use std::borrow::Borrow;
use std::collections::{HashMap, HashSet};
use std::hash::Hash;

use crate::model::{
    Change, ClaimRec, EdgeRec, EventRow, GraphState, K_LEASE, K_RETIRED, KindRow, NodeRec,
    VocabAction, VocabRow, to_event_id,
};

#[derive(Clone, Debug)]
struct LiveSlots<K> {
    rows: Vec<usize>,
    live: Vec<bool>,
    pos: HashMap<K, usize>,
}

impl<K> Default for LiveSlots<K> {
    fn default() -> Self {
        Self {
            rows: Vec::new(),
            live: Vec::new(),
            pos: HashMap::new(),
        }
    }
}

impl<K> LiveSlots<K>
where
    K: Eq + Hash,
{
    fn push_raw(&mut self, row: usize) {
        self.rows.push(row);
    }

    fn reverse(&mut self) {
        self.rows.reverse();
    }

    fn reindex(&mut self, key_of: impl Fn(usize) -> Option<K>) {
        self.live = vec![true; self.rows.len()];
        self.pos.clear();
        for (i, row) in self.rows.iter().copied().enumerate() {
            if let Some(key) = key_of(row) {
                self.pos.insert(key, i);
            }
        }
    }

    fn compact(&mut self, key_of: impl Fn(usize) -> Option<K>) {
        if self.rows.len() <= self.pos.len().saturating_mul(2).saturating_add(8) {
            return;
        }
        let mut rows = Vec::with_capacity(self.pos.len());
        for (i, row) in self.rows.drain(..).enumerate() {
            if self.live.get(i).copied().unwrap_or(false) {
                rows.push(row);
            }
        }
        self.rows = rows;
        self.reindex(key_of);
    }

    fn tombstone<Q>(&mut self, key: &Q)
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        if let Some(pos) = self.pos.remove(key)
            && let Some(flag) = self.live.get_mut(pos)
        {
            *flag = false;
        }
    }

    fn insert(&mut self, key: K, row: usize) {
        let pos = self.rows.len();
        self.rows.push(row);
        self.live.push(true);
        self.pos.insert(key, pos);
    }

    fn offset<Q>(&self, key: &Q) -> Option<usize>
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        self.pos
            .get(key)
            .and_then(|pos| self.rows.get(*pos).copied())
    }

    fn live_rev(&self) -> impl Iterator<Item = usize> + '_ {
        self.rows
            .iter()
            .rev()
            .zip(self.live.iter().rev())
            .filter_map(|(row, live)| live.then_some(*row))
    }
}

fn node_slot_key(nodes: &[NodeRec], idx: usize) -> Option<(String, String)> {
    nodes
        .get(idx)
        .map(|row| (row.node_id.clone(), row.kind.clone()))
}

fn edge_slot_key(edges: &[EdgeRec], idx: usize) -> Option<String> {
    edges.get(idx).map(|row| row.edge_id.clone())
}

fn lease_slot_key(claims: &[ClaimRec], idx: usize) -> Option<String> {
    claims.get(idx).map(|row| row.claim_id.clone())
}

#[derive(Clone, Debug, Default)]
pub(crate) struct GraphIndex {
    pub kinds: HashMap<String, bool>,
    pub node_exists: HashSet<String>,
    pub retired_nodes: HashSet<String>,
    pub node_ids_oldest: Vec<String>,
    pub carried_kinds: HashMap<String, HashSet<String>>,
    active_nodes: LiveSlots<(String, String)>,
    pub active_nodes_by_id: HashMap<String, Vec<usize>>,
    pub node_history: HashMap<String, Vec<usize>>,
    pub edge_exists: HashSet<String>,
    pub retired_edges: HashSet<String>,
    pub edge_first: HashMap<String, usize>,
    active_edges: LiveSlots<String>,
    pub edges_from: HashMap<String, Vec<usize>>,
    pub edges_to: HashMap<String, Vec<usize>>,
    pub claim_exists: HashSet<String>,
    pub retired_claims: HashSet<String>,
    pub claim_lease: HashMap<String, usize>,
    live_leases: LiveSlots<String>,
    pub leases_by_node: HashMap<String, Vec<usize>>,
    pub claim_history: HashMap<String, Vec<usize>>,
    pub changes_at: HashMap<u64, Vec<Change>>,
}

impl GraphIndex {
    pub fn rebuild(state: &GraphState) -> Self {
        let mut index = Self::default();
        index.rebuild_events(state);
        index.rebuild_vocab(state);
        index.rebuild_nodes(state);
        index.rebuild_edges(state);
        index.rebuild_claims(state);
        index.rebuild_changes(state);
        index
    }

    fn rebuild_events(&mut self, state: &GraphState) {
        for event in &state.events {
            self.changes_at.entry(event.event_id).or_default();
        }
    }

    fn rebuild_vocab(&mut self, state: &GraphState) {
        for row in &state.vocab {
            self.kinds.entry(row.kind.clone()).or_insert(false);
            if row.action == VocabAction::Retire {
                self.kinds.insert(row.kind.clone(), true);
            }
        }
    }

    fn rebuild_nodes(&mut self, state: &GraphState) {
        for (idx, row) in state.nodes.iter().enumerate() {
            if self.node_exists.insert(row.node_id.clone()) {
                self.node_ids_oldest.push(row.node_id.clone());
            }
            if row.kind == K_RETIRED {
                self.retired_nodes.insert(row.node_id.clone());
            }
            self.node_history
                .entry(row.node_id.clone())
                .or_default()
                .push(idx);
            self.carried_kinds
                .entry(row.node_id.clone())
                .or_default()
                .insert(row.kind.clone());
        }
        self.rebuild_active_nodes(state);
    }

    fn rebuild_active_nodes(&mut self, state: &GraphState) {
        let mut seen = HashSet::new();
        for (rev_i, row) in state.nodes.iter().rev().enumerate() {
            if self.retired_nodes.contains(&row.node_id) {
                continue;
            }
            let key = (row.node_id.clone(), row.kind.clone());
            if !seen.insert(key) {
                continue;
            }
            let idx = state.nodes.len() - 1 - rev_i;
            self.active_nodes.push_raw(idx);
            self.active_nodes_by_id
                .entry(row.node_id.clone())
                .or_default()
                .push(idx);
        }
        self.active_nodes.reverse();
        for rows in self.active_nodes_by_id.values_mut() {
            rows.reverse();
        }
        self.active_nodes
            .reindex(|idx| node_slot_key(&state.nodes, idx));
    }

    fn rebuild_edges(&mut self, state: &GraphState) {
        for (idx, row) in state.edges.iter().enumerate() {
            self.edge_exists.insert(row.edge_id.clone());
            self.edge_first.entry(row.edge_id.clone()).or_insert(idx);
            if row.kind == K_RETIRED {
                self.retired_edges.insert(row.edge_id.clone());
            }
        }
        self.rebuild_active_edges(state);
    }

    fn rebuild_active_edges(&mut self, state: &GraphState) {
        let mut seen = HashSet::new();
        for (rev_i, row) in state.edges.iter().rev().enumerate() {
            if self.retired_edges.contains(&row.edge_id) || !seen.insert(row.edge_id.clone()) {
                continue;
            }
            if self.node_active(&row.src_node_id) && self.node_active(&row.dst_node_id) {
                let idx = state.edges.len() - 1 - rev_i;
                self.push_active_edge_back(idx, row);
            }
        }
        self.active_edges.reverse();
        for rows in self.edges_from.values_mut() {
            rows.reverse();
        }
        for rows in self.edges_to.values_mut() {
            rows.reverse();
        }
        self.active_edges
            .reindex(|idx| edge_slot_key(&state.edges, idx));
    }

    fn rebuild_claims(&mut self, state: &GraphState) {
        for (idx, row) in state.claims.iter().enumerate() {
            self.claim_exists.insert(row.claim_id.clone());
            if row.kind == K_RETIRED {
                self.retired_claims.insert(row.claim_id.clone());
            }
            if row.kind == K_LEASE {
                self.claim_lease.insert(row.claim_id.clone(), idx);
            }
            self.claim_history
                .entry(row.node_id.clone())
                .or_default()
                .push(idx);
        }
        for (rev_i, row) in state.claims.iter().rev().enumerate() {
            if self.lease_live(row) {
                let idx = state.claims.len() - 1 - rev_i;
                self.live_leases.push_raw(idx);
                self.leases_by_node
                    .entry(row.node_id.clone())
                    .or_default()
                    .push(idx);
            }
        }
        self.live_leases.reverse();
        for rows in self.leases_by_node.values_mut() {
            rows.reverse();
        }
        self.live_leases
            .reindex(|idx| lease_slot_key(&state.claims, idx));
    }

    fn rebuild_changes(&mut self, state: &GraphState) {
        let mut grouped: HashMap<u64, Vec<Change>> = HashMap::new();
        for row in vocab_wire(&state.vocab) {
            grouped
                .entry(row.event_id)
                .or_default()
                .push(Change::Kind(kind_row(row)));
        }
        for row in state.nodes.iter().rev() {
            grouped
                .entry(row.event_id)
                .or_default()
                .push(Change::Node(row.to_row()));
        }
        for row in state.edges.iter().rev() {
            grouped
                .entry(row.event_id)
                .or_default()
                .push(Change::Edge(row.to_row()));
        }
        for row in state.claims.iter().rev() {
            grouped
                .entry(row.event_id)
                .or_default()
                .push(Change::Claim(row.to_row()));
        }
        for changes in grouped.values_mut() {
            changes.reverse();
        }
        self.changes_at = grouped;
    }

    fn node_active(&self, nid: &str) -> bool {
        self.node_exists.contains(nid) && !self.retired_nodes.contains(nid)
    }

    fn lease_live(&self, row: &ClaimRec) -> bool {
        row.kind == K_LEASE
            && !self.retired_claims.contains(&row.claim_id)
            && !self.retired_nodes.contains(&row.node_id)
    }

    fn push_active_edge_back(&mut self, idx: usize, row: &EdgeRec) {
        self.active_edges.push_raw(idx);
        self.edges_from
            .entry(row.src_node_id.clone())
            .or_default()
            .push(idx);
        self.edges_to
            .entry(row.dst_node_id.clone())
            .or_default()
            .push(idx);
    }

    pub fn live_nodes_rev(&self) -> impl Iterator<Item = usize> + '_ {
        self.active_nodes.live_rev()
    }

    pub fn live_edges_rev(&self) -> impl Iterator<Item = usize> + '_ {
        self.active_edges.live_rev()
    }

    pub fn live_leases_rev(&self) -> impl Iterator<Item = usize> + '_ {
        self.live_leases.live_rev()
    }

    pub fn active_edge_offset(&self, edge_id: &str) -> Option<usize> {
        self.active_edges.offset(edge_id)
    }

    pub fn note_event(&mut self, event: &EventRow) {
        self.changes_at.entry(event.event_id).or_default();
    }

    pub fn note_vocab(&mut self, row: &VocabRow) {
        match row.action {
            VocabAction::Add => {
                self.kinds.insert(row.kind.clone(), false);
            }
            VocabAction::Retire => {
                self.kinds.insert(row.kind.clone(), true);
            }
        }
    }

    pub fn note_node(
        &mut self,
        nodes: &[NodeRec],
        edges: &[EdgeRec],
        claims: &[ClaimRec],
        idx: usize,
    ) {
        let Some(row) = nodes.get(idx) else {
            return;
        };
        if self.node_exists.insert(row.node_id.clone()) {
            self.node_ids_oldest.push(row.node_id.clone());
        }
        self.node_history
            .entry(row.node_id.clone())
            .or_default()
            .push(idx);
        self.carried_kinds
            .entry(row.node_id.clone())
            .or_default()
            .insert(row.kind.clone());
        if row.kind == K_RETIRED {
            let nid = row.node_id.clone();
            self.retire_node(nodes, edges, claims, &nid);
        } else if !self.retired_nodes.contains(&row.node_id) {
            self.bump_active_node(nodes, idx);
        }
    }

    fn retire_node(
        &mut self,
        nodes: &[NodeRec],
        edges: &[EdgeRec],
        claims: &[ClaimRec],
        nid: &str,
    ) {
        self.retired_nodes.insert(nid.to_string());
        if let Some(rows) = self.active_nodes_by_id.remove(nid) {
            for idx in rows {
                if let Some(key) = node_slot_key(nodes, idx) {
                    self.active_nodes.tombstone(&key);
                }
            }
        }
        self.drop_leases_for_node(claims, nid);
        self.drop_edges_touching(edges, nid);
        self.active_nodes.compact(|slot| node_slot_key(nodes, slot));
    }

    fn drop_leases_for_node(&mut self, claims: &[ClaimRec], nid: &str) {
        if let Some(rows) = self.leases_by_node.remove(nid) {
            for idx in rows {
                if let Some(row) = claims.get(idx) {
                    self.live_leases.tombstone(&row.claim_id);
                }
            }
        }
        self.live_leases
            .compact(|slot| lease_slot_key(claims, slot));
    }

    fn drop_edges_touching(&mut self, edges: &[EdgeRec], nid: &str) {
        let mut ids = HashSet::new();
        if let Some(rows) = self.edges_from.get(nid) {
            for idx in rows {
                if let Some(row) = edges.get(*idx) {
                    ids.insert(row.edge_id.clone());
                }
            }
        }
        if let Some(rows) = self.edges_to.get(nid) {
            for idx in rows {
                if let Some(row) = edges.get(*idx) {
                    ids.insert(row.edge_id.clone());
                }
            }
        }
        for edge_id in ids {
            self.drop_active_edge(edges, &edge_id);
        }
    }

    fn bump_active_node(&mut self, nodes: &[NodeRec], idx: usize) {
        let Some(row) = nodes.get(idx) else {
            return;
        };
        let Some(key) = node_slot_key(nodes, idx) else {
            return;
        };
        self.active_nodes.tombstone(&key);
        self.active_nodes.insert(key, idx);
        let node_id = row.node_id.clone();
        let kind = row.kind.clone();
        let list = self.active_nodes_by_id.entry(node_id).or_default();
        list.retain(|item| nodes.get(*item).map(|r| r.kind.as_str()) != Some(kind.as_str()));
        list.push(idx);
        self.active_nodes.compact(|slot| node_slot_key(nodes, slot));
    }

    pub fn note_edge(&mut self, edges: &[EdgeRec], idx: usize) {
        let Some(row) = edges.get(idx) else {
            return;
        };
        self.edge_exists.insert(row.edge_id.clone());
        self.edge_first.entry(row.edge_id.clone()).or_insert(idx);
        if row.kind == K_RETIRED {
            self.retired_edges.insert(row.edge_id.clone());
            let edge_id = row.edge_id.clone();
            self.drop_active_edge(edges, &edge_id);
            return;
        }
        if self.retired_edges.contains(&row.edge_id) {
            return;
        }
        if self.node_active(&row.src_node_id) && self.node_active(&row.dst_node_id) {
            let edge_id = row.edge_id.clone();
            self.drop_active_edge(edges, &edge_id);
            self.bump_active_edge(edges, idx);
        }
    }

    fn bump_active_edge(&mut self, edges: &[EdgeRec], idx: usize) {
        let Some(row) = edges.get(idx) else {
            return;
        };
        self.active_edges.insert(row.edge_id.clone(), idx);
        self.edges_from
            .entry(row.src_node_id.clone())
            .or_default()
            .push(idx);
        self.edges_to
            .entry(row.dst_node_id.clone())
            .or_default()
            .push(idx);
        self.active_edges.compact(|slot| edge_slot_key(edges, slot));
    }

    fn drop_active_edge(&mut self, edges: &[EdgeRec], edge_id: &str) {
        let Some(off) = self.active_edges.offset(edge_id) else {
            return;
        };
        let Some(row) = edges.get(off) else {
            return;
        };
        let src = row.src_node_id.clone();
        let dst = row.dst_node_id.clone();
        self.active_edges.tombstone(edge_id);
        if let Some(list) = self.edges_from.get_mut(&src) {
            list.retain(|item| edges.get(*item).map(|r| r.edge_id.as_str()) != Some(edge_id));
        }
        if let Some(list) = self.edges_to.get_mut(&dst) {
            list.retain(|item| edges.get(*item).map(|r| r.edge_id.as_str()) != Some(edge_id));
        }
        self.active_edges.compact(|slot| edge_slot_key(edges, slot));
    }

    pub fn note_claim(&mut self, claims: &[ClaimRec], idx: usize) {
        let Some(row) = claims.get(idx) else {
            return;
        };
        self.claim_exists.insert(row.claim_id.clone());
        self.claim_history
            .entry(row.node_id.clone())
            .or_default()
            .push(idx);
        if row.kind == K_LEASE {
            self.claim_lease.insert(row.claim_id.clone(), idx);
        }
        if row.kind == K_RETIRED {
            self.retired_claims.insert(row.claim_id.clone());
            let claim_id = row.claim_id.clone();
            let node_id = row.node_id.clone();
            self.drop_live_lease(claims, &claim_id, &node_id);
            return;
        }
        if self.lease_live(row) {
            self.live_leases.insert(row.claim_id.clone(), idx);
            self.leases_by_node
                .entry(row.node_id.clone())
                .or_default()
                .push(idx);
            self.live_leases
                .compact(|slot| lease_slot_key(claims, slot));
        }
    }

    fn drop_live_lease(&mut self, claims: &[ClaimRec], claim_id: &str, node_id: &str) {
        self.live_leases.tombstone(claim_id);
        if let Some(list) = self.leases_by_node.get_mut(node_id) {
            list.retain(|item| claims.get(*item).map(|r| r.claim_id.as_str()) != Some(claim_id));
        }
        self.live_leases
            .compact(|slot| lease_slot_key(claims, slot));
    }
}

pub(crate) fn vocab_wire(vocab: &[VocabRow]) -> Vec<&VocabRow> {
    let split = vocab
        .iter()
        .position(|row| row.event_id != 1)
        .unwrap_or(vocab.len());
    let mut out: Vec<&VocabRow> = vocab[split..].iter().rev().collect();
    out.extend(vocab[..split].iter());
    out
}

pub(crate) fn vocab_chrono(wire: Vec<VocabRow>) -> Vec<VocabRow> {
    let split = wire
        .iter()
        .rposition(|row| row.event_id != 1)
        .map(|idx| idx + 1)
        .unwrap_or(0);
    let mut out = wire[split..].to_vec();
    out.extend(wire[..split].iter().rev().cloned());
    out
}

fn kind_row(row: &VocabRow) -> KindRow {
    KindRow {
        event_id: to_event_id(row.event_id),
        kind: row.kind.clone(),
        version: row.version as i64,
        retired: row.action == VocabAction::Retire,
    }
}

impl GraphState {
    pub(crate) fn assemble(
        events: Vec<EventRow>,
        vocab: Vec<VocabRow>,
        nodes: Vec<NodeRec>,
        edges: Vec<EdgeRec>,
        claims: Vec<ClaimRec>,
    ) -> Self {
        let mut state = Self {
            events,
            vocab,
            nodes,
            edges,
            claims,
            index: Box::new(GraphIndex::default()),
        };
        state.rebuild_index();
        state
    }

    pub(crate) fn rebuild_index(&mut self) {
        *self.index = GraphIndex::rebuild(self);
    }

    pub(crate) fn push_event_row(&mut self, event: EventRow) {
        self.index.note_event(&event);
        self.events.push(event);
    }

    pub(crate) fn push_vocab_row(&mut self, row: VocabRow) {
        self.index.note_vocab(&row);
        self.vocab.push(row);
        self.seal_changes();
    }

    pub(crate) fn push_node_row(&mut self, row: NodeRec) {
        self.nodes.push(row);
        let idx = self.nodes.len() - 1;
        self.index
            .note_node(&self.nodes, &self.edges, &self.claims, idx);
        self.seal_changes();
    }

    pub(crate) fn push_edge_row(&mut self, row: EdgeRec) {
        self.edges.push(row);
        let idx = self.edges.len() - 1;
        self.index.note_edge(&self.edges, idx);
        self.seal_changes();
    }

    pub(crate) fn push_claim_row(&mut self, row: ClaimRec) {
        self.claims.push(row);
        let idx = self.claims.len() - 1;
        self.index.note_claim(&self.claims, idx);
        self.seal_changes();
    }

    fn seal_changes(&mut self) {
        let Some(event) = self.events.last() else {
            return;
        };
        let eid = event.event_id;
        let mut changes = Vec::new();
        for row in self
            .vocab
            .iter()
            .rev()
            .take_while(|row| row.event_id == eid)
        {
            changes.push(Change::Kind(kind_row(row)));
        }
        for row in self
            .nodes
            .iter()
            .rev()
            .take_while(|row| row.event_id == eid)
        {
            changes.push(Change::Node(row.to_row()));
        }
        for row in self
            .edges
            .iter()
            .rev()
            .take_while(|row| row.event_id == eid)
        {
            changes.push(Change::Edge(row.to_row()));
        }
        for row in self
            .claims
            .iter()
            .rev()
            .take_while(|row| row.event_id == eid)
        {
            changes.push(Change::Claim(row.to_row()));
        }
        changes.reverse();
        self.index.changes_at.insert(eid, changes);
    }
}
