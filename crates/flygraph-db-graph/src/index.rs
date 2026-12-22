use std::collections::{HashMap, HashSet};

use crate::model::{
    Change, ClaimRec, EdgeRec, EventRow, GraphState, K_LEASE, K_RETIRED, KindRow, NodeRec,
    VocabAction, VocabRow, to_event_id,
};

#[derive(Clone, Debug, Default)]
pub(crate) struct GraphIndex {
    pub kinds: HashMap<String, bool>,
    pub node_exists: HashSet<String>,
    pub retired_nodes: HashSet<String>,
    pub node_ids_oldest: Vec<String>,
    pub latest_node: HashMap<String, HashMap<String, NodeRec>>,
    pub active_nodes: Vec<NodeRec>,
    pub active_node_live: Vec<bool>,
    pub active_node_pos: HashMap<(String, String), usize>,
    pub active_nodes_by_id: HashMap<String, Vec<NodeRec>>,
    pub node_history: HashMap<String, Vec<NodeRec>>,
    pub edge_exists: HashSet<String>,
    pub retired_edges: HashSet<String>,
    pub edge_endpoints: HashMap<String, (String, String)>,
    pub active_edges: Vec<EdgeRec>,
    pub active_edge_live: Vec<bool>,
    pub active_edge_pos: HashMap<String, usize>,
    pub active_edge_by_id: HashMap<String, EdgeRec>,
    pub edges_from: HashMap<String, Vec<EdgeRec>>,
    pub edges_to: HashMap<String, Vec<EdgeRec>>,
    pub claim_exists: HashSet<String>,
    pub retired_claims: HashSet<String>,
    pub claim_lease: HashMap<String, ClaimRec>,
    pub live_leases: Vec<ClaimRec>,
    pub live_lease_flag: Vec<bool>,
    pub live_lease_pos: HashMap<String, usize>,
    pub leases_by_node: HashMap<String, Vec<ClaimRec>>,
    pub claim_history: HashMap<String, Vec<ClaimRec>>,
    pub recorded_at: HashMap<u64, i64>,
    pub events_by_id: HashMap<u64, EventRow>,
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
            self.recorded_at.insert(event.event_id, event.recorded_at);
            self.events_by_id.insert(event.event_id, event.clone());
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
        for row in &state.nodes {
            if self.node_exists.insert(row.node_id.clone()) {
                self.node_ids_oldest.push(row.node_id.clone());
            }
            if row.kind == K_RETIRED {
                self.retired_nodes.insert(row.node_id.clone());
            }
            self.node_history
                .entry(row.node_id.clone())
                .or_default()
                .push(row.clone());
            self.latest_node
                .entry(row.node_id.clone())
                .or_default()
                .insert(row.kind.clone(), row.clone());
        }
        self.rebuild_active_nodes(state);
    }

    fn rebuild_active_nodes(&mut self, state: &GraphState) {
        let mut seen = HashSet::new();
        for row in state.nodes.iter().rev() {
            if self.retired_nodes.contains(&row.node_id) {
                continue;
            }
            let key = (row.node_id.clone(), row.kind.clone());
            if !seen.insert(key) {
                continue;
            }
            self.active_nodes.push(row.clone());
            self.active_nodes_by_id
                .entry(row.node_id.clone())
                .or_default()
                .push(row.clone());
        }
        self.active_nodes.reverse();
        for rows in self.active_nodes_by_id.values_mut() {
            rows.reverse();
        }
        self.reindex_active_nodes();
    }

    fn rebuild_edges(&mut self, state: &GraphState) {
        for row in &state.edges {
            self.edge_exists.insert(row.edge_id.clone());
            self.edge_endpoints
                .entry(row.edge_id.clone())
                .or_insert_with(|| (row.src_node_id.clone(), row.dst_node_id.clone()));
            if row.kind == K_RETIRED {
                self.retired_edges.insert(row.edge_id.clone());
            }
        }
        self.rebuild_active_edges(state);
    }

    fn rebuild_active_edges(&mut self, state: &GraphState) {
        let mut seen = HashSet::new();
        for row in state.edges.iter().rev() {
            if self.retired_edges.contains(&row.edge_id) || !seen.insert(row.edge_id.clone()) {
                continue;
            }
            if self.node_active(&row.src_node_id) && self.node_active(&row.dst_node_id) {
                self.push_active_edge_back(row);
            }
        }
        self.active_edges.reverse();
        for rows in self.edges_from.values_mut() {
            rows.reverse();
        }
        for rows in self.edges_to.values_mut() {
            rows.reverse();
        }
        self.reindex_active_edges();
    }

    fn rebuild_claims(&mut self, state: &GraphState) {
        for row in &state.claims {
            self.claim_exists.insert(row.claim_id.clone());
            if row.kind == K_RETIRED {
                self.retired_claims.insert(row.claim_id.clone());
            }
            if row.kind == K_LEASE {
                self.claim_lease.insert(row.claim_id.clone(), row.clone());
            }
            self.claim_history
                .entry(row.node_id.clone())
                .or_default()
                .push(row.clone());
        }
        for row in state.claims.iter().rev() {
            if self.lease_live(row) {
                self.live_leases.push(row.clone());
                self.leases_by_node
                    .entry(row.node_id.clone())
                    .or_default()
                    .push(row.clone());
            }
        }
        self.live_leases.reverse();
        for rows in self.leases_by_node.values_mut() {
            rows.reverse();
        }
        self.reindex_live_leases();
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

    fn push_active_edge_back(&mut self, row: &EdgeRec) {
        self.active_edges.push(row.clone());
        self.active_edge_by_id
            .insert(row.edge_id.clone(), row.clone());
        self.edges_from
            .entry(row.src_node_id.clone())
            .or_default()
            .push(row.clone());
        self.edges_to
            .entry(row.dst_node_id.clone())
            .or_default()
            .push(row.clone());
    }

    fn needs_compact(slots: usize, live: usize) -> bool {
        slots > live.saturating_mul(2).saturating_add(8)
    }

    fn reindex_active_nodes(&mut self) {
        self.active_node_live = vec![true; self.active_nodes.len()];
        self.active_node_pos.clear();
        for (i, row) in self.active_nodes.iter().enumerate() {
            self.active_node_pos
                .insert((row.node_id.clone(), row.kind.clone()), i);
        }
    }

    fn reindex_active_edges(&mut self) {
        self.active_edge_live = vec![true; self.active_edges.len()];
        self.active_edge_pos.clear();
        for (i, row) in self.active_edges.iter().enumerate() {
            self.active_edge_pos.insert(row.edge_id.clone(), i);
        }
    }

    fn reindex_live_leases(&mut self) {
        self.live_lease_flag = vec![true; self.live_leases.len()];
        self.live_lease_pos.clear();
        for (i, row) in self.live_leases.iter().enumerate() {
            self.live_lease_pos.insert(row.claim_id.clone(), i);
        }
    }

    fn compact_active_nodes(&mut self) {
        if !Self::needs_compact(self.active_nodes.len(), self.active_node_pos.len()) {
            return;
        }
        let mut nodes = Vec::with_capacity(self.active_node_pos.len());
        for (i, row) in self.active_nodes.drain(..).enumerate() {
            if self.active_node_live.get(i).copied().unwrap_or(false) {
                nodes.push(row);
            }
        }
        self.active_nodes = nodes;
        self.reindex_active_nodes();
    }

    fn compact_active_edges(&mut self) {
        if !Self::needs_compact(self.active_edges.len(), self.active_edge_pos.len()) {
            return;
        }
        let mut edges = Vec::with_capacity(self.active_edge_pos.len());
        for (i, row) in self.active_edges.drain(..).enumerate() {
            if self.active_edge_live.get(i).copied().unwrap_or(false) {
                edges.push(row);
            }
        }
        self.active_edges = edges;
        self.reindex_active_edges();
    }

    fn compact_live_leases(&mut self) {
        if !Self::needs_compact(self.live_leases.len(), self.live_lease_pos.len()) {
            return;
        }
        let mut leases = Vec::with_capacity(self.live_lease_pos.len());
        for (i, row) in self.live_leases.drain(..).enumerate() {
            if self.live_lease_flag.get(i).copied().unwrap_or(false) {
                leases.push(row);
            }
        }
        self.live_leases = leases;
        self.reindex_live_leases();
    }

    fn tombstone_active_node(&mut self, node_id: &str, kind: &str) {
        let key = (node_id.to_string(), kind.to_string());
        if let Some(pos) = self.active_node_pos.remove(&key)
            && let Some(flag) = self.active_node_live.get_mut(pos)
        {
            *flag = false;
        }
    }

    fn tombstone_active_edge(&mut self, edge_id: &str) {
        if let Some(pos) = self.active_edge_pos.remove(edge_id)
            && let Some(flag) = self.active_edge_live.get_mut(pos)
        {
            *flag = false;
        }
    }

    fn tombstone_live_lease(&mut self, claim_id: &str) {
        if let Some(pos) = self.live_lease_pos.remove(claim_id)
            && let Some(flag) = self.live_lease_flag.get_mut(pos)
        {
            *flag = false;
        }
    }

    pub fn live_nodes_rev(&self) -> impl Iterator<Item = &NodeRec> + '_ {
        self.active_nodes
            .iter()
            .rev()
            .zip(self.active_node_live.iter().rev())
            .filter_map(|(row, live)| live.then_some(row))
    }

    pub fn live_edges_rev(&self) -> impl Iterator<Item = &EdgeRec> + '_ {
        self.active_edges
            .iter()
            .rev()
            .zip(self.active_edge_live.iter().rev())
            .filter_map(|(row, live)| live.then_some(row))
    }

    pub fn live_leases_rev(&self) -> impl Iterator<Item = &ClaimRec> + '_ {
        self.live_leases
            .iter()
            .rev()
            .zip(self.live_lease_flag.iter().rev())
            .filter_map(|(row, live)| live.then_some(row))
    }

    pub fn note_event(&mut self, event: &EventRow) {
        self.recorded_at.insert(event.event_id, event.recorded_at);
        self.events_by_id.insert(event.event_id, event.clone());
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

    pub fn note_node(&mut self, row: &NodeRec) {
        if self.node_exists.insert(row.node_id.clone()) {
            self.node_ids_oldest.push(row.node_id.clone());
        }
        self.node_history
            .entry(row.node_id.clone())
            .or_default()
            .push(row.clone());
        self.latest_node
            .entry(row.node_id.clone())
            .or_default()
            .insert(row.kind.clone(), row.clone());
        if row.kind == K_RETIRED {
            self.retire_node(&row.node_id);
        } else if !self.retired_nodes.contains(&row.node_id) {
            self.bump_active_node(row);
        }
    }

    fn retire_node(&mut self, nid: &str) {
        self.retired_nodes.insert(nid.to_string());
        if let Some(rows) = self.active_nodes_by_id.remove(nid) {
            for row in rows {
                self.tombstone_active_node(&row.node_id, &row.kind);
            }
        }
        self.drop_leases_for_node(nid);
        self.drop_edges_touching(nid);
        self.compact_active_nodes();
    }

    fn drop_leases_for_node(&mut self, nid: &str) {
        if let Some(rows) = self.leases_by_node.remove(nid) {
            for row in rows {
                self.tombstone_live_lease(&row.claim_id);
            }
        }
        self.compact_live_leases();
    }

    fn drop_edges_touching(&mut self, nid: &str) {
        let mut ids = HashSet::new();
        if let Some(rows) = self.edges_from.get(nid) {
            for row in rows {
                ids.insert(row.edge_id.clone());
            }
        }
        if let Some(rows) = self.edges_to.get(nid) {
            for row in rows {
                ids.insert(row.edge_id.clone());
            }
        }
        for edge_id in ids {
            self.drop_active_edge(&edge_id);
        }
    }

    fn bump_active_node(&mut self, row: &NodeRec) {
        self.tombstone_active_node(&row.node_id, &row.kind);
        let pos = self.active_nodes.len();
        self.active_nodes.push(row.clone());
        self.active_node_live.push(true);
        self.active_node_pos
            .insert((row.node_id.clone(), row.kind.clone()), pos);
        let list = self
            .active_nodes_by_id
            .entry(row.node_id.clone())
            .or_default();
        list.retain(|item| item.kind != row.kind);
        list.push(row.clone());
        self.compact_active_nodes();
    }

    pub fn note_edge(&mut self, row: &EdgeRec) {
        self.edge_exists.insert(row.edge_id.clone());
        self.edge_endpoints.insert(
            row.edge_id.clone(),
            (row.src_node_id.clone(), row.dst_node_id.clone()),
        );
        if row.kind == K_RETIRED {
            self.retired_edges.insert(row.edge_id.clone());
            self.drop_active_edge(&row.edge_id);
            return;
        }
        if self.retired_edges.contains(&row.edge_id) {
            return;
        }
        if self.node_active(&row.src_node_id) && self.node_active(&row.dst_node_id) {
            self.drop_active_edge(&row.edge_id);
            self.bump_active_edge(row);
        }
    }

    fn bump_active_edge(&mut self, row: &EdgeRec) {
        let pos = self.active_edges.len();
        self.active_edges.push(row.clone());
        self.active_edge_live.push(true);
        self.active_edge_pos.insert(row.edge_id.clone(), pos);
        self.active_edge_by_id
            .insert(row.edge_id.clone(), row.clone());
        self.edges_from
            .entry(row.src_node_id.clone())
            .or_default()
            .push(row.clone());
        self.edges_to
            .entry(row.dst_node_id.clone())
            .or_default()
            .push(row.clone());
        self.compact_active_edges();
    }

    fn drop_active_edge(&mut self, edge_id: &str) {
        let Some(row) = self.active_edge_by_id.remove(edge_id) else {
            return;
        };
        self.tombstone_active_edge(edge_id);
        if let Some(list) = self.edges_from.get_mut(&row.src_node_id) {
            list.retain(|item| item.edge_id != edge_id);
        }
        if let Some(list) = self.edges_to.get_mut(&row.dst_node_id) {
            list.retain(|item| item.edge_id != edge_id);
        }
        self.compact_active_edges();
    }

    pub fn note_claim(&mut self, row: &ClaimRec) {
        self.claim_exists.insert(row.claim_id.clone());
        self.claim_history
            .entry(row.node_id.clone())
            .or_default()
            .push(row.clone());
        if row.kind == K_LEASE {
            self.claim_lease.insert(row.claim_id.clone(), row.clone());
        }
        if row.kind == K_RETIRED {
            self.retired_claims.insert(row.claim_id.clone());
            self.drop_live_lease(&row.claim_id, &row.node_id);
            return;
        }
        if self.lease_live(row) {
            let pos = self.live_leases.len();
            self.live_leases.push(row.clone());
            self.live_lease_flag.push(true);
            self.live_lease_pos.insert(row.claim_id.clone(), pos);
            self.leases_by_node
                .entry(row.node_id.clone())
                .or_default()
                .push(row.clone());
            self.compact_live_leases();
        }
    }

    fn drop_live_lease(&mut self, claim_id: &str, node_id: &str) {
        self.tombstone_live_lease(claim_id);
        if let Some(list) = self.leases_by_node.get_mut(node_id) {
            list.retain(|row| row.claim_id != claim_id);
        }
        self.compact_live_leases();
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
        self.index.note_node(&row);
        self.nodes.push(row);
        self.seal_changes();
    }

    pub(crate) fn push_edge_row(&mut self, row: EdgeRec) {
        self.index.note_edge(&row);
        self.edges.push(row);
        self.seal_changes();
    }

    pub(crate) fn push_claim_row(&mut self, row: ClaimRec) {
        self.index.note_claim(&row);
        self.claims.push(row);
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
