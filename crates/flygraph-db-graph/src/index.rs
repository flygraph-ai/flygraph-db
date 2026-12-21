use std::collections::{HashMap, HashSet};

use crate::model::{
    Change, ClaimRec, EdgeRec, EventRow, GraphState, K_LEASE, K_RETIRED, KindRow, NodeRec,
    VocabAction, VocabRow, to_event_id,
};

#[derive(Clone, Debug, Default)]
#[allow(dead_code)]
pub(crate) struct GraphIndex {
    pub kinds: HashMap<String, bool>,
    pub active_kinds: Vec<String>,
    pub node_exists: HashSet<String>,
    pub retired_nodes: HashSet<String>,
    pub node_ids_oldest: Vec<String>,
    pub latest_node: HashMap<String, HashMap<String, NodeRec>>,
    pub active_nodes: Vec<NodeRec>,
    pub active_nodes_by_id: HashMap<String, Vec<NodeRec>>,
    pub active_kinds_by_node: HashMap<String, HashSet<String>>,
    pub node_history: HashMap<String, Vec<NodeRec>>,
    pub edge_exists: HashSet<String>,
    pub retired_edges: HashSet<String>,
    pub edge_endpoints: HashMap<String, (String, String)>,
    pub latest_edge: HashMap<String, EdgeRec>,
    pub active_edges: Vec<EdgeRec>,
    pub active_edge_by_id: HashMap<String, EdgeRec>,
    pub edges_from: HashMap<String, Vec<EdgeRec>>,
    pub edges_to: HashMap<String, Vec<EdgeRec>>,
    pub edges_by_triple: HashMap<String, HashMap<String, HashMap<String, Vec<String>>>>,
    pub claim_exists: HashSet<String>,
    pub retired_claims: HashSet<String>,
    pub claim_lease: HashMap<String, ClaimRec>,
    pub live_leases: Vec<ClaimRec>,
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
        for row in &state.vocab {
            if row.action == VocabAction::Add && !self.kind_retired(&row.kind) {
                self.active_kinds.push(row.kind.clone());
            }
        }
    }

    fn rebuild_nodes(&mut self, state: &GraphState) {
        for row in state.nodes.iter().rev() {
            if self.node_exists.insert(row.node_id.clone()) {
                self.node_ids_oldest.push(row.node_id.clone());
            }
            if row.kind == K_RETIRED {
                self.retired_nodes.insert(row.node_id.clone());
            }
        }
        for row in &state.nodes {
            self.node_history
                .entry(row.node_id.clone())
                .or_default()
                .push(row.clone());
            self.latest_node
                .entry(row.node_id.clone())
                .or_default()
                .entry(row.kind.clone())
                .or_insert_with(|| row.clone());
        }
        self.rebuild_active_nodes(state);
    }

    fn rebuild_active_nodes(&mut self, state: &GraphState) {
        let mut seen = HashSet::new();
        for row in &state.nodes {
            if self.retired_nodes.contains(&row.node_id) {
                continue;
            }
            let key = (row.node_id.clone(), row.kind.clone());
            if !seen.insert(key) {
                continue;
            }
            self.push_active_node_back(row);
        }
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
            self.latest_edge
                .entry(row.edge_id.clone())
                .or_insert_with(|| row.clone());
        }
        self.rebuild_active_edges(state);
    }

    fn rebuild_active_edges(&mut self, state: &GraphState) {
        let mut seen = HashSet::new();
        for row in &state.edges {
            if self.retired_edges.contains(&row.edge_id) || !seen.insert(row.edge_id.clone()) {
                continue;
            }
            if self.node_active(&row.src_node_id) && self.node_active(&row.dst_node_id) {
                self.push_active_edge_back(row);
            }
        }
    }

    fn rebuild_claims(&mut self, state: &GraphState) {
        for row in &state.claims {
            self.claim_exists.insert(row.claim_id.clone());
            if row.kind == K_RETIRED {
                self.retired_claims.insert(row.claim_id.clone());
            }
            if row.kind == K_LEASE {
                self.claim_lease
                    .entry(row.claim_id.clone())
                    .or_insert_with(|| row.clone());
            }
            self.claim_history
                .entry(row.node_id.clone())
                .or_default()
                .push(row.clone());
        }
        for row in &state.claims {
            if self.lease_live(row) {
                self.live_leases.push(row.clone());
                self.leases_by_node
                    .entry(row.node_id.clone())
                    .or_default()
                    .push(row.clone());
            }
        }
    }

    fn rebuild_changes(&mut self, state: &GraphState) {
        let mut grouped: HashMap<u64, Vec<Change>> = HashMap::new();
        for row in &state.vocab {
            grouped
                .entry(row.event_id)
                .or_default()
                .push(Change::Kind(kind_row(row)));
        }
        for row in &state.nodes {
            grouped
                .entry(row.event_id)
                .or_default()
                .push(Change::Node(row.to_row()));
        }
        for row in &state.edges {
            grouped
                .entry(row.event_id)
                .or_default()
                .push(Change::Edge(row.to_row()));
        }
        for row in &state.claims {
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

    fn kind_retired(&self, kind: &str) -> bool {
        self.kinds.get(kind).copied().unwrap_or(false)
    }

    fn node_active(&self, nid: &str) -> bool {
        self.node_exists.contains(nid) && !self.retired_nodes.contains(nid)
    }

    fn lease_live(&self, row: &ClaimRec) -> bool {
        row.kind == K_LEASE
            && !self.retired_claims.contains(&row.claim_id)
            && !self.retired_nodes.contains(&row.node_id)
    }

    fn push_active_node_back(&mut self, row: &NodeRec) {
        self.active_nodes.push(row.clone());
        self.active_nodes_by_id
            .entry(row.node_id.clone())
            .or_default()
            .push(row.clone());
        self.active_kinds_by_node
            .entry(row.node_id.clone())
            .or_default()
            .insert(row.kind.clone());
    }

    fn push_active_edge_back(&mut self, row: &EdgeRec) {
        self.active_edges.push(row.clone());
        self.remember_active_edge(row);
    }

    fn remember_active_edge(&mut self, row: &EdgeRec) {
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
        self.edges_by_triple
            .entry(row.src_node_id.clone())
            .or_default()
            .entry(row.dst_node_id.clone())
            .or_default()
            .entry(row.kind.clone())
            .or_default()
            .push(row.edge_id.clone());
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
                self.active_kinds.insert(0, row.kind.clone());
            }
            VocabAction::Retire => {
                self.kinds.insert(row.kind.clone(), true);
                self.active_kinds.retain(|kind| kind != &row.kind);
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
            .insert(0, row.clone());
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
        self.active_nodes.retain(|row| row.node_id != nid);
        self.active_nodes_by_id.remove(nid);
        self.active_kinds_by_node.remove(nid);
        self.drop_leases_for_node(nid);
        self.drop_edges_touching(nid);
    }

    fn drop_leases_for_node(&mut self, nid: &str) {
        self.live_leases.retain(|row| row.node_id != nid);
        self.leases_by_node.remove(nid);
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
        self.active_nodes
            .retain(|item| !(item.node_id == row.node_id && item.kind == row.kind));
        self.active_nodes.insert(0, row.clone());
        let list = self
            .active_nodes_by_id
            .entry(row.node_id.clone())
            .or_default();
        list.retain(|item| item.kind != row.kind);
        list.insert(0, row.clone());
        self.active_kinds_by_node
            .entry(row.node_id.clone())
            .or_default()
            .insert(row.kind.clone());
    }

    pub fn note_edge(&mut self, row: &EdgeRec) {
        self.edge_exists.insert(row.edge_id.clone());
        self.edge_endpoints.insert(
            row.edge_id.clone(),
            (row.src_node_id.clone(), row.dst_node_id.clone()),
        );
        self.latest_edge.insert(row.edge_id.clone(), row.clone());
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
        self.active_edges.insert(0, row.clone());
        self.active_edge_by_id
            .insert(row.edge_id.clone(), row.clone());
        self.edges_from
            .entry(row.src_node_id.clone())
            .or_default()
            .insert(0, row.clone());
        self.edges_to
            .entry(row.dst_node_id.clone())
            .or_default()
            .insert(0, row.clone());
        self.edges_by_triple
            .entry(row.src_node_id.clone())
            .or_default()
            .entry(row.dst_node_id.clone())
            .or_default()
            .entry(row.kind.clone())
            .or_default()
            .insert(0, row.edge_id.clone());
    }

    fn drop_active_edge(&mut self, edge_id: &str) {
        let Some(row) = self.active_edge_by_id.remove(edge_id) else {
            return;
        };
        self.active_edges.retain(|item| item.edge_id != edge_id);
        if let Some(list) = self.edges_from.get_mut(&row.src_node_id) {
            list.retain(|item| item.edge_id != edge_id);
        }
        if let Some(list) = self.edges_to.get_mut(&row.dst_node_id) {
            list.retain(|item| item.edge_id != edge_id);
        }
        self.drop_triple(&row);
    }

    fn drop_triple(&mut self, row: &EdgeRec) {
        let Some(by_dst) = self.edges_by_triple.get_mut(&row.src_node_id) else {
            return;
        };
        let Some(by_kind) = by_dst.get_mut(&row.dst_node_id) else {
            return;
        };
        if let Some(ids) = by_kind.get_mut(&row.kind) {
            ids.retain(|id| id != &row.edge_id);
        }
    }

    pub fn note_claim(&mut self, row: &ClaimRec) {
        self.claim_exists.insert(row.claim_id.clone());
        self.claim_history
            .entry(row.node_id.clone())
            .or_default()
            .insert(0, row.clone());
        if row.kind == K_LEASE {
            self.claim_lease.insert(row.claim_id.clone(), row.clone());
        }
        if row.kind == K_RETIRED {
            self.retired_claims.insert(row.claim_id.clone());
            self.drop_live_lease(&row.claim_id);
            return;
        }
        if self.lease_live(row) {
            self.live_leases.insert(0, row.clone());
            self.leases_by_node
                .entry(row.node_id.clone())
                .or_default()
                .insert(0, row.clone());
        }
    }

    fn drop_live_lease(&mut self, claim_id: &str) {
        self.live_leases.retain(|row| row.claim_id != claim_id);
        for list in self.leases_by_node.values_mut() {
            list.retain(|row| row.claim_id != claim_id);
        }
    }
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
        self.index = Box::new(GraphIndex::rebuild(self));
    }

    pub(crate) fn push_event_row(&mut self, event: EventRow) {
        self.index.note_event(&event);
        self.events.insert(0, event);
    }

    pub(crate) fn push_vocab_row(&mut self, row: VocabRow) {
        self.index.note_vocab(&row);
        self.vocab.insert(0, row);
        self.seal_changes();
    }

    pub(crate) fn push_node_row(&mut self, row: NodeRec) {
        self.index.note_node(&row);
        self.nodes.insert(0, row);
        self.seal_changes();
    }

    pub(crate) fn push_edge_row(&mut self, row: EdgeRec) {
        self.index.note_edge(&row);
        self.edges.insert(0, row);
        self.seal_changes();
    }

    pub(crate) fn push_claim_row(&mut self, row: ClaimRec) {
        self.index.note_claim(&row);
        self.claims.insert(0, row);
        self.seal_changes();
    }

    fn seal_changes(&mut self) {
        let Some(event) = self.events.first() else {
            return;
        };
        let eid = event.event_id;
        let mut changes = Vec::new();
        for row in self.vocab.iter().take_while(|row| row.event_id == eid) {
            changes.push(Change::Kind(kind_row(row)));
        }
        for row in self.nodes.iter().take_while(|row| row.event_id == eid) {
            changes.push(Change::Node(row.to_row()));
        }
        for row in self.edges.iter().take_while(|row| row.event_id == eid) {
            changes.push(Change::Edge(row.to_row()));
        }
        for row in self.claims.iter().take_while(|row| row.event_id == eid) {
            changes.push(Change::Claim(row.to_row()));
        }
        changes.reverse();
        self.index.changes_at.insert(eid, changes);
    }
}
