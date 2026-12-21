use crate::model::{
    Change, ClaimRec, EdgeRec, EventId, GraphState, K_LEASE, K_RETIRED, KindRow, NodeRec, Recorded,
    VocabAction, VocabState, to_event_id,
};

fn max_ts(a: i64, b: i64) -> i64 {
    if a <= b { b } else { a }
}

impl GraphState {
    pub fn last_event_id(&self) -> u64 {
        self.events.first().map(|e| e.event_id).unwrap_or(0)
    }

    pub fn last_recorded_at(&self) -> i64 {
        self.events.first().map(|e| e.recorded_at).unwrap_or(0)
    }

    pub fn vocab_version(&self) -> u64 {
        self.vocab.first().map(|v| v.version).unwrap_or(0)
    }

    pub fn kind_exists(&self, k: &str) -> bool {
        self.vocab.iter().any(|v| v.kind == k)
    }

    pub fn kind_retired(&self, k: &str) -> bool {
        self.vocab
            .iter()
            .any(|v| v.kind == k && v.action == VocabAction::Retire)
    }

    pub fn kind_active(&self, k: &str) -> bool {
        self.kind_exists(k) && !self.kind_retired(k)
    }

    pub fn node_exists(&self, nid: &str) -> bool {
        self.nodes.iter().any(|n| n.node_id == nid)
    }

    pub fn node_retired(&self, nid: &str) -> bool {
        self.nodes
            .iter()
            .any(|n| n.node_id == nid && n.kind == K_RETIRED)
    }

    pub fn node_active(&self, nid: &str) -> bool {
        self.node_exists(nid) && !self.node_retired(nid)
    }

    pub fn edge_exists(&self, eid: &str) -> bool {
        self.edges.iter().any(|e| e.edge_id == eid)
    }

    pub fn edge_retired(&self, eid: &str) -> bool {
        self.edges
            .iter()
            .any(|e| e.edge_id == eid && e.kind == K_RETIRED)
    }

    pub fn edge_endpoints(&self, eid: &str) -> Option<(String, String)> {
        self.edges
            .iter()
            .find(|e| e.edge_id == eid)
            .map(|e| (e.src_node_id.clone(), e.dst_node_id.clone()))
    }

    pub fn edge_endpoints_mismatch(&self, eid: &str, src: &str, dst: &str) -> bool {
        match self.edge_endpoints(eid) {
            Some((esrc, edst)) => esrc != src || edst != dst,
            None => false,
        }
    }

    pub fn claim_exists(&self, cid: &str) -> bool {
        self.claims.iter().any(|c| c.claim_id == cid)
    }

    pub fn claim_retired(&self, cid: &str) -> bool {
        self.claims
            .iter()
            .any(|c| c.claim_id == cid && c.kind == K_RETIRED)
    }

    pub fn claim_lease(&self, cid: &str) -> Option<&ClaimRec> {
        self.claims
            .iter()
            .find(|c| c.claim_id == cid && c.kind == K_LEASE)
    }

    pub fn active_vocabulary(&self) -> Vec<String> {
        self.vocab
            .iter()
            .filter(|v| v.action == VocabAction::Add && !self.kind_retired(&v.kind))
            .map(|v| v.kind.clone())
            .collect()
    }

    pub fn vocabulary(&self) -> VocabState {
        VocabState {
            version: self.vocab_version() as i64,
            kinds: self.active_vocabulary(),
        }
    }

    pub fn active_nodes_rec(&self) -> Vec<NodeRec> {
        let mut seen = Vec::new();
        let mut out = Vec::new();
        for r in &self.nodes {
            if self.node_retired(&r.node_id)
                || seen
                    .iter()
                    .any(|s| s == &(r.node_id.clone(), r.kind.clone()))
            {
                continue;
            }
            seen.push((r.node_id.clone(), r.kind.clone()));
            out.push(r.clone());
        }
        out
    }

    pub fn active_nodes(&self) -> Vec<crate::model::NodeRow> {
        self.active_nodes_rec()
            .iter()
            .map(NodeRec::to_row)
            .collect()
    }

    pub fn active_edges_rec(&self) -> Vec<EdgeRec> {
        let mut seen = Vec::new();
        let mut out = Vec::new();
        for r in &self.edges {
            if self.edge_retired(&r.edge_id) || seen.iter().any(|s| s == &r.edge_id) {
                seen.push(r.edge_id.clone());
                continue;
            }
            seen.push(r.edge_id.clone());
            if self.node_active(&r.src_node_id) && self.node_active(&r.dst_node_id) {
                out.push(r.clone());
            }
        }
        out
    }

    pub fn active_edges(&self) -> Vec<crate::model::EdgeRow> {
        self.active_edges_rec()
            .iter()
            .map(EdgeRec::to_row)
            .collect()
    }

    pub fn active_claims_rec(&self, now: i64) -> Vec<ClaimRec> {
        self.claims
            .iter()
            .filter(|c| {
                c.kind == K_LEASE
                    && !self.claim_retired(&c.claim_id)
                    && !self.node_retired(&c.node_id)
                    && max_ts(self.last_recorded_at(), now) < c.expires_at
            })
            .cloned()
            .collect()
    }

    pub fn active_claims(&self, now: i64) -> Vec<crate::model::ClaimRow> {
        self.active_claims_rec(now)
            .iter()
            .map(ClaimRec::to_row)
            .collect()
    }

    pub fn node_has_active_claim(&self, nid: &str, now: i64) -> bool {
        self.active_claims_rec(now).iter().any(|c| c.node_id == nid)
    }

    pub fn active_node(&self, node_id: &str) -> Vec<crate::model::NodeRow> {
        self.active_nodes_rec()
            .into_iter()
            .filter(|r| r.node_id == node_id)
            .map(|r| r.to_row())
            .collect()
    }

    pub fn active_edge(&self, edge_id: &str) -> Option<crate::model::EdgeRow> {
        self.active_edges_rec()
            .into_iter()
            .find(|e| e.edge_id == edge_id)
            .map(|e| e.to_row())
    }

    pub fn active_lease(&self, node_id: &str, now: i64) -> Option<crate::model::ClaimRow> {
        self.active_claims_rec(now)
            .into_iter()
            .find(|c| c.node_id == node_id)
            .map(|c| c.to_row())
    }

    pub fn carries(&self, nid: &str, k: &str) -> bool {
        self.active_nodes_rec()
            .iter()
            .any(|r| r.node_id == nid && r.kind == k)
    }

    pub fn matches_kinds(&self, all_of: &[&str], none_of: &[&str], nid: &str) -> bool {
        all_of.iter().all(|k| self.carries(nid, k)) && !none_of.iter().any(|k| self.carries(nid, k))
    }

    pub fn nodes_by_kinds(
        &self,
        all_of: &[&str],
        none_of: &[&str],
        limit: u32,
    ) -> Vec<crate::model::NodeRow> {
        let matching: Vec<NodeRec> = self
            .active_nodes_rec()
            .into_iter()
            .filter(|r| self.matches_kinds(all_of, none_of, &r.node_id))
            .collect();
        let ids = distinct_ids(matching.iter().map(|r| r.node_id.clone()), limit as usize);
        self.active_nodes_rec()
            .into_iter()
            .filter(|r| ids.iter().any(|id| id == &r.node_id))
            .map(|r| r.to_row())
            .collect()
    }

    pub fn unclaimed_nodes(
        &self,
        all_of: &[&str],
        none_of: &[&str],
        now: i64,
        limit: u32,
    ) -> Vec<crate::model::NodeRow> {
        let oldest: Vec<String> = self.nodes.iter().rev().map(|n| n.node_id.clone()).collect();
        let unclaimed: Vec<String> = distinct_ids(oldest.into_iter(), usize::MAX)
            .into_iter()
            .filter(|nid| {
                self.node_active(nid)
                    && self.matches_kinds(all_of, none_of, nid)
                    && !self.node_has_active_claim(nid, now)
            })
            .take(limit as usize)
            .collect();
        unclaimed
            .into_iter()
            .flat_map(|nid| self.active_node(&nid))
            .collect()
    }

    pub fn edges_from(&self, node_id: &str) -> Vec<crate::model::EdgeRow> {
        self.active_edges_rec()
            .into_iter()
            .filter(|e| e.src_node_id == node_id)
            .map(|e| e.to_row())
            .collect()
    }

    pub fn edges_to(&self, node_id: &str) -> Vec<crate::model::EdgeRow> {
        self.active_edges_rec()
            .into_iter()
            .filter(|e| e.dst_node_id == node_id)
            .map(|e| e.to_row())
            .collect()
    }

    pub fn recorded_at(&self, eid: u64) -> i64 {
        self.events
            .iter()
            .find(|e| e.event_id == eid)
            .map(|e| e.recorded_at)
            .unwrap_or(0)
    }

    pub fn node_history(&self, node_id: &str) -> Vec<Recorded<crate::model::NodeRow>> {
        self.nodes
            .iter()
            .filter(|r| r.node_id == node_id)
            .map(|r| Recorded {
                event_id: to_event_id(r.event_id),
                recorded_at: self.recorded_at(r.event_id),
                row: r.to_row(),
            })
            .collect()
    }

    pub fn claim_history(&self, node_id: &str) -> Vec<Recorded<crate::model::ClaimRow>> {
        self.claims
            .iter()
            .filter(|c| c.node_id == node_id)
            .map(|c| Recorded {
                event_id: to_event_id(c.event_id),
                recorded_at: self.recorded_at(c.event_id),
                row: c.to_row(),
            })
            .collect()
    }

    pub fn events_after(&self, after: EventId, limit: u32) -> Vec<Recorded<Change>> {
        let after = if after.0 < 0 { 0 } else { after.0 as u64 };
        let mut events: Vec<_> = self
            .events
            .iter()
            .rev()
            .filter(|e| after < e.event_id)
            .take(limit as usize)
            .cloned()
            .collect();
        let mut out = Vec::new();
        for e in events.drain(..) {
            for change in self.changes_at(e.event_id) {
                out.push(Recorded {
                    event_id: to_event_id(e.event_id),
                    recorded_at: e.recorded_at,
                    row: change,
                });
            }
        }
        out
    }

    fn changes_at(&self, eid: u64) -> Vec<Change> {
        let mut changes = Vec::new();
        for r in self.vocab.iter().filter(|r| r.event_id == eid) {
            changes.push(Change::Kind(KindRow {
                event_id: to_event_id(r.event_id),
                kind: r.kind.clone(),
                version: r.version as i64,
                retired: r.action == VocabAction::Retire,
            }));
        }
        for r in self.nodes.iter().filter(|r| r.event_id == eid) {
            changes.push(Change::Node(r.to_row()));
        }
        for r in self.edges.iter().filter(|r| r.event_id == eid) {
            changes.push(Change::Edge(r.to_row()));
        }
        for r in self.claims.iter().filter(|r| r.event_id == eid) {
            changes.push(Change::Claim(r.to_row()));
        }
        changes.reverse();
        changes
    }
}

fn distinct_ids(ids: impl Iterator<Item = String>, limit: usize) -> Vec<String> {
    let mut out = Vec::new();
    for id in ids {
        if out.iter().any(|seen| seen == &id) {
            continue;
        }
        out.push(id);
        if out.len() == limit {
            break;
        }
    }
    out
}
