use std::collections::HashSet;

use crate::index::vocab_wire;
use crate::model::{
    Change, ClaimRec, EdgeRec, EventId, GraphState, NodeRec, Recorded, VocabAction, VocabState,
    to_event_id,
};

fn max_ts(a: i64, b: i64) -> i64 {
    if a <= b { b } else { a }
}

impl GraphState {
    pub fn last_event_id(&self) -> u64 {
        self.events.last().map(|e| e.event_id).unwrap_or(0)
    }

    pub fn last_recorded_at(&self) -> i64 {
        self.events.last().map(|e| e.recorded_at).unwrap_or(0)
    }

    pub fn vocab_version(&self) -> u64 {
        self.vocab.last().map(|v| v.version).unwrap_or(0)
    }

    pub fn kind_exists(&self, k: &str) -> bool {
        self.index.kinds.contains_key(k)
    }

    pub fn kind_retired(&self, k: &str) -> bool {
        self.index.kinds.get(k).copied().unwrap_or(false)
    }

    pub fn kind_active(&self, k: &str) -> bool {
        self.kind_exists(k) && !self.kind_retired(k)
    }

    pub fn node_exists(&self, nid: &str) -> bool {
        self.index.node_exists.contains(nid)
    }

    pub fn node_retired(&self, nid: &str) -> bool {
        self.index.retired_nodes.contains(nid)
    }

    pub fn node_active(&self, nid: &str) -> bool {
        self.node_exists(nid) && !self.node_retired(nid)
    }

    pub fn edge_exists(&self, eid: &str) -> bool {
        self.index.edge_exists.contains(eid)
    }

    pub fn edge_retired(&self, eid: &str) -> bool {
        self.index.retired_edges.contains(eid)
    }

    pub fn edge_endpoints(&self, eid: &str) -> Option<(String, String)> {
        self.index.edge_endpoints.get(eid).cloned()
    }

    pub fn edge_endpoints_mismatch(&self, eid: &str, src: &str, dst: &str) -> bool {
        match self.edge_endpoints(eid) {
            Some((esrc, edst)) => esrc != src || edst != dst,
            None => false,
        }
    }

    pub fn claim_exists(&self, cid: &str) -> bool {
        self.index.claim_exists.contains(cid)
    }

    pub fn claim_retired(&self, cid: &str) -> bool {
        self.index.retired_claims.contains(cid)
    }

    pub fn claim_lease(&self, cid: &str) -> Option<&ClaimRec> {
        self.index.claim_lease.get(cid)
    }

    pub fn active_vocabulary(&self) -> Vec<String> {
        vocab_wire(&self.vocab)
            .into_iter()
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
        self.index.active_nodes.iter().rev().cloned().collect()
    }

    pub fn active_nodes(&self) -> Vec<crate::model::NodeRow> {
        self.index
            .active_nodes
            .iter()
            .rev()
            .map(NodeRec::to_row)
            .collect()
    }

    pub fn active_edges_rec(&self) -> Vec<EdgeRec> {
        self.index.active_edges.iter().rev().cloned().collect()
    }

    pub fn active_edges(&self) -> Vec<crate::model::EdgeRow> {
        self.index
            .active_edges
            .iter()
            .rev()
            .map(EdgeRec::to_row)
            .collect()
    }

    pub fn active_claims_rec(&self, now: i64) -> Vec<ClaimRec> {
        let clock = max_ts(self.last_recorded_at(), now);
        self.index
            .live_leases
            .iter()
            .rev()
            .filter(|c| clock < c.expires_at)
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
        let clock = max_ts(self.last_recorded_at(), now);
        self.index
            .leases_by_node
            .get(nid)
            .map(|rows| rows.iter().any(|c| clock < c.expires_at))
            .unwrap_or(false)
    }

    pub fn active_node(&self, node_id: &str) -> Vec<crate::model::NodeRow> {
        self.index
            .active_nodes_by_id
            .get(node_id)
            .map(|rows| rows.iter().rev().map(NodeRec::to_row).collect())
            .unwrap_or_default()
    }

    pub fn active_edge(&self, edge_id: &str) -> Option<crate::model::EdgeRow> {
        self.index
            .active_edge_by_id
            .get(edge_id)
            .map(EdgeRec::to_row)
    }

    pub fn active_lease(&self, node_id: &str, now: i64) -> Option<crate::model::ClaimRow> {
        let clock = max_ts(self.last_recorded_at(), now);
        self.index.leases_by_node.get(node_id).and_then(|rows| {
            rows.iter()
                .rev()
                .find(|c| clock < c.expires_at)
                .map(ClaimRec::to_row)
        })
    }

    pub fn carries(&self, nid: &str, k: &str) -> bool {
        if self.node_retired(nid) {
            return false;
        }
        self.index
            .latest_node
            .get(nid)
            .map(|kinds| kinds.contains_key(k))
            .unwrap_or(false)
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
        let matching = self
            .index
            .active_nodes
            .iter()
            .rev()
            .filter(|r| self.matches_kinds(all_of, none_of, &r.node_id))
            .map(|r| r.node_id.clone());
        let ids = distinct_ids(matching, limit as usize);
        let selected: HashSet<String> = ids.into_iter().collect();
        self.index
            .active_nodes
            .iter()
            .rev()
            .filter(|r| selected.contains(&r.node_id))
            .map(NodeRec::to_row)
            .collect()
    }

    pub fn unclaimed_nodes(
        &self,
        all_of: &[&str],
        none_of: &[&str],
        now: i64,
        limit: u32,
    ) -> Vec<crate::model::NodeRow> {
        let mut out = Vec::new();
        let mut taken = 0usize;
        for nid in &self.index.node_ids_oldest {
            if taken == limit as usize {
                break;
            }
            if self.unclaimed_match(nid, all_of, none_of, now) {
                out.extend(self.active_node(nid));
                taken += 1;
            }
        }
        out
    }

    fn unclaimed_match(&self, nid: &str, all_of: &[&str], none_of: &[&str], now: i64) -> bool {
        self.node_active(nid)
            && self.matches_kinds(all_of, none_of, nid)
            && !self.node_has_active_claim(nid, now)
    }

    pub fn edges_from(&self, node_id: &str) -> Vec<crate::model::EdgeRow> {
        self.index
            .edges_from
            .get(node_id)
            .map(|rows| rows.iter().rev().map(EdgeRec::to_row).collect())
            .unwrap_or_default()
    }

    pub fn edges_to(&self, node_id: &str) -> Vec<crate::model::EdgeRow> {
        self.index
            .edges_to
            .get(node_id)
            .map(|rows| rows.iter().rev().map(EdgeRec::to_row).collect())
            .unwrap_or_default()
    }

    pub fn recorded_at(&self, eid: u64) -> i64 {
        self.index.recorded_at.get(&eid).copied().unwrap_or(0)
    }

    pub fn node_history(&self, node_id: &str) -> Vec<Recorded<crate::model::NodeRow>> {
        self.index
            .node_history
            .get(node_id)
            .map(|rows| {
                rows.iter()
                    .rev()
                    .map(|r| Recorded {
                        event_id: to_event_id(r.event_id),
                        recorded_at: self.recorded_at(r.event_id),
                        row: r.to_row(),
                    })
                    .collect()
            })
            .unwrap_or_default()
    }

    pub fn claim_history(&self, node_id: &str) -> Vec<Recorded<crate::model::ClaimRow>> {
        self.index
            .claim_history
            .get(node_id)
            .map(|rows| {
                rows.iter()
                    .rev()
                    .map(|c| Recorded {
                        event_id: to_event_id(c.event_id),
                        recorded_at: self.recorded_at(c.event_id),
                        row: c.to_row(),
                    })
                    .collect()
            })
            .unwrap_or_default()
    }

    pub fn events_after(&self, after: EventId, limit: u32) -> Vec<Recorded<Change>> {
        let after = if after.0 < 0 { 0 } else { after.0 as u64 };
        let mut out = Vec::new();
        let mut taken = 0u32;
        for event in &self.events {
            if event.event_id <= after {
                continue;
            }
            if taken == limit {
                break;
            }
            self.push_event_changes(event.event_id, &mut out);
            taken += 1;
        }
        out
    }

    fn push_event_changes(&self, eid: u64, out: &mut Vec<Recorded<Change>>) {
        let Some(event) = self.index.events_by_id.get(&eid) else {
            return;
        };
        let Some(changes) = self.index.changes_at.get(&eid) else {
            return;
        };
        for change in changes {
            out.push(Recorded {
                event_id: to_event_id(event.event_id),
                recorded_at: event.recorded_at,
                row: change.clone(),
            });
        }
    }
}

fn distinct_ids(ids: impl Iterator<Item = String>, limit: usize) -> Vec<String> {
    if limit == 0 {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    for id in ids {
        if !seen.insert(id.clone()) {
            continue;
        }
        out.push(id);
        if out.len() == limit {
            break;
        }
    }
    out
}
