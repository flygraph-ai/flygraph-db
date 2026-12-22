use std::collections::HashSet;

use crate::index::vocab_wire;
use crate::model::{
    Change, ClaimRec, EdgeRec, EventId, EventRow, GraphState, NodeRec, Recorded, VocabAction,
    VocabState, to_event_id,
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
        let idx = *self.index.edge_first.get(eid)?;
        let row = self.edges.get(idx)?;
        Some((row.src_node_id.clone(), row.dst_node_id.clone()))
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
        let idx = *self.index.claim_lease.get(cid)?;
        self.claims.get(idx)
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

    fn live_nodes_rev(&self) -> impl Iterator<Item = &NodeRec> + '_ {
        self.index
            .live_nodes_rev()
            .filter_map(|idx| self.nodes.get(idx))
    }

    fn live_edges_rev(&self) -> impl Iterator<Item = &EdgeRec> + '_ {
        self.index
            .live_edges_rev()
            .filter_map(|idx| self.edges.get(idx))
    }

    fn live_leases_rev(&self) -> impl Iterator<Item = &ClaimRec> + '_ {
        self.index
            .live_leases_rev()
            .filter_map(|idx| self.claims.get(idx))
    }

    pub fn active_nodes_rec(&self) -> Vec<NodeRec> {
        self.live_nodes_rev().cloned().collect()
    }

    pub fn active_nodes(&self) -> Vec<crate::model::NodeRow> {
        self.live_nodes_rev().map(NodeRec::to_row).collect()
    }

    pub fn active_edges_rec(&self) -> Vec<EdgeRec> {
        self.live_edges_rev().cloned().collect()
    }

    pub fn active_edges(&self) -> Vec<crate::model::EdgeRow> {
        self.live_edges_rev().map(EdgeRec::to_row).collect()
    }

    pub fn active_claims_rec(&self, now: i64) -> Vec<ClaimRec> {
        let clock = max_ts(self.last_recorded_at(), now);
        self.live_leases_rev()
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

    fn lease_rows(&self, nid: &str) -> impl Iterator<Item = &ClaimRec> + '_ {
        self.index
            .leases_by_node
            .get(nid)
            .into_iter()
            .flatten()
            .filter_map(|idx| self.claims.get(*idx))
    }

    pub fn node_has_active_claim(&self, nid: &str, now: i64) -> bool {
        let clock = max_ts(self.last_recorded_at(), now);
        self.lease_rows(nid).any(|c| clock < c.expires_at)
    }

    pub fn active_node(&self, node_id: &str) -> Vec<crate::model::NodeRow> {
        self.index
            .active_nodes_by_id
            .get(node_id)
            .map(|rows| {
                rows.iter()
                    .rev()
                    .filter_map(|idx| self.nodes.get(*idx).map(NodeRec::to_row))
                    .collect()
            })
            .unwrap_or_default()
    }

    pub fn active_edge(&self, edge_id: &str) -> Option<crate::model::EdgeRow> {
        let idx = self.index.active_edge_offset(edge_id)?;
        self.edges.get(idx).map(EdgeRec::to_row)
    }

    pub fn active_lease(&self, node_id: &str, now: i64) -> Option<crate::model::ClaimRow> {
        let clock = max_ts(self.last_recorded_at(), now);
        self.index.leases_by_node.get(node_id).and_then(|rows| {
            rows.iter()
                .rev()
                .filter_map(|idx| self.claims.get(*idx))
                .find(|c| clock < c.expires_at)
                .map(ClaimRec::to_row)
        })
    }

    pub fn carries(&self, nid: &str, k: &str) -> bool {
        if self.node_retired(nid) {
            return false;
        }
        self.index
            .carried_kinds
            .get(nid)
            .map(|kinds| kinds.contains(k))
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
            .live_nodes_rev()
            .filter(|r| self.matches_kinds(all_of, none_of, &r.node_id))
            .map(|r| r.node_id.clone());
        let ids = distinct_ids(matching, limit as usize);
        let selected: HashSet<String> = ids.into_iter().collect();
        self.live_nodes_rev()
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
            .map(|rows| {
                rows.iter()
                    .rev()
                    .filter_map(|idx| self.edges.get(*idx).map(EdgeRec::to_row))
                    .collect()
            })
            .unwrap_or_default()
    }

    pub fn edges_to(&self, node_id: &str) -> Vec<crate::model::EdgeRow> {
        self.index
            .edges_to
            .get(node_id)
            .map(|rows| {
                rows.iter()
                    .rev()
                    .filter_map(|idx| self.edges.get(*idx).map(EdgeRec::to_row))
                    .collect()
            })
            .unwrap_or_default()
    }

    fn event_row(&self, eid: u64) -> Option<&EventRow> {
        let idx = eid.checked_sub(1)? as usize;
        match self.events.get(idx) {
            Some(event) if event.event_id == eid => Some(event),
            _ => self.events.iter().find(|event| event.event_id == eid),
        }
    }

    pub fn recorded_at(&self, eid: u64) -> i64 {
        self.event_row(eid).map(|e| e.recorded_at).unwrap_or(0)
    }

    pub fn node_history(&self, node_id: &str) -> Vec<Recorded<crate::model::NodeRow>> {
        self.index
            .node_history
            .get(node_id)
            .map(|rows| {
                rows.iter()
                    .rev()
                    .filter_map(|idx| {
                        let r = self.nodes.get(*idx)?;
                        Some(Recorded {
                            event_id: to_event_id(r.event_id),
                            recorded_at: self.recorded_at(r.event_id),
                            row: r.to_row(),
                        })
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
                    .filter_map(|idx| {
                        let c = self.claims.get(*idx)?;
                        Some(Recorded {
                            event_id: to_event_id(c.event_id),
                            recorded_at: self.recorded_at(c.event_id),
                            row: c.to_row(),
                        })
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
            self.push_event_changes(event, &mut out);
            taken += 1;
        }
        out
    }

    fn push_event_changes(&self, event: &EventRow, out: &mut Vec<Recorded<Change>>) {
        let Some(changes) = self.index.changes_at.get(&event.event_id) else {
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
