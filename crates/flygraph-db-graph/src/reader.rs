use std::path::Path;

use flygraph_db::EventLogReader;

use crate::error::{StoreError, map_log};
use crate::model::{Change, ClaimRow, EdgeRow, EventId, GraphState, NodeRow, Recorded, VocabState};
use crate::recover::{catch_up, recover_loaded};

pub struct GraphReader {
    reader: EventLogReader,
    state: GraphState,
    t0: i64,
    applied_seq: u64,
}

impl GraphReader {
    pub fn open_dir(dir: impl AsRef<Path>) -> Result<Self, StoreError> {
        Self::open_dir_with_t0(dir, 0)
    }

    pub fn open_dir_with_t0(dir: impl AsRef<Path>, t0: i64) -> Result<Self, StoreError> {
        let reader = EventLogReader::open_dir(dir).map_err(map_log)?;
        Self::from_reader(reader, t0)
    }

    pub fn from_reader(reader: EventLogReader, t0: i64) -> Result<Self, StoreError> {
        let snapshot = reader.load_snapshot().map_err(map_log)?;
        let last_seq = reader.last_seq();
        let state = recover_loaded(
            t0,
            snapshot,
            last_seq,
            || reader.iter_all().map_err(map_log),
            |after| reader.read_after(after, usize::MAX).map_err(map_log),
        )?;
        Ok(Self {
            applied_seq: last_seq,
            reader,
            state,
            t0,
        })
    }

    pub fn refresh(&mut self) -> Result<bool, StoreError> {
        let changed = self.reader.refresh().map_err(map_log)?;
        let events = self
            .reader
            .read_after(self.applied_seq, usize::MAX)
            .map_err(map_log)?;
        catch_up(&mut self.state, &mut self.applied_seq, &events);
        Ok(changed)
    }

    pub fn graph_state(&self) -> &GraphState {
        &self.state
    }

    pub fn t0(&self) -> i64 {
        self.t0
    }

    pub fn vocabulary(&self) -> VocabState {
        self.state.vocabulary()
    }

    pub fn active_nodes(&self) -> Vec<NodeRow> {
        self.state.active_nodes()
    }

    pub fn active_edges(&self) -> Vec<EdgeRow> {
        self.state.active_edges()
    }

    pub fn active_claims(&self, now: i64) -> Vec<ClaimRow> {
        self.state.active_claims(now)
    }

    pub fn last_recorded_at(&self) -> i64 {
        self.state.last_recorded_at()
    }

    pub fn active_node(&self, node_id: &str) -> Vec<NodeRow> {
        self.state.active_node(node_id)
    }

    pub fn active_edge(&self, edge_id: &str) -> Option<EdgeRow> {
        self.state.active_edge(edge_id)
    }

    pub fn active_lease(&self, node_id: &str, now: i64) -> Option<ClaimRow> {
        self.state.active_lease(node_id, now)
    }

    pub fn nodes_by_kinds(&self, all_of: &[&str], none_of: &[&str], limit: u32) -> Vec<NodeRow> {
        self.state.nodes_by_kinds(all_of, none_of, limit)
    }

    pub fn unclaimed_nodes(
        &self,
        all_of: &[&str],
        none_of: &[&str],
        now: i64,
        limit: u32,
    ) -> Vec<NodeRow> {
        self.state.unclaimed_nodes(all_of, none_of, now, limit)
    }

    pub fn edges_from(&self, node_id: &str) -> Vec<EdgeRow> {
        self.state.edges_from(node_id)
    }

    pub fn edges_to(&self, node_id: &str) -> Vec<EdgeRow> {
        self.state.edges_to(node_id)
    }

    pub fn node_history(&self, node_id: &str) -> Vec<Recorded<NodeRow>> {
        self.state.node_history(node_id)
    }

    pub fn claim_history(&self, node_id: &str) -> Vec<Recorded<ClaimRow>> {
        self.state.claim_history(node_id)
    }

    pub fn events_after(&self, after: EventId, limit: u32) -> Vec<Recorded<Change>> {
        self.state.events_after(after, limit)
    }
}
