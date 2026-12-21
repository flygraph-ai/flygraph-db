use std::path::Path;

use flygraph_db::{EventId as LogEventId, EventLog};

use crate::apply::step;
use crate::codec::encode_graph_op;
use crate::error::{StoreError, map_log};
use crate::model::{
    Change, ClaimRow, EdgeRow, EventId, GraphState, NodeRow, Recorded, VocabState, WriteOp,
};
use crate::reader::GraphReader;
use crate::recover::{catch_up, empty_state, recover_state};

pub struct GraphStore {
    log: EventLog,
    state: GraphState,
    t0: i64,
    applied_seq: u64,
}

impl GraphStore {
    pub fn open(dir: impl AsRef<Path>) -> Result<Self, StoreError> {
        Self::open_with_t0(dir, 0)
    }

    pub fn open_with_t0(dir: impl AsRef<Path>, t0: i64) -> Result<Self, StoreError> {
        let log = EventLog::open(dir).map_err(map_log)?;
        Self::from_log(log, t0)
    }

    pub fn open_existing(dir: impl AsRef<Path>) -> Result<Self, StoreError> {
        Self::open_existing_with_t0(dir, 0)
    }

    pub fn open_existing_with_t0(dir: impl AsRef<Path>, t0: i64) -> Result<Self, StoreError> {
        let log = EventLog::open_existing(dir).map_err(map_log)?;
        Self::from_log(log, t0)
    }

    pub fn open_in_memory() -> Result<Self, StoreError> {
        Self::open_in_memory_with_t0(0)
    }

    pub fn open_in_memory_with_t0(t0: i64) -> Result<Self, StoreError> {
        let log = EventLog::open_in_memory().map_err(map_log)?;
        Self::from_log(log, t0)
    }

    fn from_log(log: EventLog, t0: i64) -> Result<Self, StoreError> {
        let snapshot = log.load_snapshot().map_err(map_log)?;
        let events = log.iter_all().map_err(map_log)?;
        let state = recover_state(t0, snapshot.as_ref(), &events);
        Ok(Self {
            applied_seq: log.last_seq(),
            log,
            state,
            t0,
        })
    }

    pub fn repair(dir: &Path) -> Result<flygraph_db::RepairReport, StoreError> {
        EventLog::repair(dir).map_err(map_log)
    }

    pub fn reader(&self) -> Result<GraphReader, StoreError> {
        let reader = self.log.reader().map_err(map_log)?;
        GraphReader::from_reader(reader, self.t0)
    }

    pub fn set_genesis(&mut self, t0: i64) -> Result<(), StoreError> {
        self.catch_up()?;
        if self.log.last_seq() != 0 {
            return Err(StoreError::InvariantViolation(
                "INVARIANT: genesis is already recorded".into(),
            ));
        }
        self.t0 = t0;
        self.state = empty_state(t0);
        self.applied_seq = 0;
        Ok(())
    }

    pub fn graph_state(&self) -> &GraphState {
        &self.state
    }

    pub fn t0(&self) -> i64 {
        self.t0
    }

    fn catch_up(&mut self) -> Result<(), StoreError> {
        self.log.refresh().map_err(map_log)?;
        let events = self
            .log
            .read_after(self.applied_seq, usize::MAX)
            .map_err(map_log)?;
        catch_up(&mut self.state, &mut self.applied_seq, &events);
        Ok(())
    }

    fn apply_write(&mut self, now: i64, op: WriteOp) -> Result<EventId, StoreError> {
        self.catch_up()?;
        let (id, next) = step(&self.state, now, &op)?;
        let payload = encode_graph_op(&op);
        let ts = monotonic_ts(self.log.last_timestamp(), now);
        self.log.append(ts, &payload).map_err(map_log)?;
        self.state = next;
        self.applied_seq = self.log.last_seq();
        Ok(EventId(id as i64))
    }

    pub fn add_kind(&mut self, now: i64, kind: &str) -> Result<EventId, StoreError> {
        self.apply_write(now, WriteOp::AddKind { kind: kind.into() })
    }

    pub fn retire_kind(&mut self, now: i64, kind: &str) -> Result<EventId, StoreError> {
        self.apply_write(now, WriteOp::RetireKind { kind: kind.into() })
    }

    pub fn record_node(
        &mut self,
        now: i64,
        node_id: &str,
        kind: &str,
        value: Option<&str>,
    ) -> Result<EventId, StoreError> {
        self.apply_write(
            now,
            WriteOp::RecordNode {
                node_id: node_id.into(),
                kind: kind.into(),
                value: value.map(str::to_string),
            },
        )
    }

    pub fn record_edge(
        &mut self,
        now: i64,
        edge_id: &str,
        src_node_id: &str,
        dst_node_id: &str,
        kind: &str,
    ) -> Result<EventId, StoreError> {
        self.apply_write(
            now,
            WriteOp::RecordEdge {
                edge_id: edge_id.into(),
                src: src_node_id.into(),
                dst: dst_node_id.into(),
                kind: kind.into(),
            },
        )
    }

    pub fn retire_node(&mut self, now: i64, node_id: &str) -> Result<EventId, StoreError> {
        self.record_node(now, node_id, crate::model::K_RETIRED, None)
    }

    pub fn retire_edge(
        &mut self,
        now: i64,
        edge_id: &str,
        src_node_id: &str,
        dst_node_id: &str,
    ) -> Result<EventId, StoreError> {
        self.record_edge(
            now,
            edge_id,
            src_node_id,
            dst_node_id,
            crate::model::K_RETIRED,
        )
    }

    pub fn acquire_claim(
        &mut self,
        now: i64,
        node_id: &str,
        holder: &str,
        expires_at: i64,
        claim_id: &str,
    ) -> Result<EventId, StoreError> {
        self.apply_write(
            now,
            WriteOp::AcquireClaim {
                node_id: node_id.into(),
                holder: holder.into(),
                expires_at,
                claim_id: claim_id.into(),
            },
        )
    }

    pub fn retire_claim(&mut self, now: i64, claim_id: &str) -> Result<EventId, StoreError> {
        self.apply_write(
            now,
            WriteOp::RetireClaim {
                claim_id: claim_id.into(),
            },
        )
    }

    pub fn transfer_claim(
        &mut self,
        now: i64,
        old_claim_id: &str,
        new_holder: &str,
        new_expires_at: i64,
        new_claim_id: &str,
    ) -> Result<EventId, StoreError> {
        self.apply_write(
            now,
            WriteOp::TransferClaim {
                old_claim_id: old_claim_id.into(),
                new_holder: new_holder.into(),
                new_expires_at,
                new_claim_id: new_claim_id.into(),
            },
        )
    }

    pub fn write_snapshot(&mut self) -> Result<(), StoreError> {
        self.catch_up()?;
        let payload = crate::codec::encode_graph_state(&self.state);
        let through = LogEventId(self.log.last_seq());
        self.log.write_snapshot(through, &payload).map_err(map_log)
    }

    pub fn vocabulary(&mut self) -> Result<VocabState, StoreError> {
        self.catch_up()?;
        Ok(self.state.vocabulary())
    }

    pub fn active_nodes(&mut self) -> Result<Vec<NodeRow>, StoreError> {
        self.catch_up()?;
        Ok(self.state.active_nodes())
    }

    pub fn active_edges(&mut self) -> Result<Vec<EdgeRow>, StoreError> {
        self.catch_up()?;
        Ok(self.state.active_edges())
    }

    pub fn active_claims(&mut self, now: i64) -> Result<Vec<ClaimRow>, StoreError> {
        self.catch_up()?;
        Ok(self.state.active_claims(now))
    }

    pub fn last_recorded_at(&mut self) -> Result<i64, StoreError> {
        self.catch_up()?;
        Ok(self.state.last_recorded_at())
    }

    pub fn active_node(&mut self, node_id: &str) -> Result<Vec<NodeRow>, StoreError> {
        self.catch_up()?;
        Ok(self.state.active_node(node_id))
    }

    pub fn active_edge(&mut self, edge_id: &str) -> Result<Option<EdgeRow>, StoreError> {
        self.catch_up()?;
        Ok(self.state.active_edge(edge_id))
    }

    pub fn active_lease(
        &mut self,
        node_id: &str,
        now: i64,
    ) -> Result<Option<ClaimRow>, StoreError> {
        self.catch_up()?;
        Ok(self.state.active_lease(node_id, now))
    }

    pub fn nodes_by_kinds(
        &mut self,
        all_of: &[&str],
        none_of: &[&str],
        limit: u32,
    ) -> Result<Vec<NodeRow>, StoreError> {
        self.catch_up()?;
        Ok(self.state.nodes_by_kinds(all_of, none_of, limit))
    }

    pub fn unclaimed_nodes(
        &mut self,
        all_of: &[&str],
        none_of: &[&str],
        now: i64,
        limit: u32,
    ) -> Result<Vec<NodeRow>, StoreError> {
        self.catch_up()?;
        Ok(self.state.unclaimed_nodes(all_of, none_of, now, limit))
    }

    pub fn edges_from(&mut self, node_id: &str) -> Result<Vec<EdgeRow>, StoreError> {
        self.catch_up()?;
        Ok(self.state.edges_from(node_id))
    }

    pub fn edges_to(&mut self, node_id: &str) -> Result<Vec<EdgeRow>, StoreError> {
        self.catch_up()?;
        Ok(self.state.edges_to(node_id))
    }

    pub fn node_history(&mut self, node_id: &str) -> Result<Vec<Recorded<NodeRow>>, StoreError> {
        self.catch_up()?;
        Ok(self.state.node_history(node_id))
    }

    pub fn claim_history(&mut self, node_id: &str) -> Result<Vec<Recorded<ClaimRow>>, StoreError> {
        self.catch_up()?;
        Ok(self.state.claim_history(node_id))
    }

    pub fn events_after(
        &mut self,
        after: EventId,
        limit: u32,
    ) -> Result<Vec<Recorded<Change>>, StoreError> {
        self.catch_up()?;
        Ok(self.state.events_after(after, limit))
    }
}

fn monotonic_ts(last: Option<i64>, now: i64) -> i64 {
    match last {
        Some(prev) if now < prev => prev,
        _ => now,
    }
}

impl GraphStore {
    pub fn append_raw(&mut self, timestamp: i64, payload: &[u8]) -> Result<u64, StoreError> {
        self.catch_up()?;
        let rec = self.log.append(timestamp, payload).map_err(map_log)?;
        self.catch_up()?;
        Ok(rec.id.0)
    }

    pub fn last_seq(&self) -> u64 {
        self.log.last_seq()
    }

    pub fn last_timestamp(&self) -> Option<i64> {
        self.log.last_timestamp()
    }
}
