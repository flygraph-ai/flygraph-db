use std::fs::{File, OpenOptions};
use std::path::{Path, PathBuf};

use flygraph_db::{EventId as LogEventId, EventLog};

use crate::apply::{apply_checked, check_op};
use crate::codec::encode_graph_op;
use crate::error::{StoreError, map_log};
use crate::model::{
    Change, ClaimRow, EdgeRow, EventId, GraphState, NodeRow, Recorded, VocabState, WriteOp,
};
use crate::reader::GraphReader;
use crate::recover::{catch_up, empty_state, recover_loaded};

struct GraphLock {
    file: File,
}

struct GraphLockGuard<'a> {
    file: &'a File,
}

impl GraphLock {
    fn open(dir: &Path) -> Result<Self, StoreError> {
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(dir.join("GRAPH.LOCK"))
            .map_err(map_io)?;
        Ok(Self { file })
    }

    fn lock(&self) -> Result<GraphLockGuard<'_>, StoreError> {
        self.file.lock().map_err(map_io)?;
        Ok(GraphLockGuard { file: &self.file })
    }
}

impl Drop for GraphLockGuard<'_> {
    fn drop(&mut self) {
        let _ = self.file.unlock();
    }
}

fn map_io(err: std::io::Error) -> StoreError {
    StoreError::Storage(format!("STORAGE: {err}"))
}

pub struct GraphStore {
    log: EventLog,
    state: GraphState,
    t0: i64,
    applied_seq: u64,
    lock: Option<GraphLock>,
}

impl GraphStore {
    pub fn open(dir: impl AsRef<Path>) -> Result<Self, StoreError> {
        Self::open_with_t0(dir, 0)
    }

    pub fn open_with_t0(dir: impl AsRef<Path>, t0: i64) -> Result<Self, StoreError> {
        let dir = dir.as_ref();
        let log = EventLog::open(dir).map_err(map_log)?;
        Self::from_log(log, t0, Some(dir.to_path_buf()))
    }

    pub fn open_existing(dir: impl AsRef<Path>) -> Result<Self, StoreError> {
        Self::open_existing_with_t0(dir, 0)
    }

    pub fn open_existing_with_t0(dir: impl AsRef<Path>, t0: i64) -> Result<Self, StoreError> {
        let dir = dir.as_ref();
        let log = EventLog::open_existing(dir).map_err(map_log)?;
        Self::from_log(log, t0, Some(dir.to_path_buf()))
    }

    pub fn open_in_memory() -> Result<Self, StoreError> {
        Self::open_in_memory_with_t0(0)
    }

    pub fn open_in_memory_with_t0(t0: i64) -> Result<Self, StoreError> {
        let log = EventLog::open_in_memory().map_err(map_log)?;
        Self::from_log(log, t0, None)
    }

    fn from_log(log: EventLog, t0: i64, dir: Option<PathBuf>) -> Result<Self, StoreError> {
        let lock = match dir {
            Some(path) => Some(GraphLock::open(&path)?),
            None => None,
        };
        let snapshot = log.load_snapshot().map_err(map_log)?;
        let last_seq = log.last_seq();
        let state = recover_loaded(
            t0,
            snapshot,
            last_seq,
            || log.iter_all().map_err(map_log),
            |after| log.read_after(after, usize::MAX).map_err(map_log),
        )?;
        Ok(Self {
            applied_seq: last_seq,
            log,
            state,
            t0,
            lock,
        })
    }

    pub fn repair(dir: &Path) -> Result<flygraph_db::RepairReport, StoreError> {
        let lock = GraphLock::open(dir)?;
        let _guard = lock.lock()?;
        EventLog::repair(dir).map_err(map_log)
    }

    pub fn reader(&self) -> Result<GraphReader, StoreError> {
        let reader = self.log.reader().map_err(map_log)?;
        GraphReader::from_reader(reader, self.t0)
    }

    fn lock_graph(&self) -> Result<(), StoreError> {
        match &self.lock {
            Some(lock) => {
                lock.file.lock().map_err(map_io)?;
                Ok(())
            }
            None => Ok(()),
        }
    }

    fn unlock_graph(&self) {
        if let Some(lock) = &self.lock {
            let _ = lock.file.unlock();
        }
    }

    fn with_graph_lock<T>(
        &mut self,
        op: impl FnOnce(&mut Self) -> Result<T, StoreError>,
    ) -> Result<T, StoreError> {
        self.lock_graph()?;
        let out = op(self);
        self.unlock_graph();
        out
    }

    pub fn set_genesis(&mut self, t0: i64) -> Result<(), StoreError> {
        self.with_graph_lock(|store| {
            store.catch_up()?;
            if store.log.last_seq() != 0 {
                return Err(StoreError::InvariantViolation(
                    "INVARIANT: genesis is already recorded".into(),
                ));
            }
            store.t0 = t0;
            store.state = empty_state(t0);
            store.applied_seq = 0;
            Ok(())
        })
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
        self.with_graph_lock(|store| store.apply_write_locked(now, op))
    }

    fn apply_write_locked(&mut self, now: i64, op: WriteOp) -> Result<EventId, StoreError> {
        self.catch_up()?;
        let prev = self.applied_seq;
        let ev = check_op(&self.state, now, &op)?;
        let id = ev.event_id;
        let payload = encode_graph_op(&op);
        let ts = monotonic_ts(self.log.last_timestamp(), now);
        let rec = self.log.append(ts, &payload).map_err(map_log)?;
        self.commit_write(prev, rec.id.0, ev, &op)?;
        Ok(EventId(id as i64))
    }

    fn commit_write(
        &mut self,
        prev: u64,
        written: u64,
        ev: crate::model::EventRow,
        op: &WriteOp,
    ) -> Result<(), StoreError> {
        if written == prev.saturating_add(1) {
            apply_checked(&mut self.state, ev, op);
            self.applied_seq = written;
            return Ok(());
        }
        self.applied_seq = prev;
        self.catch_up()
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
        self.with_graph_lock(|store| {
            store.catch_up()?;
            let payload = crate::codec::encode_graph_state(&store.state);
            let through = LogEventId(store.log.last_seq());
            store.log.write_snapshot(through, &payload).map_err(map_log)
        })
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
        self.with_graph_lock(|store| {
            store.catch_up()?;
            let prev = store.applied_seq;
            let rec = store.log.append(timestamp, payload).map_err(map_log)?;
            if rec.id.0 != prev.saturating_add(1) {
                store.applied_seq = prev;
            }
            store.catch_up()?;
            Ok(rec.id.0)
        })
    }

    pub fn last_seq(&self) -> u64 {
        self.log.last_seq()
    }

    pub fn last_timestamp(&self) -> Option<i64> {
        self.log.last_timestamp()
    }
}
