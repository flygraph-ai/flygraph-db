#![forbid(unsafe_code)]
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use flygraph_db::EventLog;
use flygraph_db_graph::{ClaimRow, GraphState, GraphStore, WriteOp};
use proptest::prelude::*;

fn temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_else(|e| panic!("{e:?}"))
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("flygraph-db-graph-{tag}-{nanos}"));
    fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    dir
}

fn seed_node(store: &mut GraphStore) {
    store
        .add_kind(1, "person")
        .unwrap_or_else(|e| panic!("{e:?}"));
    store
        .record_node(2, "n1", "person", Some("ann"))
        .unwrap_or_else(|e| panic!("{e:?}"));
}

fn skip_junk(store: &mut GraphStore, timestamp: i64) {
    store
        .append_raw(timestamp, &[0xff, 0x00])
        .unwrap_or_else(|e| panic!("{e:?}"));
}

fn claim_ids(rows: &[ClaimRow]) -> Vec<String> {
    rows.iter().map(|row| row.claim_id.clone()).collect()
}

fn event_times(state: &GraphState) -> Vec<(u64, i64)> {
    state
        .events()
        .iter()
        .map(|event| (event.event_id, event.recorded_at))
        .collect()
}

fn capture(store: &mut GraphStore, now: i64) -> (GraphState, Vec<ClaimRow>, i64) {
    (
        store.graph_state().clone(),
        store.active_claims(now).unwrap_or_else(|e| panic!("{e:?}")),
        store.last_recorded_at().unwrap_or_else(|e| panic!("{e:?}")),
    )
}

fn assert_same_view(
    store: &mut GraphStore,
    live: &GraphState,
    live_claims: &[ClaimRow],
    live_recorded_at: i64,
    now: i64,
) {
    assert_eq!(store.graph_state(), live);
    assert_eq!(event_times(store.graph_state()), event_times(live));
    assert_eq!(
        store.last_recorded_at().unwrap_or_else(|e| panic!("{e:?}")),
        live_recorded_at
    );
    assert_eq!(
        store.active_claims(now).unwrap_or_else(|e| panic!("{e:?}")),
        live_claims
    );
}

fn reopen_replay_and_snapshot(
    dir: &Path,
    live: &GraphState,
    live_claims: &[ClaimRow],
    live_recorded_at: i64,
    now: i64,
) {
    let mut replay = GraphStore::open_existing(dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_same_view(&mut replay, live, live_claims, live_recorded_at, now);
    replay.write_snapshot().unwrap_or_else(|e| panic!("{e:?}"));
    drop(replay);
    let mut snapped = GraphStore::open_existing(dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_same_view(&mut snapped, live, live_claims, live_recorded_at, now);
}

fn apply_write(store: &mut GraphStore, now: i64, op: &WriteOp) {
    let _ = match op {
        WriteOp::AddKind { kind } => store.add_kind(now, kind).map(|_| ()),
        WriteOp::RetireKind { kind } => store.retire_kind(now, kind).map(|_| ()),
        WriteOp::RecordNode {
            node_id,
            kind,
            value,
        } => store
            .record_node(now, node_id, kind, value.as_deref())
            .map(|_| ()),
        WriteOp::RecordEdge {
            edge_id,
            src,
            dst,
            kind,
        } => store.record_edge(now, edge_id, src, dst, kind).map(|_| ()),
        WriteOp::AcquireClaim {
            node_id,
            holder,
            expires_at,
            claim_id,
        } => store
            .acquire_claim(now, node_id, holder, *expires_at, claim_id)
            .map(|_| ()),
        WriteOp::RetireClaim { claim_id } => store.retire_claim(now, claim_id).map(|_| ()),
        WriteOp::TransferClaim {
            old_claim_id,
            new_holder,
            new_expires_at,
            new_claim_id,
        } => store
            .transfer_claim(now, old_claim_id, new_holder, *new_expires_at, new_claim_id)
            .map(|_| ()),
    };
}

#[test]
fn acquire_claim_after_later_skipped_record_is_refused() {
    let dir = temp_dir("acquire-skip");
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    seed_node(&mut store);
    skip_junk(&mut store, 100);
    let result = store.acquire_claim(10, "n1", "ann", 50, "c1");
    assert!(result.is_err());
    let (live, claims, recorded_at) = capture(&mut store, 10);
    assert!(claim_ids(&claims).is_empty());
    assert_eq!(recorded_at, 2);
    drop(store);
    reopen_replay_and_snapshot(&dir, &live, &claims, recorded_at, 10);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn acquire_claim_after_later_event_log_append_is_refused() {
    let dir = temp_dir("acquire-log");
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    seed_node(&mut store);
    drop(store);
    let mut log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    log.append(100, &[0xff, 0x00])
        .unwrap_or_else(|e| panic!("{e:?}"));
    drop(log);
    let mut store = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let result = store.acquire_claim(10, "n1", "ann", 50, "c1");
    assert!(result.is_err());
    let (live, claims, recorded_at) = capture(&mut store, 10);
    assert!(claim_ids(&claims).is_empty());
    drop(store);
    reopen_replay_and_snapshot(&dir, &live, &claims, recorded_at, 10);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn acquire_claim_still_valid_at_skipped_timestamp_survives_reopen() {
    let dir = temp_dir("acquire-keep");
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    seed_node(&mut store);
    skip_junk(&mut store, 100);
    store
        .acquire_claim(10, "n1", "ann", 150, "c1")
        .unwrap_or_else(|e| panic!("{e:?}"));
    let (live, claims, recorded_at) = capture(&mut store, 100);
    assert_eq!(claim_ids(&claims), vec!["c1".to_string()]);
    assert_eq!(recorded_at, 100);
    drop(store);
    reopen_replay_and_snapshot(&dir, &live, &claims, recorded_at, 100);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn transfer_claim_after_later_skipped_record_is_refused() {
    let dir = temp_dir("transfer-skip");
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    seed_node(&mut store);
    store
        .acquire_claim(3, "n1", "ann", 200, "c1")
        .unwrap_or_else(|e| panic!("{e:?}"));
    skip_junk(&mut store, 100);
    let result = store.transfer_claim(10, "c1", "bob", 50, "c2");
    assert!(result.is_err());
    let (live, claims, recorded_at) = capture(&mut store, 10);
    assert_eq!(claim_ids(&claims), vec!["c1".to_string()]);
    assert_eq!(recorded_at, 3);
    drop(store);
    reopen_replay_and_snapshot(&dir, &live, &claims, recorded_at, 10);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn transfer_claim_still_valid_at_skipped_timestamp_survives_reopen() {
    let dir = temp_dir("transfer-keep");
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    seed_node(&mut store);
    store
        .acquire_claim(3, "n1", "ann", 200, "c1")
        .unwrap_or_else(|e| panic!("{e:?}"));
    skip_junk(&mut store, 100);
    store
        .transfer_claim(10, "c1", "bob", 150, "c2")
        .unwrap_or_else(|e| panic!("{e:?}"));
    let (live, claims, recorded_at) = capture(&mut store, 100);
    assert_eq!(claim_ids(&claims), vec!["c2".to_string()]);
    assert_eq!(recorded_at, 100);
    drop(store);
    reopen_replay_and_snapshot(&dir, &live, &claims, recorded_at, 100);
    let _ = fs::remove_dir_all(&dir);
}

fn arb_id() -> impl Strategy<Value = String> {
    prop_oneof![
        Just("n1".to_string()),
        Just("n2".to_string()),
        Just("e1".to_string()),
        Just("c1".to_string()),
        Just("c2".to_string()),
        Just("c3".to_string()),
    ]
}

fn arb_op() -> impl Strategy<Value = WriteOp> {
    prop_oneof![
        Just(WriteOp::AddKind {
            kind: "person".into(),
        }),
        Just(WriteOp::AddKind {
            kind: "link".into(),
        }),
        (arb_id(), proptest::option::of("[a-z]{0,3}")).prop_map(|(node_id, value)| {
            WriteOp::RecordNode {
                node_id,
                kind: "person".into(),
                value,
            }
        }),
        (arb_id(), arb_id(), arb_id()).prop_map(|(edge_id, src, dst)| WriteOp::RecordEdge {
            edge_id,
            src,
            dst,
            kind: "link".into(),
        }),
        (arb_id(), "[a-z]{1,3}", 1i64..160, arb_id()).prop_map(
            |(node_id, holder, expires_at, claim_id)| WriteOp::AcquireClaim {
                node_id,
                holder,
                expires_at,
                claim_id,
            }
        ),
        arb_id().prop_map(|claim_id| WriteOp::RetireClaim { claim_id }),
        (arb_id(), "[a-z]{1,3}", 1i64..180, arb_id()).prop_map(
            |(old_claim_id, new_holder, new_expires_at, new_claim_id)| WriteOp::TransferClaim {
                old_claim_id,
                new_holder,
                new_expires_at,
                new_claim_id,
            }
        ),
    ]
}

#[derive(Clone, Debug)]
enum Step {
    Skip(i64),
    Write(i64, WriteOp),
}

fn arb_step() -> impl Strategy<Value = Step> {
    prop_oneof![
        (0i64..40).prop_map(Step::Skip),
        (0i64..80, arb_op()).prop_map(|(now, op)| Step::Write(now, op)),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]
    #[test]
    fn skipped_raw_records_keep_live_replay_and_snapshot_aligned(
        steps in proptest::collection::vec(arb_step(), 1..16)
    ) {
        let dir = temp_dir("skip-prop");
        let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        seed_node(&mut store);
        let mut last_ts = store.last_timestamp().unwrap_or(2);
        for step in steps {
            match step {
                Step::Skip(delta) => {
                    last_ts = last_ts.saturating_add(delta.max(1));
                    skip_junk(&mut store, last_ts);
                }
                Step::Write(now, op) => {
                    apply_write(&mut store, now, &op);
                    if let Some(ts) = store.last_timestamp() {
                        last_ts = ts;
                    }
                }
            }
        }
        let query_now = last_ts;
        let (live, claims, recorded_at) = capture(&mut store, query_now);
        drop(store);
        reopen_replay_and_snapshot(&dir, &live, &claims, recorded_at, query_now);
        let _ = fs::remove_dir_all(&dir);
    }
}
