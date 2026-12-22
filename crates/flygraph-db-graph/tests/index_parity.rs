#![forbid(unsafe_code)]
#[allow(dead_code)]
#[allow(clippy::cognitive_complexity)]
#[path = "../../../tests/oracle/mod.rs"]
mod oracle;

use std::fs;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use flygraph_db::{EventId as LogEventId, EventLog};
use flygraph_db_graph::{
    ClaimRow, EdgeRow, EventId, GraphReader, GraphStore, NodeRow, StoreError, WriteOp,
    encode_graph_op, encode_graph_state,
};
use oracle::graph::{
    ClaimRow as OracleClaim, EdgeRow as OracleEdge, EventRow as OracleEvent,
    GraphState as OracleState, NodeRow as OracleNode, VocabAction as OracleVocabAction,
    VocabRow as OracleVocab, apply_payload, encode_graph_state as oracle_encode_state,
    implicit_genesis,
};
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

fn apply_store(store: &mut GraphStore, now: i64, op: &WriteOp) {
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

fn node_eq(a: &NodeRow, b: &OracleNode) -> bool {
    a.event_id.0 == b.event_id as i64
        && a.node_id == b.node_id
        && a.kind == b.kind
        && a.value == b.value
}

fn edge_eq(a: &EdgeRow, b: &OracleEdge) -> bool {
    a.event_id.0 == b.event_id as i64
        && a.edge_id == b.edge_id
        && a.src_node_id == b.src_node_id
        && a.dst_node_id == b.dst_node_id
        && a.kind == b.kind
}

fn claim_eq(a: &ClaimRow, b: &OracleClaim) -> bool {
    a.event_id.0 == b.event_id as i64
        && a.claim_id == b.claim_id
        && a.node_id == b.node_id
        && a.holder == b.holder
        && a.kind == b.kind
        && a.expires_at == b.expires_at
}

fn nodes_eq(a: &[NodeRow], b: &[OracleNode]) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| node_eq(x, y))
}

fn edges_eq(a: &[EdgeRow], b: &[OracleEdge]) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| edge_eq(x, y))
}

fn claims_eq(a: &[ClaimRow], b: &[OracleClaim]) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| claim_eq(x, y))
}

fn compare_store_oracle(store: &mut GraphStore, oracle: &OracleState, now: i64) {
    assert_eq!(
        encode_graph_state(store.graph_state()),
        oracle_encode_state(oracle)
    );
    assert_eq!(store.graph_state().last_event_id(), oracle.last_event_id());
    assert!(nodes_eq(
        &store.active_nodes().unwrap_or_else(|e| panic!("{e:?}")),
        &oracle.active_nodes()
    ));
    assert!(edges_eq(
        &store.active_edges().unwrap_or_else(|e| panic!("{e:?}")),
        &oracle.active_edges()
    ));
    assert!(claims_eq(
        &store.active_claims(now).unwrap_or_else(|e| panic!("{e:?}")),
        &oracle.active_claims(now)
    ));
    compare_oracle_nodes(store, oracle);
}

fn compare_oracle_nodes(store: &mut GraphStore, oracle: &OracleState) {
    for nid in ["n1", "n2", "n3", "n4"] {
        compare_oracle_node(store, oracle, nid);
    }
    let selected: Vec<OracleNode> = oracle
        .active_nodes()
        .into_iter()
        .filter(|row| {
            oracle
                .active_nodes()
                .iter()
                .any(|other| other.node_id == row.node_id && other.kind == "person")
        })
        .collect();
    assert!(nodes_eq(
        &store
            .nodes_by_kinds(&["person"], &[], u32::MAX)
            .unwrap_or_else(|e| panic!("{e:?}")),
        &selected
    ));
}

fn compare_oracle_node(store: &mut GraphStore, oracle: &OracleState, nid: &str) {
    assert!(nodes_eq(
        &store.active_node(nid).unwrap_or_else(|e| panic!("{e:?}")),
        &oracle
            .active_nodes()
            .into_iter()
            .filter(|row| row.node_id == nid)
            .collect::<Vec<_>>()
    ));
    assert!(edges_eq(
        &store.edges_from(nid).unwrap_or_else(|e| panic!("{e:?}")),
        &oracle
            .active_edges()
            .into_iter()
            .filter(|row| row.src_node_id == nid)
            .collect::<Vec<_>>()
    ));
    assert!(edges_eq(
        &store.edges_to(nid).unwrap_or_else(|e| panic!("{e:?}")),
        &oracle
            .active_edges()
            .into_iter()
            .filter(|row| row.dst_node_id == nid)
            .collect::<Vec<_>>()
    ));
}

fn compare_stores(left: &mut GraphStore, right: &mut GraphStore, now: i64) {
    assert_eq!(left.graph_state(), right.graph_state());
    assert_eq!(
        encode_graph_state(left.graph_state()),
        encode_graph_state(right.graph_state())
    );
    assert_eq!(
        left.active_nodes().unwrap_or_else(|e| panic!("{e:?}")),
        right.active_nodes().unwrap_or_else(|e| panic!("{e:?}"))
    );
    assert_eq!(
        left.active_edges().unwrap_or_else(|e| panic!("{e:?}")),
        right.active_edges().unwrap_or_else(|e| panic!("{e:?}"))
    );
    assert_eq!(
        left.active_claims(now).unwrap_or_else(|e| panic!("{e:?}")),
        right.active_claims(now).unwrap_or_else(|e| panic!("{e:?}"))
    );
    assert_eq!(
        left.vocabulary().unwrap_or_else(|e| panic!("{e:?}")),
        right.vocabulary().unwrap_or_else(|e| panic!("{e:?}"))
    );
    assert_eq!(
        left.nodes_by_kinds(&["person"], &[], 8)
            .unwrap_or_else(|e| panic!("{e:?}")),
        right
            .nodes_by_kinds(&["person"], &[], 8)
            .unwrap_or_else(|e| panic!("{e:?}"))
    );
    assert_eq!(
        left.unclaimed_nodes(&[], &[], now, 8)
            .unwrap_or_else(|e| panic!("{e:?}")),
        right
            .unclaimed_nodes(&[], &[], now, 8)
            .unwrap_or_else(|e| panic!("{e:?}"))
    );
    assert_eq!(
        left.events_after(EventId(0), 16)
            .unwrap_or_else(|e| panic!("{e:?}")),
        right
            .events_after(EventId(0), 16)
            .unwrap_or_else(|e| panic!("{e:?}"))
    );
    compare_store_node_views(left, right, now);
}

fn compare_store_node_views(left: &mut GraphStore, right: &mut GraphStore, now: i64) {
    for nid in ["n1", "n2", "n3", "n4"] {
        assert_eq!(
            left.active_node(nid).unwrap_or_else(|e| panic!("{e:?}")),
            right.active_node(nid).unwrap_or_else(|e| panic!("{e:?}"))
        );
        assert_eq!(
            left.edges_from(nid).unwrap_or_else(|e| panic!("{e:?}")),
            right.edges_from(nid).unwrap_or_else(|e| panic!("{e:?}"))
        );
        assert_eq!(
            left.edges_to(nid).unwrap_or_else(|e| panic!("{e:?}")),
            right.edges_to(nid).unwrap_or_else(|e| panic!("{e:?}"))
        );
        assert_eq!(
            left.node_history(nid).unwrap_or_else(|e| panic!("{e:?}")),
            right.node_history(nid).unwrap_or_else(|e| panic!("{e:?}"))
        );
        assert_eq!(
            left.claim_history(nid).unwrap_or_else(|e| panic!("{e:?}")),
            right.claim_history(nid).unwrap_or_else(|e| panic!("{e:?}"))
        );
        assert_eq!(
            left.active_lease(nid, now)
                .unwrap_or_else(|e| panic!("{e:?}")),
            right
                .active_lease(nid, now)
                .unwrap_or_else(|e| panic!("{e:?}"))
        );
    }
}

fn replay_oracle(ops: &[(i64, WriteOp)]) -> OracleState {
    let mut state = implicit_genesis(0);
    for (now, op) in ops {
        state = apply_payload(&state, *now, &encode_graph_op(op));
    }
    state
}

fn arb_kind() -> impl Strategy<Value = String> {
    prop_oneof![
        Just("person".to_string()),
        Just("link".to_string()),
        Just("task".to_string()),
    ]
}

fn arb_id() -> impl Strategy<Value = String> {
    prop_oneof![
        Just("n1".to_string()),
        Just("n2".to_string()),
        Just("n3".to_string()),
        Just("n4".to_string()),
        Just("e1".to_string()),
        Just("e2".to_string()),
        Just("c1".to_string()),
        Just("c2".to_string()),
        Just("c3".to_string()),
    ]
}

fn arb_op() -> impl Strategy<Value = WriteOp> {
    prop_oneof![
        arb_kind().prop_map(|kind| WriteOp::AddKind { kind }),
        arb_kind().prop_map(|kind| WriteOp::RetireKind { kind }),
        (arb_id(), arb_kind(), proptest::option::of("[a-z]{0,3}")).prop_map(
            |(node_id, kind, value)| WriteOp::RecordNode {
                node_id,
                kind,
                value,
            }
        ),
        (arb_id(), arb_id(), arb_id(), arb_kind()).prop_map(|(edge_id, src, dst, kind)| {
            WriteOp::RecordEdge {
                edge_id,
                src,
                dst,
                kind,
            }
        }),
        (arb_id(), arb_kind()).prop_map(|(node_id, kind)| WriteOp::RecordNode {
            node_id,
            kind,
            value: None,
        }),
        (arb_id(), "[a-z]{1,3}", 20i64..80, arb_id()).prop_map(
            |(node_id, holder, expires_at, claim_id)| WriteOp::AcquireClaim {
                node_id,
                holder,
                expires_at,
                claim_id,
            }
        ),
        arb_id().prop_map(|claim_id| WriteOp::RetireClaim { claim_id }),
        (arb_id(), "[a-z]{1,3}", 20i64..90, arb_id()).prop_map(
            |(old_claim_id, new_holder, new_expires_at, new_claim_id)| WriteOp::TransferClaim {
                old_claim_id,
                new_holder,
                new_expires_at,
                new_claim_id,
            }
        ),
        arb_id().prop_map(|node_id| WriteOp::RecordNode {
            node_id,
            kind: "flygraph:retired".into(),
            value: None,
        }),
        (arb_id(), arb_id(), arb_id()).prop_map(|(edge_id, src, dst)| WriteOp::RecordEdge {
            edge_id,
            src,
            dst,
            kind: "flygraph:retired".into(),
        }),
    ]
}

#[test]
fn repeated_bumps_preserve_query_order_against_oracle() {
    let mut store = GraphStore::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
    let mut ops = vec![
        (
            1,
            WriteOp::AddKind {
                kind: "person".into(),
            },
        ),
        (
            2,
            WriteOp::AddKind {
                kind: "link".into(),
            },
        ),
    ];
    for i in 0..24 {
        ops.push((
            10 + i,
            WriteOp::RecordNode {
                node_id: format!("n{}", (i % 4) + 1),
                kind: "person".into(),
                value: Some(format!("v{i}")),
            },
        ));
    }
    ops.push((
        40,
        WriteOp::RecordEdge {
            edge_id: "e1".into(),
            src: "n1".into(),
            dst: "n2".into(),
            kind: "link".into(),
        },
    ));
    ops.push((
        41,
        WriteOp::RecordEdge {
            edge_id: "e2".into(),
            src: "n2".into(),
            dst: "n3".into(),
            kind: "link".into(),
        },
    ));
    ops.push((
        42,
        WriteOp::RecordEdge {
            edge_id: "e1".into(),
            src: "n1".into(),
            dst: "n2".into(),
            kind: "link".into(),
        },
    ));
    ops.push((
        43,
        WriteOp::AcquireClaim {
            node_id: "n1".into(),
            holder: "ann".into(),
            expires_at: 80,
            claim_id: "c1".into(),
        },
    ));
    ops.push((
        44,
        WriteOp::TransferClaim {
            old_claim_id: "c1".into(),
            new_holder: "bob".into(),
            new_expires_at: 90,
            new_claim_id: "c2".into(),
        },
    ));
    ops.push((
        45,
        WriteOp::RecordNode {
            node_id: "n4".into(),
            kind: "flygraph:retired".into(),
            value: None,
        },
    ));
    ops.push((
        46,
        WriteOp::RecordEdge {
            edge_id: "e2".into(),
            src: "n2".into(),
            dst: "n3".into(),
            kind: "flygraph:retired".into(),
        },
    ));
    ops.push((
        47,
        WriteOp::RetireClaim {
            claim_id: "c2".into(),
        },
    ));
    for (now, op) in &ops {
        apply_store(&mut store, *now, op);
    }
    let oracle = replay_oracle(&ops);
    compare_store_oracle(&mut store, &oracle, 50);
    let dir = temp_dir("index-replay");
    let mut disk = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    for (now, op) in &ops {
        apply_store(&mut disk, *now, op);
    }
    drop(disk);
    let mut reopened = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    compare_stores(&mut store, &mut reopened, 50);
    compare_store_oracle(&mut reopened, &oracle, 50);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn malformed_payload_is_skipped_on_replay() {
    let dir = temp_dir("index-malformed");
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    store
        .add_kind(1, "person")
        .unwrap_or_else(|e| panic!("{e:?}"));
    store
        .append_raw(2, &[0xff, 0x00])
        .unwrap_or_else(|e| panic!("{e:?}"));
    store
        .record_node(3, "n1", "person", Some("ann"))
        .unwrap_or_else(|e| panic!("{e:?}"));
    let before = store.active_nodes().unwrap_or_else(|e| panic!("{e:?}"));
    drop(store);
    let mut reopened = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(
        reopened.active_nodes().unwrap_or_else(|e| panic!("{e:?}")),
        before
    );
    let _ = fs::remove_dir_all(&dir);
}

fn snapshot_with_event_ids(ids: [u64; 4]) -> OracleState {
    let times = [0i64, 40, 50, 90];
    let mut events = Vec::new();
    for i in (0..4).rev() {
        events.push(OracleEvent {
            event_id: ids[i],
            recorded_at: times[i],
        });
    }
    OracleState {
        events,
        vocab: vec![
            OracleVocab {
                event_id: ids[1],
                kind: "person".into(),
                action: OracleVocabAction::Add,
                version: 3,
            },
            OracleVocab {
                event_id: 1,
                kind: "flygraph:lease".into(),
                action: OracleVocabAction::Add,
                version: 1,
            },
            OracleVocab {
                event_id: 1,
                kind: "flygraph:retired".into(),
                action: OracleVocabAction::Add,
                version: 1,
            },
        ],
        nodes: vec![OracleNode {
            event_id: ids[2],
            node_id: "n1".into(),
            kind: "person".into(),
            value: Some("ann".into()),
        }],
        edges: Vec::new(),
        claims: vec![OracleClaim {
            event_id: ids[3],
            claim_id: "c1".into(),
            node_id: "n1".into(),
            holder: "ann".into(),
            kind: "flygraph:lease".into(),
            expires_at: 1_000,
        }],
    }
}

fn gapped_event_ids(skip: u64) -> [u64; 4] {
    let mut ids = [1u64, 2, 3, 4];
    for id in ids.iter_mut().skip(1) {
        if *id >= skip {
            *id += 1;
        }
    }
    ids
}

fn plant_snapshot(dir: &std::path::Path, state: &OracleState) {
    let mut log = EventLog::open_existing(dir).unwrap_or_else(|e| panic!("{e:?}"));
    let payload = oracle_encode_state(state);
    log.write_snapshot(LogEventId(log.last_seq()), &payload)
        .unwrap_or_else(|e| panic!("{e:?}"));
}

fn plant_and_open(tag: &str, state: &OracleState) -> (PathBuf, Result<GraphStore, StoreError>) {
    let dir = temp_dir(tag);
    {
        let _store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    }
    plant_snapshot(&dir, state);
    let opened = GraphStore::open_existing(&dir);
    (dir, opened)
}

fn assert_snapshot_rejected(tag: &str, ids: [u64; 4]) {
    let (dir, opened) = plant_and_open(tag, &snapshot_with_event_ids(ids));
    assert!(matches!(opened, Err(StoreError::Storage(_))));
    let reader = GraphReader::open_dir(&dir);
    assert!(matches!(reader, Err(StoreError::Storage(_))));
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(log.last_seq(), 0);
    let _ = fs::remove_dir_all(&dir);
}

fn assert_valid_history(store: &mut GraphStore) {
    let times = [0i64, 40, 50, 90];
    for (i, time) in times.iter().enumerate() {
        assert_eq!(store.graph_state().recorded_at((i as u64) + 1), *time);
    }
    let nodes = store.node_history("n1").unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(nodes.len(), 1);
    assert_eq!(nodes[0].event_id.0, 3);
    assert_eq!(nodes[0].recorded_at, 50);
    let claims = store
        .claim_history("n1")
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(claims.len(), 1);
    assert_eq!(claims[0].event_id.0, 4);
    assert_eq!(claims[0].recorded_at, 90);
}

#[test]
fn gapped_snapshot_is_rejected_on_open() {
    assert_snapshot_rejected("index-gap", gapped_event_ids(2));
}

#[test]
fn repeated_snapshot_event_ids_are_rejected_on_open() {
    assert_snapshot_rejected("index-repeat", [1, 2, 2, 4]);
}

#[test]
fn out_of_order_snapshot_event_ids_are_rejected_on_open() {
    assert_snapshot_rejected("index-order", [1, 3, 2, 4]);
}

#[test]
fn wrong_first_snapshot_event_id_is_rejected_on_open() {
    assert_snapshot_rejected("index-first", [2, 3, 4, 5]);
}

#[test]
fn consecutive_snapshot_opens_with_recorded_at_and_history_times() {
    let (dir, opened) = plant_and_open("index-ok", &snapshot_with_event_ids([1, 2, 3, 4]));
    let mut store = opened.unwrap_or_else(|e| panic!("{e:?}"));
    assert_valid_history(&mut store);
    let reader = GraphReader::open_dir(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(reader.graph_state().recorded_at(4), 90);
    let _ = fs::remove_dir_all(&dir);
}

fn event_times(store: &GraphStore) -> Vec<(u64, i64)> {
    store
        .graph_state()
        .events()
        .iter()
        .map(|event| (event.event_id, event.recorded_at))
        .collect()
}

fn assert_same_history(store: &mut GraphStore, events: &[(u64, i64)]) {
    assert_eq!(event_times(store), events);
    for (eid, recorded_at) in events {
        assert_eq!(store.graph_state().recorded_at(*eid), *recorded_at);
    }
}

#[test]
fn moving_bad_id_snapshot_away_rebuilds_from_log() {
    let dir = temp_dir("index-recover");
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    store
        .add_kind(40, "person")
        .unwrap_or_else(|e| panic!("{e:?}"));
    store
        .record_node(50, "n1", "person", Some("ann"))
        .unwrap_or_else(|e| panic!("{e:?}"));
    store
        .acquire_claim(90, "n1", "ann", 1_000, "c1")
        .unwrap_or_else(|e| panic!("{e:?}"));
    store.write_snapshot().unwrap_or_else(|e| panic!("{e:?}"));
    let before_events = event_times(&store);
    let before_nodes = store.node_history("n1").unwrap_or_else(|e| panic!("{e:?}"));
    let before_claims = store
        .claim_history("n1")
        .unwrap_or_else(|e| panic!("{e:?}"));
    drop(store);
    plant_snapshot(&dir, &snapshot_with_event_ids(gapped_event_ids(2)));
    let opened = GraphStore::open_existing(&dir);
    assert!(matches!(
        opened,
        Err(StoreError::Storage(message)) if message == "STORAGE: corrupt graph snapshot"
    ));
    let moved = dir.with_extension("snapshot-moved");
    fs::rename(dir.join("snapshot.fgsnap"), &moved).unwrap_or_else(|e| panic!("{e:?}"));
    let mut reopened = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_same_history(&mut reopened, &before_events);
    assert_eq!(
        reopened
            .node_history("n1")
            .unwrap_or_else(|e| panic!("{e:?}")),
        before_nodes
    );
    assert_eq!(
        reopened
            .claim_history("n1")
            .unwrap_or_else(|e| panic!("{e:?}")),
        before_claims
    );
    let _ = fs::remove_file(&moved);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn graphstore_snapshot_reopens_after_skipped_payload() {
    let dir = temp_dir("index-skip-snap");
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    store
        .add_kind(40, "person")
        .unwrap_or_else(|e| panic!("{e:?}"));
    store
        .append_raw(45, &[0xff, 0x00])
        .unwrap_or_else(|e| panic!("{e:?}"));
    store
        .record_node(50, "n1", "person", Some("ann"))
        .unwrap_or_else(|e| panic!("{e:?}"));
    store
        .acquire_claim(90, "n1", "ann", 1_000, "c1")
        .unwrap_or_else(|e| panic!("{e:?}"));
    store.write_snapshot().unwrap_or_else(|e| panic!("{e:?}"));
    drop(store);
    let mut reopened = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_valid_history(&mut reopened);
    reopened
        .record_node(100, "n2", "person", Some("bob"))
        .unwrap_or_else(|e| panic!("{e:?}"));
    reopened
        .write_snapshot()
        .unwrap_or_else(|e| panic!("{e:?}"));
    drop(reopened);
    let again = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(again.graph_state().recorded_at(5), 100);
    assert_eq!(again.graph_state().last_event_id(), 5);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn corrupt_log_is_rejected_on_reopen() {
    let dir = temp_dir("index-corrupt");
    {
        let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        store
            .add_kind(1, "person")
            .unwrap_or_else(|e| panic!("{e:?}"));
    }
    let path = dir.join("log").join("00000000000000000001.fglog");
    let mut bytes = fs::read(&path).unwrap_or_else(|e| panic!("{e:?}"));
    let last = bytes.len() - 1;
    bytes[last] ^= 1;
    fs::write(&path, &bytes).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(GraphStore::open_existing(&dir).is_err());
    let _ = fs::remove_dir_all(&dir);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]
    #[test]
    fn incremental_replay_and_oracle_query_views_match(
        ops in proptest::collection::vec((1i64..40, arb_op()), 1..14)
    ) {
        let mut seeded = vec![
            (1i64, WriteOp::AddKind { kind: "person".into() }),
            (2i64, WriteOp::AddKind { kind: "link".into() }),
        ];
        for (i, (_, op)) in ops.iter().enumerate() {
            seeded.push((10 + i as i64, op.clone()));
        }
        let mut memory = GraphStore::open_in_memory().unwrap();
        for (now, op) in &seeded {
            apply_store(&mut memory, *now, op);
        }
        let oracle = replay_oracle(&seeded);
        compare_store_oracle(&mut memory, &oracle, 60);
        let dir = temp_dir("index-prop");
        let mut disk = GraphStore::open(&dir).unwrap();
        for (now, op) in &seeded {
            apply_store(&mut disk, *now, op);
        }
        compare_stores(&mut memory, &mut disk, 60);
        drop(disk);
        let mut reopened = GraphStore::open_existing(&dir).unwrap();
        compare_stores(&mut memory, &mut reopened, 60);
        compare_store_oracle(&mut reopened, &oracle, 60);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn gapped_snapshot_event_ids_are_rejected(skip in 2u64..5) {
        assert_snapshot_rejected("index-gap-prop", gapped_event_ids(skip));
    }

    #[test]
    fn repeated_snapshot_event_ids_are_rejected(dup in 1u64..4) {
        let mut ids = [1u64, 2, 3, 4];
        ids[dup as usize] = ids[(dup as usize) - 1];
        assert_snapshot_rejected("index-repeat-prop", ids);
    }

    #[test]
    fn out_of_order_snapshot_event_ids_are_rejected(left in 0usize..3) {
        let mut ids = [1u64, 2, 3, 4];
        ids.swap(left, left + 1);
        assert_snapshot_rejected("index-order-prop", ids);
    }

    #[test]
    fn wrong_first_snapshot_event_id_is_rejected(first in 0u64..6) {
        prop_assume!(first != 1);
        assert_snapshot_rejected("index-first-prop", [first, first + 1, first + 2, first + 3]);
    }

    #[test]
    fn consecutive_snapshot_event_ids_open(
        ops in proptest::collection::vec((1i64..40, arb_op()), 0..8)
    ) {
        let dir = temp_dir("index-ok-prop");
        let mut store = GraphStore::open(&dir).unwrap();
        store.add_kind(1, "person").unwrap();
        store.add_kind(2, "link").unwrap();
        for (i, (now, op)) in ops.iter().enumerate() {
            apply_store(&mut store, 10 + i as i64 + *now, op);
        }
        let before_events: Vec<(u64, i64)> = store
            .graph_state()
            .events()
            .iter()
            .map(|event| (event.event_id, event.recorded_at))
            .collect();
        let before_nodes = store.node_history("n1").unwrap();
        let before_claims = store.claim_history("n1").unwrap();
        store.write_snapshot().unwrap();
        drop(store);
        let mut reopened = GraphStore::open_existing(&dir).unwrap();
        let after_events: Vec<(u64, i64)> = reopened
            .graph_state()
            .events()
            .iter()
            .map(|event| (event.event_id, event.recorded_at))
            .collect();
        assert_eq!(after_events, before_events);
        for (i, (eid, recorded_at)) in after_events.iter().enumerate() {
            assert_eq!(*eid, (i as u64) + 1);
            assert_eq!(reopened.graph_state().recorded_at(*eid), *recorded_at);
        }
        assert_eq!(reopened.node_history("n1").unwrap(), before_nodes);
        assert_eq!(reopened.claim_history("n1").unwrap(), before_claims);
        let _ = fs::remove_dir_all(&dir);
    }
}
