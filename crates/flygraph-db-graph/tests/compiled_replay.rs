#![forbid(unsafe_code)]
#![allow(clippy::cognitive_complexity)]

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use flygraph_db::{EventLog, EventRecord};
use flygraph_db_graph::{
    ClaimRow, EdgeRow, EventId, GraphState, GraphStore, NodeRow, WriteOp,
    compiled_replay_experiment::{
        Mode, catch_up_report, hits, replay_report, reset_hits, set_mode,
    },
    encode_graph_op, encode_graph_state,
};
use proptest::prelude::*;
use proptest::strategy::ValueTree;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

struct ModeGuard;

impl Drop for ModeGuard {
    fn drop(&mut self) {
        set_mode(Mode::Off);
    }
}

fn with_mode<T>(mode: Mode, f: impl FnOnce() -> T) -> T {
    let _guard = ModeGuard;
    set_mode(mode);
    reset_hits();
    f()
}

fn temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_else(|e| panic!("{e:?}"))
        .as_nanos();
    let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("flygraph-compiled-{tag}-{nanos}-{seq}"));
    fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    dir
}

fn seed(store: &mut GraphStore) {
    store
        .add_kind(1, "person")
        .unwrap_or_else(|e| panic!("{e:?}"));
    store
        .record_node(2, "n1", "person", Some("ann"))
        .unwrap_or_else(|e| panic!("{e:?}"));
    store
        .record_node(3, "n2", "person", Some("bob"))
        .unwrap_or_else(|e| panic!("{e:?}"));
}

fn append_op(store: &mut GraphStore, ts: i64, op: &WriteOp) {
    store
        .append_raw(ts, &encode_graph_op(op))
        .unwrap_or_else(|e| panic!("{e:?}"));
}

fn window_ops(node: &str, claim: &str, kind: &str, value: Option<&str>, exp: i64) -> [WriteOp; 3] {
    [
        WriteOp::AcquireClaim {
            node_id: node.into(),
            holder: "ann".into(),
            expires_at: exp,
            claim_id: claim.into(),
        },
        WriteOp::RecordNode {
            node_id: node.into(),
            kind: kind.into(),
            value: value.map(str::to_string),
        },
        WriteOp::RetireClaim {
            claim_id: claim.into(),
        },
    ]
}

fn append_window(store: &mut GraphStore, t1: i64, t2: i64, t3: i64, ops: &[WriteOp; 3]) {
    append_op(store, t1, &ops[0]);
    append_op(store, t2, &ops[1]);
    append_op(store, t3, &ops[2]);
}

fn load_events(dir: &std::path::Path) -> Vec<EventRecord> {
    let log = EventLog::open_existing(dir).unwrap_or_else(|e| panic!("{e:?}"));
    log.iter_all().unwrap_or_else(|e| panic!("{e:?}"))
}

fn query_fingerprint(state: &GraphState, now: i64) -> Vec<String> {
    let mut lines = Vec::new();
    lines.push(format!("last {}", state.last_event_id()));
    lines.push(format!("recorded {}", state.last_recorded_at()));
    lines.push(format!("vocab {:?}", state.vocabulary()));
    push_nodes(&mut lines, "active", &state.active_nodes());
    push_edges(&mut lines, "edges", &state.active_edges());
    push_claims(&mut lines, "claims", &state.active_claims(now));
    push_nodes(
        &mut lines,
        "bykind",
        &state.nodes_by_kinds(&["person"], &[], u32::MAX),
    );
    push_nodes(
        &mut lines,
        "unclaimed",
        &state.unclaimed_nodes(&[], &[], now, u32::MAX),
    );
    for nid in ["n1", "n2", "n3"] {
        push_nodes(&mut lines, &format!("node {nid}"), &state.active_node(nid));
        push_edges(&mut lines, &format!("from {nid}"), &state.edges_from(nid));
        push_edges(&mut lines, &format!("to {nid}"), &state.edges_to(nid));
        lines.push(format!("hist {nid} {:?}", state.node_history(nid)));
        lines.push(format!("chist {nid} {:?}", state.claim_history(nid)));
        lines.push(format!("lease {nid} {:?}", state.active_lease(nid, now)));
    }
    lines.push(format!(
        "after {:?}",
        state.events_after(EventId(0), u32::MAX)
    ));
    lines
}

fn push_nodes(lines: &mut Vec<String>, tag: &str, rows: &[NodeRow]) {
    lines.push(format!("{tag} {rows:?}"));
}

fn push_edges(lines: &mut Vec<String>, tag: &str, rows: &[EdgeRow]) {
    lines.push(format!("{tag} {rows:?}"));
}

fn push_claims(lines: &mut Vec<String>, tag: &str, rows: &[ClaimRow]) {
    lines.push(format!("{tag} {rows:?}"));
}

fn store_fingerprint(store: &mut GraphStore, now: i64) -> Vec<String> {
    store.vocabulary().unwrap_or_else(|e| panic!("{e:?}"));
    let mut lines = query_fingerprint(store.graph_state(), now);
    lines.push(format!("seq {}", store.last_seq()));
    lines.push(format!(
        "enc {}",
        encode_graph_state(store.graph_state()).len()
    ));
    lines.push(format!(
        "nodes {:?}",
        store.active_nodes().unwrap_or_else(|e| panic!("{e:?}"))
    ));
    lines.push(format!(
        "aclaims {:?}",
        store.active_claims(now).unwrap_or_else(|e| panic!("{e:?}"))
    ));
    lines
}

fn assert_reports_equal(
    left: &flygraph_db_graph::compiled_replay_experiment::ReplayReport,
    right: &flygraph_db_graph::compiled_replay_experiment::ReplayReport,
    now: i64,
) {
    assert_eq!(left.state, right.state);
    assert_eq!(left.applied_seq, right.applied_seq);
    assert_eq!(left.rejections, right.rejections);
    assert_eq!(
        query_fingerprint(&left.state, now),
        query_fingerprint(&right.state, now)
    );
    assert_eq!(
        encode_graph_state(&left.state),
        encode_graph_state(&right.state)
    );
}

fn compare_modes(t0: i64, events: &[EventRecord], now: i64, expect_window: bool) {
    let interpreted = with_mode(Mode::Off, || replay_report(t0, events, Mode::Off));
    let compiled_a = with_mode(Mode::A, || replay_report(t0, events, Mode::A));
    let hits_a = hits();
    let compiled_b = with_mode(Mode::B, || replay_report(t0, events, Mode::B));
    let hits_b = hits();
    assert_reports_equal(&interpreted, &compiled_a, now);
    assert_reports_equal(&interpreted, &compiled_b, now);
    if expect_window {
        assert!(hits_a > 0, "variant A never entered the compiled window");
        assert!(hits_b > 0, "variant B never entered the compiled window");
    }
}

fn compare_reopen(dir: &std::path::Path, now: i64, expect_window: bool) {
    let mut interpreted = with_mode(Mode::Off, || {
        GraphStore::open_existing(dir).unwrap_or_else(|e| panic!("{e:?}"))
    });
    let left = store_fingerprint(&mut interpreted, now);
    drop(interpreted);
    let mut compiled_a = with_mode(Mode::A, || {
        GraphStore::open_existing(dir).unwrap_or_else(|e| panic!("{e:?}"))
    });
    let hits_a = hits();
    let mid = store_fingerprint(&mut compiled_a, now);
    drop(compiled_a);
    let mut compiled_b = with_mode(Mode::B, || {
        GraphStore::open_existing(dir).unwrap_or_else(|e| panic!("{e:?}"))
    });
    let hits_b = hits();
    let right = store_fingerprint(&mut compiled_b, now);
    assert_eq!(left, mid);
    assert_eq!(left, right);
    if expect_window {
        assert!(hits_a > 0, "reopen A never entered the compiled window");
        assert!(hits_b > 0, "reopen B never entered the compiled window");
    }
}

fn write_seeded_window(tag: &str, ops: [WriteOp; 3]) -> PathBuf {
    let dir = temp_dir(tag);
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    seed(&mut store);
    append_window(&mut store, 10, 11, 12, &ops);
    drop(store);
    dir
}

#[test]
fn successful_window_matches_interpreter_and_hits_compiled_path() {
    let ops = window_ops("n1", "c1", "person", Some("ann2"), 80);
    let dir = write_seeded_window("ok", ops);
    let events = load_events(&dir);
    compare_modes(0, &events, 20, true);
    compare_reopen(&dir, 20, true);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn middle_event_retires_node_and_queries_match() {
    let ops = window_ops("n1", "c1", "flygraph:retired", None, 80);
    let dir = write_seeded_window("retire-node", ops);
    let events = load_events(&dir);
    compare_modes(0, &events, 20, true);
    compare_reopen(&dir, 20, true);
    let report = with_mode(Mode::Off, || replay_report(0, &events, Mode::Off));
    assert!(report.state.node_retired("n1"));
    assert!(report.state.active_node("n1").is_empty());
    assert!(report.state.active_lease("n1", 20).is_none());
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn other_agent_event_inside_window_stays_on_interpreter() {
    let dir = temp_dir("interrupt");
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    seed(&mut store);
    append_op(
        &mut store,
        10,
        &WriteOp::AcquireClaim {
            node_id: "n1".into(),
            holder: "ann".into(),
            expires_at: 80,
            claim_id: "c1".into(),
        },
    );
    append_op(
        &mut store,
        11,
        &WriteOp::RecordNode {
            node_id: "n2".into(),
            kind: "person".into(),
            value: Some("zed".into()),
        },
    );
    append_op(
        &mut store,
        12,
        &WriteOp::RetireClaim {
            claim_id: "c1".into(),
        },
    );
    drop(store);
    let events = load_events(&dir);
    compare_modes(0, &events, 20, false);
    compare_reopen(&dir, 20, false);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn window_cut_off_at_end_of_log_stays_on_interpreter() {
    let dir = temp_dir("cutoff");
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    seed(&mut store);
    append_op(
        &mut store,
        10,
        &WriteOp::AcquireClaim {
            node_id: "n1".into(),
            holder: "ann".into(),
            expires_at: 80,
            claim_id: "c1".into(),
        },
    );
    append_op(
        &mut store,
        11,
        &WriteOp::RecordNode {
            node_id: "n1".into(),
            kind: "person".into(),
            value: Some("cut".into()),
        },
    );
    drop(store);
    let events = load_events(&dir);
    compare_modes(0, &events, 20, false);
    compare_reopen(&dir, 20, false);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn window_split_between_snapshot_and_tail() {
    let dir = temp_dir("split");
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    seed(&mut store);
    append_op(
        &mut store,
        10,
        &WriteOp::AcquireClaim {
            node_id: "n1".into(),
            holder: "ann".into(),
            expires_at: 80,
            claim_id: "c1".into(),
        },
    );
    store.write_snapshot().unwrap_or_else(|e| panic!("{e:?}"));
    append_op(
        &mut store,
        11,
        &WriteOp::RecordNode {
            node_id: "n1".into(),
            kind: "person".into(),
            value: Some("tail".into()),
        },
    );
    append_op(
        &mut store,
        12,
        &WriteOp::RetireClaim {
            claim_id: "c1".into(),
        },
    );
    drop(store);
    compare_reopen(&dir, 20, false);
    let events = load_events(&dir);
    compare_modes(0, &events, 20, true);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn window_straddling_applied_seq_uses_general_step() {
    let dir = write_seeded_window("straddle", window_ops("n1", "c1", "person", Some("s"), 80));
    let events = load_events(&dir);
    let prefix = with_mode(Mode::Off, || replay_report(0, &events[..4], Mode::Off));
    let applied = prefix.applied_seq;
    let interpreted = with_mode(Mode::Off, || {
        catch_up_report(prefix.state.clone(), applied, &events, Mode::Off)
    });
    let compiled_a = with_mode(Mode::A, || {
        catch_up_report(prefix.state.clone(), applied, &events, Mode::A)
    });
    let hits_a = hits();
    let compiled_b = with_mode(Mode::B, || {
        catch_up_report(prefix.state.clone(), applied, &events, Mode::B)
    });
    let hits_b = hits();
    assert_reports_equal(&interpreted, &compiled_a, 20);
    assert_reports_equal(&interpreted, &compiled_b, 20);
    assert_eq!(hits_a, 0);
    assert_eq!(hits_b, 0);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn same_list_offered_twice_is_idempotent() {
    let dir = write_seeded_window("twice", window_ops("n1", "c1", "person", Some("t"), 80));
    let events = load_events(&dir);
    for mode in [Mode::Off, Mode::A, Mode::B] {
        let first = with_mode(mode, || replay_report(0, &events, mode));
        let second = with_mode(mode, || {
            catch_up_report(first.state.clone(), first.applied_seq, &events, mode)
        });
        assert_eq!(first.state, second.state);
        assert_eq!(first.applied_seq, second.applied_seq);
        assert_eq!(
            query_fingerprint(&first.state, 20),
            query_fingerprint(&second.state, 20)
        );
        assert_eq!(
            second.applied_seq,
            events.last().map(|e| e.id.0).unwrap_or(0)
        );
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn overlapping_but_different_lists_match() {
    let dir = temp_dir("overlap");
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    seed(&mut store);
    append_window(
        &mut store,
        10,
        11,
        12,
        &window_ops("n1", "c1", "person", Some("a"), 80),
    );
    append_window(
        &mut store,
        13,
        14,
        15,
        &window_ops("n2", "c2", "person", Some("b"), 90),
    );
    drop(store);
    let events = load_events(&dir);
    let first_list = &events[..6];
    for mode in [Mode::Off, Mode::A, Mode::B] {
        let first = with_mode(mode, || replay_report(0, first_list, mode));
        let second = with_mode(mode, || {
            catch_up_report(first.state.clone(), first.applied_seq, &events, mode)
        });
        let full = with_mode(mode, || replay_report(0, &events, mode));
        assert_eq!(second.state, full.state);
        assert_eq!(second.applied_seq, full.applied_seq);
        assert_eq!(
            query_fingerprint(&second.state, 20),
            query_fingerprint(&full.state, 20)
        );
    }
    let interpreted = with_mode(Mode::Off, || replay_report(0, &events, Mode::Off));
    let compiled_a = with_mode(Mode::A, || replay_report(0, &events, Mode::A));
    assert_reports_equal(&interpreted, &compiled_a, 20);
    let _ = fs::remove_dir_all(&dir);
}

fn rejected_window_case(tag: &str, ops: [WriteOp; 3], expect_window: bool) {
    let dir = write_seeded_window(tag, ops);
    let events = load_events(&dir);
    compare_modes(0, &events, 20, expect_window);
    compare_reopen(&dir, 20, expect_window);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn every_combination_of_rejected_window_events() {
    rejected_window_case(
        "rej-none",
        window_ops("n1", "c1", "person", Some("ok"), 80),
        true,
    );
    rejected_window_case(
        "rej-acq",
        window_ops("missing", "c1", "person", Some("x"), 80),
        true,
    );
    rejected_window_case(
        "rej-rec",
        window_ops("n1", "c1", "unknown", Some("x"), 80),
        true,
    );
    rejected_window_case(
        "rej-acq-rec",
        window_ops("missing", "c1", "unknown", Some("x"), 80),
        true,
    );
    rejected_window_case(
        "rej-ret",
        [
            WriteOp::AcquireClaim {
                node_id: "n1".into(),
                holder: "ann".into(),
                expires_at: 80,
                claim_id: "c1".into(),
            },
            WriteOp::RecordNode {
                node_id: "n1".into(),
                kind: "person".into(),
                value: Some("x".into()),
            },
            WriteOp::RetireClaim {
                claim_id: "other".into(),
            },
        ],
        false,
    );
    rejected_window_case(
        "rej-acq-ret-shape",
        [
            WriteOp::AcquireClaim {
                node_id: "missing".into(),
                holder: "ann".into(),
                expires_at: 80,
                claim_id: "c1".into(),
            },
            WriteOp::RecordNode {
                node_id: "n1".into(),
                kind: "person".into(),
                value: Some("x".into()),
            },
            WriteOp::RetireClaim {
                claim_id: "c1".into(),
            },
        ],
        false,
    );
    rejected_window_case(
        "rej-all-shape",
        window_ops("missing", "c1", "unknown", Some("x"), 1),
        true,
    );
}

#[test]
fn rejected_acquire_then_retire_of_older_claim_with_same_id() {
    let dir = temp_dir("older-claim");
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    seed(&mut store);
    store
        .acquire_claim(4, "n1", "ann", 80, "c1")
        .unwrap_or_else(|e| panic!("{e:?}"));
    append_window(
        &mut store,
        10,
        11,
        12,
        &window_ops("n1", "c1", "person", Some("again"), 90),
    );
    drop(store);
    let events = load_events(&dir);
    compare_modes(0, &events, 20, true);
    compare_reopen(&dir, 20, true);
    let report = with_mode(Mode::Off, || replay_report(0, &events, Mode::Off));
    assert!(report.state.claim_retired("c1"));
    assert!(!report.rejections.is_empty());
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn reused_claim_ids_are_rejected() {
    let dir = temp_dir("reuse");
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    seed(&mut store);
    append_window(
        &mut store,
        10,
        11,
        12,
        &window_ops("n1", "c1", "person", Some("one"), 80),
    );
    append_window(
        &mut store,
        13,
        14,
        15,
        &window_ops("n1", "c1", "person", Some("two"), 90),
    );
    drop(store);
    let events = load_events(&dir);
    compare_modes(0, &events, 20, true);
    compare_reopen(&dir, 20, true);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn retired_nodes_reject_later_windows() {
    let dir = temp_dir("retired-node");
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    seed(&mut store);
    store
        .retire_node(4, "n1")
        .unwrap_or_else(|e| panic!("{e:?}"));
    append_window(
        &mut store,
        10,
        11,
        12,
        &window_ops("n1", "c9", "person", Some("no"), 80),
    );
    drop(store);
    let events = load_events(&dir);
    compare_modes(0, &events, 20, true);
    compare_reopen(&dir, 20, true);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn expiry_just_before_at_and_after_effective_time() {
    for (tag, exp, expect_ok) in [
        ("exp-before", 10, false),
        ("exp-at", 10, false),
        ("exp-after", 11, true),
    ] {
        let dir = temp_dir(tag);
        let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        seed(&mut store);
        let expires = if tag == "exp-before" { 9 } else { exp };
        append_window(
            &mut store,
            10,
            11,
            12,
            &window_ops("n1", "c1", "person", Some("e"), expires),
        );
        drop(store);
        let events = load_events(&dir);
        compare_modes(0, &events, 20, true);
        compare_reopen(&dir, 20, true);
        let report = with_mode(Mode::Off, || replay_report(0, &events, Mode::Off));
        if expect_ok {
            assert!(report.rejections.is_empty());
        } else {
            assert!(!report.rejections.is_empty());
        }
        let _ = fs::remove_dir_all(&dir);
    }
}

#[test]
fn backward_timestamps_use_recorded_at_max() {
    let dir = temp_dir("backward");
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    seed(&mut store);
    store
        .acquire_claim(2, "n1", "ann", 80, "c1")
        .unwrap_or_else(|e| panic!("{e:?}"));
    store
        .record_node(1, "n1", "person", Some("back"))
        .unwrap_or_else(|e| panic!("{e:?}"));
    store
        .retire_claim(0, "c1")
        .unwrap_or_else(|e| panic!("{e:?}"));
    let raw = store.append_raw(0, &encode_graph_op(&WriteOp::AddKind { kind: "z".into() }));
    assert!(raw.is_err());
    drop(store);
    let events = load_events(&dir);
    compare_modes(0, &events, 20, true);
    compare_reopen(&dir, 20, true);
    let mut events = load_events(&dir);
    if let Some(last) = events.last_mut() {
        last.timestamp = 0;
    }
    compare_modes(0, &events, 20, true);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn log_sequence_differing_from_event_id() {
    let dir = temp_dir("seq-gap");
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    seed(&mut store);
    store
        .append_raw(4, &[0xff, 0x00])
        .unwrap_or_else(|e| panic!("{e:?}"));
    append_window(
        &mut store,
        10,
        11,
        12,
        &window_ops("n1", "c1", "person", Some("gap"), 80),
    );
    drop(store);
    let events = load_events(&dir);
    compare_modes(0, &events, 20, true);
    compare_reopen(&dir, 20, true);
    let report = with_mode(Mode::Off, || replay_report(0, &events, Mode::Off));
    assert_eq!(report.state.last_event_id(), report.applied_seq);
    assert_ne!(report.state.last_event_id(), report.applied_seq + 1);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn malformed_payloads_beside_and_inside_would_be_window() {
    let dir = temp_dir("malformed");
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    seed(&mut store);
    store
        .append_raw(4, &[0xff, 0x00])
        .unwrap_or_else(|e| panic!("{e:?}"));
    append_op(
        &mut store,
        10,
        &WriteOp::AcquireClaim {
            node_id: "n1".into(),
            holder: "ann".into(),
            expires_at: 80,
            claim_id: "c1".into(),
        },
    );
    store
        .append_raw(11, &[0xff, 0x01])
        .unwrap_or_else(|e| panic!("{e:?}"));
    append_op(
        &mut store,
        12,
        &WriteOp::RetireClaim {
            claim_id: "c1".into(),
        },
    );
    store
        .append_raw(13, &[0x00])
        .unwrap_or_else(|e| panic!("{e:?}"));
    append_window(
        &mut store,
        14,
        15,
        16,
        &window_ops("n2", "c2", "person", Some("ok"), 90),
    );
    drop(store);
    let events = load_events(&dir);
    compare_modes(0, &events, 20, true);
    compare_reopen(&dir, 20, true);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn skipped_event_advances_applied_seq() {
    let dir = temp_dir("skip-seq");
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    seed(&mut store);
    store
        .append_raw(4, &[0xff, 0x00])
        .unwrap_or_else(|e| panic!("{e:?}"));
    append_op(
        &mut store,
        5,
        &WriteOp::AcquireClaim {
            node_id: "missing".into(),
            holder: "ann".into(),
            expires_at: 80,
            claim_id: "c1".into(),
        },
    );
    drop(store);
    let events = load_events(&dir);
    for mode in [Mode::Off, Mode::A, Mode::B] {
        let report = with_mode(mode, || replay_report(0, &events, mode));
        assert_eq!(
            report.applied_seq,
            events.last().map(|e| e.id.0).unwrap_or(0)
        );
        let again = with_mode(mode, || {
            catch_up_report(report.state.clone(), report.applied_seq, &events, mode)
        });
        assert_eq!(again.state, report.state);
        assert_eq!(again.applied_seq, report.applied_seq);
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn record_rejected_after_acquire_keeps_live_lease_queries() {
    let dir = write_seeded_window(
        "live-lease",
        window_ops("n1", "c1", "unknown", Some("x"), 80),
    );
    let events = load_events(&dir);
    compare_modes(0, &events, 20, true);
    let report = with_mode(Mode::B, || replay_report(0, &events, Mode::B));
    assert!(report.state.claim_retired("c1"));
    let kept_dir = temp_dir("lease-open");
    let mut store = GraphStore::open(&kept_dir).unwrap_or_else(|e| panic!("{e:?}"));
    seed(&mut store);
    append_op(
        &mut store,
        10,
        &WriteOp::AcquireClaim {
            node_id: "n1".into(),
            holder: "ann".into(),
            expires_at: 80,
            claim_id: "c1".into(),
        },
    );
    append_op(
        &mut store,
        11,
        &WriteOp::RecordNode {
            node_id: "n1".into(),
            kind: "unknown".into(),
            value: Some("x".into()),
        },
    );
    append_op(
        &mut store,
        12,
        &WriteOp::AddKind {
            kind: "task".into(),
        },
    );
    drop(store);
    let kept_events = load_events(&kept_dir);
    compare_modes(0, &kept_events, 20, false);
    let kept = with_mode(Mode::B, || replay_report(0, &kept_events, Mode::B));
    assert!(kept.state.active_lease("n1", 20).is_some());
    let _ = fs::remove_dir_all(&dir);
    let _ = fs::remove_dir_all(&kept_dir);
}

fn arb_id() -> impl Strategy<Value = String> {
    prop_oneof![
        Just("n1".to_string()),
        Just("n2".to_string()),
        Just("n3".to_string()),
        Just("c1".to_string()),
        Just("c2".to_string()),
        Just("c3".to_string()),
    ]
}

fn arb_kind() -> impl Strategy<Value = String> {
    prop_oneof![
        4 => Just("person".to_string()),
        1 => Just("task".to_string()),
        3 => Just("flygraph:retired".to_string()),
        1 => Just("flygraph:lease".to_string()),
        1 => Just("unknown".to_string()),
    ]
}

fn arb_matching_window() -> impl Strategy<Value = [WriteOp; 3]> {
    (
        prop_oneof![Just("n1".to_string()), Just("n2".to_string())],
        prop_oneof![Just("c1".to_string()), Just("c2".to_string())],
        arb_kind(),
        proptest::option::of("[a-z]{0,3}"),
        prop_oneof![1i64..12, 20i64..90],
    )
        .prop_map(|(node, claim, kind, value, exp)| {
            window_ops(&node, &claim, &kind, value.as_deref(), exp)
        })
}

fn arb_retire_node_window() -> impl Strategy<Value = [WriteOp; 3]> {
    (
        prop_oneof![Just("n1".to_string()), Just("n2".to_string())],
        prop_oneof![Just("c1".to_string()), Just("c2".to_string())],
        20i64..90,
    )
        .prop_map(|(node, claim, exp)| window_ops(&node, &claim, "flygraph:retired", None, exp))
}

fn arb_reuse_claim_window() -> impl Strategy<Value = [WriteOp; 3]> {
    (
        prop_oneof![Just("n1".to_string()), Just("n2".to_string())],
        Just("c1".to_string()),
        arb_kind(),
        20i64..90,
    )
        .prop_map(|(node, claim, kind, exp)| window_ops(&node, &claim, &kind, None, exp))
}

fn arb_mismatch_window() -> impl Strategy<Value = [WriteOp; 3]> {
    (
        arb_id(),
        arb_id(),
        arb_kind(),
        proptest::option::of("[a-z]{0,3}"),
        1i64..40,
    )
        .prop_map(|(node, claim, kind, value, exp)| {
            [
                WriteOp::AcquireClaim {
                    node_id: node,
                    holder: "ann".into(),
                    expires_at: exp,
                    claim_id: claim,
                },
                WriteOp::RecordNode {
                    node_id: "n2".into(),
                    kind,
                    value,
                },
                WriteOp::RetireClaim {
                    claim_id: "c2".into(),
                },
            ]
        })
}

fn arb_window() -> impl Strategy<Value = [WriteOp; 3]> {
    prop_oneof![
        6 => arb_matching_window(),
        4 => arb_retire_node_window(),
        4 => arb_reuse_claim_window(),
        2 => arb_mismatch_window(),
    ]
}

fn arb_interrupt() -> impl Strategy<Value = WriteOp> {
    prop_oneof![
        Just(WriteOp::AddKind {
            kind: "task".into()
        }),
        arb_id().prop_map(|claim_id| WriteOp::RetireClaim { claim_id }),
        (arb_id(), arb_kind()).prop_map(|(node_id, kind)| WriteOp::RecordNode {
            node_id,
            kind,
            value: None,
        }),
    ]
}

proptest! {
    #[test]
    fn generated_windows_match_interpreter(
        windows in proptest::collection::vec(arb_window(), 1..5),
        interrupt in proptest::option::of(arb_interrupt()),
        junk in any::<bool>(),
        force_interrupt in proptest::bool::weighted(0.2),
        live_claim in proptest::bool::weighted(0.45),
    ) {
        let dir = temp_dir("prop");
        let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        seed(&mut store);
        store.add_kind(4, "task").ok();
        let mut ts = 10i64;
        if live_claim {
            append_op(
                &mut store,
                ts,
                &WriteOp::AcquireClaim {
                    node_id: "n1".into(),
                    holder: "ann".into(),
                    expires_at: 200,
                    claim_id: "c1".into(),
                },
            );
            ts += 1;
        }
        let mut saw_window = false;
        for ops in &windows {
            if force_interrupt {
                if let Some(op) = &interrupt {
                    append_op(&mut store, ts, &ops[0]);
                    ts += 1;
                    append_op(&mut store, ts, op);
                    ts += 1;
                    append_op(&mut store, ts, &ops[1]);
                    ts += 1;
                    append_op(&mut store, ts, &ops[2]);
                    ts += 1;
                } else {
                    append_window(&mut store, ts, ts + 1, ts + 2, ops);
                    ts += 3;
                    if is_window_ops(ops) {
                        saw_window = true;
                    }
                }
            } else {
                append_window(&mut store, ts, ts + 1, ts + 2, ops);
                ts += 3;
                if is_window_ops(ops) {
                    saw_window = true;
                }
            }
            if junk {
                store
                    .append_raw(ts, &[0xff, 0x00])
                    .unwrap_or_else(|e| panic!("{e:?}"));
                ts += 1;
            }
        }
        drop(store);
        let events = load_events(&dir);
        let expect_window = saw_window && !force_interrupt;
        compare_modes(0, &events, 50, expect_window);
        compare_reopen(&dir, 50, expect_window);
        let _ = fs::remove_dir_all(&dir);
    }
}

fn is_window_ops(ops: &[WriteOp; 3]) -> bool {
    match (&ops[0], &ops[1], &ops[2]) {
        (
            WriteOp::AcquireClaim {
                node_id, claim_id, ..
            },
            WriteOp::RecordNode { node_id: n2, .. },
            WriteOp::RetireClaim { claim_id: c2 },
        ) => node_id == n2 && claim_id == c2,
        _ => false,
    }
}

#[test]
fn switch_off_open_matches_default_public_api() {
    let dir = write_seeded_window("off", window_ops("n1", "c1", "person", Some("d"), 80));
    set_mode(Mode::Off);
    reset_hits();
    let mut off = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let left = store_fingerprint(&mut off, 20);
    assert_eq!(hits(), 0);
    drop(off);
    let compiled = with_mode(Mode::A, || {
        let mut on = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        let fp = store_fingerprint(&mut on, 20);
        (fp, hits())
    });
    assert_eq!(left, compiled.0);
    assert!(compiled.1 > 0);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn window_in_live_catch_up_and_snapshot_tail_hits_compiled_path() {
    for mode in [Mode::A, Mode::B] {
        for kind in ["person", "flygraph:retired"] {
            let dir = temp_dir("live");
            let mut writer = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
            seed(&mut writer);
            writer.write_snapshot().unwrap_or_else(|e| panic!("{e:?}"));
            let mut off = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
            let mut on = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
            let mut reader = on.reader().unwrap_or_else(|e| panic!("{e:?}"));
            append_window(
                &mut writer,
                10,
                11,
                12,
                &window_ops("n1", "c1", kind, None, 80),
            );
            set_mode(Mode::Off);
            let want = store_fingerprint(&mut off, 20);
            with_mode(mode, || {
                assert_eq!(want, store_fingerprint(&mut on, 20));
                assert_eq!(hits(), 1);
                assert_eq!(want, store_fingerprint(&mut on, 20));
                assert_eq!(hits(), 1);
                reader.refresh().unwrap_or_else(|e| panic!("{e:?}"));
                assert_eq!(hits(), 2);
                assert_eq!(
                    query_fingerprint(off.graph_state(), 20),
                    query_fingerprint(reader.graph_state(), 20)
                );
                drop(on);
                let mut reopened =
                    GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
                assert_eq!(hits(), 3);
                assert_eq!(want, store_fingerprint(&mut reopened, 20));
            });
            let _ = fs::remove_dir_all(&dir);
        }
    }
}

#[test]
fn repeated_sequence_inside_a_window_is_dropped_before_the_scan() {
    let dir = write_seeded_window(
        "dup-inside",
        window_ops("n1", "c1", "person", Some("d"), 80),
    );
    let clean = load_events(&dir);
    let want = with_mode(Mode::Off, || replay_report(0, &clean, Mode::Off));
    assert!(want.rejections.is_empty());
    for at in clean.len() - 3..clean.len() {
        let mut events = clean.clone();
        events.insert(at + 1, clean[at].clone());
        for (mode, windows) in [(Mode::Off, 0), (Mode::A, 1), (Mode::B, 1)] {
            let (got, seen) = with_mode(mode, || {
                let report = replay_report(0, &events, mode);
                (report, hits())
            });
            assert_reports_equal(&want, &got, 20);
            assert_eq!(seen, windows);
        }
    }
    let _ = fs::remove_dir_all(&dir);
}

fn generated_case_events(
    windows: &[[WriteOp; 3]],
    interrupt: &Option<WriteOp>,
    junk: bool,
    force_interrupt: bool,
    live_claim: bool,
) -> Vec<EventRecord> {
    let mut events = Vec::new();
    let mut seq = 1u64;
    let seed_ops = [
        WriteOp::AddKind {
            kind: "person".into(),
        },
        WriteOp::RecordNode {
            node_id: "n1".into(),
            kind: "person".into(),
            value: Some("ann".into()),
        },
        WriteOp::RecordNode {
            node_id: "n2".into(),
            kind: "person".into(),
            value: Some("bob".into()),
        },
        WriteOp::AddKind {
            kind: "task".into(),
        },
    ];
    let mut ts = 1i64;
    for op in seed_ops {
        events.push(EventRecord {
            id: flygraph_db::EventId(seq),
            timestamp: ts,
            payload: encode_graph_op(&op),
        });
        seq += 1;
        ts += 1;
    }
    ts = 10;
    if live_claim {
        events.push(EventRecord {
            id: flygraph_db::EventId(seq),
            timestamp: ts,
            payload: encode_graph_op(&WriteOp::AcquireClaim {
                node_id: "n1".into(),
                holder: "ann".into(),
                expires_at: 200,
                claim_id: "c1".into(),
            }),
        });
        seq += 1;
        ts += 1;
    }
    for ops in windows {
        if force_interrupt {
            if let Some(op) = interrupt {
                for item in [&ops[0], op, &ops[1], &ops[2]] {
                    events.push(EventRecord {
                        id: flygraph_db::EventId(seq),
                        timestamp: ts,
                        payload: encode_graph_op(item),
                    });
                    seq += 1;
                    ts += 1;
                }
            } else {
                for item in ops {
                    events.push(EventRecord {
                        id: flygraph_db::EventId(seq),
                        timestamp: ts,
                        payload: encode_graph_op(item),
                    });
                    seq += 1;
                    ts += 1;
                }
            }
        } else {
            for item in ops {
                events.push(EventRecord {
                    id: flygraph_db::EventId(seq),
                    timestamp: ts,
                    payload: encode_graph_op(item),
                });
                seq += 1;
                ts += 1;
            }
        }
        if junk {
            events.push(EventRecord {
                id: flygraph_db::EventId(seq),
                timestamp: ts,
                payload: vec![0xff, 0x00],
            });
            seq += 1;
            ts += 1;
        }
    }
    events
}

fn case_flags(events: &[EventRecord]) -> (bool, bool, bool, bool) {
    let report = replay_report(0, events, Mode::Off);
    let mut retire_node = false;
    let mut acquire_ok = false;
    let mut reject_acquire_accept_retire = false;
    let mut hit = false;
    let mut i = 0usize;
    while i < events.len() {
        if i + 2 < events.len() {
            let d1 = flygraph_db_graph::decode_graph_op(&events[i].payload);
            let d2 = flygraph_db_graph::decode_graph_op(&events[i + 1].payload);
            let d3 = flygraph_db_graph::decode_graph_op(&events[i + 2].payload);
            if is_decoded_window(&d1, &d2, &d3) {
                hit = true;
                if let Some(WriteOp::RecordNode { kind, .. }) = &d2
                    && kind == "flygraph:retired"
                {
                    let rec_rejected = report.rejections.iter().any(|r| r.index == i + 1);
                    if !rec_rejected {
                        retire_node = true;
                    }
                }
                let acq_rejected = report.rejections.iter().any(|r| r.index == i);
                let ret_rejected = report.rejections.iter().any(|r| r.index == i + 2);
                if !acq_rejected {
                    acquire_ok = true;
                }
                if acq_rejected && !ret_rejected {
                    reject_acquire_accept_retire = true;
                }
                i += 3;
                continue;
            }
        }
        i += 1;
    }
    (hit, retire_node, reject_acquire_accept_retire, acquire_ok)
}

fn is_decoded_window(a: &Option<WriteOp>, b: &Option<WriteOp>, c: &Option<WriteOp>) -> bool {
    match (a, b, c) {
        (
            Some(WriteOp::AcquireClaim {
                node_id, claim_id, ..
            }),
            Some(WriteOp::RecordNode { node_id: n2, .. }),
            Some(WriteOp::RetireClaim { claim_id: c2 }),
        ) => node_id == n2 && claim_id == c2,
        _ => false,
    }
}

#[test]
fn generated_property_cases_meet_minimum_counts() {
    let strategy = (
        proptest::collection::vec(arb_window(), 1..5),
        proptest::option::of(arb_interrupt()),
        any::<bool>(),
        proptest::bool::weighted(0.2),
        proptest::bool::weighted(0.45),
    );
    let mut min_hit = u32::MAX;
    let mut min_retire = u32::MAX;
    let mut min_reject_retire = u32::MAX;
    let mut min_acquire_ok = u32::MAX;
    for seed in 0u64..20 {
        let mut runner = proptest::test_runner::TestRunner::new_with_rng(
            proptest::test_runner::Config::with_cases(256),
            proptest::test_runner::TestRng::from_seed(
                proptest::test_runner::RngAlgorithm::ChaCha,
                &seed.to_le_bytes().repeat(4)[..32],
            ),
        );
        let mut hit = 0u32;
        let mut retire = 0u32;
        let mut reject_retire = 0u32;
        let mut acquire_ok = 0u32;
        for _ in 0..256 {
            let tree = strategy
                .new_tree(&mut runner)
                .unwrap_or_else(|e| panic!("{e:?}"));
            let (windows, interrupt, junk, force_interrupt, live_claim) = tree.current();
            let events =
                generated_case_events(&windows, &interrupt, junk, force_interrupt, live_claim);
            let flags = case_flags(&events);
            if flags.0 {
                hit += 1;
            }
            if flags.1 {
                retire += 1;
            }
            if flags.2 {
                reject_retire += 1;
            }
            if flags.3 {
                acquire_ok += 1;
            }
        }
        min_hit = min_hit.min(hit);
        min_retire = min_retire.min(retire);
        min_reject_retire = min_reject_retire.min(reject_retire);
        min_acquire_ok = min_acquire_ok.min(acquire_ok);
    }
    assert!(min_hit >= 160, "min compiled windows {min_hit}");
    assert!(min_retire >= 40, "min retire-node windows {min_retire}");
    assert!(
        min_reject_retire >= 40,
        "min rejected-acquire accepted-retire {min_reject_retire}"
    );
    assert!(
        min_acquire_ok >= 80,
        "min accepted acquire {min_acquire_ok}"
    );
}

#[test]
fn window_retiring_node_with_edges_both_ways_drops_them_from_active_queries() {
    for mode in [Mode::A, Mode::B] {
        let dir = temp_dir("edges");
        let mut writer = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        seed(&mut writer);
        writer
            .record_node(4, "n3", "person", None)
            .unwrap_or_else(|e| panic!("{e:?}"));
        writer
            .record_edge(5, "out", "n1", "n2", "person")
            .unwrap_or_else(|e| panic!("{e:?}"));
        writer
            .record_edge(6, "in", "n3", "n1", "person")
            .unwrap_or_else(|e| panic!("{e:?}"));
        writer
            .record_edge(7, "other", "n2", "n3", "person")
            .unwrap_or_else(|e| panic!("{e:?}"));
        writer.write_snapshot().unwrap_or_else(|e| panic!("{e:?}"));
        let mut off = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        let mut on = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        append_window(
            &mut writer,
            10,
            11,
            12,
            &window_ops("n1", "c1", "flygraph:retired", None, 80),
        );
        set_mode(Mode::Off);
        assert_eq!(
            off.active_edges().unwrap_or_else(|e| panic!("{e:?}")).len(),
            1
        );
        assert_eq!(
            off.edges_from("n1").unwrap_or_else(|e| panic!("{e:?}")),
            vec![]
        );
        assert_eq!(
            off.edges_to("n1").unwrap_or_else(|e| panic!("{e:?}")),
            vec![]
        );
        with_mode(mode, || {
            assert_eq!(
                on.active_edges().unwrap_or_else(|e| panic!("{e:?}")),
                off.active_edges().unwrap_or_else(|e| panic!("{e:?}"))
            );
            assert_eq!(hits(), 1);
            for node in ["n1", "n2", "n3"] {
                assert_eq!(
                    on.edges_from(node).unwrap_or_else(|e| panic!("{e:?}")),
                    off.edges_from(node).unwrap_or_else(|e| panic!("{e:?}"))
                );
                assert_eq!(
                    on.edges_to(node).unwrap_or_else(|e| panic!("{e:?}")),
                    off.edges_to(node).unwrap_or_else(|e| panic!("{e:?}"))
                );
            }
            let mut reopened = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
            assert_eq!(hits(), 2);
            assert_eq!(
                reopened.active_edges().unwrap_or_else(|e| panic!("{e:?}")),
                off.active_edges().unwrap_or_else(|e| panic!("{e:?}"))
            );
        });
        let _ = fs::remove_dir_all(&dir);
    }
}

#[test]
fn window_recording_a_retired_kind_already_on_the_node_is_rejected() {
    for mode in [Mode::A, Mode::B] {
        let dir = temp_dir("retired-kind");
        let mut writer = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        seed(&mut writer);
        writer.add_kind(4, "k").unwrap_or_else(|e| panic!("{e:?}"));
        writer
            .record_node(5, "n1", "k", Some("old"))
            .unwrap_or_else(|e| panic!("{e:?}"));
        writer
            .retire_kind(6, "k")
            .unwrap_or_else(|e| panic!("{e:?}"));
        writer.write_snapshot().unwrap_or_else(|e| panic!("{e:?}"));
        let mut off = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        let mut on = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        append_window(
            &mut writer,
            10,
            11,
            12,
            &window_ops("n1", "c2", "k", Some("new"), 80),
        );
        set_mode(Mode::Off);
        let before = off.graph_state().node_history("n1").len();
        off.active_edges().unwrap_or_else(|e| panic!("{e:?}"));
        assert_eq!(off.graph_state().node_history("n1").len(), before);
        let want = query_fingerprint(off.graph_state(), 20);
        with_mode(mode, || {
            on.active_edges().unwrap_or_else(|e| panic!("{e:?}"));
            assert_eq!(hits(), 1);
            assert_eq!(query_fingerprint(on.graph_state(), 20), want);
            let reopened = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
            assert_eq!(hits(), 2);
            assert_eq!(query_fingerprint(reopened.graph_state(), 20), want);
        });
        let _ = fs::remove_dir_all(&dir);
    }
}

#[test]
fn window_recording_on_an_already_retired_node_is_rejected() {
    for mode in [Mode::Off, Mode::A, Mode::B] {
        let dir = temp_dir("retired-node");
        let mut writer = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        seed(&mut writer);
        writer
            .record_node(4, "n1", "flygraph:retired", None)
            .unwrap_or_else(|e| panic!("{e:?}"));
        writer.write_snapshot().unwrap_or_else(|e| panic!("{e:?}"));
        let mut off = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        let mut on = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        append_window(
            &mut writer,
            10,
            11,
            12,
            &window_ops("n1", "c1", "person", Some("new"), 80),
        );
        set_mode(Mode::Off);
        let before = off.graph_state().node_history("n1").len();
        off.active_edges().unwrap_or_else(|e| panic!("{e:?}"));
        assert_eq!(off.graph_state().node_history("n1").len(), before);
        assert!(off.graph_state().node_retired("n1"));
        let want = query_fingerprint(off.graph_state(), 20);
        with_mode(mode, || {
            on.active_edges().unwrap_or_else(|e| panic!("{e:?}"));
            if mode != Mode::Off {
                assert_eq!(hits(), 1);
            }
            assert_eq!(on.graph_state().node_history("n1").len(), before);
            assert!(on.graph_state().node_retired("n1"));
            assert_eq!(query_fingerprint(on.graph_state(), 20), want);
            let reopened = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
            if mode != Mode::Off {
                assert_eq!(hits(), 2);
            }
            assert_eq!(reopened.graph_state().node_history("n1").len(), before);
            assert_eq!(query_fingerprint(reopened.graph_state(), 20), want);
        });
        let events = load_events(&dir);
        let report = with_mode(mode, || replay_report(0, &events, mode));
        assert!(
            report
                .rejections
                .iter()
                .any(|r| r.index + 2 == events.len())
        );
        let _ = fs::remove_dir_all(&dir);
    }
}
