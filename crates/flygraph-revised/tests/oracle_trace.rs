#![forbid(unsafe_code)]

mod lean_runner;
mod oracle;

use std::fs;
use std::path::Path;

use lean_runner::{
    assert_match, begin_lean_rebuild, lean_bin_fresh, lean_file_name, lean_input, lean_sources,
    lean_version, oracle_lines, run_lean, run_lean_raw, stamp_path,
};
use oracle::{
    ClaimStatus, Fault, Kind, LogEvent, Op, Outcome, Record, RejectReason, encode_record, replay,
};

fn kind(name: &str) -> Kind {
    Kind(name.to_string())
}

fn event(sequence: u64, timestamp: i64, record: Record) -> LogEvent {
    LogEvent {
        sequence,
        timestamp,
        payload: encode_record(&record),
    }
}

fn raw(sequence: u64, timestamp: i64, payload: Vec<u8>) -> LogEvent {
    LogEvent {
        sequence,
        timestamp,
        payload,
    }
}

fn genesis(timestamp: i64) -> LogEvent {
    event(1, timestamp, Record::Genesis)
}

fn op(sequence: u64, timestamp: i64, operation: Op) -> LogEvent {
    event(sequence, timestamp, Record::Op(operation))
}

fn add_kind(sequence: u64, timestamp: i64, name: &str) -> LogEvent {
    op(sequence, timestamp, Op::AddKind { kind: kind(name) })
}

fn retire_kind(sequence: u64, timestamp: i64, name: &str) -> LogEvent {
    op(sequence, timestamp, Op::RetireKind { kind: kind(name) })
}

fn create_node(sequence: u64, timestamp: i64, name: &str, value: Option<&str>) -> LogEvent {
    op(
        sequence,
        timestamp,
        Op::CreateNode {
            kind: kind(name),
            value: value.map(str::to_string),
        },
    )
}

fn label_node(
    sequence: u64,
    timestamp: i64,
    node: u64,
    name: &str,
    value: Option<&str>,
) -> LogEvent {
    op(
        sequence,
        timestamp,
        Op::LabelNode {
            node,
            kind: kind(name),
            value: value.map(str::to_string),
        },
    )
}

fn retire_node(sequence: u64, timestamp: i64, node: u64) -> LogEvent {
    op(sequence, timestamp, Op::RetireNode { node })
}

fn create_edge(sequence: u64, timestamp: i64, src: u64, dst: u64, name: &str) -> LogEvent {
    op(
        sequence,
        timestamp,
        Op::CreateEdge {
            src,
            dst,
            kind: kind(name),
        },
    )
}

fn label_edge(sequence: u64, timestamp: i64, edge: u64, name: &str) -> LogEvent {
    op(
        sequence,
        timestamp,
        Op::LabelEdge {
            edge,
            kind: kind(name),
        },
    )
}

fn retire_edge(sequence: u64, timestamp: i64, edge: u64) -> LogEvent {
    op(sequence, timestamp, Op::RetireEdge { edge })
}

fn acquire(sequence: u64, timestamp: i64, node: u64, holder: &str, expires_at: i64) -> LogEvent {
    op(
        sequence,
        timestamp,
        Op::AcquireClaim {
            node,
            holder: holder.into(),
            expires_at,
        },
    )
}

fn retire_claim(sequence: u64, timestamp: i64, claim: u64) -> LogEvent {
    op(sequence, timestamp, Op::RetireClaim { claim })
}

fn transfer(sequence: u64, timestamp: i64, old: u64, holder: &str, expires_at: i64) -> LogEvent {
    op(
        sequence,
        timestamp,
        Op::TransferClaim {
            old,
            holder: holder.into(),
            expires_at,
        },
    )
}

fn happy_prefix() -> Vec<LogEvent> {
    vec![
        genesis(0),
        add_kind(2, 1, "person"),
        add_kind(3, 2, "link"),
        create_node(4, 3, "person", Some("ann")),
        create_node(5, 4, "person", None),
        create_edge(6, 5, 4, 5, "link"),
        acquire(7, 6, 4, "ann", 50),
    ]
}

fn all_ops_log() -> Vec<LogEvent> {
    let mut log = happy_prefix();
    log.extend([
        transfer(8, 7, 7, "bob", 80),
        retire_claim(9, 8, 8),
        label_edge(10, 9, 6, "link"),
        retire_edge(11, 10, 6),
        retire_node(12, 11, 5),
        retire_kind(13, 12, "link"),
        create_node(14, 13, "person", Some("cy")),
        label_node(15, 14, 4, "person", Some("")),
    ]);
    log
}

#[test]
fn oracle_trace_empty_and_genesis() {
    let logs = vec![Vec::new(), vec![genesis(0)], vec![genesis(-5)]];
    assert_match(&logs);
    assert_eq!(
        replay(&[]),
        Outcome {
            state: None,
            fault: None
        }
    );
}

#[test]
fn oracle_trace_all_operations_and_transfer_order() {
    let log = all_ops_log();
    assert_match(std::slice::from_ref(&log));
    let outcome = replay(&log);
    let state = outcome.state.expect("state");
    assert!(outcome.fault.is_none());
    let transfer_rows: Vec<_> = state
        .claims
        .iter()
        .filter(|r| r.event_id == 8)
        .cloned()
        .collect();
    assert_eq!(transfer_rows.len(), 2);
    assert_eq!(transfer_rows[0].claim, 7);
    assert_eq!(transfer_rows[0].status, ClaimStatus::Retired);
    assert_eq!(transfer_rows[1].claim, 8);
    assert_eq!(transfer_rows[1].status, ClaimStatus::Leased);
}

#[test]
fn oracle_trace_expiry_and_retirements() {
    let logs = vec![
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            create_node(3, 2, "person", None),
            acquire(4, 3, 3, "ann", 10),
            acquire(5, 10, 3, "bob", 20),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            create_node(3, 2, "person", None),
            acquire(4, 3, 3, "ann", 10),
            retire_claim(5, 4, 4),
            acquire(6, 5, 3, "bob", 20),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            add_kind(3, 2, "link"),
            create_node(4, 3, "person", None),
            create_node(5, 4, "person", None),
            create_edge(6, 5, 4, 5, "link"),
            retire_node(7, 6, 4),
            retire_edge(8, 7, 6),
            retire_kind(9, 8, "link"),
        ],
    ];
    assert_match(&logs);
}

#[test]
fn oracle_trace_replay_faults() {
    let logs = vec![
        vec![raw(2, 0, encode_record(&Record::Genesis))],
        vec![genesis(0), add_kind(4, 1, "person")],
        vec![raw(1, 0, Vec::new())],
        vec![raw(1, 0, vec![0x00])],
        vec![raw(1, 0, vec![0x1c])],
        vec![raw(1, 0, vec![0x10, 0x00])],
        vec![genesis(0), raw(2, 1, vec![0x11])],
        vec![
            genesis(0),
            raw(2, 1, {
                let mut payload = encode_record(&Record::Op(Op::AddKind {
                    kind: kind("person"),
                }));
                payload.push(0);
                payload
            }),
        ],
        vec![
            genesis(0),
            raw(2, 1, {
                let mut payload = vec![0x11];
                payload.extend_from_slice(&4u32.to_le_bytes());
                payload.extend_from_slice(&[0xff, 0xff, 0xff, 0xff]);
                payload
            }),
        ],
        vec![genesis(0), add_kind(2, 1, "flygraph:retired")],
        vec![add_kind(1, 0, "person")],
        vec![genesis(0), event(2, 1, Record::Genesis)],
        vec![genesis(10), add_kind(2, 5, "person")],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            add_kind(3, 2, "person"),
        ],
    ];
    assert_match(&logs);
    assert_eq!(replay(&logs[0]).fault, Some((1, Fault::WrongSeq)));
    assert_eq!(replay(&logs[10]).fault, Some((1, Fault::MissingGenesis)));
    assert_eq!(replay(&logs[11]).fault, Some((2, Fault::RepeatedGenesis)));
    assert_eq!(
        replay(&logs[12]).fault,
        Some((2, Fault::Rejected(RejectReason::ClockRewind)))
    );
}

#[test]
fn oracle_trace_rejected_operations() {
    let logs = vec![
        vec![genesis(0), retire_kind(2, 1, "person")],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            retire_kind(3, 2, "person"),
            add_kind(4, 3, "person"),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            retire_kind(3, 2, "person"),
            retire_kind(4, 3, "person"),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            create_node(3, 2, "other", None),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            create_node(3, 2, "person", None),
            retire_node(4, 3, 3),
            label_node(5, 4, 3, "person", None),
        ],
        vec![genesis(0), retire_node(2, 1, 9)],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            add_kind(3, 2, "link"),
            create_node(4, 3, "person", None),
            create_edge(5, 4, 4, 9, "link"),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            add_kind(3, 2, "link"),
            create_node(4, 3, "person", None),
            create_node(5, 4, "person", None),
            create_edge(6, 5, 4, 5, "link"),
            retire_node(7, 6, 4),
            label_edge(8, 7, 6, "link"),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            acquire(3, 2, 9, "ann", 10),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            create_node(3, 2, "person", None),
            acquire(4, 3, 3, "ann", 3),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            create_node(3, 2, "person", None),
            acquire(4, 3, 3, "ann", 10),
            acquire(5, 4, 3, "bob", 20),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            create_node(3, 2, "person", None),
            retire_claim(4, 3, 9),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            create_node(3, 2, "person", None),
            acquire(4, 3, 3, "ann", 10),
            retire_claim(5, 4, 4),
            retire_claim(6, 5, 4),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            create_node(3, 2, "person", None),
            acquire(4, 3, 3, "ann", 10),
            transfer(5, 10, 4, "bob", 20),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            create_node(3, 2, "person", None),
            acquire(4, 3, 3, "ann", 10),
            retire_node(5, 4, 3),
            transfer(6, 5, 4, "bob", 20),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            create_node(3, 2, "person", None),
            label_node(4, 3, 99, "person", Some("v")),
        ],
    ];
    assert_match(&logs);
}

#[test]
fn oracle_trace_stops_at_first_fault() {
    let log = vec![
        genesis(0),
        add_kind(2, 1, "person"),
        raw(3, 2, vec![0x00]),
        add_kind(4, 3, "link"),
    ];
    assert_match(std::slice::from_ref(&log));
    let outcome = replay(&log);
    assert_eq!(outcome.fault, Some((3, Fault::Undecodable)));
    let state = outcome.state.expect("prefix");
    assert_eq!(state.last_id(), 2);
}

#[test]
fn oracle_trace_equal_times_and_unknown_ids() {
    let logs = vec![
        vec![genesis(5), add_kind(2, 5, "person")],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            label_node(3, 2, 1, "person", Some("v")),
        ],
        vec![genesis(0), add_kind(2, 1, ""), create_node(3, 2, "", None)],
    ];
    assert_match(&logs);
}

fn sized_kind_name(payload_len: usize) -> String {
    "a".repeat(payload_len - 5)
}

fn add_kind_sized(sequence: u64, timestamp: i64, payload_len: usize) -> LogEvent {
    add_kind(sequence, timestamp, &sized_kind_name(payload_len))
}

#[test]
fn oracle_trace_too_large_payload_is_undecodable() {
    let payload = vec![0x11; oracle::MAX_PAYLOAD + 1];
    let log = vec![genesis(0), raw(2, 1, payload)];
    assert_match(std::slice::from_ref(&log));
    assert_eq!(replay(&log).fault, Some((2, Fault::Undecodable)));
}

#[test]
fn oracle_max_payload_boundary() {
    let valid = vec![genesis(0), add_kind_sized(2, 1, oracle::MAX_PAYLOAD)];
    let over = vec![genesis(0), add_kind_sized(2, 1, oracle::MAX_PAYLOAD + 1)];
    let valid_out = replay(&valid);
    assert!(valid_out.fault.is_none());
    let state = valid_out.state.expect("state");
    assert_eq!(state.last_id(), 2);
    assert_eq!(state.kinds.len(), 1);
    assert_eq!(replay(&over).fault, Some((2, Fault::Undecodable)));
    let over_raw = vec![genesis(0), raw(2, 1, vec![0x11; oracle::MAX_PAYLOAD + 1])];
    assert_match(std::slice::from_ref(&over_raw));
}

#[test]
fn oracle_trace_large_valid_payload_within_ceiling() {
    let log = vec![genesis(0), add_kind_sized(2, 1, 100_000)];
    assert_match(std::slice::from_ref(&log));
    let outcome = replay(&log);
    assert!(outcome.fault.is_none());
}

#[test]
fn lean_runner_refuses_payload_above_ceiling() {
    let log = vec![genesis(0), add_kind_sized(2, 1, 200_001)];
    let output = run_lean_raw(&lean_input(std::slice::from_ref(&log)));
    assert!(!output.status.success());
}

#[test]
fn lean_runner_rejects_malformed_input() {
    let bad_count = run_lean_raw("nope\n");
    assert!(!bad_count.status.success());
    let bad_event = run_lean_raw("1\n1\nnot-an-event\n");
    assert!(!bad_event.status.success());
    let seq_overflow = run_lean_raw("1\n1\n18446744073709551616 0 10\n");
    assert!(!seq_overflow.status.success());
    let ts_high = run_lean_raw("1\n1\n1 9223372036854775808 10\n");
    assert!(!ts_high.status.success());
    let ts_low = run_lean_raw("1\n1\n1 -9223372036854775809 10\n");
    assert!(!ts_low.status.success());
    let seq_underscore = run_lean_raw("1\n1\n1_0 0 10\n");
    assert!(!seq_underscore.status.success());
    let ts_underscore = run_lean_raw("1\n1\n1 1_0 10\n");
    assert!(!ts_underscore.status.success());
    let count_underscore = run_lean_raw("1_0\n");
    assert!(!count_underscore.status.success());
    let trailing = run_lean_raw("1\n1\n1 0 10\nextra\n");
    assert!(!trailing.status.success());
}

#[test]
fn oracle_trace_empty_and_missing_label_values() {
    let logs = vec![
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            create_node(3, 2, "person", None),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            create_node(3, 2, "person", Some("")),
        ],
    ];
    assert_match(&logs);
    let none_lines = oracle::render_outcome(&replay(&logs[0]));
    let empty_lines = oracle::render_outcome(&replay(&logs[1]));
    assert!(none_lines.iter().any(|line| line.ends_with(" none")));
    assert!(empty_lines.iter().any(|line| line.ends_with(" some:-")));
    assert_ne!(none_lines, empty_lines);
}

fn write_cache_fixture(dir: &Path, lean_dir: &Path, source: &str, bin: &[u8], stamp: &str) {
    fs::create_dir_all(dir).unwrap_or_else(|e| panic!("{e:?}"));
    fs::create_dir_all(lean_dir.join("revised")).unwrap_or_else(|e| panic!("{e:?}"));
    for name in lean_sources() {
        fs::write(lean_dir.join(name), source).unwrap_or_else(|e| panic!("{e:?}"));
        fs::write(dir.join(lean_file_name(name)), source).unwrap_or_else(|e| panic!("{e:?}"));
    }
    fs::write(dir.join("r8-trace"), bin).unwrap_or_else(|e| panic!("{e:?}"));
    fs::write(stamp_path(dir), stamp).unwrap_or_else(|e| panic!("{e:?}"));
}

#[test]
fn lean_cache_freshness_uses_content_and_version() {
    let root = std::env::temp_dir().join(format!(
        "flygraph-revised-cache-freshness-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&root);
    let cache = root.join("cache");
    let lean_dir = root.join("lean");
    let version = lean_version();
    write_cache_fixture(&cache, &lean_dir, "def x := 1\n", b"binary", &version);
    let bin = cache.join("r8-trace");
    assert!(lean_bin_fresh(&cache, &bin, &lean_dir));
    fs::write(lean_dir.join("revised/R8Trace.lean"), "def x := 2\n")
        .unwrap_or_else(|e| panic!("{e:?}"));
    let older = std::time::SystemTime::UNIX_EPOCH + std::time::Duration::from_secs(1_577_836_800);
    fs::File::options()
        .write(true)
        .open(lean_dir.join("revised/R8Trace.lean"))
        .unwrap_or_else(|e| panic!("{e:?}"))
        .set_modified(older)
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(!lean_bin_fresh(&cache, &bin, &lean_dir));
    write_cache_fixture(&cache, &lean_dir, "def x := 1\n", b"", &version);
    assert!(!lean_bin_fresh(&cache, &bin, &lean_dir));
    write_cache_fixture(&cache, &lean_dir, "def x := 1\n", b"binary", "other-lean");
    assert!(!lean_bin_fresh(&cache, &bin, &lean_dir));
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn failed_lean_rebuild_leaves_cache_stale() {
    let root = std::env::temp_dir().join(format!(
        "flygraph-revised-cache-rebuild-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&root);
    let cache = root.join("cache");
    let lean_dir = root.join("lean");
    let version = lean_version();
    write_cache_fixture(&cache, &lean_dir, "def x := 1\n", b"binary", &version);
    let bin = cache.join("r8-trace");
    assert!(lean_bin_fresh(&cache, &bin, &lean_dir));
    fs::write(lean_dir.join("revised/R8Trace.lean"), "def x := 2\n")
        .unwrap_or_else(|e| panic!("{e:?}"));
    begin_lean_rebuild(&cache, &lean_dir);
    assert!(!bin.exists());
    assert!(!stamp_path(&cache).exists());
    assert!(!lean_bin_fresh(&cache, &bin, &lean_dir));
    let _ = fs::remove_dir_all(&root);
}

fn u32_le(n: u32) -> Vec<u8> {
    n.to_le_bytes().to_vec()
}

fn u64_le(n: u64) -> Vec<u8> {
    n.to_le_bytes().to_vec()
}

fn i64_le(n: i64) -> Vec<u8> {
    n.to_le_bytes().to_vec()
}

fn text_bytes(s: &str) -> Vec<u8> {
    let mut out = u32_le(s.len() as u32);
    out.extend_from_slice(s.as_bytes());
    out
}

fn golden_payloads() -> Vec<Vec<u8>> {
    let mut add = vec![0x11];
    add.extend(text_bytes("person"));
    let mut retire_kind = vec![0x12];
    retire_kind.extend(text_bytes("person"));
    let mut create_node = vec![0x13];
    create_node.extend(text_bytes("person"));
    create_node.push(1);
    create_node.extend(text_bytes("ann"));
    let mut label_node = vec![0x14];
    label_node.extend(u64_le(3));
    label_node.extend(text_bytes("person"));
    label_node.push(0);
    let mut retire_node = vec![0x15];
    retire_node.extend(u64_le(3));
    let mut create_edge = vec![0x16];
    create_edge.extend(u64_le(3));
    create_edge.extend(u64_le(4));
    create_edge.extend(text_bytes("link"));
    let mut label_edge = vec![0x17];
    label_edge.extend(u64_le(5));
    label_edge.extend(text_bytes("link"));
    let mut retire_edge = vec![0x18];
    retire_edge.extend(u64_le(5));
    let mut acquire = vec![0x19];
    acquire.extend(u64_le(3));
    acquire.extend(text_bytes("ann"));
    acquire.extend(i64_le(-7));
    let mut retire_claim = vec![0x1A];
    retire_claim.extend(u64_le(6));
    let mut transfer = vec![0x1B];
    transfer.extend(u64_le(6));
    transfer.extend(text_bytes("bob"));
    transfer.extend(i64_le(80));
    vec![
        vec![0x10],
        add,
        retire_kind,
        create_node,
        label_node,
        retire_node,
        create_edge,
        label_edge,
        retire_edge,
        acquire,
        retire_claim,
        transfer,
    ]
}

fn golden_records() -> [Record; 12] {
    [
        Record::Genesis,
        Record::Op(Op::AddKind {
            kind: kind("person"),
        }),
        Record::Op(Op::RetireKind {
            kind: kind("person"),
        }),
        Record::Op(Op::CreateNode {
            kind: kind("person"),
            value: Some("ann".into()),
        }),
        Record::Op(Op::LabelNode {
            node: 3,
            kind: kind("person"),
            value: None,
        }),
        Record::Op(Op::RetireNode { node: 3 }),
        Record::Op(Op::CreateEdge {
            src: 3,
            dst: 4,
            kind: kind("link"),
        }),
        Record::Op(Op::LabelEdge {
            edge: 5,
            kind: kind("link"),
        }),
        Record::Op(Op::RetireEdge { edge: 5 }),
        Record::Op(Op::AcquireClaim {
            node: 3,
            holder: "ann".into(),
            expires_at: -7,
        }),
        Record::Op(Op::RetireClaim { claim: 6 }),
        Record::Op(Op::TransferClaim {
            old: 6,
            holder: "bob".into(),
            expires_at: 80,
        }),
    ]
}

fn golden_replay_log() -> Vec<LogEvent> {
    vec![
        genesis(0),
        add_kind(2, 1, "person"),
        add_kind(3, 2, "link"),
        create_node(4, 3, "person", Some("ann")),
        create_node(5, 4, "person", None),
        create_edge(6, 5, 4, 5, "link"),
        label_node(7, 6, 4, "person", None),
        label_edge(8, 7, 6, "link"),
        acquire(9, 8, 4, "ann", 50),
        transfer(10, 9, 9, "bob", 80),
        retire_claim(11, 10, 10),
        retire_edge(12, 11, 6),
        retire_node(13, 12, 5),
        retire_kind(14, 13, "link"),
    ]
}

fn assert_golden_codec() {
    let expected = golden_payloads();
    let records = golden_records();
    assert_eq!(expected.len(), records.len());
    for (payload, record) in expected.iter().zip(records.iter()) {
        assert_eq!(&encode_record(record), payload);
        assert_eq!(oracle::decode_record(payload).as_ref(), Some(record));
    }
}

fn assert_create_edge_order(log: &[LogEvent]) {
    assert_eq!(log[5].payload[0], 0x16);
    assert_eq!(&log[5].payload[1..9], &u64_le(4));
    assert_eq!(&log[5].payload[9..17], &u64_le(5));
}

#[test]
fn oracle_golden_vectors_match_codec_and_trace() {
    assert_golden_codec();
    let log = golden_replay_log();
    assert_create_edge_order(&log);
    assert_match(std::slice::from_ref(&log));
    let outcome = replay(&log);
    assert!(outcome.fault.is_none());
    let state = outcome.state.expect("state");
    assert_eq!(state.last_id(), 14);
    assert_eq!(state.events.len(), 14);
    let lines = oracle::render_outcome(&replay(&log));
    assert!(lines.iter().any(|line| line.contains(" some:616e6e")));
    assert!(lines.iter().any(|line| line.ends_with(" none")));
}

#[test]
fn oracle_trace_batch_matches_lean() {
    let logs = vec![
        Vec::new(),
        vec![genesis(0)],
        all_ops_log(),
        vec![genesis(0), raw(2, 1, vec![0x1c])],
        vec![add_kind(1, 0, "person")],
    ];
    let lean_lines = run_lean(&logs);
    let oracle_out = oracle_lines(&logs);
    assert_eq!(lean_lines, oracle_out);
}
