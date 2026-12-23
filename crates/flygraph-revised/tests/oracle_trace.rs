#![forbid(unsafe_code)]

mod oracle;

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;

use oracle::{
    ClaimStatus, Fault, LogEvent, Op, Outcome, Record, RejectReason, UserKind, encode_record,
    hex_payload, replay,
};

fn kind(name: &str) -> UserKind {
    UserKind::parse(name).unwrap_or_else(|| panic!("kind {name}"))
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

fn label_node(
    sequence: u64,
    timestamp: i64,
    node: &str,
    name: &str,
    value: Option<&str>,
) -> LogEvent {
    op(
        sequence,
        timestamp,
        Op::LabelNode {
            node: node.into(),
            kind: kind(name),
            value: value.map(str::to_string),
        },
    )
}

fn retire_node(sequence: u64, timestamp: i64, node: &str) -> LogEvent {
    op(sequence, timestamp, Op::RetireNode { node: node.into() })
}

fn link_edge(
    sequence: u64,
    timestamp: i64,
    edge: &str,
    src: &str,
    dst: &str,
    name: &str,
) -> LogEvent {
    op(
        sequence,
        timestamp,
        Op::LinkEdge {
            edge: edge.into(),
            src: src.into(),
            dst: dst.into(),
            kind: kind(name),
        },
    )
}

fn retire_edge(sequence: u64, timestamp: i64, edge: &str, src: &str, dst: &str) -> LogEvent {
    op(
        sequence,
        timestamp,
        Op::RetireEdge {
            edge: edge.into(),
            src: src.into(),
            dst: dst.into(),
        },
    )
}

fn acquire(
    sequence: u64,
    timestamp: i64,
    node: &str,
    holder: &str,
    expires_at: i64,
    claim: &str,
) -> LogEvent {
    op(
        sequence,
        timestamp,
        Op::AcquireClaim {
            node: node.into(),
            holder: holder.into(),
            expires_at,
            claim: claim.into(),
        },
    )
}

fn retire_claim(sequence: u64, timestamp: i64, claim: &str) -> LogEvent {
    op(
        sequence,
        timestamp,
        Op::RetireClaim {
            claim: claim.into(),
        },
    )
}

fn transfer(
    sequence: u64,
    timestamp: i64,
    old: &str,
    holder: &str,
    expires_at: i64,
    new: &str,
) -> LogEvent {
    op(
        sequence,
        timestamp,
        Op::TransferClaim {
            old: old.into(),
            holder: holder.into(),
            expires_at,
            new: new.into(),
        },
    )
}

fn happy_prefix() -> Vec<LogEvent> {
    vec![
        genesis(0),
        add_kind(2, 1, "person"),
        add_kind(3, 2, "link"),
        label_node(4, 3, "n1", "person", Some("ann")),
        label_node(5, 4, "n2", "person", None),
        link_edge(6, 5, "e1", "n1", "n2", "link"),
        acquire(7, 6, "n1", "ann", 50, "c1"),
    ]
}

fn all_ops_log() -> Vec<LogEvent> {
    let mut log = happy_prefix();
    log.extend([
        transfer(8, 7, "c1", "bob", 80, "c2"),
        retire_claim(9, 8, "c2"),
        retire_edge(10, 9, "e1", "n1", "n2"),
        retire_node(11, 10, "n2"),
        retire_kind(12, 11, "link"),
        label_node(13, 11, "n3", "person", Some("cy")),
    ]);
    log
}

fn lean_sources() -> [&'static str; 12] {
    [
        "EventLog.lean",
        "Index.lean",
        "Segments.lean",
        "Snapshot.lean",
        "Reader.lean",
        "FlygraphCore.lean",
        "GraphBridge.lean",
        "revised/R1Rules.lean",
        "revised/R2Facts.lean",
        "revised/R3Codec.lean",
        "revised/R4Replay.lean",
        "revised/R8Trace.lean",
    ]
}

fn lean_file_name(name: &str) -> &str {
    Path::new(name)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or(name)
}

fn copy_lean_sources(dir: &Path, lean_dir: &Path) {
    for name in lean_sources() {
        let src = fs::read_to_string(lean_dir.join(name)).unwrap_or_else(|e| panic!("{e:?}"));
        fs::write(dir.join(lean_file_name(name)), src).unwrap_or_else(|e| panic!("{e:?}"));
    }
}

fn compile_one(dir: &Path, name: &str, olean: bool, cfile: bool) {
    let file = lean_file_name(name);
    let stem = file.trim_end_matches(".lean");
    let mut cmd = Command::new("lean");
    if file != "EventLog.lean" && file != "FlygraphCore.lean" {
        cmd.env("LEAN_PATH", dir);
    }
    cmd.arg("--root").arg(dir);
    if olean {
        cmd.arg("-o").arg(dir.join(format!("{stem}.olean")));
    }
    if cfile {
        cmd.arg("-c").arg(dir.join(format!("{stem}.c")));
    }
    cmd.arg(dir.join(file));
    let output = cmd.output().unwrap_or_else(|e| panic!("{e:?}"));
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

fn lean_version() -> String {
    let output = Command::new("lean")
        .arg("--version")
        .output()
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8_lossy(&output.stdout).trim().to_string()
}

fn stamp_path(dir: &Path) -> PathBuf {
    dir.join("lean-version.txt")
}

fn write_lean_stamp(dir: &Path) {
    fs::write(stamp_path(dir), lean_version()).unwrap_or_else(|e| panic!("{e:?}"));
}

fn sources_match_cache(dir: &Path, lean_dir: &Path) -> bool {
    lean_sources().iter().all(|name| {
        let current = fs::read(lean_dir.join(name)).ok();
        let cached = fs::read(dir.join(lean_file_name(name))).ok();
        current.is_some() && current == cached
    })
}

fn invalidate_lean_cache(dir: &Path) {
    let _ = fs::remove_file(dir.join("r8-trace"));
    let _ = fs::remove_file(stamp_path(dir));
}

fn begin_lean_rebuild(dir: &Path, lean_dir: &Path) {
    invalidate_lean_cache(dir);
    copy_lean_sources(dir, lean_dir);
}

fn compile_lean_trace(dir: &Path, lean_dir: &Path) -> PathBuf {
    begin_lean_rebuild(dir, lean_dir);
    for name in lean_sources() {
        compile_one(dir, name, true, true);
    }
    let bin = dir.join("r8-trace");
    let linked = Command::new("leanc")
        .arg("-O2")
        .arg("-o")
        .arg(&bin)
        .arg(dir.join("EventLog.c"))
        .arg(dir.join("Index.c"))
        .arg(dir.join("Segments.c"))
        .arg(dir.join("Snapshot.c"))
        .arg(dir.join("Reader.c"))
        .arg(dir.join("FlygraphCore.c"))
        .arg(dir.join("GraphBridge.c"))
        .arg(dir.join("R1Rules.c"))
        .arg(dir.join("R2Facts.c"))
        .arg(dir.join("R3Codec.c"))
        .arg(dir.join("R4Replay.c"))
        .arg(dir.join("R8Trace.c"))
        .output()
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(
        linked.status.success(),
        "{}",
        String::from_utf8_lossy(&linked.stderr)
    );
    write_lean_stamp(dir);
    bin
}

fn lean_bin_fresh(dir: &Path, bin: &Path, lean_dir: &Path) -> bool {
    let Ok(bin_meta) = fs::metadata(bin) else {
        return false;
    };
    if bin_meta.len() == 0 {
        return false;
    }
    let Ok(stamp) = fs::read_to_string(stamp_path(dir)) else {
        return false;
    };
    stamp == lean_version() && sources_match_cache(dir, lean_dir)
}

fn lean_trace_bin() -> &'static PathBuf {
    static BIN: OnceLock<PathBuf> = OnceLock::new();
    BIN.get_or_init(|| {
        let dir = std::env::temp_dir().join("flygraph-revised-lean-trace");
        fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        let lean_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean");
        let lock = fs::OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(dir.join("build.lock"))
            .unwrap_or_else(|e| panic!("{e:?}"));
        lock.lock().unwrap_or_else(|e| panic!("{e:?}"));
        let bin = dir.join("r8-trace");
        let built = if lean_bin_fresh(&dir, &bin, &lean_dir) {
            bin
        } else {
            compile_lean_trace(&dir, &lean_dir)
        };
        lock.unlock().unwrap_or_else(|e| panic!("{e:?}"));
        built
    })
}

fn lean_input(logs: &[Vec<LogEvent>]) -> String {
    let mut out = format!("{}\n", logs.len());
    for log in logs {
        out.push_str(&format!("{}\n", log.len()));
        for event in log {
            out.push_str(&format!(
                "{} {} {}\n",
                event.sequence,
                event.timestamp,
                hex_payload(&event.payload)
            ));
        }
    }
    out
}

fn run_lean_raw(input: &str) -> std::process::Output {
    let mut child = Command::new(lean_trace_bin())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("{e:?}"));
    {
        let mut stdin = child.stdin.take().unwrap_or_else(|| panic!("stdin"));
        stdin
            .write_all(input.as_bytes())
            .unwrap_or_else(|e| panic!("{e:?}"));
    }
    child.wait_with_output().unwrap_or_else(|e| panic!("{e:?}"))
}

fn run_lean(logs: &[Vec<LogEvent>]) -> Vec<String> {
    let output = run_lean_raw(&lean_input(logs));
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .map(str::to_string)
        .collect()
}

fn oracle_lines(logs: &[Vec<LogEvent>]) -> Vec<String> {
    let mut lines = Vec::new();
    for log in logs {
        lines.extend(oracle::render_outcome(&replay(log)));
    }
    lines
}

fn assert_match(logs: &[Vec<LogEvent>]) {
    let lean_lines = run_lean(logs);
    let oracle_out = oracle_lines(logs);
    assert_eq!(lean_lines, oracle_out);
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
    assert_eq!(transfer_rows[0].claim, "c1");
    assert_eq!(transfer_rows[0].status, ClaimStatus::Retired);
    assert_eq!(transfer_rows[1].claim, "c2");
    assert_eq!(transfer_rows[1].status, ClaimStatus::Leased);
}

#[test]
fn oracle_trace_expiry_and_retirements() {
    let logs = vec![
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            label_node(3, 2, "n1", "person", None),
            acquire(4, 3, "n1", "ann", 10, "c1"),
            acquire(5, 10, "n1", "bob", 20, "c2"),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            label_node(3, 2, "n1", "person", None),
            acquire(4, 3, "n1", "ann", 10, "c1"),
            retire_claim(5, 4, "c1"),
            acquire(6, 5, "n1", "bob", 20, "c2"),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            add_kind(3, 2, "link"),
            label_node(4, 3, "n1", "person", None),
            label_node(5, 4, "n2", "person", None),
            link_edge(6, 5, "e1", "n1", "n2", "link"),
            retire_edge(7, 6, "e1", "n1", "n2"),
            retire_node(8, 7, "n1"),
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
        vec![raw(1, 0, vec![0x1a])],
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
        vec![
            genesis(0),
            raw(2, 1, {
                let mut payload = vec![0x11];
                payload.extend_from_slice(&9u32.to_le_bytes());
                payload.extend_from_slice(b"flygraph:");
                payload
            }),
        ],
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
            label_node(3, 2, "n1", "other", None),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            label_node(3, 2, "n1", "person", None),
            retire_node(4, 3, "n1"),
            label_node(5, 4, "n1", "person", None),
        ],
        vec![genesis(0), retire_node(2, 1, "n1")],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            add_kind(3, 2, "link"),
            label_node(4, 3, "n1", "person", None),
            link_edge(5, 4, "e1", "n1", "n2", "link"),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            add_kind(3, 2, "link"),
            label_node(4, 3, "n1", "person", None),
            label_node(5, 4, "n2", "person", None),
            link_edge(6, 5, "e1", "n1", "n2", "link"),
            link_edge(7, 6, "e1", "n2", "n1", "link"),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            acquire(3, 2, "n1", "ann", 10, "c1"),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            label_node(3, 2, "n1", "person", None),
            acquire(4, 3, "n1", "ann", 3, "c1"),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            label_node(3, 2, "n1", "person", None),
            acquire(4, 3, "n1", "ann", 10, "c1"),
            acquire(5, 4, "n1", "bob", 20, "c2"),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            label_node(3, 2, "n1", "person", None),
            retire_claim(4, 3, "c1"),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            label_node(3, 2, "n1", "person", None),
            acquire(4, 3, "n1", "ann", 10, "c1"),
            retire_claim(5, 4, "c1"),
            retire_claim(6, 5, "c1"),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            label_node(3, 2, "n1", "person", None),
            acquire(4, 3, "n1", "ann", 10, "c1"),
            transfer(5, 10, "c1", "bob", 20, "c2"),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            label_node(3, 2, "n1", "person", None),
            acquire(4, 3, "n1", "ann", 10, "c1"),
            retire_node(5, 4, "n1"),
            transfer(6, 5, "c1", "bob", 20, "c2"),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            label_node(3, 2, "n1", "person", None),
            acquire(4, 3, "n1", "ann", 50, "c1"),
            acquire(5, 4, "n1", "bob", 60, "c1"),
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
fn oracle_trace_equal_times_and_label_unknown_node() {
    let logs = vec![
        vec![genesis(5), add_kind(2, 5, "person")],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            label_node(3, 2, "fresh", "person", Some("v")),
        ],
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
}

#[test]
fn oracle_trace_empty_and_missing_label_values() {
    let logs = vec![
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            label_node(3, 2, "n1", "person", None),
        ],
        vec![
            genesis(0),
            add_kind(2, 1, "person"),
            label_node(3, 2, "n1", "person", Some("")),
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

#[test]
fn oracle_trace_batch_matches_lean() {
    let logs = vec![
        Vec::new(),
        vec![genesis(0)],
        all_ops_log(),
        vec![genesis(0), raw(2, 1, vec![0x1a])],
        vec![add_kind(1, 0, "person")],
    ];
    let lean_lines = run_lean(&logs);
    let oracle_out = oracle_lines(&logs);
    assert_eq!(lean_lines, oracle_out);
}
