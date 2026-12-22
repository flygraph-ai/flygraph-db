#![forbid(unsafe_code)]
#[allow(clippy::cognitive_complexity)]
mod oracle;
#[path = "tempdir/mod.rs"]
mod tempdir;

use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::OnceLock;

use flygraph_db::{EventId, EventLog, EventLogReader, LogError, Snapshot};
use oracle::{Event, Input, LogState, step_append_batch};
use proptest::prelude::*;

struct XorShift64 {
    state: u64,
}

impl XorShift64 {
    fn new(seed: u64) -> Self {
        Self {
            state: if seed == 0 {
                0x9E37_79B9_7F4A_7C15
            } else {
                seed
            },
        }
    }

    fn next(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.state = x;
        x
    }
}

fn hex_encode(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".into();
    }
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::new();
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn lean_bin() -> &'static PathBuf {
    static BIN: OnceLock<PathBuf> = OnceLock::new();
    BIN.get_or_init(|| {
        let dir = std::env::temp_dir().join("flygraph-db-lean-trace");
        let _ = std::fs::create_dir_all(&dir);
        let c_file = dir.join("trace.c");
        let bin = dir.join("trace");
        let lean_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/lean");
        for name in [
            "EventLog.lean",
            "Index.lean",
            "Segments.lean",
            "Snapshot.lean",
            "Reader.lean",
            "Trace.lean",
        ] {
            let src =
                std::fs::read_to_string(lean_dir.join(name)).unwrap_or_else(|e| panic!("{e:?}"));
            std::fs::write(dir.join(name), src).unwrap_or_else(|e| panic!("{e:?}"));
        }
        let event_c = dir.join("EventLog.c");
        let index_c = dir.join("Index.c");
        let event = Command::new("lean")
            .arg("--root")
            .arg(&dir)
            .arg("-o")
            .arg(dir.join("EventLog.olean"))
            .arg("-c")
            .arg(&event_c)
            .arg(dir.join("EventLog.lean"))
            .output()
            .unwrap_or_else(|e| panic!("{e:?}"));
        assert!(
            event.status.success(),
            "{}",
            String::from_utf8_lossy(&event.stderr)
        );
        let index = Command::new("lean")
            .env("LEAN_PATH", &dir)
            .arg("--root")
            .arg(&dir)
            .arg("-o")
            .arg(dir.join("Index.olean"))
            .arg("-c")
            .arg(&index_c)
            .arg(dir.join("Index.lean"))
            .output()
            .unwrap_or_else(|e| panic!("{e:?}"));
        assert!(
            index.status.success(),
            "{}",
            String::from_utf8_lossy(&index.stderr)
        );
        let segments_c = dir.join("Segments.c");
        let segments = Command::new("lean")
            .env("LEAN_PATH", &dir)
            .arg("--root")
            .arg(&dir)
            .arg("-o")
            .arg(dir.join("Segments.olean"))
            .arg("-c")
            .arg(&segments_c)
            .arg(dir.join("Segments.lean"))
            .output()
            .unwrap_or_else(|e| panic!("{e:?}"));
        assert!(
            segments.status.success(),
            "{}",
            String::from_utf8_lossy(&segments.stderr)
        );
        let snapshot_c = dir.join("Snapshot.c");
        let snapshot = Command::new("lean")
            .env("LEAN_PATH", &dir)
            .arg("--root")
            .arg(&dir)
            .arg("-o")
            .arg(dir.join("Snapshot.olean"))
            .arg("-c")
            .arg(&snapshot_c)
            .arg(dir.join("Snapshot.lean"))
            .output()
            .unwrap_or_else(|e| panic!("{e:?}"));
        assert!(
            snapshot.status.success(),
            "{}",
            String::from_utf8_lossy(&snapshot.stderr)
        );
        let reader_c = dir.join("Reader.c");
        let reader = Command::new("lean")
            .env("LEAN_PATH", &dir)
            .arg("--root")
            .arg(&dir)
            .arg("-o")
            .arg(dir.join("Reader.olean"))
            .arg("-c")
            .arg(&reader_c)
            .arg(dir.join("Reader.lean"))
            .output()
            .unwrap_or_else(|e| panic!("{e:?}"));
        assert!(
            reader.status.success(),
            "{}",
            String::from_utf8_lossy(&reader.stderr)
        );
        let compiled = Command::new("lean")
            .env("LEAN_PATH", &dir)
            .arg("--root")
            .arg(&dir)
            .arg("-c")
            .arg(&c_file)
            .arg(dir.join("Trace.lean"))
            .output()
            .unwrap_or_else(|e| panic!("{e:?}"));
        assert!(
            compiled.status.success(),
            "{}",
            String::from_utf8_lossy(&compiled.stderr)
        );
        let linked = Command::new("leanc")
            .arg("-O2")
            .arg("-o")
            .arg(&bin)
            .arg(&event_c)
            .arg(&index_c)
            .arg(&segments_c)
            .arg(&snapshot_c)
            .arg(&reader_c)
            .arg(&c_file)
            .output()
            .unwrap_or_else(|e| panic!("{e:?}"));
        assert!(
            linked.status.success(),
            "{}",
            String::from_utf8_lossy(&linked.stderr)
        );
        bin
    })
}

fn run_lean(input: &str) -> Vec<String> {
    let mut child = Command::new(lean_bin())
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
    let output = child.wait_with_output().unwrap_or_else(|e| panic!("{e:?}"));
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

fn oracle_error(err: oracle::LogError) -> &'static str {
    match err {
        oracle::LogError::EmptyBatch => "error EmptyBatch",
        oracle::LogError::ClockRewind => "error ClockRewind",
        oracle::LogError::FrameTooLarge => "error FrameTooLarge",
        oracle::LogError::SeqGap => "error SeqGap",
        oracle::LogError::CorruptHeader => "error CorruptHeader",
        oracle::LogError::BadVersion => "error BadVersion",
        oracle::LogError::CorruptBody => "error CorruptBody",
    }
}

fn snapshot_error(err: oracle::SnapshotError) -> String {
    match err {
        oracle::SnapshotError::CorruptSnapshot => "error CorruptSnapshot".into(),
        oracle::SnapshotError::Log(inner) => oracle_error(inner).into(),
    }
}

fn rust_error(err: LogError) -> String {
    match err {
        LogError::EmptyBatch => "error EmptyBatch".into(),
        LogError::ClockRewind => "error ClockRewind".into(),
        LogError::FrameTooLarge => "error FrameTooLarge".into(),
        LogError::SeqGap => "error SeqGap".into(),
        LogError::CorruptHeader => "error CorruptHeader".into(),
        LogError::BadVersion => "error BadVersion".into(),
        LogError::CorruptBody => "error CorruptBody".into(),
        LogError::CorruptSnapshot => "error CorruptSnapshot".into(),
        LogError::ReopenRequired => "error ReopenRequired".into(),
        other => format!("error {other:?}"),
    }
}

fn render_oracle_state(state: &LogState) -> Vec<String> {
    let events = state.events();
    let ts = match state.last_timestamp() {
        Some(t) => t.to_string(),
        None => "none".into(),
    };
    let mut lines = vec![format!("head {} {} {}", state.last_seq(), ts, events.len())];
    for e in events {
        lines.push(format!(
            "event {} {} {}",
            e.seq,
            e.timestamp,
            hex_encode(&e.payload)
        ));
    }
    lines
}

fn render_log_state(log: &EventLog) -> Vec<String> {
    let events = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    let ts = match log.last_timestamp() {
        Some(t) => t.to_string(),
        None => "none".into(),
    };
    let mut lines = vec![format!("head {} {} {}", log.last_seq(), ts, events.len())];
    for e in events {
        lines.push(format!(
            "event {} {} {}",
            e.id.0,
            e.timestamp,
            hex_encode(&e.payload)
        ));
    }
    lines
}

#[derive(Clone, Debug)]
enum Op {
    Append { ts: i64, payload: Vec<u8> },
    Batch { inputs: Vec<(i64, Vec<u8>)> },
    ReadAfter { after: u64, limit: usize },
    IterAll,
}

fn op_line(op: &Op) -> String {
    match op {
        Op::Append { ts, payload } => format!("A {ts} {}", hex_encode(payload)),
        Op::Batch { inputs } => {
            let mut line = format!("B {}", inputs.len());
            for (ts, payload) in inputs {
                line.push_str(&format!(" {ts} {}", hex_encode(payload)));
            }
            line
        }
        Op::ReadAfter { after, limit } => format!("R {after} {limit}"),
        Op::IterAll => "I".into(),
    }
}

fn apply_oracle(state: &mut LogState, op: &Op) -> Vec<String> {
    match op {
        Op::Append { ts, payload } => {
            let inputs = [Input {
                timestamp: *ts,
                payload: payload.clone(),
            }];
            match step_append_batch(state, &inputs) {
                Ok(next) => {
                    *state = next;
                    vec![format!("ok {}", state.last_seq())]
                }
                Err(err) => vec![oracle_error(err).into()],
            }
        }
        Op::Batch { inputs } => {
            let mapped: Vec<Input> = inputs
                .iter()
                .map(|(ts, payload)| Input {
                    timestamp: *ts,
                    payload: payload.clone(),
                })
                .collect();
            match step_append_batch(state, &mapped) {
                Ok(next) => {
                    let start = state.events().len();
                    *state = next;
                    state
                        .events()
                        .into_iter()
                        .skip(start)
                        .map(|e| format!("ok {}", e.seq))
                        .collect()
                }
                Err(err) => vec![oracle_error(err).into()],
            }
        }
        Op::ReadAfter { after, limit } => {
            let bytes = oracle::encode_segment(state);
            oracle::stream_read_after(&bytes, *after, *limit)
                .unwrap_or_else(|e| panic!("{e:?}"))
                .into_iter()
                .map(|e| format!("event {} {} {}", e.seq, e.timestamp, hex_encode(&e.payload)))
                .collect()
        }
        Op::IterAll => {
            let bytes = oracle::encode_segment(state);
            oracle::stream_scan(&bytes)
                .unwrap_or_else(|e| panic!("{e:?}"))
                .0
                .events()
                .into_iter()
                .map(|e| format!("event {} {} {}", e.seq, e.timestamp, hex_encode(&e.payload)))
                .collect()
        }
    }
}

fn apply_log(log: &mut EventLog, op: &Op) -> Vec<String> {
    match op {
        Op::Append { ts, payload } => match log.append(*ts, payload) {
            Ok(rec) => vec![format!("ok {}", rec.id.0)],
            Err(err) => vec![rust_error(err)],
        },
        Op::Batch { inputs } => {
            let refs: Vec<(i64, &[u8])> =
                inputs.iter().map(|(ts, p)| (*ts, p.as_slice())).collect();
            match log.append_batch(&refs) {
                Ok(recs) => recs.into_iter().map(|r| format!("ok {}", r.id.0)).collect(),
                Err(err) => vec![rust_error(err)],
            }
        }
        Op::ReadAfter { after, limit } => log
            .read_after(*after, *limit)
            .unwrap_or_else(|e| panic!("{e:?}"))
            .into_iter()
            .map(|e| {
                format!(
                    "event {} {} {}",
                    e.id.0,
                    e.timestamp,
                    hex_encode(&e.payload)
                )
            })
            .collect(),
        Op::IterAll => log
            .iter_all()
            .unwrap_or_else(|e| panic!("{e:?}"))
            .into_iter()
            .map(|e| {
                format!(
                    "event {} {} {}",
                    e.id.0,
                    e.timestamp,
                    hex_encode(&e.payload)
                )
            })
            .collect(),
    }
}

fn run_oracle(ops: &[Op]) -> Vec<String> {
    let mut state = LogState::empty();
    let mut lines = render_oracle_state(&state);
    for op in ops {
        lines.extend(apply_oracle(&mut state, op));
        lines.extend(render_oracle_state(&state));
    }
    lines.push("end".into());
    lines
}

fn run_log(ops: &[Op]) -> Vec<String> {
    let mut log = EventLog::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
    let mut lines = render_log_state(&log);
    for op in ops {
        lines.extend(apply_log(&mut log, op));
        lines.extend(render_log_state(&log));
    }
    lines.push("end".into());
    lines
}

fn lean_input(ops: &[Op]) -> String {
    let mut out = String::from("1\n");
    out.push_str(&format!("{}\n", ops.len()));
    for op in ops {
        out.push_str(&op_line(op));
        out.push('\n');
    }
    out
}

fn gen_ops(rng: &mut XorShift64, n: usize) -> Vec<Op> {
    let mut ops = Vec::new();
    let mut clock = 0i64;
    for _ in 0..n {
        match rng.next() % 6 {
            0 | 1 => {
                clock += (rng.next() % 3) as i64;
                let len = (rng.next() % 8) as usize;
                let mut payload = vec![0u8; len];
                for b in &mut payload {
                    *b = rng.next() as u8;
                }
                ops.push(Op::Append { ts: clock, payload });
            }
            2 => {
                let count = (rng.next() % 3) as usize;
                let mut inputs = Vec::new();
                for _ in 0..count {
                    clock += (rng.next() % 2) as i64;
                    inputs.push((clock, vec![rng.next() as u8]));
                }
                ops.push(Op::Batch { inputs });
            }
            3 => ops.push(Op::ReadAfter {
                after: rng.next() % 8,
                limit: (rng.next() % 8) as usize,
            }),
            4 => ops.push(Op::IterAll),
            _ => {
                ops.push(Op::Append {
                    ts: clock.saturating_sub(1),
                    payload: vec![1],
                });
            }
        }
    }
    ops
}

#[test]
fn crc32c_test_vector() {
    assert_eq!(oracle::crc32c(b"123456789"), 0xE306_9283);
}

fn assert_max_index(max_bytes: &[u8], max_state: &LogState) {
    let scanned = oracle::stream_scan(max_bytes).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(scanned.0, *max_state);
    let idx = oracle::build_index(max_bytes).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(idx.entries.len(), 1);
    assert_eq!(idx.tail.valid_bytes, max_bytes.len());
    let indexed =
        oracle::indexed_read_after(max_bytes, &idx, 0, 8).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(indexed, oracle::read_after(max_state, 0, 8));
}

#[test]
fn oracle_decode_roundtrip_and_max_bounds() {
    let mut state = LogState::empty();
    state = step_append_batch(
        &state,
        &[Input {
            timestamp: 1,
            payload: b"a".to_vec(),
        }],
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    let bytes = oracle::encode_segment(&state);
    let decoded = oracle::decode_segment(&bytes).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(decoded, state);

    let max_state = LogState {
        first_seq: u64::MAX,
        batches: vec![vec![Event {
            seq: u64::MAX,
            timestamp: 1,
            payload: b"max".to_vec(),
        }]],
    };
    let max_bytes = oracle::encode_segment(&max_state);
    let reopened = oracle::decode_segment(&max_bytes).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(reopened, max_state);
    assert_max_index(&max_bytes, &max_state);
    let (repaired, valid_len) =
        oracle::repair_segment(&max_bytes).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(repaired, max_state);
    assert_eq!(valid_len, max_bytes.len());

    let mut wrap = oracle::encode_header(u64::MAX);
    wrap.extend_from_slice(&oracle::encode_frame(&[
        Event {
            seq: u64::MAX,
            timestamp: 1,
            payload: b"a".to_vec(),
        },
        Event {
            seq: 0,
            timestamp: 2,
            payload: b"b".to_vec(),
        },
    ]));
    let err = oracle::decode_segment(&wrap);
    assert!(matches!(err, Err(oracle::LogError::SeqGap)));
}

#[test]
fn three_way_deterministic_parity() {
    let mut rng = XorShift64::new(0xC0FF_EE00_D15E_A5E5);
    for _ in 0..12 {
        let ops = gen_ops(&mut rng, 8);
        let oracle_lines = run_oracle(&ops);
        let log_lines = run_log(&ops);
        let lean_lines = run_lean(&lean_input(&ops));
        assert_eq!(oracle_lines, log_lines);
        assert_eq!(oracle_lines, lean_lines);
    }
}

fn apply_disk(ops: &[Op]) -> Vec<String> {
    let dir = tempdir::temp_dir("disk");
    {
        let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        for op in ops {
            let _ = apply_log(&mut log, op);
        }
    }
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let lines = render_log_state(&log);
    let _ = std::fs::remove_dir_all(&dir);
    lines
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]
    #[test]
    fn three_way_proptest_parity(seed in 1u64..10_000) {
        let mut rng = XorShift64::new(seed);
        let ops = gen_ops(&mut rng, 6);
        let oracle_lines = run_oracle(&ops);
        let log_lines = run_log(&ops);
        prop_assert_eq!(oracle_lines, log_lines);
    }

    #[test]
    fn disk_reopen_matches_memory(seed in 1u64..10_000) {
        let mut rng = XorShift64::new(seed);
        let ops = gen_ops(&mut rng, 5);
        let mut memory = EventLog::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
        for op in &ops {
            let _ = apply_log(&mut memory, op);
        }
        let disk = apply_disk(&ops);
        prop_assert_eq!(render_log_state(&memory), disk);
    }
}

#[test]
fn disk_truncate_requires_explicit_repair() {
    let dir = tempdir::temp_dir("trunc");
    {
        let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
        log.append(2, b"b").unwrap_or_else(|e| panic!("{e:?}"));
    }
    let path = dir.join("log").join("00000000000000000001.fglog");
    let bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("{e:?}"));
    let torn = &bytes[..bytes.len() - 1];
    std::fs::write(&path, torn).unwrap_or_else(|e| panic!("{e:?}"));
    let err = EventLog::open_existing(&dir);
    assert!(matches!(err, Err(LogError::CorruptBody)));
    let unchanged = std::fs::read(&path).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(unchanged, torn);
    let report = EventLog::repair(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(report.discarded_bytes > 0);
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let events = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(events.len(), 1);
    assert_eq!(events[0].payload, b"a");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn indexed_scan_matches_c1_and_fails_on_corruption() {
    let mut state = LogState::empty();
    state = step_append_batch(
        &state,
        &[Input {
            timestamp: 1,
            payload: b"a".to_vec(),
        }],
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    state = step_append_batch(
        &state,
        &[Input {
            timestamp: 2,
            payload: b"b".to_vec(),
        }],
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    let bytes = oracle::encode_segment(&state);
    let (scanned, idx) = oracle::stream_scan(&bytes).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(scanned, state);
    assert_eq!(idx.entries.len(), 2);
    assert_eq!(
        oracle::indexed_read_after(&bytes, &idx, 0, 8).unwrap_or_else(|e| panic!("{e:?}")),
        oracle::read_after(&state, 0, 8)
    );
    assert_eq!(
        oracle::indexed_read_after(&bytes, &idx, 1, 8).unwrap_or_else(|e| panic!("{e:?}")),
        oracle::read_after(&state, 1, 8)
    );
    let appended = oracle::append_index(
        &idx,
        &[Event {
            seq: 3,
            timestamp: 3,
            payload: b"c".to_vec(),
        }],
    );
    assert_eq!(appended.entries.len(), 3);
    let mut bad = bytes.clone();
    let last = bad.len() - 1;
    bad[last] ^= 1;
    let err = oracle::stream_scan(&bad);
    assert!(matches!(err, Err(oracle::LogError::CorruptBody)));
    let read_err = oracle::indexed_read_after(&bad, &idx, 0, 8);
    assert!(matches!(read_err, Err(oracle::LogError::CorruptBody)));
}

#[test]
fn append_index_max_matches_build_index() {
    let empty = LogState {
        first_seq: u64::MAX,
        batches: Vec::new(),
    };
    let empty_bytes = oracle::encode_segment(&empty);
    let idx0 = oracle::build_index(&empty_bytes).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(idx0.tail.next_seq, Some(u64::MAX));
    let events = vec![Event {
        seq: u64::MAX,
        timestamp: 1,
        payload: b"max".to_vec(),
    }];
    let idx1 = oracle::append_index(&idx0, &events);
    let state = LogState {
        first_seq: u64::MAX,
        batches: vec![events],
    };
    let bytes = oracle::encode_segment(&state);
    let rebuilt = oracle::build_index(&bytes).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(idx1, rebuilt);
    assert_eq!(idx1.tail.next_seq, None);
    assert_eq!(idx1.entries[0].last_seq, u64::MAX);
}

#[test]
fn indexed_read_seeks_and_stops_at_limit() {
    let mut state = LogState::empty();
    for (ts, payload) in [(1, b"a".as_slice()), (2, b"b"), (3, b"c")] {
        state = step_append_batch(
            &state,
            &[Input {
                timestamp: ts,
                payload: payload.to_vec(),
            }],
        )
        .unwrap_or_else(|e| panic!("{e:?}"));
    }
    let bytes = oracle::encode_segment(&state);
    let idx = oracle::build_index(&bytes).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(idx.entries.len(), 3);
    assert_eq!(
        oracle::indexed_events(&bytes, &idx, 1).unwrap_or_else(|e| panic!("{e:?}")),
        oracle::read_after(&state, 1, 8)
    );
    assert_eq!(
        oracle::indexed_read_after(&bytes, &idx, 1, 8).unwrap_or_else(|e| panic!("{e:?}")),
        oracle::read_after(&state, 1, 8)
    );
    assert_eq!(
        oracle::indexed_read_after(&bytes, &idx, 0, 1).unwrap_or_else(|e| panic!("{e:?}")),
        oracle::read_after(&state, 0, 1)
    );
    let mut skip_first = bytes.clone();
    skip_first[idx.entries[0].offset] ^= 1;
    assert_eq!(
        oracle::indexed_read_after(&skip_first, &idx, 1, 8).unwrap_or_else(|e| panic!("{e:?}")),
        oracle::read_after(&state, 1, 8)
    );
    let mut skip_last = bytes.clone();
    skip_last[idx.entries[2].offset] ^= 1;
    assert_eq!(
        oracle::indexed_read_after(&skip_last, &idx, 0, 1).unwrap_or_else(|e| panic!("{e:?}")),
        oracle::read_after(&state, 0, 1)
    );
    let visited = oracle::indexed_read_after(&skip_last, &idx, 0, 8);
    assert!(matches!(visited, Err(oracle::LogError::CorruptBody)));
}

fn frame_starts(bytes: &[u8]) -> Vec<usize> {
    let mut starts = Vec::new();
    let mut off = 32usize;
    while off + 8 <= bytes.len() {
        let len = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap_or([0; 4])) as usize;
        starts.push(off);
        off += 8 + len;
    }
    starts
}

fn write_three(dir: &std::path::Path) {
    let mut log = EventLog::open(dir).unwrap_or_else(|e| panic!("{e:?}"));
    log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
    log.append(2, b"b").unwrap_or_else(|e| panic!("{e:?}"));
    log.append(3, b"c").unwrap_or_else(|e| panic!("{e:?}"));
}

fn max_header() -> [u8; 32] {
    let mut hdr = [0u8; 32];
    hdr[..8].copy_from_slice(b"FLYG_LOG");
    hdr[8..12].copy_from_slice(&1u32.to_le_bytes());
    hdr[16..24].copy_from_slice(&u64::MAX.to_le_bytes());
    let crc = oracle::crc32c(&hdr[..28]);
    hdr[28..32].copy_from_slice(&crc.to_le_bytes());
    hdr
}

#[test]
fn disk_read_after_seeks_and_stops_at_limit() {
    let dir = tempdir::temp_dir("seek");
    write_three(&dir);
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let skipped = log.read_after(1, 8).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(skipped.len(), 2);
    assert_eq!(skipped[0].payload, b"b");
    let limited = log.read_after(0, 1).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(limited.len(), 1);
    assert_eq!(limited[0].payload, b"a");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn disk_post_open_corruption_skips_unvisited_frames() {
    let dir = tempdir::temp_dir("corrupt");
    write_three(&dir);
    let path = dir.join("log").join("00000000000000000001.fglog");
    let bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("{e:?}"));
    let starts = frame_starts(&bytes);
    assert_eq!(starts.len(), 3);
    let mut skip_first = bytes.clone();
    skip_first[starts[0]] ^= 1;
    std::fs::write(&path, &skip_first).unwrap_or_else(|e| panic!("{e:?}"));
    let opened = EventLog::open_existing(&dir);
    assert!(matches!(opened, Err(LogError::CorruptBody)));
    std::fs::write(&path, &bytes).unwrap_or_else(|e| panic!("{e:?}"));
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    std::fs::write(&path, &skip_first).unwrap_or_else(|e| panic!("{e:?}"));
    let skipped = log.read_after(1, 8).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(skipped[0].payload, b"b");
    let visited = log.read_after(0, 8);
    assert!(matches!(visited, Err(LogError::CorruptBody)));
    drop(log);
    std::fs::write(&path, &bytes).unwrap_or_else(|e| panic!("{e:?}"));
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let mut skip_last = bytes.clone();
    skip_last[starts[2]] ^= 1;
    std::fs::write(&path, &skip_last).unwrap_or_else(|e| panic!("{e:?}"));
    let limited = log.read_after(0, 1).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(limited[0].payload, b"a");
    let visited = log.iter_all();
    assert!(matches!(visited, Err(LogError::CorruptBody)));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn memory_and_disk_max_seq_indexed_reads() {
    let mut memory = EventLog::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
    let _ = memory.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
    let rows = memory.read_after(0, 8).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(rows.len(), 1);
    let dir = tempdir::temp_dir("max");
    std::fs::create_dir_all(dir.join("log")).unwrap_or_else(|e| panic!("{e:?}"));
    std::fs::write(
        dir.join("log").join("00000000000000000001.fglog"),
        max_header(),
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    let err = EventLog::open_existing(&dir);
    assert!(matches!(err, Err(LogError::CorruptHeader)));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn segmented_oracle_rotate_and_read() {
    let mut log = oracle::empty_segmented_log(oracle::DEFAULT_MAX_SEGMENT_BYTES);
    log.max_segment_bytes = 40;
    log = oracle::append_segments(
        &log,
        &[Input {
            timestamp: 1,
            payload: b"a".to_vec(),
        }],
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    log = oracle::append_segments(
        &log,
        &[Input {
            timestamp: 2,
            payload: b"b".to_vec(),
        }],
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    let files = oracle::segment_files(&log);
    let decoded = oracle::decode_segments(&files).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(decoded.events().len(), 2);
    let opened = oracle::open_segments(&files).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(oracle::find_segment(&opened, 1), 1);
    let rows = oracle::read_after_segments(&files, 0, 8).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(rows.len(), 2);
    let _ = oracle::segmented_read_after(&opened, 0, 8).unwrap_or_else(|e| panic!("{e:?}"));
    let _ = oracle::segment_file_name(1);
    let repaired = oracle::repair_segments(&files).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(repaired.0.len(), 2);
    let flat = oracle::decode_segments(&files).unwrap_or_else(|e| panic!("{e:?}"));
    let rotated = oracle::rotate(&log, &flat).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(rotated.closed.len(), 2);
}

fn render_segmented(log: &oracle::SegmentedLog) -> Vec<String> {
    match oracle::decode_segments(&oracle::segment_files(log)) {
        Err(err) => vec![oracle_error(err).to_string()],
        Ok(state) => {
            let events = state.events();
            let ts = match state.last_timestamp() {
                Some(t) => t.to_string(),
                None => "none".into(),
            };
            let mut lines = vec![format!("head {} {} {}", state.last_seq(), ts, events.len())];
            for e in events {
                lines.push(format!(
                    "event {} {} {}",
                    e.seq,
                    e.timestamp,
                    hex_encode(&e.payload)
                ));
            }
            lines
        }
    }
}

fn parse_hex_payload(hex: &str) -> Vec<u8> {
    if hex == "-" {
        return Vec::new();
    }
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap_or_else(|e| panic!("{e:?}")))
        .collect()
}

fn apply_segmented_append(log: &mut oracle::SegmentedLog, ts: &str, hex: &str) -> String {
    match oracle::append_segments(
        log,
        &[Input {
            timestamp: ts.parse().unwrap_or_else(|e| panic!("{e:?}")),
            payload: parse_hex_payload(hex),
        }],
    ) {
        Ok(next) => {
            *log = next;
            let state = oracle::decode_segments(&oracle::segment_files(log))
                .unwrap_or_else(|e| panic!("{e:?}"));
            format!("ok {}", state.last_seq())
        }
        Err(err) => oracle_error(err).to_string(),
    }
}

fn apply_segmented_rotate(log: &mut oracle::SegmentedLog) -> String {
    match oracle::decode_segments(&oracle::segment_files(log)) {
        Err(err) => oracle_error(err).to_string(),
        Ok(flat) => match oracle::rotate(log, &flat) {
            Ok(next) => {
                *log = next;
                "ok rotate".into()
            }
            Err(err) => oracle_error(err).to_string(),
        },
    }
}

fn apply_segmented_read(log: &oracle::SegmentedLog, after: &str, limit: &str) -> Vec<String> {
    match oracle::read_after_segments(
        &oracle::segment_files(log),
        after.parse().unwrap_or_else(|e| panic!("{e:?}")),
        limit.parse().unwrap_or_else(|e| panic!("{e:?}")),
    ) {
        Ok(rows) => rows
            .into_iter()
            .map(|e| format!("event {} {} {}", e.seq, e.timestamp, hex_encode(&e.payload)))
            .collect(),
        Err(err) => vec![oracle_error(err).to_string()],
    }
}

fn apply_segmented_iter(log: &oracle::SegmentedLog) -> Vec<String> {
    match oracle::decode_segments(&oracle::segment_files(log)) {
        Ok(state) => state
            .events()
            .into_iter()
            .map(|e| format!("event {} {} {}", e.seq, e.timestamp, hex_encode(&e.payload)))
            .collect(),
        Err(err) => vec![oracle_error(err).to_string()],
    }
}

fn apply_segmented_truncate(log: &mut oracle::SegmentedLog, k: &str) -> String {
    let keep: usize = k.parse().unwrap_or_else(|e| panic!("{e:?}"));
    let mut trimmed = log.active.clone();
    trimmed.bytes.truncate(keep);
    let mut files = log.closed.clone();
    files.push(trimmed.clone());
    match oracle::open_segments(&files) {
        Ok(_) => {
            log.active = trimmed;
            "ok truncate".into()
        }
        Err(err) => oracle_error(err).to_string(),
    }
}

fn apply_segmented_repair(log: &mut oracle::SegmentedLog, k: &str) -> String {
    let keep: usize = k.parse().unwrap_or_else(|e| panic!("{e:?}"));
    let mut trimmed = log.active.clone();
    trimmed.bytes.truncate(keep);
    let mut files = log.closed.clone();
    files.push(trimmed);
    match oracle::repair_segments(&files) {
        Ok((repaired, _)) => {
            if let Some(active) = repaired.last() {
                log.closed = repaired[..repaired.len() - 1].to_vec();
                log.active = active.clone();
                "ok repair".into()
            } else {
                "error CorruptHeader".into()
            }
        }
        Err(err) => oracle_error(err).to_string(),
    }
}

fn apply_segmented_line(log: &mut oracle::SegmentedLog, line: &str) -> Vec<String> {
    let parts: Vec<&str> = line.split(' ').collect();
    match parts.as_slice() {
        ["M", n] => {
            log.max_segment_bytes = n.parse().unwrap_or_else(|e| panic!("{e:?}"));
            vec!["ok max".into()]
        }
        ["A", ts, hex] => vec![apply_segmented_append(log, ts, hex)],
        ["X"] => vec![apply_segmented_rotate(log)],
        ["R", after, limit] => apply_segmented_read(log, after, limit),
        ["I"] => apply_segmented_iter(log),
        ["T", k] => vec![apply_segmented_truncate(log, k)],
        ["P", k] => vec![apply_segmented_repair(log, k)],
        _ => panic!("bad script line {line}"),
    }
}

fn run_segmented_oracle(script: &[&str]) -> Vec<String> {
    let mut log = oracle::empty_segmented_log(oracle::DEFAULT_MAX_SEGMENT_BYTES);
    let mut lines = render_segmented(&log);
    for line in script {
        lines.extend(apply_segmented_line(&mut log, line));
        lines.extend(render_segmented(&log));
    }
    lines.push("end".into());
    lines
}

fn apply_snapshot_save(store: &mut oracle::SnapshotStore, seq: &str, hex: &str) -> String {
    match oracle::save_snapshot(
        store,
        seq.parse().unwrap_or_else(|e| panic!("{e:?}")),
        &parse_hex_payload(hex),
    ) {
        Ok(next) => {
            *store = next;
            format!("ok snapshot {seq}")
        }
        Err(err) => snapshot_error(err),
    }
}

fn apply_snapshot_load(store: &oracle::SnapshotStore) -> Vec<String> {
    match oracle::replay_plan(
        &oracle::segment_files(&store.log),
        store.snapshot.as_deref(),
    ) {
        Ok((None, tail)) => {
            let mut lines = vec!["ok none".into()];
            lines
                .extend(tail.into_iter().map(|e| {
                    format!("event {} {} {}", e.seq, e.timestamp, hex_encode(&e.payload))
                }));
            lines
        }
        Ok((Some(snap), tail)) => {
            let mut lines = vec![format!(
                "snapshot {} {}",
                snap.through_seq,
                hex_encode(&snap.payload)
            )];
            lines
                .extend(tail.into_iter().map(|e| {
                    format!("event {} {} {}", e.seq, e.timestamp, hex_encode(&e.payload))
                }));
            lines
        }
        Err(err) => vec![snapshot_error(err)],
    }
}

fn apply_snapshot_corrupt(store: &mut oracle::SnapshotStore, k: &str) -> String {
    let keep: usize = k.parse().unwrap_or_else(|e| panic!("{e:?}"));
    match store.snapshot.as_mut() {
        None => "error CorruptSnapshot".into(),
        Some(bytes) => {
            bytes.truncate(keep);
            "ok corrupt".into()
        }
    }
}

fn apply_snapshot_repair(store: &mut oracle::SnapshotStore, k: &str) -> String {
    let keep: usize = k.parse().unwrap_or_else(|e| panic!("{e:?}"));
    let mut trimmed = store.log.active.clone();
    trimmed.bytes.truncate(keep);
    let mut files = store.log.closed.clone();
    files.push(trimmed);
    match oracle::repair_segments(&files) {
        Ok((repaired, _)) => {
            if let Some(active) = repaired.last() {
                store.log.closed = repaired[..repaired.len() - 1].to_vec();
                store.log.active = active.clone();
                match oracle::decode_segments(&repaired) {
                    Ok(flat) => {
                        store.snapshot =
                            oracle::repair_snapshot(store.snapshot.as_deref(), flat.last_seq());
                        store.tmp = None;
                        "ok repair".into()
                    }
                    Err(err) => oracle_error(err).to_string(),
                }
            } else {
                "error CorruptHeader".into()
            }
        }
        Err(err) => oracle_error(err).to_string(),
    }
}

fn apply_snapshot_line(store: &mut oracle::SnapshotStore, line: &str) -> Vec<String> {
    let parts: Vec<&str> = line.split(' ').collect();
    match parts.as_slice() {
        ["S", seq, hex] => vec![apply_snapshot_save(store, seq, hex)],
        ["L"] => apply_snapshot_load(store),
        ["C", k] => vec![apply_snapshot_corrupt(store, k)],
        ["P", k] => vec![apply_snapshot_repair(store, k)],
        _ => apply_segmented_line(&mut store.log, line),
    }
}

fn run_snapshot_oracle(script: &[&str]) -> Vec<String> {
    let mut store = oracle::empty_snapshot_store(oracle::DEFAULT_MAX_SEGMENT_BYTES);
    let mut lines = render_segmented(&store.log);
    for line in script {
        lines.extend(apply_snapshot_line(&mut store, line));
        lines.extend(render_segmented(&store.log));
    }
    lines.push("end".into());
    lines
}

fn lean_script(script: &[&str]) -> String {
    let mut input = String::from("1\n");
    input.push_str(&format!("{}\n", script.len()));
    for line in script {
        input.push_str(line);
        input.push('\n');
    }
    input
}

#[test]
fn segmented_lean_oracle_rotate_setmax_and_repair() {
    let script = [
        "M 40", "A 1 61", "A 2 62", "X", "A 3 63", "R 0 8", "I", "T 32", "P 32", "R 1 8",
    ];
    let mut input = String::from("1\n");
    input.push_str(&format!("{}\n", script.len()));
    for line in script {
        input.push_str(line);
        input.push('\n');
    }
    let lean_lines = run_lean(&input);
    let oracle_lines = run_segmented_oracle(&script);
    assert_eq!(lean_lines, oracle_lines);
}

fn render_records(events: &[flygraph_db::EventRecord]) -> Vec<String> {
    events
        .iter()
        .map(|e| {
            format!(
                "event {} {} {}",
                e.id.0,
                e.timestamp,
                hex_encode(&e.payload)
            )
        })
        .collect()
}

fn oracle_payloads(log: &oracle::SegmentedLog) -> Vec<oracle::Event> {
    oracle::decode_segments(&oracle::segment_files(log))
        .unwrap_or_else(|e| panic!("{e:?}"))
        .events()
}

fn assert_log_matches_oracle(log: &EventLog, oracle_log: &oracle::SegmentedLog) {
    let events = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    let expected = oracle_payloads(oracle_log);
    assert_eq!(events.len(), expected.len());
    for (got, want) in events.iter().zip(expected.iter()) {
        assert_eq!(got.id.0, want.seq);
        assert_eq!(got.timestamp, want.timestamp);
        assert_eq!(got.payload, want.payload);
    }
    let after = log.read_after(0, 8).unwrap_or_else(|e| panic!("{e:?}"));
    let oracle_after = oracle::read_after_segments(&oracle::segment_files(oracle_log), 0, 8)
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(render_records(&after).len(), oracle_after.len());
}

fn drive_small_max(seed: u64) -> (Vec<String>, Vec<String>, Vec<String>) {
    let mut rng = XorShift64::new(seed);
    let mut oracle_log = oracle::empty_segmented_log(40);
    let mut memory =
        EventLog::open_in_memory_with_max_segment_bytes(40).unwrap_or_else(|e| panic!("{e:?}"));
    let dir = tempdir::temp_dir("seg");
    let mut disk =
        EventLog::open_with_max_segment_bytes(&dir, 40).unwrap_or_else(|e| panic!("{e:?}"));
    let mut clock = 0i64;
    for _ in 0..6 {
        clock += 1;
        let payload = vec![rng.next() as u8];
        oracle_log = oracle::append_segments(
            &oracle_log,
            &[Input {
                timestamp: clock,
                payload: payload.clone(),
            }],
        )
        .unwrap_or_else(|e| panic!("{e:?}"));
        memory
            .append(clock, &payload)
            .unwrap_or_else(|e| panic!("{e:?}"));
        disk.append(clock, &payload)
            .unwrap_or_else(|e| panic!("{e:?}"));
        let after = rng.next() % 4;
        let limit = (rng.next() % 4) as usize;
        let mem_rows = memory
            .read_after(after, limit)
            .unwrap_or_else(|e| panic!("{e:?}"));
        let disk_rows = disk
            .read_after(after, limit)
            .unwrap_or_else(|e| panic!("{e:?}"));
        let oracle_rows =
            oracle::read_after_segments(&oracle::segment_files(&oracle_log), after, limit)
                .unwrap_or_else(|e| panic!("{e:?}"));
        assert_eq!(render_records(&mem_rows).len(), oracle_rows.len());
        assert_eq!(render_records(&disk_rows), render_records(&mem_rows));
    }
    assert_log_matches_oracle(&memory, &oracle_log);
    drop(disk);
    let reopened = EventLog::open_existing_with_max_segment_bytes(&dir, 128)
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_log_matches_oracle(&reopened, &oracle_log);
    let memory_lines = render_log_state(&memory);
    let disk_lines = render_log_state(&reopened);
    let oracle_state = oracle::decode_segments(&oracle::segment_files(&oracle_log))
        .unwrap_or_else(|e| panic!("{e:?}"));
    let oracle_lines = render_oracle_state(&oracle_state);
    let _ = std::fs::remove_dir_all(&dir);
    (memory_lines, disk_lines, oracle_lines)
}

#[test]
fn segmented_three_way_small_max_rotation() {
    let (memory_lines, disk_lines, oracle_lines) = drive_small_max(0x51E6_u64);
    assert_eq!(memory_lines, oracle_lines);
    assert_eq!(disk_lines, oracle_lines);
    let script = ["M 40", "A 1 61", "A 2 62", "A 3 63", "R 0 8", "I"];
    let mut input = String::from("1\n");
    input.push_str(&format!("{}\n", script.len()));
    for line in script {
        input.push_str(line);
        input.push('\n');
    }
    let lean_lines = run_lean(&input);
    let oracle_script = run_segmented_oracle(&script);
    assert_eq!(lean_lines, oracle_script);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(8))]
    #[test]
    fn segmented_proptest_small_max(seed in 1u64..2_000) {
        let (memory_lines, disk_lines, oracle_lines) = drive_small_max(seed);
        prop_assert_eq!(&memory_lines, &oracle_lines);
        prop_assert_eq!(&disk_lines, &oracle_lines);
    }
}

fn sample_snapshot(through_seq: u64, payload: &[u8]) -> oracle::Snapshot {
    oracle::Snapshot {
        through_seq,
        payload: payload.to_vec(),
    }
}

#[test]
fn snapshot_oracle_roundtrip_and_zero() {
    let empty = sample_snapshot(0, b"");
    let bytes = oracle::encode_snapshot(&empty);
    assert_eq!(bytes.len(), 36);
    let decoded = oracle::decode_snapshot(&bytes).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(decoded, empty);
    let snap = sample_snapshot(2, b"ab");
    let encoded = oracle::encode_snapshot(&snap);
    let round = oracle::decode_snapshot(&encoded).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(round, snap);
    assert_eq!(oracle::MAX_SNAPSHOT_LEN, 256 * 1024 * 1024);
}

fn assert_decode_err(bytes: &[u8]) {
    assert!(oracle::decode_snapshot(bytes).is_err());
}

#[test]
fn snapshot_oracle_rejects_corruption_and_ahead() {
    let snap = sample_snapshot(1, b"xy");
    let bytes = oracle::encode_snapshot(&snap);
    assert_decode_err(&bytes[..bytes.len() - 1]);
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert_decode_err(&trailing);
    let mut magic = bytes.clone();
    magic[0] ^= 1;
    assert_decode_err(&magic);
    let mut version = bytes.clone();
    version[8] = 2;
    assert_decode_err(&version);
    let mut flags = bytes.clone();
    flags[12] = 1;
    assert_decode_err(&flags);
    let mut header_crc = bytes.clone();
    header_crc[28] ^= 1;
    assert_decode_err(&header_crc);
    let mut payload_crc = bytes.clone();
    let last = payload_crc.len() - 1;
    payload_crc[last] ^= 1;
    assert_decode_err(&payload_crc);
    let ahead = sample_snapshot(3, b"z");
    let ahead_bytes = oracle::encode_snapshot(&ahead);
    assert!(matches!(
        oracle::load_snapshot(Some(&ahead_bytes), 2),
        Err(oracle::SnapshotError::CorruptSnapshot)
    ));
    assert!(matches!(
        oracle::write_snapshot(2, &ahead),
        Err(oracle::SnapshotError::CorruptSnapshot)
    ));
    assert_eq!(
        oracle::load_snapshot(None, 0).unwrap_or_else(|e| panic!("{e:?}")),
        None
    );
    let store = oracle::empty_snapshot_store(oracle::DEFAULT_MAX_SEGMENT_BYTES);
    let repaired = oracle::repair_snapshot_store(&store).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(repaired.snapshot.is_none());
    assert!(repaired.tmp.is_none());
}

fn fold_payloads(events: &[oracle::Event]) -> Vec<u8> {
    let mut out = Vec::new();
    for event in events {
        out.extend_from_slice(&event.payload);
    }
    out
}

#[test]
fn snapshot_oracle_tail_fold_equivalence() {
    let mut log = oracle::empty_segmented_log(oracle::DEFAULT_MAX_SEGMENT_BYTES);
    for (ts, payload) in [(1, b"a".as_slice()), (2, b"b"), (3, b"c")] {
        log = oracle::append_segments(
            &log,
            &[Input {
                timestamp: ts,
                payload: payload.to_vec(),
            }],
        )
        .unwrap_or_else(|e| panic!("{e:?}"));
    }
    let files = oracle::segment_files(&log);
    let flat = oracle::decode_segments(&files).unwrap_or_else(|e| panic!("{e:?}"));
    let prefix: Vec<_> = flat.events().into_iter().filter(|e| e.seq <= 1).collect();
    let folded = fold_payloads(&prefix);
    let store = oracle::save_snapshot(
        &oracle::SnapshotStore {
            log: log.clone(),
            snapshot: None,
            tmp: None,
        },
        1,
        &folded,
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    let (loaded, tail) =
        oracle::replay_plan(&files, store.snapshot.as_deref()).unwrap_or_else(|e| panic!("{e:?}"));
    let snap = loaded.unwrap_or_else(|| panic!("snapshot"));
    let mut replayed = snap.payload.clone();
    replayed.extend_from_slice(&fold_payloads(&tail));
    assert_eq!(replayed, fold_payloads(&flat.events()));
}

#[test]
fn snapshot_lean_oracle_save_load_corrupt() {
    let script = [
        "A 1 61",
        "A 2 62",
        "S 0 -",
        "L",
        "S 1 61",
        "L",
        "S 3 00",
        "C 10",
        "L",
        "P 32",
        "L",
        "A 3 63",
        "S 3 616263",
        "L",
    ];
    let lean_lines = run_lean(&lean_script(&script));
    let oracle_lines = run_snapshot_oracle(&script);
    assert_eq!(lean_lines, oracle_lines);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]
    #[test]
    fn snapshot_proptest_roundtrip(through in 0u64..32, payload in proptest::collection::vec(any::<u8>(), 0..24)) {
        let snap = sample_snapshot(through, &payload);
        let bytes = oracle::encode_snapshot(&snap);
        let decoded = oracle::decode_snapshot(&bytes).unwrap_or_else(|e| panic!("{e:?}"));
        prop_assert_eq!(decoded, snap);
        let mut torn = bytes.clone();
        torn.truncate(bytes.len().saturating_sub(1));
        prop_assert!(oracle::decode_snapshot(&torn).is_err());
        let mut extra = bytes;
        extra.push(7);
        prop_assert!(oracle::decode_snapshot(&extra).is_err());
    }

    #[test]
    fn snapshot_proptest_fold(seed in 1u64..2_000) {
        let mut rng = XorShift64::new(seed);
        let mut log = oracle::empty_segmented_log(oracle::DEFAULT_MAX_SEGMENT_BYTES);
        let n = 1 + (rng.next() % 4) as usize;
        for i in 0..n {
            log = oracle::append_segments(
                &log,
                &[Input {
                    timestamp: (i as i64) + 1,
                    payload: vec![rng.next() as u8],
                }],
            )
            .unwrap_or_else(|e| panic!("{e:?}"));
        }
        let files = oracle::segment_files(&log);
        let flat = oracle::decode_segments(&files).unwrap_or_else(|e| panic!("{e:?}"));
        let through = rng.next() % (flat.last_seq() + 1);
        let prefix: Vec<_> = flat.events().into_iter().filter(|e| e.seq <= through).collect();
        let folded = fold_payloads(&prefix);
        let store = oracle::save_snapshot(
            &oracle::SnapshotStore {
                log,
                snapshot: None,
                tmp: None,
            },
            through,
            &folded,
        )
        .unwrap_or_else(|e| panic!("{e:?}"));
        let (loaded, tail) =
            oracle::replay_plan(&files, store.snapshot.as_deref()).unwrap_or_else(|e| panic!("{e:?}"));
        let snap = loaded.unwrap_or_else(|| panic!("snapshot"));
        let mut replayed = snap.payload;
        replayed.extend_from_slice(&fold_payloads(&tail));
        prop_assert_eq!(replayed, fold_payloads(&flat.events()));
        prop_assert_eq!(snap.through_seq, through);
    }
}

fn fold_record_payloads(events: &[flygraph_db::EventRecord]) -> Vec<u8> {
    let mut out = Vec::new();
    for event in events {
        out.extend_from_slice(&event.payload);
    }
    out
}

fn apply_log_save(log: &mut EventLog, seq: &str, hex: &str) -> String {
    match log.write_snapshot(
        EventId(seq.parse().unwrap_or_else(|e| panic!("{e:?}"))),
        &parse_hex_payload(hex),
    ) {
        Ok(()) => format!("ok snapshot {seq}"),
        Err(err) => rust_error(err),
    }
}

fn apply_log_load(log: &EventLog) -> Vec<String> {
    match log.load_snapshot() {
        Ok(None) => {
            let mut lines = vec!["ok none".into()];
            let tail = log
                .read_after(0, usize::MAX)
                .unwrap_or_else(|e| panic!("{e:?}"));
            lines.extend(render_records(&tail));
            lines
        }
        Ok(Some(snap)) => {
            let mut lines = vec![format!(
                "snapshot {} {}",
                snap.through_seq.0,
                hex_encode(&snap.payload)
            )];
            let tail = log
                .read_after(snap.through_seq.0, usize::MAX)
                .unwrap_or_else(|e| panic!("{e:?}"));
            lines.extend(render_records(&tail));
            lines
        }
        Err(err) => vec![rust_error(err)],
    }
}

fn apply_log_append(log: &mut EventLog, ts: &str, hex: &str) -> String {
    match log.append(
        ts.parse().unwrap_or_else(|e| panic!("{e:?}")),
        &parse_hex_payload(hex),
    ) {
        Ok(rec) => format!("ok {}", rec.id.0),
        Err(err) => rust_error(err),
    }
}

fn apply_log_read(log: &EventLog, after: &str, limit: &str) -> Vec<String> {
    match log.read_after(
        after.parse().unwrap_or_else(|e| panic!("{e:?}")),
        limit.parse().unwrap_or_else(|e| panic!("{e:?}")),
    ) {
        Ok(rows) => render_records(&rows),
        Err(err) => vec![rust_error(err)],
    }
}

fn apply_log_iter(log: &EventLog) -> Vec<String> {
    match log.iter_all() {
        Ok(rows) => render_records(&rows),
        Err(err) => vec![rust_error(err)],
    }
}

fn active_log_path(dir: &std::path::Path) -> PathBuf {
    let mut best = 1u64;
    let entries = std::fs::read_dir(dir.join("log")).unwrap_or_else(|e| panic!("{e:?}"));
    for entry in entries {
        let entry = entry.unwrap_or_else(|e| panic!("{e:?}"));
        let name = entry.file_name();
        let Some(name) = name.to_str() else {
            continue;
        };
        if name.len() != 26 || !name.ends_with(".fglog") {
            continue;
        }
        let Ok(seq) = name[..20].parse::<u64>() else {
            continue;
        };
        if seq > best {
            best = seq;
        }
    }
    dir.join("log").join(format!("{best:020}.fglog"))
}

fn apply_disk_corrupt(dir: &std::path::Path, k: &str) -> String {
    let path = dir.join("snapshot.fgsnap");
    if !path.exists() {
        return "error CorruptSnapshot".into();
    }
    let keep: usize = k.parse().unwrap_or_else(|e| panic!("{e:?}"));
    let mut bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("{e:?}"));
    bytes.truncate(keep);
    std::fs::write(&path, bytes).unwrap_or_else(|e| panic!("{e:?}"));
    "ok corrupt".into()
}

fn apply_disk_repair(
    dir: &std::path::Path,
    log: &mut Option<EventLog>,
    max_segment_bytes: u64,
    k: &str,
) -> String {
    *log = None;
    let keep: usize = k.parse().unwrap_or_else(|e| panic!("{e:?}"));
    let path = active_log_path(dir);
    let mut bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("{e:?}"));
    bytes.truncate(keep);
    std::fs::write(&path, bytes).unwrap_or_else(|e| panic!("{e:?}"));
    match EventLog::repair(dir) {
        Ok(_) => {
            *log = Some(
                EventLog::open_existing_with_max_segment_bytes(dir, max_segment_bytes)
                    .unwrap_or_else(|e| panic!("{e:?}")),
            );
            "ok repair".into()
        }
        Err(err) => rust_error(err),
    }
}

fn apply_disk_snapshot_line(
    dir: &std::path::Path,
    log: &mut Option<EventLog>,
    max_segment_bytes: &mut u64,
    line: &str,
) -> Vec<String> {
    let parts: Vec<&str> = line.split(' ').collect();
    match parts.as_slice() {
        ["M", n] => {
            *max_segment_bytes = n.parse().unwrap_or_else(|e| panic!("{e:?}"));
            vec!["ok max".into()]
        }
        ["A", ts, hex] => {
            let handle = log.as_mut().unwrap_or_else(|| panic!("log"));
            vec![apply_log_append(handle, ts, hex)]
        }
        ["R", after, limit] => {
            let handle = log.as_ref().unwrap_or_else(|| panic!("log"));
            apply_log_read(handle, after, limit)
        }
        ["I"] => {
            let handle = log.as_ref().unwrap_or_else(|| panic!("log"));
            apply_log_iter(handle)
        }
        ["S", seq, hex] => {
            let handle = log.as_mut().unwrap_or_else(|| panic!("log"));
            vec![apply_log_save(handle, seq, hex)]
        }
        ["L"] => {
            let handle = log.as_ref().unwrap_or_else(|| panic!("log"));
            apply_log_load(handle)
        }
        ["C", k] => vec![apply_disk_corrupt(dir, k)],
        ["P", k] => vec![apply_disk_repair(dir, log, *max_segment_bytes, k)],
        _ => panic!("bad script line {line}"),
    }
}

fn run_disk_snapshot_script(script: &[&str]) -> Vec<String> {
    let dir = tempdir::temp_dir("snap-disk");
    let mut max_segment_bytes = oracle::DEFAULT_MAX_SEGMENT_BYTES as u64;
    let mut log = Some(
        EventLog::open_with_max_segment_bytes(&dir, max_segment_bytes)
            .unwrap_or_else(|e| panic!("{e:?}")),
    );
    let mut lines = render_log_state(log.as_ref().unwrap_or_else(|| panic!("log")));
    for line in script {
        lines.extend(apply_disk_snapshot_line(
            &dir,
            &mut log,
            &mut max_segment_bytes,
            line,
        ));
        lines.extend(render_log_state(
            log.as_ref().unwrap_or_else(|| panic!("log")),
        ));
    }
    lines.push("end".into());
    let _ = std::fs::remove_dir_all(&dir);
    lines
}

fn apply_memory_corrupt(_log: &EventLog) -> String {
    "error CorruptSnapshot".into()
}

fn apply_memory_snapshot_line(log: &mut EventLog, line: &str) -> Vec<String> {
    let parts: Vec<&str> = line.split(' ').collect();
    match parts.as_slice() {
        ["A", ts, hex] => vec![apply_log_append(log, ts, hex)],
        ["R", after, limit] => apply_log_read(log, after, limit),
        ["I"] => apply_log_iter(log),
        ["S", seq, hex] => vec![apply_log_save(log, seq, hex)],
        ["L"] => apply_log_load(log),
        ["C", _] => vec![apply_memory_corrupt(log)],
        _ => panic!("bad script line {line}"),
    }
}

fn run_memory_snapshot_script(script: &[&str]) -> Vec<String> {
    let mut log = EventLog::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
    let mut lines = render_log_state(&log);
    for line in script {
        lines.extend(apply_memory_snapshot_line(&mut log, line));
        lines.extend(render_log_state(&log));
    }
    lines.push("end".into());
    lines
}

#[test]
fn snapshot_eventlog_lean_oracle_save_load_corrupt() {
    let script = [
        "A 1 61",
        "A 2 62",
        "S 0 -",
        "L",
        "S 1 61",
        "L",
        "S 3 00",
        "C 10",
        "L",
        "P 32",
        "L",
        "A 3 63",
        "S 3 616263",
        "L",
    ];
    let lean_lines = run_lean(&lean_script(&script));
    let oracle_lines = run_snapshot_oracle(&script);
    let disk_lines = run_disk_snapshot_script(&script);
    assert_eq!(lean_lines, oracle_lines);
    assert_eq!(disk_lines, lean_lines);
}

#[test]
fn snapshot_memory_save_load_zero_and_ahead() {
    let script = [
        "A 1 61", "A 2 62", "S 0 -", "L", "S 1 61", "L", "S 3 00", "L",
    ];
    let lean_lines = run_lean(&lean_script(&script));
    let oracle_lines = run_snapshot_oracle(&script);
    let memory_lines = run_memory_snapshot_script(&script);
    assert_eq!(lean_lines, oracle_lines);
    assert_eq!(memory_lines, lean_lines);
}

fn drive_snapshot_fold(max_segment_bytes: u64, seed: u64) {
    let mut rng = XorShift64::new(seed);
    let mut memory = EventLog::open_in_memory_with_max_segment_bytes(max_segment_bytes)
        .unwrap_or_else(|e| panic!("{e:?}"));
    let dir = tempdir::temp_dir("snap-fold");
    let mut disk = EventLog::open_with_max_segment_bytes(&dir, max_segment_bytes)
        .unwrap_or_else(|e| panic!("{e:?}"));
    let n = 2 + (rng.next() % 4) as usize;
    for i in 0..n {
        let payload = vec![rng.next() as u8];
        memory
            .append((i as i64) + 1, &payload)
            .unwrap_or_else(|e| panic!("{e:?}"));
        disk.append((i as i64) + 1, &payload)
            .unwrap_or_else(|e| panic!("{e:?}"));
    }
    let through = rng.next() % (memory.last_seq() + 1);
    let prefix = memory
        .read_after(0, usize::MAX)
        .unwrap_or_else(|e| panic!("{e:?}"))
        .into_iter()
        .filter(|e| e.id.0 <= through)
        .collect::<Vec<_>>();
    let folded = fold_record_payloads(&prefix);
    memory
        .write_snapshot(EventId(through), &folded)
        .unwrap_or_else(|e| panic!("{e:?}"));
    disk.write_snapshot(EventId(through), &folded)
        .unwrap_or_else(|e| panic!("{e:?}"));
    let mem_snap = memory
        .load_snapshot()
        .unwrap_or_else(|e| panic!("{e:?}"))
        .unwrap_or_else(|| panic!("snapshot"));
    let disk_snap = disk
        .load_snapshot()
        .unwrap_or_else(|e| panic!("{e:?}"))
        .unwrap_or_else(|| panic!("snapshot"));
    assert_eq!(mem_snap, disk_snap);
    let mem_tail = memory
        .read_after(through, usize::MAX)
        .unwrap_or_else(|e| panic!("{e:?}"));
    let disk_tail = disk
        .read_after(through, usize::MAX)
        .unwrap_or_else(|e| panic!("{e:?}"));
    let mut mem_replayed = mem_snap.payload.clone();
    mem_replayed.extend_from_slice(&fold_record_payloads(&mem_tail));
    let mut disk_replayed = disk_snap.payload;
    disk_replayed.extend_from_slice(&fold_record_payloads(&disk_tail));
    let all = fold_record_payloads(&memory.iter_all().unwrap_or_else(|e| panic!("{e:?}")));
    assert_eq!(mem_replayed, all);
    assert_eq!(disk_replayed, all);
    assert_eq!(mem_snap.through_seq, EventId(through));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn snapshot_eventlog_tail_fold_and_rotation() {
    drive_snapshot_fold(oracle::DEFAULT_MAX_SEGMENT_BYTES as u64, 0x51A9_u64);
    drive_snapshot_fold(40, 0x51A9_u64);
}

#[test]
fn snapshot_ahead_of_log_after_repair() {
    let dir = tempdir::temp_dir("snap-ahead");
    {
        let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
        log.append(2, b"b").unwrap_or_else(|e| panic!("{e:?}"));
        log.write_snapshot(EventId(2), b"ab")
            .unwrap_or_else(|e| panic!("{e:?}"));
    }
    let path = dir.join("log").join("00000000000000000001.fglog");
    let bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("{e:?}"));
    let starts = frame_starts(&bytes);
    assert_eq!(starts.len(), 2);
    std::fs::write(&path, &bytes[..starts[1]]).unwrap_or_else(|e| panic!("{e:?}"));
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(log.last_seq(), 1);
    let err = log.load_snapshot();
    assert!(matches!(err, Err(LogError::CorruptSnapshot)));
    drop(log);
    EventLog::repair(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(!dir.join("snapshot.fgsnap").exists());
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(
        log.load_snapshot().unwrap_or_else(|e| panic!("{e:?}")),
        None
    );
    let _ = std::fs::remove_dir_all(&dir);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(8))]
    #[test]
    fn snapshot_eventlog_proptest_roundtrip(through in 0u64..8, payload in proptest::collection::vec(any::<u8>(), 0..24)) {
        let mut memory = EventLog::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
        let dir = tempdir::temp_dir("snap-prop");
        let mut disk = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        for i in 0..through {
            memory.append((i as i64) + 1, &[i as u8]).unwrap_or_else(|e| panic!("{e:?}"));
            disk.append((i as i64) + 1, &[i as u8]).unwrap_or_else(|e| panic!("{e:?}"));
        }
        memory
            .write_snapshot(EventId(through), &payload)
            .unwrap_or_else(|e| panic!("{e:?}"));
        disk.write_snapshot(EventId(through), &payload)
            .unwrap_or_else(|e| panic!("{e:?}"));
        let mem = memory
            .load_snapshot()
            .unwrap_or_else(|e| panic!("{e:?}"))
            .unwrap_or_else(|| panic!("snapshot"));
        let got = disk
            .load_snapshot()
            .unwrap_or_else(|e| panic!("{e:?}"))
            .unwrap_or_else(|| panic!("snapshot"));
        let want = Snapshot {
            through_seq: EventId(through),
            payload,
        };
        prop_assert_eq!(&mem, &want);
        prop_assert_eq!(&got, &want);
        let encoded = oracle::encode_snapshot(&oracle::Snapshot {
            through_seq: through,
            payload: want.payload.clone(),
        });
        let disk_bytes = std::fs::read(dir.join("snapshot.fgsnap")).unwrap_or_else(|e| panic!("{e:?}"));
        prop_assert_eq!(disk_bytes, encoded);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn snapshot_eventlog_proptest_fold(seed in 1u64..1_000) {
        drive_snapshot_fold(40, seed);
    }
}

fn reader_slot<'a>(
    readers: &'a [Option<oracle::ReaderState>],
    idx: &str,
) -> Option<&'a oracle::ReaderState> {
    let i: usize = idx.parse().unwrap_or_else(|e| panic!("{e:?}"));
    readers.get(i).and_then(|r| r.as_ref())
}

fn apply_reader_open(
    store: &oracle::SnapshotStore,
    extras: &[(String, Vec<u8>)],
    readers: &mut Vec<Option<oracle::ReaderState>>,
    idx: &str,
) -> Vec<String> {
    let i: usize = idx.parse().unwrap_or_else(|e| panic!("{e:?}"));
    match oracle::open_reader_disk(store, extras) {
        Ok(reader) => {
            if readers.len() <= i {
                readers.resize(i + 1, None);
            }
            let last = oracle::decode_segments(&oracle::segment_files(&store.log))
                .map(|s| s.last_seq())
                .unwrap_or(0);
            let n = reader.observed.len();
            readers[i] = Some(reader);
            vec![format!("ok reader {i} {last} {n}")]
        }
        Err(err) => vec![oracle_error(err).to_string()],
    }
}

fn apply_reader_refresh(
    store: &oracle::SnapshotStore,
    extras: &[(String, Vec<u8>)],
    readers: &mut [Option<oracle::ReaderState>],
    idx: &str,
) -> Vec<String> {
    let i: usize = idx.parse().unwrap_or_else(|e| panic!("{e:?}"));
    let Some(reader) = readers.get(i).and_then(|r| r.clone()) else {
        return vec!["error CorruptHeader".into()];
    };
    match oracle::refresh_reader_disk(&reader, store, extras) {
        Ok(next) => {
            let last = next
                .observed
                .last()
                .map(|e| e.seq)
                .unwrap_or_else(|| next.active.state.last_seq());
            let n = next.observed.len();
            readers[i] = Some(next);
            vec![format!("ok refresh {i} {last} {n}")]
        }
        Err(oracle::ReaderError::ReopenRequired) => vec!["error ReopenRequired".into()],
        Err(oracle::ReaderError::Log(err)) => vec![oracle_error(err).to_string()],
    }
}

fn render_reader_rows(rows: Vec<oracle::Event>) -> Vec<String> {
    rows.into_iter()
        .map(|e| format!("event {} {} {}", e.seq, e.timestamp, hex_encode(&e.payload)))
        .collect()
}

fn apply_reader_read(
    readers: &[Option<oracle::ReaderState>],
    idx: &str,
    after: &str,
    limit: &str,
) -> Vec<String> {
    match reader_slot(readers, idx) {
        None => vec!["error CorruptHeader".into()],
        Some(reader) => match oracle::reader_read_after(
            reader,
            after.parse().unwrap_or_else(|e| panic!("{e:?}")),
            limit.parse().unwrap_or_else(|e| panic!("{e:?}")),
        ) {
            Ok(rows) => render_reader_rows(rows),
            Err(err) => vec![oracle_error(err).to_string()],
        },
    }
}

fn apply_reader_load(
    store: &oracle::SnapshotStore,
    readers: &[Option<oracle::ReaderState>],
    idx: &str,
) -> Vec<String> {
    match reader_slot(readers, idx) {
        None => vec!["error CorruptHeader".into()],
        Some(reader) => match oracle::reader_load_snapshot(reader, store.snapshot.as_deref()) {
            Ok((None, tail)) => {
                let mut lines = vec!["ok none".into()];
                lines.extend(render_reader_rows(tail));
                lines
            }
            Ok((Some(snap), tail)) => {
                let mut lines = vec![format!(
                    "snapshot {} {}",
                    snap.through_seq,
                    hex_encode(&snap.payload)
                )];
                lines.extend(render_reader_rows(tail));
                lines
            }
            Err(err) => vec![snapshot_error(err)],
        },
    }
}

fn apply_reader_line(
    store: &mut oracle::SnapshotStore,
    extras: &mut Vec<(String, Vec<u8>)>,
    readers: &mut Vec<Option<oracle::ReaderState>>,
    line: &str,
) -> Vec<String> {
    let parts: Vec<&str> = line.split(' ').collect();
    match parts.as_slice() {
        ["RO", idx] => apply_reader_open(store, extras, readers, idx),
        ["RF", idx] => apply_reader_refresh(store, extras, readers, idx),
        ["RR", idx, after, limit] => apply_reader_read(readers, idx, after, limit),
        ["RL", idx] => apply_reader_load(store, readers, idx),
        ["TF", name, hex] => {
            extras.push(((*name).to_string(), parse_hex_payload(hex)));
            vec!["ok extra".into()]
        }
        _ => apply_snapshot_line(store, line),
    }
}

fn run_reader_oracle(script: &[&str]) -> Vec<String> {
    let mut store = oracle::empty_snapshot_store(oracle::DEFAULT_MAX_SEGMENT_BYTES);
    let mut extras = Vec::new();
    let mut readers = Vec::new();
    let mut lines = render_segmented(&store.log);
    for line in script {
        lines.extend(apply_reader_line(
            &mut store,
            &mut extras,
            &mut readers,
            line,
        ));
        lines.extend(render_segmented(&store.log));
    }
    lines.push("end".into());
    lines
}

#[test]
fn reader_oracle_open_refresh_and_tmp() {
    let mut store = oracle::empty_snapshot_store(oracle::DEFAULT_MAX_SEGMENT_BYTES);
    store.log = oracle::append_segments(
        &store.log,
        &[Input {
            timestamp: 1,
            payload: b"a".to_vec(),
        }],
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    let reader = oracle::open_reader_disk(&store, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(reader.observed.len(), 1);
    store.log = oracle::append_segments(
        &store.log,
        &[Input {
            timestamp: 2,
            payload: b"b".to_vec(),
        }],
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    let refreshed =
        oracle::refresh_reader_disk(&reader, &store, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(refreshed.observed.len(), 2);
    let extras = vec![("00000000000000000001.fglog.tmp".into(), vec![1, 2, 3])];
    let ignored = oracle::open_reader_disk(&store, &extras).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(ignored.observed.len(), 2);
    let rows = oracle::reader_read_after(&refreshed, 0, 8).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(rows.len(), 2);
}

#[test]
fn writer_oracle_refresh_fails_on_shrink() {
    let mut store = oracle::empty_snapshot_store(oracle::DEFAULT_MAX_SEGMENT_BYTES);
    store.log = oracle::append_segments(
        &store.log,
        &[Input {
            timestamp: 1,
            payload: b"a".to_vec(),
        }],
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    let writer = oracle::open_writer(&store);
    store.log.active.bytes.truncate(32);
    let err = oracle::refresh_writer(&writer, &store);
    assert!(matches!(err, Err(oracle::ReaderError::ReopenRequired)));
}

#[test]
fn reader_oracle_refresh_fails_on_shrink() {
    let mut store = oracle::empty_snapshot_store(oracle::DEFAULT_MAX_SEGMENT_BYTES);
    store.log = oracle::append_segments(
        &store.log,
        &[Input {
            timestamp: 1,
            payload: b"a".to_vec(),
        }],
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    let reader = oracle::open_reader_disk(&store, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    store.log.active.bytes.truncate(32);
    let err = oracle::refresh_reader_disk(&reader, &store, &[]);
    assert!(matches!(err, Err(oracle::ReaderError::ReopenRequired)));
}

#[test]
fn reader_lean_oracle_refresh_rotate_snapshot() {
    let script = [
        "A 1 61",
        "RO 0",
        "A 2 62",
        "RF 0",
        "RR 0 0 8",
        "S 1 61",
        "RL 0",
        "M 40",
        "A 3 63",
        "A 4 64",
        "RF 0",
        "RR 0 1 8",
        "TF 00000000000000000001.fglog.tmp 00",
        "RF 0",
        "P 32",
        "RF 0",
    ];
    let lean_lines = run_lean(&lean_script(&script));
    let oracle_lines = run_reader_oracle(&script);
    assert_eq!(lean_lines, oracle_lines);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(8))]
    #[test]
    fn reader_proptest_refresh_matches_open(seed in 1u64..1_000) {
        let mut rng = XorShift64::new(seed);
        let mut log = oracle::empty_segmented_log(40);
        let n = 1 + (rng.next() % 4) as usize;
        for i in 0..n {
            log = oracle::append_segments(
                &log,
                &[Input {
                    timestamp: (i as i64) + 1,
                    payload: vec![rng.next() as u8],
                }],
            )
            .unwrap_or_else(|e| panic!("{e:?}"));
        }
        let store = oracle::SnapshotStore {
            log: log.clone(),
            snapshot: None,
            tmp: None,
        };
        let reader = oracle::open_reader_disk(&store, &[]).unwrap_or_else(|e| panic!("{e:?}"));
        log = oracle::append_segments(
            &log,
            &[Input {
                timestamp: (n as i64) + 1,
                payload: vec![rng.next() as u8],
            }],
        )
        .unwrap_or_else(|e| panic!("{e:?}"));
        let store = oracle::SnapshotStore {
            log,
            snapshot: None,
            tmp: None,
        };
        let refreshed =
            oracle::refresh_reader_disk(&reader, &store, &[]).unwrap_or_else(|e| panic!("{e:?}"));
        let fresh = oracle::open_reader_disk(&store, &[]).unwrap_or_else(|e| panic!("{e:?}"));
        prop_assert_eq!(refreshed.observed, fresh.observed);
        prop_assert_eq!(refreshed.cached_write_offset, fresh.cached_write_offset);
        prop_assert!(refreshed.closed.len() >= reader.closed.len());
        prop_assert_eq!(
            refreshed.closed[..reader.closed.len()]
                .iter()
                .map(|s| s.file.clone())
                .collect::<Vec<_>>(),
            reader
                .closed
                .iter()
                .map(|s| s.file.clone())
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn reader_proptest_lean_oracle_scripts(seed in 1u64..200) {
        let mut rng = XorShift64::new(seed);
        let mut script = Vec::new();
        let n = 4 + (rng.next() % 5) as usize;
        script.push("RO 0".to_string());
        script.push("RO 1".to_string());
        let mut ts = 1i64;
        for _ in 0..n {
            match rng.next() % 8 {
                0 => {
                    script.push(format!("A {ts} {:02x}", rng.next() as u8));
                    ts += 1;
                }
                1 => script.push("RF 0".into()),
                2 => script.push("RF 1".into()),
                3 => script.push("RR 0 0 8".into()),
                4 => script.push("RL 0".into()),
                5 => script.push("S 0 -".into()),
                6 => script.push("TF 00000000000000000001.fglog.tmp 00".into()),
                _ => script.push("M 40".into()),
            }
        }
        script.push("RF 0".into());
        script.push("RR 1 0 8".into());
        let lines: Vec<&str> = script.iter().map(String::as_str).collect();
        let lean_lines = run_lean(&lean_script(&lines));
        let oracle_lines = run_reader_oracle(&lines);
        prop_assert_eq!(lean_lines, oracle_lines);
    }
}

fn render_reader_log(reader: &EventLogReader) -> Vec<String> {
    let events = reader.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    let ts = match reader.last_timestamp() {
        Some(t) => t.to_string(),
        None => "none".into(),
    };
    let mut lines = vec![format!(
        "head {} {} {}",
        reader.last_seq(),
        ts,
        events.len()
    )];
    for e in events {
        lines.push(format!(
            "event {} {} {}",
            e.id.0,
            e.timestamp,
            hex_encode(&e.payload)
        ));
    }
    lines
}

fn render_disk_reader_store(dir: &std::path::Path) -> Vec<String> {
    let reader = EventLogReader::open_dir(dir).unwrap_or_else(|e| panic!("{e:?}"));
    render_reader_log(&reader)
}

fn apply_disk_reader_open(
    dir: &std::path::Path,
    readers: &mut Vec<Option<EventLogReader>>,
    idx: &str,
) -> Vec<String> {
    let i: usize = idx.parse().unwrap_or_else(|e| panic!("{e:?}"));
    match EventLogReader::open_dir(dir) {
        Ok(reader) => {
            if readers.len() <= i {
                readers.resize_with(i + 1, || None);
            }
            let last = reader.last_seq();
            let n = reader.iter_all().unwrap_or_else(|e| panic!("{e:?}")).len();
            readers[i] = Some(reader);
            vec![format!("ok reader {i} {last} {n}")]
        }
        Err(err) => vec![rust_error(err)],
    }
}

fn apply_disk_reader_refresh(readers: &mut [Option<EventLogReader>], idx: &str) -> Vec<String> {
    let i: usize = idx.parse().unwrap_or_else(|e| panic!("{e:?}"));
    let Some(reader) = readers.get_mut(i).and_then(|r| r.as_mut()) else {
        return vec!["error CorruptHeader".into()];
    };
    match reader.refresh() {
        Ok(_) => {
            let last = reader.last_seq();
            let n = reader.iter_all().unwrap_or_else(|e| panic!("{e:?}")).len();
            vec![format!("ok refresh {i} {last} {n}")]
        }
        Err(err) => vec![rust_error(err)],
    }
}

fn apply_disk_reader_read(
    readers: &[Option<EventLogReader>],
    idx: &str,
    after: &str,
    limit: &str,
) -> Vec<String> {
    let i: usize = idx.parse().unwrap_or_else(|e| panic!("{e:?}"));
    match readers.get(i).and_then(|r| r.as_ref()) {
        None => vec!["error CorruptHeader".into()],
        Some(reader) => match reader.read_after(
            after.parse().unwrap_or_else(|e| panic!("{e:?}")),
            limit.parse().unwrap_or_else(|e| panic!("{e:?}")),
        ) {
            Ok(rows) => render_records(&rows),
            Err(err) => vec![rust_error(err)],
        },
    }
}

fn apply_disk_reader_load(readers: &[Option<EventLogReader>], idx: &str) -> Vec<String> {
    let i: usize = idx.parse().unwrap_or_else(|e| panic!("{e:?}"));
    match readers.get(i).and_then(|r| r.as_ref()) {
        None => vec!["error CorruptHeader".into()],
        Some(reader) => match reader.load_snapshot() {
            Ok(None) => {
                let mut lines = vec!["ok none".into()];
                let tail = reader
                    .read_after(0, usize::MAX)
                    .unwrap_or_else(|e| panic!("{e:?}"));
                lines.extend(render_records(&tail));
                lines
            }
            Ok(Some(snap)) => {
                let mut lines = vec![format!(
                    "snapshot {} {}",
                    snap.through_seq.0,
                    hex_encode(&snap.payload)
                )];
                let tail = reader
                    .read_after(snap.through_seq.0, usize::MAX)
                    .unwrap_or_else(|e| panic!("{e:?}"));
                lines.extend(render_records(&tail));
                lines
            }
            Err(err) => vec![rust_error(err)],
        },
    }
}

fn apply_disk_reader_repair(dir: &std::path::Path, log: &mut EventLog, k: &str) -> String {
    let keep: usize = k.parse().unwrap_or_else(|e| panic!("{e:?}"));
    let path = active_log_path(dir);
    let mut bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("{e:?}"));
    bytes.truncate(keep);
    std::fs::write(&path, bytes).unwrap_or_else(|e| panic!("{e:?}"));
    match EventLog::repair(dir) {
        Ok(_) => {
            let _ = log.refresh();
            "ok repair".into()
        }
        Err(err) => rust_error(err),
    }
}

fn apply_disk_reader_line(
    dir: &std::path::Path,
    log: &mut EventLog,
    readers: &mut Vec<Option<EventLogReader>>,
    line: &str,
) -> Vec<String> {
    let parts: Vec<&str> = line.split(' ').collect();
    match parts.as_slice() {
        ["RO", idx] => apply_disk_reader_open(dir, readers, idx),
        ["RF", idx] => apply_disk_reader_refresh(readers, idx),
        ["RR", idx, after, limit] => apply_disk_reader_read(readers, idx, after, limit),
        ["RL", idx] => apply_disk_reader_load(readers, idx),
        ["TF", name, hex] => {
            let path = dir.join("log").join(name);
            std::fs::write(path, parse_hex_payload(hex)).unwrap_or_else(|e| panic!("{e:?}"));
            vec!["ok extra".into()]
        }
        ["M", n] => {
            log.set_max_segment_bytes(n.parse().unwrap_or_else(|e| panic!("{e:?}")));
            vec!["ok max".into()]
        }
        ["A", ts, hex] => vec![apply_log_append(log, ts, hex)],
        ["R", after, limit] => apply_log_read(log, after, limit),
        ["I"] => apply_log_iter(log),
        ["S", seq, hex] => vec![apply_log_save(log, seq, hex)],
        ["L"] => apply_log_load(log),
        ["P", k] => vec![apply_disk_reader_repair(dir, log, k)],
        _ => panic!("bad script line {line}"),
    }
}

fn run_disk_reader_script(script: &[&str]) -> Vec<String> {
    let dir = tempdir::temp_dir("reader-disk");
    let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let mut readers = Vec::new();
    let mut lines = render_disk_reader_store(&dir);
    for line in script {
        lines.extend(apply_disk_reader_line(&dir, &mut log, &mut readers, line));
        lines.extend(render_disk_reader_store(&dir));
    }
    lines.push("end".into());
    let _ = std::fs::remove_dir_all(&dir);
    lines
}

fn apply_memory_reader_open(
    log: &EventLog,
    readers: &mut Vec<Option<EventLogReader>>,
    idx: &str,
) -> Vec<String> {
    let i: usize = idx.parse().unwrap_or_else(|e| panic!("{e:?}"));
    match log.reader() {
        Ok(reader) => {
            if readers.len() <= i {
                readers.resize_with(i + 1, || None);
            }
            let last = reader.last_seq();
            let n = reader.iter_all().unwrap_or_else(|e| panic!("{e:?}")).len();
            readers[i] = Some(reader);
            vec![format!("ok reader {i} {last} {n}")]
        }
        Err(err) => vec![rust_error(err)],
    }
}

fn apply_memory_reader_line(
    log: &mut EventLog,
    readers: &mut Vec<Option<EventLogReader>>,
    line: &str,
) -> Vec<String> {
    let parts: Vec<&str> = line.split(' ').collect();
    match parts.as_slice() {
        ["RO", idx] => apply_memory_reader_open(log, readers, idx),
        ["RF", idx] => apply_disk_reader_refresh(readers, idx),
        ["RR", idx, after, limit] => apply_disk_reader_read(readers, idx, after, limit),
        ["RL", idx] => apply_disk_reader_load(readers, idx),
        ["M", n] => {
            log.set_max_segment_bytes(n.parse().unwrap_or_else(|e| panic!("{e:?}")));
            vec!["ok max".into()]
        }
        ["A", ts, hex] => vec![apply_log_append(log, ts, hex)],
        ["R", after, limit] => apply_log_read(log, after, limit),
        ["I"] => apply_log_iter(log),
        ["S", seq, hex] => vec![apply_log_save(log, seq, hex)],
        ["L"] => apply_log_load(log),
        ["P", _] => match log.repair_in_place() {
            Ok(_) => vec!["ok repair".into()],
            Err(err) => vec![rust_error(err)],
        },
        _ => panic!("bad script line {line}"),
    }
}

fn run_memory_reader_script(script: &[&str]) -> Vec<String> {
    let mut log = EventLog::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
    let mut readers = Vec::new();
    let mut lines = render_log_state(&log);
    for line in script {
        lines.extend(apply_memory_reader_line(&mut log, &mut readers, line));
        let _ = log.refresh();
        lines.extend(render_log_state(&log));
    }
    lines.push("end".into());
    lines
}

#[test]
fn reader_eventlog_lean_oracle_refresh_rotate_snapshot() {
    let script = [
        "A 1 61",
        "RO 0",
        "A 2 62",
        "RF 0",
        "RR 0 0 8",
        "S 1 61",
        "RL 0",
        "M 40",
        "A 3 63",
        "A 4 64",
        "RF 0",
        "RR 0 1 8",
        "TF 00000000000000000001.fglog.tmp 00",
        "RF 0",
        "P 32",
        "RF 0",
    ];
    let lean_lines = run_lean(&lean_script(&script));
    let oracle_lines = run_reader_oracle(&script);
    let disk_lines = run_disk_reader_script(&script);
    assert_eq!(lean_lines, oracle_lines);
    assert_eq!(disk_lines, lean_lines);
}

#[test]
fn reader_memory_refresh_rotate_snapshot() {
    let script = [
        "A 1 61", "RO 0", "A 2 62", "RF 0", "RR 0 0 8", "S 1 61", "RL 0", "M 40", "A 3 63",
        "A 4 64", "RF 0", "RR 0 1 8",
    ];
    let lean_lines = run_lean(&lean_script(&script));
    let memory_lines = run_memory_reader_script(&script);
    assert_eq!(memory_lines, lean_lines);
}

#[test]
fn reader_refresh_matches_fresh_open() {
    let dir = tempdir::temp_dir("reader-match");
    let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let mut reader = EventLogReader::open_dir(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
    log.append(2, b"b").unwrap_or_else(|e| panic!("{e:?}"));
    assert!(reader.refresh().unwrap_or_else(|e| panic!("{e:?}")));
    let fresh = EventLogReader::open_dir(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(
        reader.iter_all().unwrap_or_else(|e| panic!("{e:?}")),
        fresh.iter_all().unwrap_or_else(|e| panic!("{e:?}"))
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn reader_never_creates_lock_or_mutates() {
    let dir = tempdir::temp_dir("reader-ro");
    {
        let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
    }
    let before = std::fs::read(dir.join("log").join("00000000000000000001.fglog"))
        .unwrap_or_else(|e| panic!("{e:?}"));
    let mut reader = EventLogReader::open_dir(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let _ = reader.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    let _ = reader.refresh().unwrap_or_else(|e| panic!("{e:?}"));
    let _ = reader.load_snapshot().unwrap_or_else(|e| panic!("{e:?}"));
    let after = std::fs::read(dir.join("log").join("00000000000000000001.fglog"))
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(before, after);
    let missing = tempdir::temp_dir("reader-missing");
    let err = EventLogReader::open_dir(&missing);
    assert!(matches!(err, Err(LogError::NotFound)));
    assert!(!missing.join("LOCK").exists());
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&missing);
}
