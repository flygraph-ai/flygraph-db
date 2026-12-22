#![forbid(unsafe_code)]
#[allow(dead_code)]
#[allow(clippy::cognitive_complexity)]
#[path = "../../../tests/oracle/mod.rs"]
mod oracle;

use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::time::{SystemTime, UNIX_EPOCH};

use flygraph_db_graph::{GraphReader, GraphStore, WriteOp, encode_graph_op};
use oracle::graph::{
    GraphState as OracleState, VocabAction, WriteOp as OracleOp, decode_graph_op,
    encode_graph_op as oracle_encode, encode_graph_state, implicit_genesis, project_graph_state,
};
use oracle::{Input, LogState, step_append_batch};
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

fn parse_hex(hex: &str) -> Vec<u8> {
    if hex == "-" {
        return Vec::new();
    }
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap_or_else(|e| panic!("{e:?}")))
        .collect()
}

fn sample_ops() -> Vec<WriteOp> {
    vec![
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
            value: None,
        },
        WriteOp::AddKind {
            kind: "link".into(),
        },
        WriteOp::RecordEdge {
            edge_id: "e1".into(),
            src: "n1".into(),
            dst: "n2".into(),
            kind: "link".into(),
        },
        WriteOp::AcquireClaim {
            node_id: "n1".into(),
            holder: "ann".into(),
            expires_at: 50,
            claim_id: "c1".into(),
        },
        WriteOp::TransferClaim {
            old_claim_id: "c1".into(),
            new_holder: "bob".into(),
            new_expires_at: 80,
            new_claim_id: "c2".into(),
        },
        WriteOp::RetireClaim {
            claim_id: "c2".into(),
        },
        WriteOp::RetireKind {
            kind: "link".into(),
        },
    ]
}

fn render_graph(s: &flygraph_db_graph::GraphState) -> Vec<String> {
    let mut lines = vec![format!(
        "graph {} {} {} {} {} {} {}",
        s.last_event_id(),
        s.last_recorded_at(),
        s.events().len(),
        s.vocab().len(),
        s.nodes().len(),
        s.edges().len(),
        s.claims().len()
    )];
    for e in s.events().iter().rev() {
        lines.push(format!("gevent {} {}", e.event_id, e.recorded_at));
    }
    let vocab = s.vocab();
    let split = vocab
        .iter()
        .position(|row| row.event_id != 1)
        .unwrap_or(vocab.len());
    for v in vocab[split..].iter().rev().chain(vocab[..split].iter()) {
        let action = match v.action {
            flygraph_db_graph::VocabAction::Add => "add",
            flygraph_db_graph::VocabAction::Retire => "retire",
        };
        lines.push(format!(
            "gvocab {} {} {} {}",
            v.event_id, v.kind, action, v.version
        ));
    }
    for n in s.nodes().iter().rev() {
        let value = n.value.clone().unwrap_or_else(|| "-".into());
        lines.push(format!(
            "gnode {} {} {} {}",
            n.event_id, n.node_id, n.kind, value
        ));
    }
    for e in s.edges().iter().rev() {
        lines.push(format!(
            "gedge {} {} {} {} {}",
            e.event_id, e.edge_id, e.src_node_id, e.dst_node_id, e.kind
        ));
    }
    for c in s.claims().iter().rev() {
        lines.push(format!(
            "gclaim {} {} {} {} {} {}",
            c.event_id, c.claim_id, c.node_id, c.holder, c.kind, c.expires_at
        ));
    }
    lines
}

fn render_oracle(s: &OracleState) -> Vec<String> {
    let mut lines = vec![format!(
        "graph {} {} {} {} {} {} {}",
        s.last_event_id(),
        s.last_recorded_at(),
        s.events.len(),
        s.vocab.len(),
        s.nodes.len(),
        s.edges.len(),
        s.claims.len()
    )];
    for e in &s.events {
        lines.push(format!("gevent {} {}", e.event_id, e.recorded_at));
    }
    for v in &s.vocab {
        let action = match v.action {
            VocabAction::Add => "add",
            VocabAction::Retire => "retire",
        };
        lines.push(format!(
            "gvocab {} {} {} {}",
            v.event_id, v.kind, action, v.version
        ));
    }
    for n in &s.nodes {
        let value = n.value.clone().unwrap_or_else(|| "-".into());
        lines.push(format!(
            "gnode {} {} {} {}",
            n.event_id, n.node_id, n.kind, value
        ));
    }
    for e in &s.edges {
        lines.push(format!(
            "gedge {} {} {} {} {}",
            e.event_id, e.edge_id, e.src_node_id, e.dst_node_id, e.kind
        ));
    }
    for c in &s.claims {
        lines.push(format!(
            "gclaim {} {} {} {} {} {}",
            c.event_id, c.claim_id, c.node_id, c.holder, c.kind, c.expires_at
        ));
    }
    lines
}

fn render_head(seq: u64, ts: Option<i64>, n: usize) -> Vec<String> {
    let ts = match ts {
        Some(t) => t.to_string(),
        None => "none".into(),
    };
    vec![format!("head {seq} {ts} {n}")]
}

fn oracle_error(err: oracle::LogError) -> String {
    match err {
        oracle::LogError::EmptyBatch => "error EmptyBatch".into(),
        oracle::LogError::ClockRewind => "error ClockRewind".into(),
        oracle::LogError::FrameTooLarge => "error FrameTooLarge".into(),
        oracle::LogError::SeqGap => "error SeqGap".into(),
        oracle::LogError::CorruptHeader => "error CorruptHeader".into(),
        oracle::LogError::BadVersion => "error BadVersion".into(),
        oracle::LogError::CorruptBody => "error CorruptBody".into(),
    }
}

fn run_oracle_script(script: &[&str]) -> Vec<String> {
    let mut log = LogState::empty();
    let mut t0 = 0i64;
    let mut snapshot: Option<(u64, Vec<u8>)> = None;
    let mut lines = render_head(log.last_seq(), log.last_timestamp(), log.events().len());
    for line in script {
        let parts: Vec<&str> = line.split(' ').collect();
        match parts.as_slice() {
            ["GT", t] => {
                t0 = t.parse().unwrap_or_else(|e| panic!("{e:?}"));
                lines.push("ok genesis".into());
            }
            ["GA", ts, hex] => {
                let payload = parse_hex(hex);
                if decode_graph_op(&payload).is_none() {
                    lines.push("error MalformedOp".into());
                } else {
                    match step_append_batch(
                        &log,
                        &[Input {
                            timestamp: ts.parse().unwrap_or_else(|e| panic!("{e:?}")),
                            payload,
                        }],
                    ) {
                        Ok(next) => {
                            log = next;
                            lines.push(format!("ok {}", log.last_seq()));
                        }
                        Err(err) => lines.push(oracle_error(err)),
                    }
                }
            }
            ["A", ts, hex] => {
                match step_append_batch(
                    &log,
                    &[Input {
                        timestamp: ts.parse().unwrap_or_else(|e| panic!("{e:?}")),
                        payload: parse_hex(hex),
                    }],
                ) {
                    Ok(next) => {
                        log = next;
                        lines.push(format!("ok {}", log.last_seq()));
                    }
                    Err(err) => lines.push(oracle_error(err)),
                }
            }
            ["GS"] => {
                let g = project_graph_state(t0, &log.events());
                snapshot = Some((log.last_seq(), encode_graph_state(&g)));
                lines.push(format!("ok snapshot {}", log.last_seq()));
            }
            ["GQ"] => {
                lines.extend(render_oracle(&project_graph_state(t0, &log.events())));
            }
            ["GL"] => match &snapshot {
                None => lines.extend(render_oracle(&project_graph_state(t0, &log.events()))),
                Some((through, bytes)) => match oracle::graph::decode_graph_state(bytes) {
                    None => lines.push("error CorruptSnapshot".into()),
                    Some(g) => {
                        let mut state = g;
                        for e in log.events() {
                            if e.seq > *through {
                                state = oracle::apply_payload(&state, e.timestamp, &e.payload);
                            }
                        }
                        lines.extend(render_oracle(&state));
                    }
                },
            },
            _ => panic!("bad script {line}"),
        }
        lines.extend(render_head(
            log.last_seq(),
            log.last_timestamp(),
            log.events().len(),
        ));
    }
    lines.push("end".into());
    lines
}

fn store_error(err: flygraph_db_graph::StoreError) -> String {
    match err {
        flygraph_db_graph::StoreError::Storage(msg) if msg.contains("ClockRewind") => {
            "error ClockRewind".into()
        }
        flygraph_db_graph::StoreError::Storage(msg) if msg.contains("EmptyBatch") => {
            "error EmptyBatch".into()
        }
        other => format!("error {other:?}"),
    }
}

fn run_store_script(script: &[&str]) -> Vec<String> {
    let dir = temp_dir("store-script");
    let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let mut t0 = 0i64;
    let mut lines = render_head(
        store.last_seq(),
        store.last_timestamp(),
        store.last_seq() as usize,
    );
    for line in script {
        let parts: Vec<&str> = line.split(' ').collect();
        match parts.as_slice() {
            ["GT", t] => {
                t0 = t.parse().unwrap_or_else(|e| panic!("{e:?}"));
                store.set_genesis(t0).unwrap_or_else(|e| panic!("{e:?}"));
                lines.push("ok genesis".into());
            }
            ["GA", ts, hex] => {
                let payload = parse_hex(hex);
                if flygraph_db_graph::decode_graph_op(&payload).is_none() {
                    lines.push("error MalformedOp".into());
                } else {
                    match store.append_raw(ts.parse().unwrap_or_else(|e| panic!("{e:?}")), &payload)
                    {
                        Ok(seq) => lines.push(format!("ok {seq}")),
                        Err(err) => lines.push(store_error(err)),
                    }
                }
            }
            ["A", ts, hex] => {
                match store.append_raw(
                    ts.parse().unwrap_or_else(|e| panic!("{e:?}")),
                    &parse_hex(hex),
                ) {
                    Ok(seq) => lines.push(format!("ok {seq}")),
                    Err(err) => lines.push(store_error(err)),
                }
            }
            ["GS"] => {
                store.write_snapshot().unwrap_or_else(|e| panic!("{e:?}"));
                lines.push(format!("ok snapshot {}", store.last_seq()));
            }
            ["GQ"] => {
                lines.extend(render_graph(store.graph_state()));
            }
            ["GL"] => {
                drop(store);
                store =
                    GraphStore::open_existing_with_t0(&dir, t0).unwrap_or_else(|e| panic!("{e:?}"));
                lines.extend(render_graph(store.graph_state()));
            }
            _ => panic!("bad script {line}"),
        }
        lines.extend(render_head(
            store.last_seq(),
            store.last_timestamp(),
            store.last_seq() as usize,
        ));
    }
    lines.push("end".into());
    let _ = fs::remove_dir_all(&dir);
    lines
}

fn lean_sources() -> [&'static str; 8] {
    [
        "EventLog.lean",
        "Index.lean",
        "Segments.lean",
        "Snapshot.lean",
        "Reader.lean",
        "FlygraphCore.lean",
        "GraphBridge.lean",
        "GraphTrace.lean",
    ]
}

fn lean_bin_fresh(bin: &std::path::Path, lean_dir: &std::path::Path) -> bool {
    let Ok(bin_meta) = std::fs::metadata(bin) else {
        return false;
    };
    let Ok(bin_time) = bin_meta.modified() else {
        return false;
    };
    lean_sources().iter().all(|name| {
        std::fs::metadata(lean_dir.join(name))
            .and_then(|meta| meta.modified())
            .map(|stamp| stamp <= bin_time)
            .unwrap_or(false)
    })
}

fn compile_lean_graph(dir: &std::path::Path, lean_dir: &std::path::Path) -> PathBuf {
    for name in lean_sources() {
        let src = std::fs::read_to_string(lean_dir.join(name)).unwrap_or_else(|e| panic!("{e:?}"));
        std::fs::write(dir.join(name), src).unwrap_or_else(|e| panic!("{e:?}"));
    }
    let compile = |name: &str, olean: bool, cfile: bool| {
        let mut cmd = Command::new("lean");
        if name != "EventLog.lean" && name != "FlygraphCore.lean" {
            cmd.env("LEAN_PATH", dir);
        }
        cmd.arg("--root").arg(dir);
        if olean {
            let stem = name.trim_end_matches(".lean");
            cmd.arg("-o").arg(dir.join(format!("{stem}.olean")));
        }
        if cfile {
            let stem = name.trim_end_matches(".lean");
            cmd.arg("-c").arg(dir.join(format!("{stem}.c")));
        }
        cmd.arg(dir.join(name));
        let output = cmd.output().unwrap_or_else(|e| panic!("{e:?}"));
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    };
    compile("EventLog.lean", true, true);
    compile("Index.lean", true, true);
    compile("Segments.lean", true, true);
    compile("Snapshot.lean", true, true);
    compile("Reader.lean", true, true);
    compile("FlygraphCore.lean", true, true);
    compile("GraphBridge.lean", true, true);
    compile("GraphTrace.lean", false, true);
    let bin = dir.join("graph-trace");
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
        .arg(dir.join("GraphTrace.c"))
        .output()
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(
        linked.status.success(),
        "{}",
        String::from_utf8_lossy(&linked.stderr)
    );
    bin
}

fn lean_graph_bin() -> &'static PathBuf {
    static BIN: OnceLock<PathBuf> = OnceLock::new();
    BIN.get_or_init(|| {
        let dir = std::env::temp_dir().join("flygraph-db-lean-graph-trace");
        let _ = std::fs::create_dir_all(&dir);
        let lean_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean");
        let lock = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(dir.join("build.lock"))
            .unwrap_or_else(|e| panic!("{e:?}"));
        lock.lock().unwrap_or_else(|e| panic!("{e:?}"));
        let bin = dir.join("graph-trace");
        let built = if lean_bin_fresh(&bin, &lean_dir) {
            bin
        } else {
            compile_lean_graph(&dir, &lean_dir)
        };
        lock.unlock().unwrap_or_else(|e| panic!("{e:?}"));
        built
    })
}

fn run_lean_graph(input: &str) -> Vec<String> {
    let mut child = Command::new(lean_graph_bin())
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

fn lean_script(script: &[&str]) -> String {
    let mut out = format!("1\n{}\n", script.len());
    for line in script {
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn sample_script() -> Vec<String> {
    let ops = sample_ops();
    let mut script: Vec<String> = vec!["GT 0".into()];
    for (i, op) in ops.iter().enumerate() {
        script.push(format!("GA {} {}", i + 1, hex_encode(&encode_graph_op(op))));
    }
    script.push("GQ".into());
    script.push("GS".into());
    script.push("GL".into());
    script.push("GA 20 00".into());
    script
}

#[test]
fn graph_trace_lean_oracle_store_replay_and_snapshot() {
    let script = sample_script();
    let refs: Vec<&str> = script.iter().map(String::as_str).collect();
    let lean_lines = run_lean_graph(&lean_script(&refs));
    let oracle_lines = run_oracle_script(&refs);
    let store_lines = run_store_script(&refs);
    assert_eq!(lean_lines, oracle_lines);
    assert_eq!(oracle_lines, store_lines);
}

fn arb_kind() -> impl Strategy<Value = String> {
    prop_oneof![
        Just("person".to_string()),
        Just("link".to_string()),
        Just("task".to_string()),
        Just("flygraph:lease".to_string()),
    ]
}

fn arb_id() -> impl Strategy<Value = String> {
    prop_oneof![
        Just("n1".to_string()),
        Just("n2".to_string()),
        Just("e1".to_string()),
        Just("c1".to_string()),
        Just("c2".to_string()),
    ]
}

fn arb_op() -> impl Strategy<Value = WriteOp> {
    prop_oneof![
        arb_kind().prop_map(|kind| WriteOp::AddKind { kind }),
        arb_kind().prop_map(|kind| WriteOp::RetireKind { kind }),
        (arb_id(), arb_kind(), proptest::option::of("[a-z]{0,3}")).prop_map(
            |(node_id, kind, value)| {
                WriteOp::RecordNode {
                    node_id,
                    kind,
                    value,
                }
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
        (arb_id(), "[a-z]{1,3}", 1i64..80, arb_id()).prop_map(
            |(node_id, holder, expires_at, claim_id)| {
                WriteOp::AcquireClaim {
                    node_id,
                    holder,
                    expires_at,
                    claim_id,
                }
            }
        ),
        arb_id().prop_map(|claim_id| WriteOp::RetireClaim { claim_id }),
        (arb_id(), "[a-z]{1,3}", 1i64..90, arb_id()).prop_map(
            |(old_claim_id, new_holder, new_expires_at, new_claim_id)| WriteOp::TransferClaim {
                old_claim_id,
                new_holder,
                new_expires_at,
                new_claim_id,
            }
        ),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]
    #[test]
    fn randomized_three_way_projection(ops in proptest::collection::vec((1i64..40, arb_op()), 1..10)) {
        let mut script: Vec<String> = vec!["GT 0".into()];
        for (ts, (_, op)) in (1i64..).zip(ops.iter()) {
            script.push(format!("GA {ts} {}", hex_encode(&encode_graph_op(op))));
        }
        script.push("GQ".into());
        script.push("GS".into());
        script.push(format!(
            "GA 50 {}",
            hex_encode(&encode_graph_op(&WriteOp::AddKind {
                kind: "extra".into()
            }))
        ));
        script.push("GL".into());
        script.push("GQ".into());
        let refs: Vec<&str> = script.iter().map(String::as_str).collect();
        let lean_lines = run_lean_graph(&lean_script(&refs));
        let oracle_lines = run_oracle_script(&refs);
        let store_lines = run_store_script(&refs);
        prop_assert_eq!(&lean_lines, &oracle_lines);
        prop_assert_eq!(&oracle_lines, &store_lines);
        let dir = temp_dir("reader-prop");
        let mut store = GraphStore::open(&dir).unwrap();
        let mut reader = {
            store.add_kind(1, "seed").unwrap();
            GraphReader::open_dir(&dir).unwrap()
        };
        for (i, (_, op)) in ops.iter().enumerate() {
            let _ = store.append_raw((i as i64) + 2, &encode_graph_op(op));
        }
        store.write_snapshot().unwrap();
        reader.refresh().unwrap();
        prop_assert_eq!(reader.graph_state(), store.graph_state());
        let _ = fs::remove_dir_all(&dir);
    }
}

#[test]
fn failed_ops_snapshot_script_matches_oracle() {
    let ops = [
        WriteOp::RetireKind {
            kind: "person".into(),
        },
        WriteOp::RetireKind {
            kind: "task".into(),
        },
        WriteOp::AddKind {
            kind: "task".into(),
        },
    ];
    let mut script: Vec<String> = vec!["GT 0".into()];
    for (i, op) in ops.iter().enumerate() {
        script.push(format!("GA {} {}", i + 1, hex_encode(&encode_graph_op(op))));
    }
    script.push("GQ".into());
    script.push("GS".into());
    script.push(format!(
        "GA 50 {}",
        hex_encode(&encode_graph_op(&WriteOp::AddKind {
            kind: "extra".into()
        }))
    ));
    script.push("GQ".into());
    script.push("GL".into());
    script.push("GQ".into());
    let refs: Vec<&str> = script.iter().map(String::as_str).collect();
    let oracle_lines = run_oracle_script(&refs);
    let store_lines = run_store_script(&refs);
    assert_eq!(oracle_lines, store_lines);
}

fn graph_lines(lines: &[String]) -> Vec<String> {
    let start = lines
        .iter()
        .rposition(|line| line.starts_with("graph "))
        .unwrap_or_else(|| panic!("missing graph"));
    let mut out = Vec::new();
    for line in &lines[start..] {
        if line.starts_with("head ") || line == "end" {
            break;
        }
        out.push(line.clone());
    }
    out
}

#[test]
fn acquire_record_retire_window_catch_up_matches_lean() {
    let seed = [
        WriteOp::AddKind {
            kind: "person".into(),
        },
        WriteOp::RecordNode {
            node_id: "n1".into(),
            kind: "person".into(),
            value: Some("ann".into()),
        },
    ];
    let window = [
        WriteOp::AcquireClaim {
            node_id: "n1".into(),
            holder: "ann".into(),
            expires_at: 80,
            claim_id: "c1".into(),
        },
        WriteOp::RecordNode {
            node_id: "n1".into(),
            kind: "person".into(),
            value: Some("held".into()),
        },
        WriteOp::RetireClaim {
            claim_id: "c1".into(),
        },
    ];
    let mut script: Vec<String> = vec!["GT 0".into()];
    for (i, op) in seed.iter().chain(window.iter()).enumerate() {
        script.push(format!("GA {} {}", i + 1, hex_encode(&encode_graph_op(op))));
    }
    script.push("GQ".into());
    let refs: Vec<&str> = script.iter().map(String::as_str).collect();
    let lean_lines = run_lean_graph(&lean_script(&refs));
    let dir = temp_dir("window-batch");
    let mut writer = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    writer.set_genesis(0).unwrap_or_else(|e| panic!("{e:?}"));
    for (i, op) in seed.iter().enumerate() {
        writer
            .append_raw((i as i64) + 1, &encode_graph_op(op))
            .unwrap_or_else(|e| panic!("{e:?}"));
    }
    let mut reader = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    reader.vocabulary().unwrap_or_else(|e| panic!("{e:?}"));
    for (i, op) in window.iter().enumerate() {
        writer
            .append_raw((seed.len() + i) as i64 + 1, &encode_graph_op(op))
            .unwrap_or_else(|e| panic!("{e:?}"));
    }
    #[cfg(all(
        feature = "compiled-replay-experiment",
        feature = "compiled-replay-hits"
    ))]
    flygraph_db_graph::compiled_replay_experiment::reset_hits();
    reader.vocabulary().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(render_graph(reader.graph_state()), graph_lines(&lean_lines));
    #[cfg(all(
        feature = "compiled-replay-experiment",
        feature = "compiled-replay-hits"
    ))]
    {
        let mode = std::env::var("FLYGRAPH_COMPILED_REPLAY").unwrap_or_default();
        if mode.eq_ignore_ascii_case("a") || mode.eq_ignore_ascii_case("b") {
            assert!(
                flygraph_db_graph::compiled_replay_experiment::hits() > 0,
                "compiled window count {}",
                flygraph_db_graph::compiled_replay_experiment::hits()
            );
        }
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn empty_log_is_implicit_genesis() {
    let store = GraphStore::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(store.graph_state(), &flygraph_db_graph::implicit_genesis(0));
    assert_eq!(
        flygraph_db_graph::encode_graph_state(store.graph_state()),
        encode_graph_state(&implicit_genesis(0))
    );
    assert_eq!(store.last_seq(), 0);
    let _ = OracleOp::AddKind { kind: "x".into() };
    let _ = oracle_encode;
}
