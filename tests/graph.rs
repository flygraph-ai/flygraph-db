#![forbid(unsafe_code)]
#[allow(dead_code)]
#[allow(clippy::cognitive_complexity)]
mod oracle;

use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::OnceLock;

use flygraph_db::EventLog;
use oracle::graph::{
    GraphState, WriteOp, decode_graph_op, decode_graph_state, encode_graph_op, encode_graph_state,
    implicit_genesis, project_graph_state, replay_core,
};
use oracle::{Input, LogState, step_append_batch};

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

#[test]
fn graph_op_codec_roundtrip_all_mutations() {
    for op in sample_ops() {
        let bytes = encode_graph_op(&op);
        assert_eq!(decode_graph_op(&bytes), Some(op));
    }
}

#[test]
fn graph_op_codec_rejects_malformed() {
    assert_eq!(decode_graph_op(&[]), None);
    assert_eq!(decode_graph_op(&[7]), None);
    let op = WriteOp::AddKind {
        kind: "person".into(),
    };
    let bytes = encode_graph_op(&op);
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert_eq!(decode_graph_op(&trailing), None);
    assert_eq!(decode_graph_op(&bytes[..bytes.len() - 1]), None);
}

#[test]
fn graph_snapshot_codec_roundtrip() {
    let ops: Vec<(i64, WriteOp)> = sample_ops()
        .into_iter()
        .enumerate()
        .map(|(i, op)| ((i as i64) + 1, op))
        .collect();
    let state = replay_core(0, &ops);
    let bytes = encode_graph_state(&state);
    assert_eq!(decode_graph_state(&bytes), Some(state.clone()));
    assert_eq!(decode_graph_state(&bytes[..bytes.len() - 1]), None);
    let mut trailing = bytes;
    trailing.push(1);
    assert_eq!(decode_graph_state(&trailing), None);
    let genesis = implicit_genesis(0);
    assert_eq!(
        decode_graph_state(&encode_graph_state(&genesis)),
        Some(genesis)
    );
}

#[test]
fn empty_log_projects_implicit_genesis() {
    let state = project_graph_state(0, &[]);
    assert_eq!(state, implicit_genesis(0));
    assert_eq!(state.last_event_id(), 1);
    assert!(state.kind_active("flygraph:retired"));
    assert!(state.kind_active("flygraph:lease"));
}

fn oracle_log_from_ops(ops: &[(i64, WriteOp)]) -> LogState {
    let mut state = LogState::empty();
    for (ts, op) in ops {
        state = step_append_batch(
            &state,
            &[Input {
                timestamp: *ts,
                payload: encode_graph_op(op),
            }],
        )
        .unwrap_or_else(|e| panic!("{e:?}"));
    }
    state
}

fn render_graph(s: &GraphState) -> Vec<String> {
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
            oracle::graph::VocabAction::Add => "add",
            oracle::graph::VocabAction::Retire => "retire",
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

fn render_head(state: &LogState) -> Vec<String> {
    let ts = match state.last_timestamp() {
        Some(t) => t.to_string(),
        None => "none".into(),
    };
    vec![format!(
        "head {} {} {}",
        state.last_seq(),
        ts,
        state.events().len()
    )]
}

fn run_oracle_script(script: &[&str]) -> Vec<String> {
    let mut log = LogState::empty();
    let mut t0 = 0i64;
    let mut snapshot: Option<(u64, Vec<u8>)> = None;
    let mut lines = render_head(&log);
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
                lines.extend(render_graph(&project_graph_state(t0, &log.events())));
            }
            ["GL"] => match &snapshot {
                None => lines.extend(render_graph(&project_graph_state(t0, &log.events()))),
                Some((through, bytes)) => match decode_graph_state(bytes) {
                    None => lines.push("error CorruptSnapshot".into()),
                    Some(g) => {
                        let mut state = g;
                        for e in log.events() {
                            if e.seq > *through {
                                state = oracle::apply_payload(&state, e.timestamp, &e.payload);
                            }
                        }
                        lines.extend(render_graph(&state));
                    }
                },
            },
            _ => panic!("bad script {line}"),
        }
        lines.extend(render_head(&log));
    }
    lines.push("end".into());
    lines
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
        let lean_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/lean");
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

#[test]
fn graph_trace_lean_oracle_replay_and_snapshot() {
    let ops = sample_ops();
    let mut script: Vec<String> = vec!["GT 0".into()];
    for (i, op) in ops.iter().enumerate() {
        script.push(format!("GA {} {}", i + 1, hex_encode(&encode_graph_op(op))));
    }
    script.push("GQ".into());
    script.push("GS".into());
    script.push("GL".into());
    script.push("GA 20 00".into());
    let refs: Vec<&str> = script.iter().map(String::as_str).collect();
    let lean_lines = run_lean_graph(&lean_script(&refs));
    let oracle_lines = run_oracle_script(&refs);
    assert_eq!(lean_lines, oracle_lines);
}

#[test]
fn graph_projection_matches_core_replay_and_rust_log() {
    let ops: Vec<(i64, WriteOp)> = sample_ops()
        .into_iter()
        .enumerate()
        .map(|(i, op)| ((i as i64) + 1, op))
        .collect();
    let core = replay_core(0, &ops);
    let log = oracle_log_from_ops(&ops);
    let projected = project_graph_state(0, &log.events());
    assert_eq!(projected, core);
    assert_eq!(projected.last_event_id(), ops.len() as u64 + 1);
    assert_eq!(log.last_seq(), ops.len() as u64);
    let mut rust = EventLog::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
    for (ts, op) in &ops {
        rust.append(*ts, &encode_graph_op(op))
            .unwrap_or_else(|e| panic!("{e:?}"));
    }
    let rust_events: Vec<oracle::Event> = rust
        .iter_all()
        .unwrap_or_else(|e| panic!("{e:?}"))
        .into_iter()
        .map(|e| oracle::Event {
            seq: e.id.0,
            timestamp: e.timestamp,
            payload: e.payload,
        })
        .collect();
    assert_eq!(project_graph_state(0, &rust_events), core);
}
