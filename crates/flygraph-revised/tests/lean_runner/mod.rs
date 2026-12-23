#![forbid(unsafe_code)]
#![allow(dead_code)]

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;

use crate::oracle::{LogEvent, hex_payload, render_outcome, replay};

pub fn lean_sources() -> [&'static str; 12] {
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

pub fn lean_file_name(name: &str) -> &str {
    Path::new(name)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or(name)
}

fn io_err(err: std::io::Error) -> String {
    format!("{err:?}")
}

fn copy_lean_sources(dir: &Path, lean_dir: &Path) -> Result<(), String> {
    for name in lean_sources() {
        let src = fs::read_to_string(lean_dir.join(name)).map_err(io_err)?;
        fs::write(dir.join(lean_file_name(name)), src).map_err(io_err)?;
    }
    Ok(())
}

fn compile_one(dir: &Path, name: &str, olean: bool, cfile: bool) -> Result<(), String> {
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
    let output = cmd.output().map_err(io_err)?;
    if output.status.success() {
        Ok(())
    } else {
        Err(String::from_utf8_lossy(&output.stderr).into_owned())
    }
}

pub fn lean_version() -> String {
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

pub fn stamp_path(dir: &Path) -> PathBuf {
    dir.join("lean-version.txt")
}

fn write_lean_stamp(dir: &Path) -> Result<(), String> {
    fs::write(stamp_path(dir), lean_version()).map_err(io_err)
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

pub fn begin_lean_rebuild(dir: &Path, lean_dir: &Path) {
    invalidate_lean_cache(dir);
    copy_lean_sources(dir, lean_dir).unwrap_or_else(|e| panic!("{e}"));
}

fn compile_all(dir: &Path) -> Result<(), String> {
    for name in lean_sources() {
        compile_one(dir, name, true, true)?;
    }
    Ok(())
}

fn link_trace(dir: &Path) -> Result<PathBuf, String> {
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
        .map_err(io_err)?;
    if linked.status.success() {
        Ok(bin)
    } else {
        Err(String::from_utf8_lossy(&linked.stderr).into_owned())
    }
}

fn compile_lean_trace(dir: &Path, lean_dir: &Path) -> Result<PathBuf, String> {
    invalidate_lean_cache(dir);
    copy_lean_sources(dir, lean_dir)?;
    compile_all(dir)?;
    let bin = link_trace(dir)?;
    write_lean_stamp(dir)?;
    Ok(bin)
}

pub fn lean_bin_fresh(dir: &Path, bin: &Path, lean_dir: &Path) -> bool {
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

fn lock_build(dir: &Path) -> Result<fs::File, String> {
    fs::OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(dir.join("build.lock"))
        .map_err(io_err)
}

fn build_or_reuse(dir: &Path, lean_dir: &Path) -> Result<PathBuf, String> {
    let lock = lock_build(dir)?;
    lock.lock().map_err(io_err)?;
    let bin = dir.join("r8-trace");
    let built = if lean_bin_fresh(dir, &bin, lean_dir) {
        Ok(bin)
    } else {
        compile_lean_trace(dir, lean_dir)
    };
    lock.unlock().map_err(io_err)?;
    built
}

fn build_lean_trace() -> Result<PathBuf, String> {
    let dir = std::env::temp_dir().join("flygraph-revised-lean-trace");
    fs::create_dir_all(&dir).map_err(io_err)?;
    let lean_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean");
    build_or_reuse(&dir, &lean_dir)
}

pub fn lean_trace_bin() -> &'static PathBuf {
    static BIN: OnceLock<Result<PathBuf, String>> = OnceLock::new();
    match BIN.get_or_init(build_lean_trace) {
        Ok(path) => path,
        Err(err) => panic!("{err}"),
    }
}

pub fn lean_input(logs: &[Vec<LogEvent>]) -> String {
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

fn write_stdin(mut stdin: std::process::ChildStdin, payload: Vec<u8>) {
    let _ = stdin.write_all(&payload);
}

pub fn run_lean_raw(input: &str) -> std::process::Output {
    let mut child = Command::new(lean_trace_bin())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("{e:?}"));
    let stdin = child.stdin.take().unwrap_or_else(|| panic!("stdin"));
    let payload = input.as_bytes().to_vec();
    let writer = std::thread::spawn(move || write_stdin(stdin, payload));
    let output = child.wait_with_output().unwrap_or_else(|e| panic!("{e:?}"));
    writer.join().unwrap_or_else(|_| panic!("stdin writer"));
    output
}

pub fn run_lean(logs: &[Vec<LogEvent>]) -> Vec<String> {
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

pub fn oracle_lines(logs: &[Vec<LogEvent>]) -> Vec<String> {
    let mut lines = Vec::new();
    for log in logs {
        lines.extend(render_outcome(&replay(log)));
    }
    lines
}

pub fn assert_match(logs: &[Vec<LogEvent>]) {
    let lean_lines = run_lean(logs);
    let oracle_out = oracle_lines(logs);
    assert_eq!(lean_lines, oracle_out);
}

pub fn assert_match_batched(logs: &[Vec<LogEvent>], batch: usize) {
    for chunk in logs.chunks(batch) {
        assert_match(chunk);
    }
}
