#![forbid(unsafe_code)]
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const SOURCES: [&str; 10] = [
    include_str!("lean/EventLog.lean"),
    include_str!("lean/Index.lean"),
    include_str!("lean/Segments.lean"),
    include_str!("lean/Snapshot.lean"),
    include_str!("lean/Reader.lean"),
    include_str!("lean/Trace.lean"),
    include_str!("lean/FlygraphCore.lean"),
    include_str!("lean/GraphBridge.lean"),
    include_str!("lean/GraphTrace.lean"),
    include_str!("lean/CompiledReplay.lean"),
];
const CORE_SHA256: &str = "471bdc079eca9cf264dd7d2a05e02ca7f94dcaade89a0e91d52cd5b6e5691c0c";
const STANDARD_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];
const FORBIDDEN: [&str; 10] = [
    "sorry",
    "admit",
    "axiom",
    "Mathlib",
    "Lake",
    "native_decide",
    "implemented_by",
    "extern",
    "unsafe",
    "bv_decide",
];

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn compile_modules(dir: &Path) {
    for name in [
        "EventLog.lean",
        "Index.lean",
        "Segments.lean",
        "Snapshot.lean",
        "Reader.lean",
        "Trace.lean",
        "FlygraphCore.lean",
        "GraphBridge.lean",
        "GraphTrace.lean",
        "CompiledReplay.lean",
    ] {
        let src = repo_root().join("tests/lean").join(name);
        let text = fs::read_to_string(&src).unwrap_or_else(|e| panic!("{e:?}"));
        fs::write(dir.join(name), text).unwrap_or_else(|e| panic!("{e:?}"));
    }
    for name in [
        "EventLog.lean",
        "Index.lean",
        "Segments.lean",
        "Snapshot.lean",
        "Reader.lean",
        "FlygraphCore.lean",
        "GraphBridge.lean",
        "CompiledReplay.lean",
    ] {
        let stem = name.trim_end_matches(".lean");
        let mut cmd = Command::new("lean");
        if name != "EventLog.lean" && name != "FlygraphCore.lean" {
            cmd.env("LEAN_PATH", dir);
        }
        let output = cmd
            .arg("--root")
            .arg(dir)
            .arg("-o")
            .arg(dir.join(format!("{stem}.olean")))
            .arg(dir.join(name))
            .output()
            .unwrap_or_else(|e| panic!("{e:?}"));
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

fn lean_build_dir() -> PathBuf {
    let dir = std::env::temp_dir().join("flygraph-db-lean-axioms");
    let _ = fs::create_dir_all(&dir);
    compile_modules(&dir);
    dir
}

fn run_lean(dir: &Path, source: String) -> Vec<String> {
    let check = dir.join("Check.lean");
    fs::write(&check, source).unwrap_or_else(|e| panic!("{e:?}"));
    let output = Command::new("lean")
        .env("LEAN_PATH", dir)
        .arg("--root")
        .arg(dir)
        .arg(&check)
        .output()
        .unwrap_or_else(|e| panic!("{e:?}"));
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    let err = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(output.status.success(), "lean failed:\n{text}{err}");
    text.lines().map(String::from).collect()
}

fn axioms_of(report: &str) -> Vec<&str> {
    match report.split_once("depends on axioms: [") {
        Some((_, list)) => list.trim_end_matches(']').split(", ").collect(),
        None => {
            assert!(
                report.ends_with("does not depend on any axioms"),
                "unexpected report: {report}"
            );
            Vec::new()
        }
    }
}

fn column0_theorems(source: &str) -> Vec<String> {
    source
        .lines()
        .filter(|line| line.starts_with("theorem "))
        .filter_map(|line| {
            line.trim_start_matches("theorem ")
                .split(|c: char| c.is_whitespace() || "(:{[".contains(c))
                .next()
                .map(str::to_string)
        })
        .collect()
}

fn scan_comments(path: &Path, text: &str) -> Vec<String> {
    let mut hits = Vec::new();
    let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
    if name == "Cargo.lock" {
        return hits;
    }
    let ext = path.extension().and_then(|s| s.to_str()).unwrap_or("");
    match ext {
        "rs" => scan_rust(path, text, &mut hits),
        "lean" => scan_lean(path, text, &mut hits),
        "toml" => scan_hash(path, text, &mut hits, "toml"),
        "yml" | "yaml" => scan_hash(path, text, &mut hits, "yaml"),
        "sh" => scan_shell(path, text, &mut hits),
        _ => {}
    }
    hits
}

fn scan_rust(path: &Path, text: &str, hits: &mut Vec<String>) {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            hits.push(format!("{}: rust line comment", path.display()));
            break;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            hits.push(format!("{}: rust block comment", path.display()));
            break;
        }
        i += 1;
    }
}

fn scan_lean(path: &Path, text: &str, hits: &mut Vec<String>) {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            hits.push(format!("{}: lean line comment", path.display()));
            break;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            hits.push(format!("{}: lean block comment", path.display()));
            break;
        }
        i += 1;
    }
}

fn scan_hash(path: &Path, text: &str, hits: &mut Vec<String>, kind: &str) {
    for (idx, line) in text.lines().enumerate() {
        let mut quote = None;
        let chars: Vec<char> = line.chars().collect();
        let mut i = 0;
        while i < chars.len() {
            let c = chars[i];
            if let Some(q) = quote {
                if c == '\\' && q == '"' {
                    i += 2;
                    continue;
                }
                if c == q {
                    quote = None;
                }
                i += 1;
                continue;
            }
            if c == '"' || c == '\'' {
                quote = Some(c);
                i += 1;
                continue;
            }
            if c == '#' {
                hits.push(format!("{}:{}: {kind} comment", path.display(), idx + 1));
                break;
            }
            i += 1;
        }
    }
}

fn scan_shell(path: &Path, text: &str, hits: &mut Vec<String>) {
    for (idx, line) in text.lines().enumerate() {
        if idx == 0 && line.starts_with("#!") {
            continue;
        }
        if line.contains('#') {
            hits.push(format!("{}:{}: shell comment", path.display(), idx + 1));
        }
    }
}

fn walk(dir: &Path, hits: &mut Vec<String>) {
    let entries = fs::read_dir(dir).unwrap_or_else(|e| panic!("{e:?}"));
    for entry in entries {
        let entry = entry.unwrap_or_else(|e| panic!("{e:?}"));
        let path = entry.path();
        let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if name == ".git" || name == "target" {
            continue;
        }
        if path.is_dir() {
            walk(&path, hits);
            continue;
        }
        if name == "FlygraphCore.lean" {
            continue;
        }
        if let Ok(text) = fs::read_to_string(&path) {
            hits.extend(scan_comments(&path, &text));
        }
    }
}

fn assert_lean_version() {
    let toolchain =
        fs::read_to_string(repo_root().join("lean-toolchain")).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(toolchain.trim(), "leanprover/lean4:v4.37.1");
    let version = Command::new("lean")
        .arg("--version")
        .output()
        .unwrap_or_else(|e| panic!("{e:?}"));
    let text = String::from_utf8_lossy(&version.stdout);
    assert!(text.contains("version 4.37.1"), "{text}");
}

fn assert_forbidden_tokens() {
    for source in SOURCES {
        for token in FORBIDDEN {
            assert!(
                !source
                    .split(|c: char| !c.is_alphanumeric() && c != '_')
                    .any(|w| w == token),
                "forbidden token {token}"
            );
        }
    }
}

fn theorem_names(source: &str) -> Vec<String> {
    let names = column0_theorems(source);
    assert!(!names.is_empty());
    names
}

fn assert_standard_axioms(dir: &Path, import: &str, namespace: &str, names: &[String]) {
    let mut source = format!("import {import}\n");
    for name in names {
        source.push_str(&format!("#print axioms {namespace}.{name}\n"));
    }
    let reports = run_lean(dir, source);
    assert_eq!(reports.len(), names.len(), "{reports:#?}");
    for report in &reports {
        for axiom in axioms_of(report) {
            assert!(STANDARD_AXIOMS.contains(&axiom), "{report}");
        }
    }
}

fn assert_core_sha256() {
    let path = repo_root().join("tests/lean/FlygraphCore.lean");
    let output = Command::new("sha256sum")
        .arg(&path)
        .output()
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(output.status.success());
    let text = String::from_utf8_lossy(&output.stdout);
    let hash = text.split_whitespace().next().unwrap_or("");
    assert_eq!(hash, CORE_SHA256);
}

fn revised_lean_files() -> Vec<PathBuf> {
    let dir = repo_root().join("tests/lean/revised");
    let mut files = Vec::new();
    let entries = fs::read_dir(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    for entry in entries {
        let path = entry.unwrap_or_else(|e| panic!("{e:?}")).path();
        let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if name.ends_with(".lean") {
            files.push(path);
        }
    }
    files.sort();
    assert!(!files.is_empty());
    files
}

fn assert_forbidden_in(source: &str) {
    for token in FORBIDDEN {
        assert!(
            !source
                .split(|c: char| !c.is_alphanumeric() && c != '_')
                .any(|w| w == token),
            "forbidden token {token}"
        );
    }
}

fn compile_revised_file(dir: &Path, src: &Path) {
    let name = src
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or_else(|| panic!("revised file name"));
    let text = fs::read_to_string(src).unwrap_or_else(|e| panic!("{e:?}"));
    fs::write(dir.join(name), text).unwrap_or_else(|e| panic!("{e:?}"));
    let stem = name.trim_end_matches(".lean");
    let output = Command::new("lean")
        .env("LEAN_PATH", dir)
        .arg("--root")
        .arg(dir)
        .arg("-o")
        .arg(dir.join(format!("{stem}.olean")))
        .arg(dir.join(name))
        .output()
        .unwrap_or_else(|e| panic!("{e:?}"));
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success() && stdout.is_empty() && stderr.is_empty(),
        "{stdout}{stderr}"
    );
}

fn module_axiom_source(module: &str) -> String {
    format!(
        "import Lean\nimport {module}\nopen Lean Elab Command\nrun_cmd do\n  let env ← getEnv\n  let some idx := env.getModuleIdx? `{module} | throwError \"missing module\"\n  let names := env.constants.fold (init := (#[] : Array Name)) fun acc name _ =>\n    if env.getModuleIdxFor? name == some idx then acc.push name else acc\n  for name in names do\n    let some info := env.find? name | throwError \"missing declaration\"\n    match info with\n    | .axiomInfo _ => throwError \"module declares an axiom\"\n    | _ => pure ()\n    let axs ← collectAxioms name\n    for a in axs do\n      unless a == `propext || a == `Classical.choice || a == `Quot.sound do\n        throwError \"nonstandard axiom\"\n"
    )
}

fn assert_module_axioms(dir: &Path, module: &str) {
    let check = dir.join("Check.lean");
    fs::write(&check, module_axiom_source(module)).unwrap_or_else(|e| panic!("{e:?}"));
    let output = Command::new("lean")
        .env("LEAN_PATH", dir)
        .arg("--root")
        .arg(dir)
        .arg(&check)
        .output()
        .unwrap_or_else(|e| panic!("{e:?}"));
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success() && stdout.is_empty() && stderr.is_empty(),
        "{stdout}{stderr}"
    );
}

fn assert_revised_axioms(dir: &Path) {
    for src in revised_lean_files() {
        let text = fs::read_to_string(&src).unwrap_or_else(|e| panic!("{e:?}"));
        assert_forbidden_in(&text);
        compile_revised_file(dir, &src);
        let file_name = src.file_name().and_then(|s| s.to_str()).unwrap_or("");
        let module = file_name.trim_end_matches(".lean");
        assert_module_axioms(dir, module);
    }
}

#[test]
fn lean_toolchain_and_axioms() {
    assert_lean_version();
    assert_forbidden_tokens();
    assert_core_sha256();
    let mut event_names = Vec::new();
    for source in &SOURCES[..5] {
        event_names.extend(column0_theorems(source));
    }
    assert!(!event_names.is_empty());
    let dir = lean_build_dir();
    assert_standard_axioms(&dir, "Reader", "EventLogSpec", &event_names);
    assert_standard_axioms(
        &dir,
        "FlygraphCore",
        "GraphStoreSpec",
        &theorem_names(SOURCES[6]),
    );
    assert_standard_axioms(
        &dir,
        "GraphBridge",
        "GraphBridge",
        &theorem_names(SOURCES[7]),
    );
    assert_standard_axioms(
        &dir,
        "CompiledReplay",
        "CompiledReplay",
        &theorem_names(SOURCES[9]),
    );
    assert_revised_axioms(&dir);
}

#[test]
fn repository_has_zero_comments() {
    let mut hits = Vec::new();
    walk(&repo_root(), &mut hits);
    assert!(hits.is_empty(), "{hits:#?}");
}
