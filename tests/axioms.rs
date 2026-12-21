use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const SOURCES: [&str; 6] = [
    include_str!("lean/EventLog.lean"),
    include_str!("lean/Index.lean"),
    include_str!("lean/Segments.lean"),
    include_str!("lean/Snapshot.lean"),
    include_str!("lean/Reader.lean"),
    include_str!("lean/Trace.lean"),
];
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
    ] {
        let src = repo_root().join("tests/lean").join(name);
        let text = fs::read_to_string(&src).unwrap_or_else(|e| panic!("{e:?}"));
        fs::write(dir.join(name), text).unwrap_or_else(|e| panic!("{e:?}"));
    }
    let event = Command::new("lean")
        .arg("--root")
        .arg(dir)
        .arg("-o")
        .arg(dir.join("EventLog.olean"))
        .arg(dir.join("EventLog.lean"))
        .output()
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(
        event.status.success(),
        "{}",
        String::from_utf8_lossy(&event.stderr)
    );
    let index = Command::new("lean")
        .env("LEAN_PATH", dir)
        .arg("--root")
        .arg(dir)
        .arg("-o")
        .arg(dir.join("Index.olean"))
        .arg(dir.join("Index.lean"))
        .output()
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(
        index.status.success(),
        "{}",
        String::from_utf8_lossy(&index.stderr)
    );
    let segments = Command::new("lean")
        .env("LEAN_PATH", dir)
        .arg("--root")
        .arg(dir)
        .arg("-o")
        .arg(dir.join("Segments.olean"))
        .arg(dir.join("Segments.lean"))
        .output()
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(
        segments.status.success(),
        "{}",
        String::from_utf8_lossy(&segments.stderr)
    );
    let snapshot = Command::new("lean")
        .env("LEAN_PATH", dir)
        .arg("--root")
        .arg(dir)
        .arg("-o")
        .arg(dir.join("Snapshot.olean"))
        .arg(dir.join("Snapshot.lean"))
        .output()
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(
        snapshot.status.success(),
        "{}",
        String::from_utf8_lossy(&snapshot.stderr)
    );
    let reader = Command::new("lean")
        .env("LEAN_PATH", dir)
        .arg("--root")
        .arg(dir)
        .arg("-o")
        .arg(dir.join("Reader.olean"))
        .arg(dir.join("Reader.lean"))
        .output()
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(
        reader.status.success(),
        "{}",
        String::from_utf8_lossy(&reader.stderr)
    );
}

fn run_lean(source: String) -> Vec<String> {
    let dir = std::env::temp_dir().join("flygraph-db-lean-axioms");
    let _ = fs::create_dir_all(&dir);
    compile_modules(&dir);
    let check = dir.join("Check.lean");
    fs::write(&check, source).unwrap_or_else(|e| panic!("{e:?}"));
    let output = Command::new("lean")
        .env("LEAN_PATH", &dir)
        .arg("--root")
        .arg(&dir)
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

fn theorem_names() -> Vec<String> {
    let mut names = Vec::new();
    for source in SOURCES {
        names.extend(column0_theorems(source));
    }
    assert!(!names.is_empty());
    names
}

fn assert_standard_axioms(names: &[String]) {
    let mut source = String::from("import Reader\n");
    for name in names {
        source.push_str(&format!("#print axioms EventLogSpec.{name}\n"));
    }
    let reports = run_lean(source);
    assert_eq!(reports.len(), names.len(), "{reports:#?}");
    for report in &reports {
        for axiom in axioms_of(report) {
            assert!(STANDARD_AXIOMS.contains(&axiom), "{report}");
        }
    }
}

#[test]
fn lean_toolchain_and_axioms() {
    assert_lean_version();
    assert_forbidden_tokens();
    let names = theorem_names();
    assert_standard_axioms(&names);
}

#[test]
fn repository_has_zero_comments() {
    let mut hits = Vec::new();
    walk(&repo_root(), &mut hits);
    assert!(hits.is_empty(), "{hits:#?}");
}
