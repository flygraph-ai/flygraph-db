#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};

const HOOK: &str = "crates/flygraph-db-graph/benches/arena/fullsync_hook.rs";
const ARENA: &str = "crates/flygraph-db-graph/benches/arena.rs";
const CHECK: &str = "tests/unsafe_code.rs";

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn compact(text: &str) -> String {
    text.chars()
        .filter(|c| !c.is_whitespace() && *c != '"' && *c != '\'')
        .collect()
}

fn read_text(path: &Path) -> String {
    String::from_utf8_lossy(&fs::read(path).unwrap_or_else(|e| panic!("{}: {e:?}", path.display())))
        .into_owned()
}

fn skip_entry(path: &Path) -> bool {
    let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
    path.is_symlink() || name == ".git" || name == "target"
}

fn collect(dir: &Path, files: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).unwrap_or_else(|e| panic!("{e:?}")) {
        let path = entry.unwrap_or_else(|e| panic!("{e:?}")).path();
        if skip_entry(&path) {
            continue;
        } else if path.is_dir() {
            collect(&path, files);
        } else if path.is_file() {
            files.push(path);
        }
    }
}

fn relaxed_uses(text: &str) -> usize {
    text.match_indices("unsafe_code")
        .filter(|(at, _)| {
            let before = compact(&text[..*at]);
            !(before.ends_with("deny(") || before.ends_with("forbid("))
        })
        .count()
}

fn push_folder_roots(dir: &Path, roots: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries {
        let path = entry.unwrap_or_else(|e| panic!("{e:?}")).path();
        if skip_entry(&path) {
            continue;
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            roots.push(path);
        } else if path.join("main.rs").is_file() {
            roots.push(path.join("main.rs"));
        }
    }
}

fn push_manifest_roots(pkg: &Path, roots: &mut Vec<PathBuf>) {
    for line in read_text(&pkg.join("Cargo.toml")).lines() {
        let packed = compact(line);
        let Some(at) = packed.find("path=") else {
            continue;
        };
        let path = pkg.join(packed[at + 5..].split([',', '}']).next().unwrap_or(""));
        if path.extension().is_some_and(|ext| ext == "rs") && path.is_file() {
            roots.push(path);
        }
    }
}

fn target_roots(pkg: &Path) -> Vec<PathBuf> {
    let mut roots = Vec::new();
    for rel in ["src/lib.rs", "src/main.rs", "build.rs"] {
        if pkg.join(rel).is_file() {
            roots.push(pkg.join(rel));
        }
    }
    for folder in ["src/bin", "tests", "benches", "examples"] {
        push_folder_roots(&pkg.join(folder), &mut roots);
    }
    push_manifest_roots(pkg, &mut roots);
    roots
}

fn member_dirs(manifest: &str) -> Vec<PathBuf> {
    let packed = compact(manifest);
    let start = packed
        .find("members=[")
        .unwrap_or_else(|| panic!("workspace members missing"));
    packed[start + 9..]
        .split(']')
        .next()
        .unwrap_or("")
        .split(',')
        .filter(|name| !name.is_empty())
        .map(|name| root().join(name))
        .collect()
}

#[test]
fn relaxed_unsafe_code_stays_in_the_hook() {
    let base = root();
    let hook = base.join(HOOK);
    let mut files = Vec::new();
    collect(&base, &mut files);
    for path in files {
        let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
        if path == base.join(CHECK) || ext == "toml" || ext == "md" {
            continue;
        }
        assert_eq!(
            relaxed_uses(&read_text(&path)),
            usize::from(path == hook) * 2,
            "{}",
            path.display()
        );
    }
    assert!(hook.is_file(), "{HOOK} is missing");
}

#[test]
fn every_package_target_forbids_unsafe_code() {
    let manifest = read_text(&root().join("Cargo.toml"));
    let packed = compact(&manifest);
    assert!(packed.contains("[workspace.lints.rust]") && packed.contains("unsafe_code=deny"));
    for pkg in member_dirs(&manifest) {
        let pkg_manifest = compact(&read_text(&pkg.join("Cargo.toml")));
        assert!(
            pkg_manifest.contains("[lints]workspace=true")
                || pkg_manifest.contains("lints.workspace=true"),
            "{}",
            pkg.display()
        );
        for path in target_roots(&pkg) {
            if path != root().join(ARENA) {
                assert!(
                    read_text(&path).contains("#![forbid(unsafe_code)]"),
                    "{} must forbid unsafe_code",
                    path.display()
                );
            }
        }
    }
}
