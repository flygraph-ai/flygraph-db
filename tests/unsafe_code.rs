use std::fs;
use std::path::{Path, PathBuf};

const HOOK: &str = "crates/flygraph-db-graph/benches/arena/fullsync_hook.rs";
const HOOK_UNSAFE: usize = 3;
const HOOK_ALLOW: usize = 2;
const LINT: &str = "unsafe_code";
const KEYWORD: &str = "unsafe";

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn is_ident(byte: u8) -> bool {
    byte == b'_' || byte.is_ascii_alphanumeric() || !byte.is_ascii()
}

fn byte_at(bytes: &[u8], at: usize) -> u8 {
    bytes.get(at).copied().unwrap_or(0)
}

fn skip_quoted(bytes: &[u8], open: usize, quote: u8) -> usize {
    let mut at = open + 1;
    while at < bytes.len() && bytes[at] != quote {
        at += if bytes[at] == b'\\' { 2 } else { 1 };
    }
    at + 1
}

fn skip_raw_string(bytes: &[u8], start: usize) -> Option<usize> {
    let hashes = bytes[start..].iter().take_while(|b| **b == b'#').count();
    let open = start + hashes;
    if byte_at(bytes, open) != b'"' {
        return None;
    }
    let mut close = vec![b'"'];
    close.resize(hashes + 1, b'#');
    let body = open + 1;
    let found = bytes[body..]
        .windows(close.len())
        .position(|window| window == close.as_slice());
    Some(found.map_or(bytes.len(), |offset| body + offset + close.len()))
}

fn skip_apostrophe(bytes: &[u8], open: usize) -> usize {
    if byte_at(bytes, open + 1) == b'\\' {
        return skip_quoted(bytes, open, b'\'');
    }
    let mut end = open + 2;
    while byte_at(bytes, end) & 0xC0 == 0x80 {
        end += 1;
    }
    if byte_at(bytes, end) == b'\'' {
        end + 1
    } else {
        open + 1
    }
}

fn skip_block_comment(bytes: &[u8], open: usize) -> usize {
    let mut depth = 1;
    let mut at = open + 2;
    while at < bytes.len() && depth > 0 {
        match (bytes[at], byte_at(bytes, at + 1)) {
            (b'/', b'*') => {
                depth += 1;
                at += 2;
            }
            (b'*', b'/') => {
                depth -= 1;
                at += 2;
            }
            _ => at += 1,
        }
    }
    at
}

fn skip_line(bytes: &[u8], start: usize) -> usize {
    bytes[start..]
        .iter()
        .position(|b| *b == b'\n')
        .map_or(bytes.len(), |offset| start + offset)
}

fn skip_literal(bytes: &[u8], at: usize) -> Option<usize> {
    match (bytes[at], byte_at(bytes, at + 1)) {
        (b'"', _) => Some(skip_quoted(bytes, at, b'"')),
        (b'\'', _) => Some(skip_apostrophe(bytes, at)),
        (b'/', b'/') => Some(skip_line(bytes, at)),
        (b'/', b'*') => Some(skip_block_comment(bytes, at)),
        _ => None,
    }
}

fn word_end(bytes: &[u8], start: usize) -> usize {
    bytes[start..]
        .iter()
        .position(|b| !is_ident(*b))
        .map_or(bytes.len(), |offset| start + offset)
}

fn read_word(text: &str, start: usize) -> (Option<&str>, usize) {
    let bytes = text.as_bytes();
    let end = word_end(bytes, start);
    let word = &text[start..end];
    if matches!(word, "r" | "br" | "cr")
        && let Some(next) = skip_raw_string(bytes, end)
    {
        return (None, next);
    }
    if word == "r" && byte_at(bytes, end) == b'#' {
        return (None, word_end(bytes, end + 1));
    }
    (Some(word), end)
}

fn tokens(text: &str) -> Vec<&str> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        if let Some(next) = skip_literal(bytes, at) {
            at = next;
        } else if is_ident(bytes[at]) {
            let (word, next) = read_word(text, at);
            found.extend(word);
            at = next;
        } else {
            if !bytes[at].is_ascii_whitespace() {
                found.push(&text[at..at + 1]);
            }
            at += 1;
        }
    }
    found
}

fn count_unsafe(text: &str) -> usize {
    tokens(text).iter().filter(|word| **word == KEYWORD).count()
}

fn count_relaxed(text: &str) -> usize {
    let words = tokens(text);
    let total = words.iter().filter(|word| **word == LINT).count();
    let strict = words
        .windows(3)
        .filter(|w| matches!(w[0], "deny" | "forbid") && w[1] == "(" && w[2] == LINT)
        .count();
    total - strict
}

fn collect(dir: &Path, skip: &[PathBuf], files: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).unwrap_or_else(|e| panic!("{e:?}")) {
        let path = entry.unwrap_or_else(|e| panic!("{e:?}")).path();
        if skip.contains(&path) {
            continue;
        }
        if path.is_dir() {
            collect(&path, skip, files);
        } else {
            files.push(path);
        }
    }
}

fn repo_files() -> Vec<PathBuf> {
    let root = repo_root();
    let mut files = Vec::new();
    collect(&root, &[root.join(".git"), root.join("target")], &mut files);
    files
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e:?}", path.display()))
}

fn has_line_pair(text: &str, first: &str, second: &str) -> bool {
    let lines: Vec<&str> = text.lines().collect();
    lines.windows(2).any(|w| w[0] == first && w[1] == second)
}

#[test]
fn unsafe_stays_in_the_fullsync_hook() {
    let hook = repo_root().join(HOOK);
    let mut hits = Vec::new();
    for path in repo_files() {
        if path.extension().is_none_or(|ext| ext != "rs") {
            continue;
        }
        let text = read(&path);
        let found = (count_unsafe(&text), count_relaxed(&text));
        let allowed = if path == hook {
            (HOOK_UNSAFE, HOOK_ALLOW)
        } else {
            (0, 0)
        };
        if found != allowed {
            hits.push(format!(
                "{}: (unsafe, relaxed lint) is {found:?}, must be {allowed:?}",
                path.display()
            ));
        }
    }
    assert!(hook.is_file(), "{HOOK} is missing");
    assert!(hits.is_empty(), "{hits:#?}");
}

#[test]
fn every_package_denies_unsafe_code() {
    let root = read(&repo_root().join("Cargo.toml"));
    assert!(has_line_pair(
        &root,
        "[workspace.lints.rust]",
        "unsafe_code = \"deny\""
    ));
    for path in repo_files() {
        if path.file_name().is_some_and(|name| name == "Cargo.toml") {
            assert!(
                has_line_pair(&read(&path), "[lints]", "workspace = true"),
                "{} does not inherit the workspace lints",
                path.display()
            );
        }
    }
}

#[test]
fn scanner_reads_code_and_skips_literals() {
    let quote = "let q = b'\"'; unsafe { f() }";
    let escaped = "let q = '\\''; let s = \"\\\"\"; unsafe { f() }";
    let lifetime = "fn f<'a>(x: &'a str) { unsafe { g(x) } }";
    let attribute = "#[unsafe(no_mangle)] pub fn f() {}";
    for code in [quote, escaped, lifetime, attribute] {
        assert_eq!(count_unsafe(code), 1, "{code}");
    }
    let plain = "let s = \"unsafe\"; let c = 'é'; let unsafe_count = 1;";
    let raw = "let s = r#\"unsafe \" unsafe\"#; let b = br\"unsafe\"; let r#unsafe = 1;";
    let multiline = "let s = \"line\nunsafe\nline\";";
    for code in [plain, raw, multiline] {
        assert_eq!(count_unsafe(code), 0, "{code}");
    }
    assert_eq!(count_relaxed("#![forbid(unsafe_code)]"), 0);
    assert_eq!(count_relaxed("#![cfg_attr(test, allow(unsafe_code))]"), 1);
}
