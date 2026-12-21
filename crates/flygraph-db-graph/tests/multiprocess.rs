use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use flygraph_db_graph::{GraphReader, GraphStore, StoreError};

fn temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_else(|e| panic!("{e:?}"))
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("flygraph-db-graph-{tag}-{nanos}"));
    fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    dir
}

fn spawn_worker(test: &str, dir: &Path, role: &str) -> std::process::Child {
    let exe = env::current_exe().unwrap_or_else(|e| panic!("{e:?}"));
    Command::new(exe)
        .arg("--exact")
        .arg(test)
        .arg("--nocapture")
        .env("FLYGRAPH_GRAPH_WORKER", role)
        .env("FLYGRAPH_GRAPH_DIR", dir)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("{e:?}"))
}

fn wait_ok(child: std::process::Child) {
    let output = child.wait_with_output().unwrap_or_else(|e| panic!("{e:?}"));
    assert!(
        output.status.success(),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn seed(dir: &Path) {
    let mut store = GraphStore::open(dir).unwrap_or_else(|e| panic!("{e:?}"));
    store
        .add_kind(1, "person")
        .unwrap_or_else(|e| panic!("{e:?}"));
    store
        .record_node(2, "n1", "person", Some("ann"))
        .unwrap_or_else(|e| panic!("{e:?}"));
}

#[test]
fn snapshot_tail_fast_startup() {
    let dir = temp_dir("snap");
    {
        let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        store
            .add_kind(1, "person")
            .unwrap_or_else(|e| panic!("{e:?}"));
        store
            .record_node(2, "n1", "person", None)
            .unwrap_or_else(|e| panic!("{e:?}"));
        store.write_snapshot().unwrap_or_else(|e| panic!("{e:?}"));
        store
            .record_node(3, "n2", "person", None)
            .unwrap_or_else(|e| panic!("{e:?}"));
    }
    let store = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(store.graph_state().last_event_id(), 4);
    assert_eq!(store.graph_state().nodes.len(), 2);
    let reader = GraphReader::open_dir(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(reader.graph_state(), store.graph_state());
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn corrupt_snapshot_recovers_via_repair() {
    let dir = temp_dir("corrupt-snap");
    {
        let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        store
            .add_kind(1, "person")
            .unwrap_or_else(|e| panic!("{e:?}"));
        store.write_snapshot().unwrap_or_else(|e| panic!("{e:?}"));
    }
    let snap = dir.join("snapshot.fgsnap");
    let mut bytes = fs::read(&snap).unwrap_or_else(|e| panic!("{e:?}"));
    let last = bytes.len() - 1;
    bytes[last] ^= 1;
    fs::write(&snap, &bytes).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(GraphStore::open_existing(&dir).is_err());
    GraphStore::repair(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let store = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(store.graph_state().last_event_id(), 2);
    assert!(store.graph_state().kind_active("person"));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn torn_tail_repair_then_reopen() {
    let dir = temp_dir("torn");
    seed(&dir);
    let path = dir.join("log").join("00000000000000000001.fglog");
    let bytes = fs::read(&path).unwrap_or_else(|e| panic!("{e:?}"));
    fs::write(&path, &bytes[..bytes.len() - 1]).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(GraphStore::open_existing(&dir).is_err());
    GraphStore::repair(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let store = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(store.last_seq(), 1);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn multiprocess_writer_and_reader_refresh() {
    if env::var("FLYGRAPH_GRAPH_WORKER").ok().as_deref() == Some("writer") {
        let dir = env::var("FLYGRAPH_GRAPH_DIR").unwrap_or_else(|e| panic!("{e:?}"));
        let mut store = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        store
            .add_kind(1, "person")
            .unwrap_or_else(|e| panic!("{e:?}"));
        for i in 0..8 {
            store
                .record_node(2 + i, &format!("n{i}"), "person", None)
                .unwrap_or_else(|e| panic!("{e:?}"));
        }
        store.write_snapshot().unwrap_or_else(|e| panic!("{e:?}"));
        return;
    }
    if env::var("FLYGRAPH_GRAPH_WORKER").ok().as_deref() == Some("reader") {
        let dir = env::var("FLYGRAPH_GRAPH_DIR").unwrap_or_else(|e| panic!("{e:?}"));
        let mut reader = GraphReader::open_dir(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        let mut seen = 0usize;
        for _ in 0..200 {
            reader.refresh().unwrap_or_else(|e| panic!("{e:?}"));
            seen = reader.active_nodes().len();
            if seen >= 8 {
                break;
            }
            thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(seen, 8);
        return;
    }
    let dir = temp_dir("mp");
    {
        let _ = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    }
    let writer = spawn_worker("multiprocess_writer_and_reader_refresh", &dir, "writer");
    let reader = spawn_worker("multiprocess_writer_and_reader_refresh", &dir, "reader");
    wait_ok(writer);
    wait_ok(reader);
    let store = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(store.graph_state().nodes.len(), 8);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn reader_reopen_required_after_repair() {
    if env::var("FLYGRAPH_GRAPH_WORKER").ok().as_deref() == Some("reader") {
        let dir = PathBuf::from(env::var("FLYGRAPH_GRAPH_DIR").unwrap_or_else(|e| panic!("{e:?}")));
        let mut reader = GraphReader::open_dir(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        fs::write(dir.join("reader-ready"), b"1").unwrap_or_else(|e| panic!("{e:?}"));
        for _ in 0..200 {
            if dir.join("repaired").exists() {
                break;
            }
            thread::sleep(Duration::from_millis(5));
        }
        let err = reader.refresh();
        assert!(matches!(err, Err(StoreError::ReopenRequired)));
        return;
    }
    let dir = temp_dir("reopen");
    seed(&dir);
    let reader = spawn_worker("reader_reopen_required_after_repair", &dir, "reader");
    for _ in 0..200 {
        if dir.join("reader-ready").exists() {
            break;
        }
        thread::sleep(Duration::from_millis(5));
    }
    let path = dir.join("log").join("00000000000000000001.fglog");
    let bytes = fs::read(&path).unwrap_or_else(|e| panic!("{e:?}"));
    fs::write(&path, &bytes[..bytes.len() - 1]).unwrap_or_else(|e| panic!("{e:?}"));
    GraphStore::repair(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    fs::write(dir.join("repaired"), b"1").unwrap_or_else(|e| panic!("{e:?}"));
    wait_ok(reader);
    let store = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(store.last_seq(), 1);
    let _ = fs::remove_dir_all(&dir);
}
