#![forbid(unsafe_code)]
use std::fs;
use std::path::PathBuf;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use flygraph_db_graph::{EventId, GraphStore};

fn temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_else(|e| panic!("{e:?}"))
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("flygraph-db-graph-{tag}-{nanos}"));
    fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    dir
}

fn populate(store: &mut GraphStore, n: u32) {
    store
        .add_kind(1, "person")
        .unwrap_or_else(|e| panic!("{e:?}"));
    store
        .add_kind(2, "link")
        .unwrap_or_else(|e| panic!("{e:?}"));
    for i in 0..n {
        let nid = format!("n{i}");
        store
            .record_node(10 + i as i64, &nid, "person", Some("v"))
            .unwrap_or_else(|e| panic!("{e:?}"));
    }
}

#[test]
fn large_n_queries_stay_linear() {
    let mut store = GraphStore::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
    populate(&mut store, 2000);
    for i in 0..500u32 {
        let eid = format!("e{i}");
        let src = format!("n{i}");
        let dst = format!("n{}", i + 1);
        store
            .record_edge(3000 + i as i64, &eid, &src, &dst, "link")
            .unwrap_or_else(|e| panic!("{e:?}"));
    }
    let start = Instant::now();
    let nodes = store.active_nodes().unwrap_or_else(|e| panic!("{e:?}"));
    let edges = store.active_edges().unwrap_or_else(|e| panic!("{e:?}"));
    let claims = store
        .active_claims(4000)
        .unwrap_or_else(|e| panic!("{e:?}"));
    let by_kinds = store
        .nodes_by_kinds(&["person"], &[], 32)
        .unwrap_or_else(|e| panic!("{e:?}"));
    let unclaimed = store
        .unclaimed_nodes(&[], &[], 4000, 32)
        .unwrap_or_else(|e| panic!("{e:?}"));
    let events = store
        .events_after(EventId(0), 32)
        .unwrap_or_else(|e| panic!("{e:?}"));
    let elapsed = start.elapsed();
    assert_eq!(nodes.len(), 2000);
    assert_eq!(edges.len(), 500);
    assert!(claims.is_empty());
    assert_eq!(by_kinds.len(), 32);
    assert_eq!(unclaimed.len(), 32);
    assert!(events.len() >= 32);
    assert!(
        elapsed.as_millis() < 500,
        "queries took {} ms",
        elapsed.as_millis()
    );
}

#[test]
fn writes_and_cold_replay_stay_linear() {
    let start = Instant::now();
    let mut memory = GraphStore::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
    populate(&mut memory, 2000);
    let write_elapsed = start.elapsed();
    assert_eq!(
        memory
            .active_nodes()
            .unwrap_or_else(|e| panic!("{e:?}"))
            .len(),
        2000
    );
    assert!(
        write_elapsed.as_millis() < 2000,
        "writes took {} ms",
        write_elapsed.as_millis()
    );

    let dir = temp_dir("scale-replay");
    let mut disk = GraphStore::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    populate(&mut disk, 2000);
    drop(disk);
    let replay_start = Instant::now();
    let reopened = GraphStore::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let replay_elapsed = replay_start.elapsed();
    assert_eq!(reopened.graph_state().last_event_id(), 2003);
    assert!(
        replay_elapsed.as_millis() < 2000,
        "cold replay took {} ms",
        replay_elapsed.as_millis()
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kind_limits_match_empty_at_zero() {
    let mut store = GraphStore::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
    store
        .add_kind(1, "person")
        .unwrap_or_else(|e| panic!("{e:?}"));
    store
        .record_node(2, "n1", "person", Some("a"))
        .unwrap_or_else(|e| panic!("{e:?}"));
    store
        .record_node(3, "n2", "person", Some("b"))
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(
        store
            .nodes_by_kinds(&["person"], &[], 0)
            .unwrap_or_else(|e| panic!("{e:?}"))
            .is_empty()
    );
    assert!(
        store
            .unclaimed_nodes(&[], &[], 4, 0)
            .unwrap_or_else(|e| panic!("{e:?}"))
            .is_empty()
    );
}
