use std::time::Instant;

use flygraph_db_graph::GraphStore;

#[test]
fn large_n_queries_stay_linear() {
    let mut store = GraphStore::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
    store
        .add_kind(1, "person")
        .unwrap_or_else(|e| panic!("{e:?}"));
    store
        .add_kind(2, "link")
        .unwrap_or_else(|e| panic!("{e:?}"));
    for i in 0..2000u32 {
        let nid = format!("n{i}");
        store
            .record_node(10 + i as i64, &nid, "person", Some("v"))
            .unwrap_or_else(|e| panic!("{e:?}"));
    }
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
        .events_after(flygraph_db_graph::EventId(0), 32)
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
