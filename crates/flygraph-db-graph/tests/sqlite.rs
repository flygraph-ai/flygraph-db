#![forbid(unsafe_code)]
use flygraph_core::{
    Change as CoreChange, ClaimRow as CoreClaim, EdgeRow as CoreEdge, EventId as CoreEventId,
    GraphStore as CoreStore, NodeRow as CoreNode, StoreError as CoreError,
};
use flygraph_db_graph::{Change, ClaimRow, EdgeRow, EventId, GraphStore, NodeRow, StoreError};
use proptest::prelude::*;

fn uuid_at(n: u8) -> String {
    format!("00000000-0000-4000-8000-{:012}", n)
}

fn core_uuid(n: u8) -> flygraph_core::Uuid {
    flygraph_core::Uuid::parse_str(&uuid_at(n)).unwrap_or_else(|e| panic!("{e:?}"))
}

fn map_core_err(err: CoreError) -> String {
    err.to_string()
}

fn map_err(err: StoreError) -> String {
    err.to_string()
}

fn node_eq(a: &NodeRow, b: &CoreNode) -> bool {
    a.event_id.0 == b.event_id.0 && a.node_id == b.node_id && a.kind == b.kind && a.value == b.value
}

fn edge_eq(a: &EdgeRow, b: &CoreEdge) -> bool {
    a.event_id.0 == b.event_id.0
        && a.edge_id == b.edge_id
        && a.src_node_id == b.src_node_id
        && a.dst_node_id == b.dst_node_id
        && a.kind == b.kind
}

fn claim_eq(a: &ClaimRow, b: &CoreClaim) -> bool {
    a.event_id.0 == b.event_id.0
        && a.claim_id == b.claim_id.to_string()
        && a.node_id == b.node_id
        && a.holder == b.holder
        && a.kind == b.kind
        && a.expires_at == b.expires_at
}

fn nodes_eq(a: &[NodeRow], b: &[CoreNode]) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| node_eq(x, y))
}

fn edges_eq(a: &[EdgeRow], b: &[CoreEdge]) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| edge_eq(x, y))
}

fn claims_eq(a: &[ClaimRow], b: &[CoreClaim]) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| claim_eq(x, y))
}

fn change_eq(a: &Change, b: &CoreChange) -> bool {
    match (a, b) {
        (Change::Kind(x), CoreChange::Kind(y)) => {
            x.event_id.0 == y.event_id.0
                && x.kind == y.kind
                && x.version == y.version
                && x.retired == y.retired
        }
        (Change::Node(x), CoreChange::Node(y)) => node_eq(x, y),
        (Change::Edge(x), CoreChange::Edge(y)) => edge_eq(x, y),
        (Change::Claim(x), CoreChange::Claim(y)) => claim_eq(x, y),
        _ => false,
    }
}

fn compare_lists(ours: &mut GraphStore, core: &CoreStore, now: i64) {
    let vocab_a = ours.vocabulary().unwrap_or_else(|e| panic!("{e:?}"));
    let vocab_b = core.vocabulary().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(vocab_a.version, vocab_b.version);
    assert_eq!(vocab_a.kinds, vocab_b.kinds);
    assert_eq!(
        ours.last_recorded_at().unwrap_or_else(|e| panic!("{e:?}")),
        core.last_recorded_at().unwrap_or_else(|e| panic!("{e:?}"))
    );
    assert!(nodes_eq(
        &ours.active_nodes().unwrap_or_else(|e| panic!("{e:?}")),
        &core.active_nodes().unwrap_or_else(|e| panic!("{e:?}"))
    ));
    assert!(edges_eq(
        &ours.active_edges().unwrap_or_else(|e| panic!("{e:?}")),
        &core.active_edges().unwrap_or_else(|e| panic!("{e:?}"))
    ));
    assert!(claims_eq(
        &ours.active_claims(now).unwrap_or_else(|e| panic!("{e:?}")),
        &core.active_claims(now).unwrap_or_else(|e| panic!("{e:?}"))
    ));
}

fn compare_node(ours: &mut GraphStore, core: &CoreStore, nid: &str, now: i64) {
    assert!(nodes_eq(
        &ours.active_node(nid).unwrap_or_else(|e| panic!("{e:?}")),
        &core.active_node(nid).unwrap_or_else(|e| panic!("{e:?}"))
    ));
    assert!(edges_eq(
        &ours.edges_from(nid).unwrap_or_else(|e| panic!("{e:?}")),
        &core.edges_from(nid).unwrap_or_else(|e| panic!("{e:?}"))
    ));
    assert!(edges_eq(
        &ours.edges_to(nid).unwrap_or_else(|e| panic!("{e:?}")),
        &core.edges_to(nid).unwrap_or_else(|e| panic!("{e:?}"))
    ));
    compare_node_history(ours, core, nid);
    compare_claim_history(ours, core, nid);
    let lease_a = ours
        .active_lease(nid, now)
        .unwrap_or_else(|e| panic!("{e:?}"));
    let lease_b = core
        .active_lease(nid, now)
        .unwrap_or_else(|e| panic!("{e:?}"));
    match (lease_a, lease_b) {
        (None, None) => {}
        (Some(x), Some(y)) => assert!(claim_eq(&x, &y)),
        other => panic!("{other:?}"),
    }
}

fn compare_node_history(ours: &mut GraphStore, core: &CoreStore, nid: &str) {
    let hist_a = ours.node_history(nid).unwrap_or_else(|e| panic!("{e:?}"));
    let hist_b = core.node_history(nid).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(hist_a.len(), hist_b.len());
    for (x, y) in hist_a.iter().zip(hist_b.iter()) {
        assert_eq!(x.event_id.0, y.event_id.0);
        assert_eq!(x.recorded_at, y.recorded_at);
        assert!(node_eq(&x.row, &y.row));
    }
}

fn compare_claim_history(ours: &mut GraphStore, core: &CoreStore, nid: &str) {
    let ch_a = ours.claim_history(nid).unwrap_or_else(|e| panic!("{e:?}"));
    let ch_b = core.claim_history(nid).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(ch_a.len(), ch_b.len());
    for (x, y) in ch_a.iter().zip(ch_b.iter()) {
        assert_eq!(x.event_id.0, y.event_id.0);
        assert_eq!(x.recorded_at, y.recorded_at);
        assert!(claim_eq(&x.row, &y.row));
    }
}

fn compare_filters(ours: &mut GraphStore, core: &CoreStore, now: i64) {
    for eid in ["e1", "e2"] {
        let a = ours.active_edge(eid).unwrap_or_else(|e| panic!("{e:?}"));
        let b = core.active_edge(eid).unwrap_or_else(|e| panic!("{e:?}"));
        match (a, b) {
            (None, None) => {}
            (Some(x), Some(y)) => assert!(edge_eq(&x, &y)),
            other => panic!("{other:?}"),
        }
    }
    assert!(nodes_eq(
        &ours
            .nodes_by_kinds(&["person"], &[], u32::MAX)
            .unwrap_or_else(|e| panic!("{e:?}")),
        &core
            .nodes_by_kinds(&["person"], &[], u32::MAX)
            .unwrap_or_else(|e| panic!("{e:?}"))
    ));
    assert!(nodes_eq(
        &ours
            .unclaimed_nodes(&[], &[], now, u32::MAX)
            .unwrap_or_else(|e| panic!("{e:?}")),
        &core
            .unclaimed_nodes(&[], &[], now, u32::MAX)
            .unwrap_or_else(|e| panic!("{e:?}"))
    ));
}

fn compare_events_after(ours: &mut GraphStore, core: &CoreStore, after: i64) {
    let ev_a = ours
        .events_after(EventId(after), u32::MAX)
        .unwrap_or_else(|e| panic!("{e:?}"));
    let ev_b = core
        .events_after(CoreEventId(after), u32::MAX)
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(ev_a.len(), ev_b.len());
    for (x, y) in ev_a.iter().zip(ev_b.iter()) {
        assert_eq!(x.event_id.0, y.event_id.0);
        assert_eq!(x.recorded_at, y.recorded_at);
        assert!(change_eq(&x.row, &y.row));
    }
}

fn compare_events(ours: &mut GraphStore, core: &CoreStore) {
    compare_events_after(ours, core, 0);
    compare_events_after(ours, core, -1);
    compare_events_after(ours, core, i64::MIN);
}

fn compare_queries(ours: &mut GraphStore, core: &CoreStore, now: i64) {
    compare_lists(ours, core, now);
    for nid in ["n1", "n2", "n3"] {
        compare_node(ours, core, nid, now);
    }
    compare_filters(ours, core, now);
    compare_events(ours, core);
}

fn apply_pair(
    ours: &mut GraphStore,
    core: &mut CoreStore,
    now: i64,
    op: u8,
    a: &str,
    b: &str,
    c: &str,
) {
    let left = match op {
        0 => ours.add_kind(now, a).map(|id| id.0).map_err(map_err),
        1 => ours.retire_kind(now, a).map(|id| id.0).map_err(map_err),
        2 => ours
            .record_node(now, a, b, Some(c))
            .map(|id| id.0)
            .map_err(map_err),
        3 => ours
            .record_edge(now, a, b, c, "link")
            .map(|id| id.0)
            .map_err(map_err),
        4 => ours.retire_node(now, a).map(|id| id.0).map_err(map_err),
        5 => ours
            .acquire_claim(now, a, b, now + 20, &uuid_at(1))
            .map(|id| id.0)
            .map_err(map_err),
        6 => ours
            .retire_claim(now, &uuid_at(1))
            .map(|id| id.0)
            .map_err(map_err),
        _ => ours
            .transfer_claim(now, &uuid_at(1), b, now + 30, &uuid_at(2))
            .map(|id| id.0)
            .map_err(map_err),
    };
    let right = match op {
        0 => core.add_kind(now, a).map(|id| id.0).map_err(map_core_err),
        1 => core
            .retire_kind(now, a)
            .map(|id| id.0)
            .map_err(map_core_err),
        2 => core
            .record_node(now, a, b, Some(c))
            .map(|id| id.0)
            .map_err(map_core_err),
        3 => core
            .record_edge(now, a, b, c, "link")
            .map(|id| id.0)
            .map_err(map_core_err),
        4 => core
            .retire_node(now, a)
            .map(|id| id.0)
            .map_err(map_core_err),
        5 => core
            .acquire_claim(now, a, b, now + 20, core_uuid(1))
            .map(|id| id.0)
            .map_err(map_core_err),
        6 => core
            .retire_claim(now, core_uuid(1))
            .map(|id| id.0)
            .map_err(map_core_err),
        _ => core
            .transfer_claim(now, core_uuid(1), b, now + 30, core_uuid(2))
            .map(|id| id.0)
            .map_err(map_core_err),
    };
    assert_eq!(left, right);
}

#[test]
fn zero_kind_limits_match_sqlite() {
    let mut ours = GraphStore::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
    let mut core = CoreStore::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(
        ours.add_kind(1, "person").map(|id| id.0).map_err(map_err),
        core.add_kind(1, "person")
            .map(|id| id.0)
            .map_err(map_core_err)
    );
    assert_eq!(
        ours.record_node(2, "n1", "person", Some("ann"))
            .map(|id| id.0)
            .map_err(map_err),
        core.record_node(2, "n1", "person", Some("ann"))
            .map(|id| id.0)
            .map_err(map_core_err)
    );
    assert!(nodes_eq(
        &ours
            .nodes_by_kinds(&["person"], &[], 0)
            .unwrap_or_else(|e| panic!("{e:?}")),
        &core
            .nodes_by_kinds(&["person"], &[], 0)
            .unwrap_or_else(|e| panic!("{e:?}"))
    ));
    assert!(nodes_eq(
        &ours
            .unclaimed_nodes(&[], &[], 3, 0)
            .unwrap_or_else(|e| panic!("{e:?}")),
        &core
            .unclaimed_nodes(&[], &[], 3, 0)
            .unwrap_or_else(|e| panic!("{e:?}"))
    ));
}

#[test]
fn genesis_queries_match_sqlite() {
    let mut ours = GraphStore::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
    let core = CoreStore::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
    compare_queries(&mut ours, &core, 0);
}

#[test]
fn sample_mutations_match_sqlite() {
    let mut ours = GraphStore::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
    let mut core = CoreStore::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(
        ours.add_kind(1, "person").map(|id| id.0).map_err(map_err),
        core.add_kind(1, "person")
            .map(|id| id.0)
            .map_err(map_core_err)
    );
    assert_eq!(
        ours.add_kind(2, "link").map(|id| id.0).map_err(map_err),
        core.add_kind(2, "link")
            .map(|id| id.0)
            .map_err(map_core_err)
    );
    assert_eq!(
        ours.record_node(3, "n1", "person", Some("ann"))
            .map(|id| id.0)
            .map_err(map_err),
        core.record_node(3, "n1", "person", Some("ann"))
            .map(|id| id.0)
            .map_err(map_core_err)
    );
    assert_eq!(
        ours.record_node(4, "n2", "person", None)
            .map(|id| id.0)
            .map_err(map_err),
        core.record_node(4, "n2", "person", None)
            .map(|id| id.0)
            .map_err(map_core_err)
    );
    assert_eq!(
        ours.record_edge(5, "e1", "n1", "n2", "link")
            .map(|id| id.0)
            .map_err(map_err),
        core.record_edge(5, "e1", "n1", "n2", "link")
            .map(|id| id.0)
            .map_err(map_core_err)
    );
    assert_eq!(
        ours.acquire_claim(6, "n1", "ann", 40, &uuid_at(1))
            .map(|id| id.0)
            .map_err(map_err),
        core.acquire_claim(6, "n1", "ann", 40, core_uuid(1))
            .map(|id| id.0)
            .map_err(map_core_err)
    );
    compare_queries(&mut ours, &core, 10);
    assert_eq!(
        ours.transfer_claim(11, &uuid_at(1), "bob", 50, &uuid_at(2))
            .map(|id| id.0)
            .map_err(map_err),
        core.transfer_claim(11, core_uuid(1), "bob", 50, core_uuid(2))
            .map(|id| id.0)
            .map_err(map_core_err)
    );
    compare_queries(&mut ours, &core, 12);
    assert_eq!(
        ours.add_kind(13, "person").map_err(map_err),
        core.add_kind(13, "person")
            .map(|_| flygraph_db_graph::EventId(0))
            .map_err(map_core_err)
    );
}

fn arb_id() -> impl Strategy<Value = String> {
    prop_oneof![
        Just("n1".to_string()),
        Just("n2".to_string()),
        Just("n3".to_string()),
        Just("e1".to_string()),
        Just("person".to_string()),
        Just("link".to_string()),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]
    #[test]
    fn four_way_sqlite_parity(ops in proptest::collection::vec((0u8..8, arb_id(), arb_id(), arb_id()), 1..12)) {
        let mut ours = GraphStore::open_in_memory().unwrap();
        let mut core = CoreStore::open_in_memory().unwrap();
        let _ = ours.add_kind(1, "person");
        let _ = core.add_kind(1, "person");
        let _ = ours.add_kind(2, "link");
        let _ = core.add_kind(2, "link");
        for (now, (op, a, b, c)) in (3i64..).zip(ops) {
            apply_pair(&mut ours, &mut core, now, op, &a, &b, &c);
            compare_queries(&mut ours, &core, now);
        }
    }
}
