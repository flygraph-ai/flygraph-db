#![forbid(unsafe_code)]
#[allow(dead_code)]
#[allow(clippy::cognitive_complexity)]
#[path = "../../../tests/oracle/mod.rs"]
mod oracle;

use flygraph_db_graph::{
    GraphStore, WriteOp, decode_graph_op, decode_graph_state, encode_graph_op, encode_graph_state,
    implicit_genesis,
};
use oracle::graph::{
    WriteOp as OracleOp, decode_graph_op as oracle_decode_op,
    decode_graph_state as oracle_decode_state, encode_graph_op as oracle_encode_op,
    encode_graph_state as oracle_encode_state, implicit_genesis as oracle_genesis,
    replay_core as oracle_replay,
};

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

fn to_oracle(op: &WriteOp) -> OracleOp {
    match op {
        WriteOp::AddKind { kind } => OracleOp::AddKind { kind: kind.clone() },
        WriteOp::RetireKind { kind } => OracleOp::RetireKind { kind: kind.clone() },
        WriteOp::RecordNode {
            node_id,
            kind,
            value,
        } => OracleOp::RecordNode {
            node_id: node_id.clone(),
            kind: kind.clone(),
            value: value.clone(),
        },
        WriteOp::RecordEdge {
            edge_id,
            src,
            dst,
            kind,
        } => OracleOp::RecordEdge {
            edge_id: edge_id.clone(),
            src: src.clone(),
            dst: dst.clone(),
            kind: kind.clone(),
        },
        WriteOp::AcquireClaim {
            node_id,
            holder,
            expires_at,
            claim_id,
        } => OracleOp::AcquireClaim {
            node_id: node_id.clone(),
            holder: holder.clone(),
            expires_at: *expires_at,
            claim_id: claim_id.clone(),
        },
        WriteOp::RetireClaim { claim_id } => OracleOp::RetireClaim {
            claim_id: claim_id.clone(),
        },
        WriteOp::TransferClaim {
            old_claim_id,
            new_holder,
            new_expires_at,
            new_claim_id,
        } => OracleOp::TransferClaim {
            old_claim_id: old_claim_id.clone(),
            new_holder: new_holder.clone(),
            new_expires_at: *new_expires_at,
            new_claim_id: new_claim_id.clone(),
        },
    }
}

#[test]
fn graph_op_codec_matches_oracle() {
    for op in sample_ops() {
        let bytes = encode_graph_op(&op);
        assert_eq!(bytes, oracle_encode_op(&to_oracle(&op)));
        assert_eq!(decode_graph_op(&bytes), Some(op.clone()));
        assert_eq!(
            oracle_decode_op(&bytes).map(|o| format!("{o:?}")),
            Some(format!("{:?}", to_oracle(&op)))
        );
    }
}

#[test]
fn graph_op_codec_rejects_malformed() {
    assert_eq!(decode_graph_op(&[]), None);
    assert_eq!(decode_graph_op(&[7]), None);
    let bytes = encode_graph_op(&WriteOp::AddKind {
        kind: "person".into(),
    });
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert_eq!(decode_graph_op(&trailing), None);
    assert_eq!(decode_graph_op(&bytes[..bytes.len() - 1]), None);
    assert_eq!(decode_graph_op(&[0, 1, 0, 0, 0, 0xff]), None);
    assert_eq!(decode_graph_op(&[0, 8, 0, 0, 0, b'a']), None);
}

#[test]
fn graph_snapshot_codec_matches_oracle() {
    let ops: Vec<(i64, OracleOp)> = sample_ops()
        .iter()
        .enumerate()
        .map(|(i, op)| ((i as i64) + 1, to_oracle(op)))
        .collect();
    let oracle_state = oracle_replay(0, &ops);
    let mut store = GraphStore::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
    for (i, op) in sample_ops().iter().enumerate() {
        store
            .append_raw((i as i64) + 1, &encode_graph_op(op))
            .unwrap_or_else(|e| panic!("{e:?}"));
    }
    let bytes = encode_graph_state(store.graph_state());
    assert_eq!(bytes, oracle_encode_state(&oracle_state));
    assert_eq!(
        decode_graph_state(&bytes).as_ref(),
        Some(store.graph_state())
    );
    assert_eq!(
        oracle_decode_state(&bytes).map(|s| oracle_encode_state(&s)),
        Some(bytes.clone())
    );
    assert_eq!(decode_graph_state(&bytes[..bytes.len() - 1]), None);
    let mut trailing = bytes;
    trailing.push(1);
    assert_eq!(decode_graph_state(&trailing), None);
    let genesis = implicit_genesis(0);
    assert_eq!(
        encode_graph_state(&genesis),
        oracle_encode_state(&oracle_genesis(0))
    );
    assert_eq!(
        decode_graph_state(&encode_graph_state(&genesis)),
        Some(genesis)
    );
}

#[test]
fn graph_snapshot_codec_rejects_nonconsecutive_event_ids() {
    let mut state = oracle_replay(
        0,
        &sample_ops()
            .iter()
            .enumerate()
            .map(|(i, op)| ((i as i64) + 1, to_oracle(op)))
            .collect::<Vec<_>>(),
    );
    assert!(oracle_decode_state(&oracle_encode_state(&state)).is_some());
    state.events[0].event_id = state.events[0].event_id.saturating_add(1);
    let gapped = oracle_encode_state(&state);
    assert_eq!(decode_graph_state(&gapped), None);
    assert_eq!(oracle_decode_state(&gapped), None);
}
