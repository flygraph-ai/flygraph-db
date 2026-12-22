use crate::model::{
    ClaimRec, EdgeRec, EventRow, GraphState, NodeRec, VocabAction, VocabRow, WriteOp,
};

fn encode_u32(n: u32) -> Vec<u8> {
    n.to_le_bytes().to_vec()
}

fn decode_u32(bs: &[u8]) -> Option<(u32, &[u8])> {
    if bs.len() < 4 {
        None
    } else {
        Some((u32::from_le_bytes([bs[0], bs[1], bs[2], bs[3]]), &bs[4..]))
    }
}

fn encode_u64(n: u64) -> Vec<u8> {
    n.to_le_bytes().to_vec()
}

fn decode_u64(bs: &[u8]) -> Option<(u64, &[u8])> {
    if bs.len() < 8 {
        None
    } else {
        let mut raw = [0u8; 8];
        raw.copy_from_slice(&bs[..8]);
        Some((u64::from_le_bytes(raw), &bs[8..]))
    }
}

fn encode_i64(n: i64) -> Vec<u8> {
    n.to_le_bytes().to_vec()
}

fn decode_i64(bs: &[u8]) -> Option<(i64, &[u8])> {
    if bs.len() < 8 {
        None
    } else {
        let mut raw = [0u8; 8];
        raw.copy_from_slice(&bs[..8]);
        Some((i64::from_le_bytes(raw), &bs[8..]))
    }
}

fn encode_string(s: &str) -> Vec<u8> {
    let raw = s.as_bytes();
    let mut out = encode_u32(raw.len() as u32);
    out.extend_from_slice(raw);
    out
}

fn decode_string(bs: &[u8]) -> Option<(String, &[u8])> {
    let (n, rest) = decode_u32(bs)?;
    let n = n as usize;
    if rest.len() < n {
        return None;
    }
    let s = std::str::from_utf8(&rest[..n]).ok()?.to_string();
    Some((s, &rest[n..]))
}

fn encode_opt_string(v: &Option<String>) -> Vec<u8> {
    match v {
        None => vec![0],
        Some(s) => {
            let mut out = vec![1];
            out.extend(encode_string(s));
            out
        }
    }
}

fn decode_opt_string(bs: &[u8]) -> Option<(Option<String>, &[u8])> {
    let tag = *bs.first()?;
    if tag == 0 {
        Some((None, &bs[1..]))
    } else if tag == 1 {
        let (s, rest) = decode_string(&bs[1..])?;
        Some((Some(s), rest))
    } else {
        None
    }
}

fn encode_action(a: VocabAction) -> Vec<u8> {
    match a {
        VocabAction::Add => vec![0],
        VocabAction::Retire => vec![1],
    }
}

fn decode_action(bs: &[u8]) -> Option<(VocabAction, &[u8])> {
    let tag = *bs.first()?;
    if tag == 0 {
        Some((VocabAction::Add, &bs[1..]))
    } else if tag == 1 {
        Some((VocabAction::Retire, &bs[1..]))
    } else {
        None
    }
}

pub fn encode_graph_op(op: &WriteOp) -> Vec<u8> {
    match op {
        WriteOp::AddKind { kind } => {
            let mut out = vec![0];
            out.extend(encode_string(kind));
            out
        }
        WriteOp::RetireKind { kind } => {
            let mut out = vec![1];
            out.extend(encode_string(kind));
            out
        }
        WriteOp::RecordNode {
            node_id,
            kind,
            value,
        } => {
            let mut out = vec![2];
            out.extend(encode_string(node_id));
            out.extend(encode_string(kind));
            out.extend(encode_opt_string(value));
            out
        }
        WriteOp::RecordEdge {
            edge_id,
            src,
            dst,
            kind,
        } => {
            let mut out = vec![3];
            out.extend(encode_string(edge_id));
            out.extend(encode_string(src));
            out.extend(encode_string(dst));
            out.extend(encode_string(kind));
            out
        }
        WriteOp::AcquireClaim {
            node_id,
            holder,
            expires_at,
            claim_id,
        } => {
            let mut out = vec![4];
            out.extend(encode_string(node_id));
            out.extend(encode_string(holder));
            out.extend(encode_i64(*expires_at));
            out.extend(encode_string(claim_id));
            out
        }
        WriteOp::RetireClaim { claim_id } => {
            let mut out = vec![5];
            out.extend(encode_string(claim_id));
            out
        }
        WriteOp::TransferClaim {
            old_claim_id,
            new_holder,
            new_expires_at,
            new_claim_id,
        } => {
            let mut out = vec![6];
            out.extend(encode_string(old_claim_id));
            out.extend(encode_string(new_holder));
            out.extend(encode_i64(*new_expires_at));
            out.extend(encode_string(new_claim_id));
            out
        }
    }
}

fn decode_graph_op_rest(bs: &[u8]) -> Option<(WriteOp, &[u8])> {
    let tag = *bs.first()?;
    let rest = &bs[1..];
    match tag {
        0 => {
            let (kind, r) = decode_string(rest)?;
            Some((WriteOp::AddKind { kind }, r))
        }
        1 => {
            let (kind, r) = decode_string(rest)?;
            Some((WriteOp::RetireKind { kind }, r))
        }
        2 => decode_record_node(rest),
        3 => decode_record_edge(rest),
        4 => decode_acquire_claim(rest),
        5 => {
            let (claim_id, r) = decode_string(rest)?;
            Some((WriteOp::RetireClaim { claim_id }, r))
        }
        6 => decode_transfer_claim(rest),
        _ => None,
    }
}

fn decode_record_node(rest: &[u8]) -> Option<(WriteOp, &[u8])> {
    let (node_id, r1) = decode_string(rest)?;
    let (kind, r2) = decode_string(r1)?;
    let (value, r3) = decode_opt_string(r2)?;
    Some((
        WriteOp::RecordNode {
            node_id,
            kind,
            value,
        },
        r3,
    ))
}

fn decode_record_edge(rest: &[u8]) -> Option<(WriteOp, &[u8])> {
    let (edge_id, r1) = decode_string(rest)?;
    let (src, r2) = decode_string(r1)?;
    let (dst, r3) = decode_string(r2)?;
    let (kind, r4) = decode_string(r3)?;
    Some((
        WriteOp::RecordEdge {
            edge_id,
            src,
            dst,
            kind,
        },
        r4,
    ))
}

fn decode_acquire_claim(rest: &[u8]) -> Option<(WriteOp, &[u8])> {
    let (node_id, r1) = decode_string(rest)?;
    let (holder, r2) = decode_string(r1)?;
    let (expires_at, r3) = decode_i64(r2)?;
    let (claim_id, r4) = decode_string(r3)?;
    Some((
        WriteOp::AcquireClaim {
            node_id,
            holder,
            expires_at,
            claim_id,
        },
        r4,
    ))
}

fn decode_transfer_claim(rest: &[u8]) -> Option<(WriteOp, &[u8])> {
    let (old_claim_id, r1) = decode_string(rest)?;
    let (new_holder, r2) = decode_string(r1)?;
    let (new_expires_at, r3) = decode_i64(r2)?;
    let (new_claim_id, r4) = decode_string(r3)?;
    Some((
        WriteOp::TransferClaim {
            old_claim_id,
            new_holder,
            new_expires_at,
            new_claim_id,
        },
        r4,
    ))
}

pub fn decode_graph_op(bs: &[u8]) -> Option<WriteOp> {
    match decode_graph_op_rest(bs) {
        Some((op, [])) => Some(op),
        _ => None,
    }
}

fn encode_event_row(r: &EventRow) -> Vec<u8> {
    let mut out = encode_u64(r.event_id);
    out.extend(encode_i64(r.recorded_at));
    out
}

fn decode_event_row(bs: &[u8]) -> Option<(EventRow, &[u8])> {
    let (event_id, r1) = decode_u64(bs)?;
    let (recorded_at, r2) = decode_i64(r1)?;
    Some((
        EventRow {
            event_id,
            recorded_at,
        },
        r2,
    ))
}

fn encode_vocab_row(r: &VocabRow) -> Vec<u8> {
    let mut out = encode_u64(r.event_id);
    out.extend(encode_string(&r.kind));
    out.extend(encode_action(r.action));
    out.extend(encode_u64(r.version));
    out
}

fn decode_vocab_row(bs: &[u8]) -> Option<(VocabRow, &[u8])> {
    let (event_id, r1) = decode_u64(bs)?;
    let (kind, r2) = decode_string(r1)?;
    let (action, r3) = decode_action(r2)?;
    let (version, r4) = decode_u64(r3)?;
    Some((
        VocabRow {
            event_id,
            kind,
            action,
            version,
        },
        r4,
    ))
}

fn encode_node_row(r: &NodeRec) -> Vec<u8> {
    let mut out = encode_u64(r.event_id);
    out.extend(encode_string(&r.node_id));
    out.extend(encode_string(&r.kind));
    out.extend(encode_opt_string(&r.value));
    out
}

fn decode_node_row(bs: &[u8]) -> Option<(NodeRec, &[u8])> {
    let (event_id, r1) = decode_u64(bs)?;
    let (node_id, r2) = decode_string(r1)?;
    let (kind, r3) = decode_string(r2)?;
    let (value, r4) = decode_opt_string(r3)?;
    Some((
        NodeRec {
            event_id,
            node_id,
            kind,
            value,
        },
        r4,
    ))
}

fn encode_edge_row(r: &EdgeRec) -> Vec<u8> {
    let mut out = encode_u64(r.event_id);
    out.extend(encode_string(&r.edge_id));
    out.extend(encode_string(&r.src_node_id));
    out.extend(encode_string(&r.dst_node_id));
    out.extend(encode_string(&r.kind));
    out
}

fn decode_edge_row(bs: &[u8]) -> Option<(EdgeRec, &[u8])> {
    let (event_id, r1) = decode_u64(bs)?;
    let (edge_id, r2) = decode_string(r1)?;
    let (src_node_id, r3) = decode_string(r2)?;
    let (dst_node_id, r4) = decode_string(r3)?;
    let (kind, r5) = decode_string(r4)?;
    Some((
        EdgeRec {
            event_id,
            edge_id,
            src_node_id,
            dst_node_id,
            kind,
        },
        r5,
    ))
}

fn encode_claim_row(r: &ClaimRec) -> Vec<u8> {
    let mut out = encode_u64(r.event_id);
    out.extend(encode_string(&r.claim_id));
    out.extend(encode_string(&r.node_id));
    out.extend(encode_string(&r.holder));
    out.extend(encode_string(&r.kind));
    out.extend(encode_i64(r.expires_at));
    out
}

fn decode_claim_row(bs: &[u8]) -> Option<(ClaimRec, &[u8])> {
    let (event_id, r1) = decode_u64(bs)?;
    let (claim_id, r2) = decode_string(r1)?;
    let (node_id, r3) = decode_string(r2)?;
    let (holder, r4) = decode_string(r3)?;
    let (kind, r5) = decode_string(r4)?;
    let (expires_at, r6) = decode_i64(r5)?;
    Some((
        ClaimRec {
            event_id,
            claim_id,
            node_id,
            holder,
            kind,
            expires_at,
        },
        r6,
    ))
}

type RowDecoder<T> = fn(&[u8]) -> Option<(T, &[u8])>;

fn decode_list<T>(bs: &[u8], dec: RowDecoder<T>) -> Option<(Vec<T>, &[u8])> {
    let (n, mut rest) = decode_u32(bs)?;
    let mut rows = Vec::new();
    for _ in 0..n {
        let (row, next) = dec(rest)?;
        rows.push(row);
        rest = next;
    }
    Some((rows, rest))
}

fn encode_rev<T>(rows: &[T], enc: fn(&T) -> Vec<u8>) -> Vec<u8> {
    let mut out = encode_u32(rows.len() as u32);
    for row in rows.iter().rev() {
        out.extend(enc(row));
    }
    out
}

pub fn encode_graph_state(s: &GraphState) -> Vec<u8> {
    let vocab = crate::index::vocab_wire(&s.vocab);
    let mut out = encode_rev(&s.events, encode_event_row);
    out.extend(encode_u32(vocab.len() as u32));
    for row in vocab {
        out.extend(encode_vocab_row(row));
    }
    out.extend(encode_rev(&s.nodes, encode_node_row));
    out.extend(encode_rev(&s.edges, encode_edge_row));
    out.extend(encode_rev(&s.claims, encode_claim_row));
    out
}

fn chrono_from_wire<T>(mut rows: Vec<T>) -> Vec<T> {
    rows.reverse();
    rows
}

fn consecutive_event_ids(events: &[crate::model::EventRow]) -> bool {
    events
        .iter()
        .enumerate()
        .all(|(i, event)| event.event_id == i as u64 + 1)
}

pub fn decode_graph_state(bs: &[u8]) -> Option<GraphState> {
    let (events, r1) = decode_list(bs, decode_event_row)?;
    let (vocab, r2) = decode_list(r1, decode_vocab_row)?;
    let (nodes, r3) = decode_list(r2, decode_node_row)?;
    let (edges, r4) = decode_list(r3, decode_edge_row)?;
    let (claims, r5) = decode_list(r4, decode_claim_row)?;
    let events = chrono_from_wire(events);
    if r5.is_empty() && consecutive_event_ids(&events) {
        Some(GraphState::assemble(
            events,
            crate::index::vocab_chrono(vocab),
            chrono_from_wire(nodes),
            chrono_from_wire(edges),
            chrono_from_wire(claims),
        ))
    } else {
        None
    }
}
