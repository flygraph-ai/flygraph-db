use crate::codec::decode_graph_op;
use crate::error::StoreError;
use crate::model::{
    ClaimRec, EdgeRec, EventRow, GraphState, K_LEASE, K_RETIRED, NodeRec, VocabAction, VocabRow,
    WriteOp,
};

fn max_ts(a: i64, b: i64) -> i64 {
    if a <= b { b } else { a }
}

fn is_reserved(k: &str) -> bool {
    k.starts_with("flygraph:")
}

fn is_seed_kind(k: &str) -> bool {
    k == K_RETIRED || k == K_LEASE
}

fn next_event(s: &GraphState, now: i64) -> EventRow {
    EventRow {
        event_id: s.last_event_id() + 1,
        recorded_at: max_ts(s.last_recorded_at(), now),
    }
}

fn push_event(s: &GraphState, ev: EventRow) -> GraphState {
    let mut events = vec![ev];
    events.extend(s.events.clone());
    GraphState {
        events,
        vocab: s.vocab.clone(),
        nodes: s.nodes.clone(),
        edges: s.edges.clone(),
        claims: s.claims.clone(),
    }
}

pub fn step(s: &GraphState, now: i64, op: &WriteOp) -> Result<(u64, GraphState), StoreError> {
    let ev = next_event(s, now);
    match op {
        WriteOp::AddKind { kind } => step_add_kind(s, ev, kind),
        WriteOp::RetireKind { kind } => step_retire_kind(s, ev, kind),
        WriteOp::RecordNode {
            node_id,
            kind,
            value,
        } => step_record_node(s, ev, node_id, kind, value),
        WriteOp::RecordEdge {
            edge_id,
            src,
            dst,
            kind,
        } => step_record_edge(s, ev, edge_id, src, dst, kind),
        WriteOp::AcquireClaim {
            node_id,
            holder,
            expires_at,
            claim_id,
        } => step_acquire_claim(s, ev, node_id, holder, *expires_at, claim_id),
        WriteOp::RetireClaim { claim_id } => step_retire_claim(s, ev, claim_id),
        WriteOp::TransferClaim {
            old_claim_id,
            new_holder,
            new_expires_at,
            new_claim_id,
        } => step_transfer_claim(
            s,
            ev,
            old_claim_id,
            new_holder,
            *new_expires_at,
            new_claim_id,
        ),
    }
}

fn step_add_kind(
    s: &GraphState,
    ev: EventRow,
    kind: &str,
) -> Result<(u64, GraphState), StoreError> {
    if is_reserved(kind) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: kind name is reserved".into(),
        ));
    }
    if s.kind_retired(kind) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: cannot re-add retired kind".into(),
        ));
    }
    if s.kind_exists(kind) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: kind already exists".into(),
        ));
    }
    let mut next = push_event(s, ev.clone());
    next.vocab.insert(
        0,
        VocabRow {
            event_id: ev.event_id,
            kind: kind.into(),
            action: VocabAction::Add,
            version: s.vocab_version() + 1,
        },
    );
    Ok((ev.event_id, next))
}

fn step_retire_kind(
    s: &GraphState,
    ev: EventRow,
    kind: &str,
) -> Result<(u64, GraphState), StoreError> {
    if is_seed_kind(kind) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: seed kind is permanently locked".into(),
        ));
    }
    if !s.kind_exists(kind) {
        return Err(StoreError::NotFound("NOT_FOUND: unknown kind".into()));
    }
    if s.kind_retired(kind) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: kind already retired".into(),
        ));
    }
    let mut next = push_event(s, ev.clone());
    next.vocab.insert(
        0,
        VocabRow {
            event_id: ev.event_id,
            kind: kind.into(),
            action: VocabAction::Retire,
            version: s.vocab_version() + 1,
        },
    );
    Ok((ev.event_id, next))
}

fn step_record_node(
    s: &GraphState,
    ev: EventRow,
    nid: &str,
    kind: &str,
    value: &Option<String>,
) -> Result<(u64, GraphState), StoreError> {
    check_node_write(s, nid, kind, value)?;
    let mut next = push_event(s, ev.clone());
    next.nodes.insert(
        0,
        NodeRec {
            event_id: ev.event_id,
            node_id: nid.into(),
            kind: kind.into(),
            value: value.clone(),
        },
    );
    Ok((ev.event_id, next))
}

fn check_node_write(
    s: &GraphState,
    nid: &str,
    kind: &str,
    value: &Option<String>,
) -> Result<(), StoreError> {
    if !s.kind_active(kind) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: kind unknown or retired".into(),
        ));
    }
    if kind == K_LEASE {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: flygraph:lease cannot label a node or an edge".into(),
        ));
    }
    if s.node_retired(nid) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: node is permanently retired".into(),
        ));
    }
    if kind == K_RETIRED && !s.node_exists(nid) {
        return Err(StoreError::NotFound(
            "NOT_FOUND: cannot retire unknown node".into(),
        ));
    }
    if kind == K_RETIRED && value.is_some() {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: node retirement value must be None".into(),
        ));
    }
    Ok(())
}

fn step_record_edge(
    s: &GraphState,
    ev: EventRow,
    eid: &str,
    src: &str,
    dst: &str,
    kind: &str,
) -> Result<(u64, GraphState), StoreError> {
    check_edge_write(s, eid, src, dst, kind)?;
    let mut next = push_event(s, ev.clone());
    next.edges.insert(
        0,
        EdgeRec {
            event_id: ev.event_id,
            edge_id: eid.into(),
            src_node_id: src.into(),
            dst_node_id: dst.into(),
            kind: kind.into(),
        },
    );
    Ok((ev.event_id, next))
}

fn check_edge_write(
    s: &GraphState,
    eid: &str,
    src: &str,
    dst: &str,
    kind: &str,
) -> Result<(), StoreError> {
    if !s.kind_active(kind) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: kind unknown or retired".into(),
        ));
    }
    if kind == K_LEASE {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: flygraph:lease cannot label a node or an edge".into(),
        ));
    }
    if s.edge_retired(eid) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: edge is permanently retired".into(),
        ));
    }
    check_edge_endpoints(s, eid, src, dst, kind)
}

fn check_edge_endpoints(
    s: &GraphState,
    eid: &str,
    src: &str,
    dst: &str,
    kind: &str,
) -> Result<(), StoreError> {
    if !s.node_exists(src) || !s.node_exists(dst) {
        return Err(StoreError::NotFound(
            "NOT_FOUND: edge endpoint node does not exist".into(),
        ));
    }
    if s.node_retired(src) || s.node_retired(dst) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: edge endpoint node is retired".into(),
        ));
    }
    if s.edge_endpoints_mismatch(eid, src, dst) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: edge endpoints are immutable".into(),
        ));
    }
    if kind == K_RETIRED && !s.edge_exists(eid) {
        return Err(StoreError::NotFound(
            "NOT_FOUND: cannot retire unknown edge".into(),
        ));
    }
    Ok(())
}

fn step_acquire_claim(
    s: &GraphState,
    ev: EventRow,
    nid: &str,
    holder: &str,
    exp: i64,
    cid: &str,
) -> Result<(u64, GraphState), StoreError> {
    check_acquire(s, &ev, nid, exp, cid)?;
    let mut next = push_event(s, ev.clone());
    next.claims.insert(
        0,
        ClaimRec {
            event_id: ev.event_id,
            claim_id: cid.into(),
            node_id: nid.into(),
            holder: holder.into(),
            kind: K_LEASE.into(),
            expires_at: exp,
        },
    );
    Ok((ev.event_id, next))
}

fn check_acquire(
    s: &GraphState,
    ev: &EventRow,
    nid: &str,
    exp: i64,
    cid: &str,
) -> Result<(), StoreError> {
    if !s.node_exists(nid) {
        return Err(StoreError::NotFound(
            "NOT_FOUND: claim target node does not exist".into(),
        ));
    }
    if s.node_retired(nid) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: cannot claim retired node".into(),
        ));
    }
    if s.claim_exists(cid) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: claim_id must be fresh".into(),
        ));
    }
    if exp <= ev.recorded_at {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: expires_at must be > recorded_at".into(),
        ));
    }
    if s.node_has_active_claim(nid, ev.recorded_at) {
        return Err(StoreError::ClaimConflict(
            "CONFLICT: node already holds an active lease".into(),
        ));
    }
    Ok(())
}

fn step_retire_claim(
    s: &GraphState,
    ev: EventRow,
    cid: &str,
) -> Result<(u64, GraphState), StoreError> {
    let Some(old) = s.claim_lease(cid) else {
        return Err(StoreError::NotFound("NOT_FOUND: unknown claim_id".into()));
    };
    if s.claim_retired(cid) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: claim already retired".into(),
        ));
    }
    let mut next = push_event(s, ev.clone());
    next.claims.insert(0, retired_claim(&ev, cid, old));
    Ok((ev.event_id, next))
}

fn retired_claim(ev: &EventRow, cid: &str, old: &ClaimRec) -> ClaimRec {
    ClaimRec {
        event_id: ev.event_id,
        claim_id: cid.into(),
        node_id: old.node_id.clone(),
        holder: old.holder.clone(),
        kind: K_RETIRED.into(),
        expires_at: old.expires_at,
    }
}

fn step_transfer_claim(
    s: &GraphState,
    ev: EventRow,
    old_cid: &str,
    new_holder: &str,
    new_exp: i64,
    new_cid: &str,
) -> Result<(u64, GraphState), StoreError> {
    let old = check_transfer(s, &ev, old_cid, new_exp, new_cid)?;
    let mut next = push_event(s, ev.clone());
    next.claims.insert(0, retired_claim(&ev, old_cid, &old));
    next.claims.insert(
        0,
        ClaimRec {
            event_id: ev.event_id,
            claim_id: new_cid.into(),
            node_id: old.node_id,
            holder: new_holder.into(),
            kind: K_LEASE.into(),
            expires_at: new_exp,
        },
    );
    Ok((ev.event_id, next))
}

fn check_transfer(
    s: &GraphState,
    ev: &EventRow,
    old_cid: &str,
    new_exp: i64,
    new_cid: &str,
) -> Result<ClaimRec, StoreError> {
    let Some(old) = s.claim_lease(old_cid) else {
        return Err(StoreError::NotFound("NOT_FOUND: unknown claim_id".into()));
    };
    if s.claim_retired(old_cid) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: claim already retired".into(),
        ));
    }
    if s.node_retired(&old.node_id) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: target node is retired".into(),
        ));
    }
    if ev.recorded_at >= old.expires_at {
        return Err(StoreError::ClaimConflict(
            "CONFLICT: old claim expired at recorded_at".into(),
        ));
    }
    if s.claim_exists(new_cid) || new_cid == old_cid {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: new_claim_id must be fresh".into(),
        ));
    }
    if new_exp <= ev.recorded_at {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: new_expires_at must be > recorded_at".into(),
        ));
    }
    Ok(old.clone())
}

pub fn apply_payload(s: &GraphState, timestamp: i64, payload: &[u8]) -> GraphState {
    match decode_graph_op(payload) {
        None => s.clone(),
        Some(op) => match step(s, timestamp, &op) {
            Ok((_, next)) => next,
            Err(_) => s.clone(),
        },
    }
}

pub fn project_graph_state(t0: i64, events: &[(i64, Vec<u8>)]) -> GraphState {
    let mut state = crate::model::implicit_genesis(t0);
    for (timestamp, payload) in events {
        state = apply_payload(&state, *timestamp, payload);
    }
    state
}
