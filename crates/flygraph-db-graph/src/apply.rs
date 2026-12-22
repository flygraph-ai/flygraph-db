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

pub(crate) fn next_event(s: &GraphState, now: i64) -> EventRow {
    EventRow {
        event_id: s.last_event_id() + 1,
        recorded_at: max_ts(s.last_recorded_at(), now),
    }
}

pub fn check_op(s: &GraphState, now: i64, op: &WriteOp) -> Result<EventRow, StoreError> {
    let ev = next_event(s, now);
    match op {
        WriteOp::AddKind { kind } => check_add_kind(s, kind)?,
        WriteOp::RetireKind { kind } => check_retire_kind(s, kind)?,
        WriteOp::RecordNode {
            node_id,
            kind,
            value,
        } => check_node_write(s, node_id, kind, value)?,
        WriteOp::RecordEdge {
            edge_id,
            src,
            dst,
            kind,
        } => check_edge_write(s, edge_id, src, dst, kind)?,
        WriteOp::AcquireClaim {
            node_id,
            expires_at,
            claim_id,
            ..
        } => check_acquire(s, &ev, node_id, *expires_at, claim_id)?,
        WriteOp::RetireClaim { claim_id } => {
            check_retire_claim(s, claim_id)?;
        }
        WriteOp::TransferClaim {
            old_claim_id,
            new_expires_at,
            new_claim_id,
            ..
        } => {
            check_transfer(s, &ev, old_claim_id, *new_expires_at, new_claim_id)?;
        }
    }
    Ok(ev)
}

pub fn apply_checked(s: &mut GraphState, ev: EventRow, op: &WriteOp) {
    s.push_event_row(ev.clone());
    match op {
        WriteOp::AddKind { kind } => apply_add_kind(s, &ev, kind),
        WriteOp::RetireKind { kind } => apply_retire_kind(s, &ev, kind),
        WriteOp::RecordNode {
            node_id,
            kind,
            value,
        } => apply_record_node(s, &ev, node_id, kind, value),
        WriteOp::RecordEdge {
            edge_id,
            src,
            dst,
            kind,
        } => apply_record_edge(s, &ev, edge_id, src, dst, kind),
        WriteOp::AcquireClaim {
            node_id,
            holder,
            expires_at,
            claim_id,
        } => apply_acquire_claim(s, &ev, node_id, holder, *expires_at, claim_id),
        WriteOp::RetireClaim { claim_id } => apply_retire_claim(s, &ev, claim_id),
        WriteOp::TransferClaim {
            old_claim_id,
            new_holder,
            new_expires_at,
            new_claim_id,
        } => apply_transfer_claim(
            s,
            &ev,
            old_claim_id,
            new_holder,
            *new_expires_at,
            new_claim_id,
        ),
    }
}

pub fn step_in_place(s: &mut GraphState, now: i64, op: &WriteOp) -> Result<u64, StoreError> {
    let ev = check_op(s, now, op)?;
    let id = ev.event_id;
    apply_checked(s, ev, op);
    Ok(id)
}

fn check_add_kind(s: &GraphState, kind: &str) -> Result<(), StoreError> {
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
    Ok(())
}

fn apply_add_kind(s: &mut GraphState, ev: &EventRow, kind: &str) {
    s.push_vocab_row(VocabRow {
        event_id: ev.event_id,
        kind: kind.into(),
        action: VocabAction::Add,
        version: s.vocab_version() + 1,
    });
}

fn check_retire_kind(s: &GraphState, kind: &str) -> Result<(), StoreError> {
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
    Ok(())
}

fn apply_retire_kind(s: &mut GraphState, ev: &EventRow, kind: &str) {
    s.push_vocab_row(VocabRow {
        event_id: ev.event_id,
        kind: kind.into(),
        action: VocabAction::Retire,
        version: s.vocab_version() + 1,
    });
}

pub(crate) fn apply_record_node(
    s: &mut GraphState,
    ev: &EventRow,
    nid: &str,
    kind: &str,
    value: &Option<String>,
) {
    s.push_node_row(NodeRec {
        event_id: ev.event_id,
        node_id: nid.into(),
        kind: kind.into(),
        value: value.clone(),
    });
}

pub(crate) fn check_node_write(
    s: &GraphState,
    nid: &str,
    kind: &str,
    value: &Option<String>,
) -> Result<(), StoreError> {
    check_record_kind(s, kind)?;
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
    check_retire_node_value(kind, value)
}

fn check_record_kind(s: &GraphState, kind: &str) -> Result<(), StoreError> {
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
    Ok(())
}

fn check_retire_node_value(kind: &str, value: &Option<String>) -> Result<(), StoreError> {
    if kind == K_RETIRED && value.is_some() {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: node retirement value must be None".into(),
        ));
    }
    Ok(())
}

#[cfg(feature = "compiled-replay-experiment")]
pub(crate) fn check_record_after_acquire(
    s: &GraphState,
    kind: &str,
    value: &Option<String>,
) -> Result<(), StoreError> {
    check_record_kind(s, kind)?;
    check_retire_node_value(kind, value)
}

fn apply_record_edge(
    s: &mut GraphState,
    ev: &EventRow,
    eid: &str,
    src: &str,
    dst: &str,
    kind: &str,
) {
    s.push_edge_row(EdgeRec {
        event_id: ev.event_id,
        edge_id: eid.into(),
        src_node_id: src.into(),
        dst_node_id: dst.into(),
        kind: kind.into(),
    });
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

pub(crate) fn apply_acquire_claim(
    s: &mut GraphState,
    ev: &EventRow,
    nid: &str,
    holder: &str,
    exp: i64,
    cid: &str,
) {
    s.push_claim_row(ClaimRec {
        event_id: ev.event_id,
        claim_id: cid.into(),
        node_id: nid.into(),
        holder: holder.into(),
        kind: K_LEASE.into(),
        expires_at: exp,
    });
}

pub(crate) fn check_acquire(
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

pub(crate) fn check_retire_claim(s: &GraphState, cid: &str) -> Result<(), StoreError> {
    if s.claim_lease(cid).is_none() {
        return Err(StoreError::NotFound("NOT_FOUND: unknown claim_id".into()));
    }
    if s.claim_retired(cid) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: claim already retired".into(),
        ));
    }
    Ok(())
}

pub(crate) fn apply_retire_claim(s: &mut GraphState, ev: &EventRow, cid: &str) {
    let Some(old) = s.claim_lease(cid).cloned() else {
        return;
    };
    s.push_claim_row(retired_claim(ev, cid, &old));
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

fn apply_transfer_claim(
    s: &mut GraphState,
    ev: &EventRow,
    old_cid: &str,
    new_holder: &str,
    new_exp: i64,
    new_cid: &str,
) {
    let Some(old) = s.claim_lease(old_cid).cloned() else {
        return;
    };
    s.push_claim_row(retired_claim(ev, old_cid, &old));
    s.push_claim_row(ClaimRec {
        event_id: ev.event_id,
        claim_id: new_cid.into(),
        node_id: old.node_id,
        holder: new_holder.into(),
        kind: K_LEASE.into(),
        expires_at: new_exp,
    });
}

fn check_transfer(
    s: &GraphState,
    ev: &EventRow,
    old_cid: &str,
    new_exp: i64,
    new_cid: &str,
) -> Result<(), StoreError> {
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
    Ok(())
}

pub fn apply_payload_in_place(s: &mut GraphState, timestamp: i64, payload: &[u8]) {
    let Some(op) = decode_graph_op(payload) else {
        return;
    };
    let _ = step_in_place(s, timestamp, &op);
}
