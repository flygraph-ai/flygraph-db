use std::cell::Cell;

use flygraph_db::EventRecord;

use crate::apply::{apply_checked, check_op};
use crate::codec::decode_graph_op;
use crate::error::StoreError;
use crate::model::{
    ClaimRec, EventRow, GraphState, K_LEASE, K_RETIRED, NodeRec, WriteOp, implicit_genesis,
};

const MODE_UNSET: u8 = 255;
const MODE_OFF: u8 = 0;
const MODE_A: u8 = 1;
const MODE_B: u8 = 2;

thread_local! {
    static MODE: Cell<u8> = const { Cell::new(MODE_UNSET) };
    static HITS: Cell<u64> = const { Cell::new(0) };
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Off,
    A,
    B,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SkipReason {
    Undecodable,
    Rejected(StoreError),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rejection {
    pub index: usize,
    pub reason: SkipReason,
}

#[derive(Clone, Debug)]
pub struct ReplayReport {
    pub state: GraphState,
    pub applied_seq: u64,
    pub rejections: Vec<Rejection>,
}

pub fn set_mode(mode: Mode) {
    MODE.with(|cell| cell.set(mode_code(mode)));
}

pub fn hits() -> u64 {
    HITS.with(Cell::get)
}

pub fn reset_hits() {
    HITS.with(|cell| cell.set(0));
}

fn mode_code(mode: Mode) -> u8 {
    match mode {
        Mode::Off => MODE_OFF,
        Mode::A => MODE_A,
        Mode::B => MODE_B,
    }
}

fn mode_from_code(code: u8) -> Mode {
    match code {
        MODE_A => Mode::A,
        MODE_B => Mode::B,
        _ => Mode::Off,
    }
}

fn env_mode() -> Mode {
    match std::env::var("FLYGRAPH_COMPILED_REPLAY") {
        Ok(value) if value == "a" || value == "A" => Mode::A,
        Ok(value) if value == "b" || value == "B" => Mode::B,
        _ => Mode::Off,
    }
}

pub fn current_mode() -> Mode {
    MODE.with(|cell| {
        let code = cell.get();
        if code == MODE_UNSET {
            env_mode()
        } else {
            mode_from_code(code)
        }
    })
}

pub fn active() -> bool {
    current_mode() != Mode::Off
}

fn bump_hits() {
    HITS.with(|cell| cell.set(cell.get().saturating_add(1)));
}

fn max_ts(a: i64, b: i64) -> i64 {
    if a <= b { b } else { a }
}

fn next_event(s: &GraphState, now: i64) -> EventRow {
    EventRow {
        event_id: s.last_event_id() + 1,
        recorded_at: max_ts(s.last_recorded_at(), now),
    }
}

fn pending(events: &[EventRecord], applied_seq: u64) -> Vec<(usize, &EventRecord)> {
    events
        .iter()
        .enumerate()
        .filter(|(_, event)| event.id.0 > applied_seq)
        .collect()
}

fn decode_pending(pending: &[(usize, &EventRecord)]) -> Vec<Option<WriteOp>> {
    pending
        .iter()
        .map(|(_, event)| decode_graph_op(&event.payload))
        .collect()
}

fn is_window(a: &Option<WriteOp>, b: &Option<WriteOp>, c: &Option<WriteOp>) -> bool {
    match (a, b, c) {
        (
            Some(WriteOp::AcquireClaim {
                node_id, claim_id, ..
            }),
            Some(WriteOp::RecordNode { node_id: n2, .. }),
            Some(WriteOp::RetireClaim { claim_id: c2 }),
        ) => node_id == n2 && claim_id == c2,
        _ => false,
    }
}

fn push_rejection(out: &mut Option<&mut Vec<Rejection>>, index: usize, reason: SkipReason) {
    if let Some(list) = out.as_mut() {
        list.push(Rejection { index, reason });
    }
}

fn apply_decoded(
    state: &mut GraphState,
    timestamp: i64,
    decoded: &Option<WriteOp>,
    index: usize,
    rejections: &mut Option<&mut Vec<Rejection>>,
) {
    let Some(op) = decoded else {
        push_rejection(rejections, index, SkipReason::Undecodable);
        return;
    };
    match check_op(state, timestamp, op) {
        Ok(ev) => apply_checked(state, ev, op),
        Err(err) => push_rejection(rejections, index, SkipReason::Rejected(err)),
    }
}

fn specialized_acquire(
    state: &mut GraphState,
    now: i64,
    node_id: &str,
    holder: &str,
    expires_at: i64,
    claim_id: &str,
) -> Result<(), StoreError> {
    let op = WriteOp::AcquireClaim {
        node_id: node_id.into(),
        holder: holder.into(),
        expires_at,
        claim_id: claim_id.into(),
    };
    let ev = check_op(state, now, &op)?;
    apply_checked(state, ev, &op);
    Ok(())
}

fn specialized_record(
    state: &mut GraphState,
    now: i64,
    node_id: &str,
    kind: &str,
    value: &Option<String>,
) -> Result<(), StoreError> {
    let op = WriteOp::RecordNode {
        node_id: node_id.into(),
        kind: kind.into(),
        value: value.clone(),
    };
    let ev = check_op(state, now, &op)?;
    apply_checked(state, ev, &op);
    Ok(())
}

fn specialized_retire(state: &mut GraphState, now: i64, claim_id: &str) -> Result<(), StoreError> {
    let op = WriteOp::RetireClaim {
        claim_id: claim_id.into(),
    };
    let ev = check_op(state, now, &op)?;
    apply_checked(state, ev, &op);
    Ok(())
}

fn skip_specialized(
    result: Result<(), StoreError>,
    index: usize,
    rejections: &mut Option<&mut Vec<Rejection>>,
) {
    if let Err(err) = result {
        push_rejection(rejections, index, SkipReason::Rejected(err));
    }
}

struct WindowCall<'a> {
    t1: i64,
    t2: i64,
    t3: i64,
    acquire: &'a WriteOp,
    record: &'a WriteOp,
    retire: &'a WriteOp,
    i1: usize,
    i2: usize,
    i3: usize,
}

fn compiled_window_a(
    state: &mut GraphState,
    window: &WindowCall<'_>,
    rejections: &mut Option<&mut Vec<Rejection>>,
) {
    let WriteOp::AcquireClaim {
        node_id,
        holder,
        expires_at,
        claim_id,
    } = window.acquire
    else {
        return;
    };
    let WriteOp::RecordNode {
        node_id: rec_node,
        kind,
        value,
    } = window.record
    else {
        return;
    };
    let WriteOp::RetireClaim {
        claim_id: ret_claim,
    } = window.retire
    else {
        return;
    };
    let acquired = specialized_acquire(state, window.t1, node_id, holder, *expires_at, claim_id);
    skip_specialized(acquired, window.i1, rejections);
    let recorded = specialized_record(state, window.t2, rec_node, kind, value);
    skip_specialized(recorded, window.i2, rejections);
    let retired = specialized_retire(state, window.t3, ret_claim);
    skip_specialized(retired, window.i3, rejections);
}

fn record_after_acquire(
    state: &mut GraphState,
    now: i64,
    node_id: &str,
    kind: &str,
    value: &Option<String>,
) -> Result<(), StoreError> {
    if !state.kind_active(kind) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: kind unknown or retired".into(),
        ));
    }
    if kind == K_LEASE {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: flygraph:lease cannot label a node or an edge".into(),
        ));
    }
    if kind == K_RETIRED && value.is_some() {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: node retirement value must be None".into(),
        ));
    }
    let ev = next_event(state, now);
    state.push_event_row(ev.clone());
    state.push_node_row(NodeRec {
        event_id: ev.event_id,
        node_id: node_id.into(),
        kind: kind.into(),
        value: value.clone(),
    });
    Ok(())
}

fn retire_after_acquire(
    state: &mut GraphState,
    now: i64,
    claim_id: &str,
    node_id: &str,
    holder: &str,
    expires_at: i64,
) {
    let ev = next_event(state, now);
    state.push_event_row(ev.clone());
    state.push_claim_row(ClaimRec {
        event_id: ev.event_id,
        claim_id: claim_id.into(),
        node_id: node_id.into(),
        holder: holder.into(),
        kind: K_RETIRED.into(),
        expires_at,
    });
}

fn compiled_window_b(
    state: &mut GraphState,
    window: &WindowCall<'_>,
    rejections: &mut Option<&mut Vec<Rejection>>,
) {
    let WriteOp::AcquireClaim {
        node_id,
        holder,
        expires_at,
        claim_id,
    } = window.acquire
    else {
        return;
    };
    let WriteOp::RecordNode { kind, value, .. } = window.record else {
        return;
    };
    match specialized_acquire(state, window.t1, node_id, holder, *expires_at, claim_id) {
        Err(err) => {
            push_rejection(rejections, window.i1, SkipReason::Rejected(err));
            let recorded = specialized_record_op(state, window.t2, window.record);
            skip_specialized(recorded, window.i2, rejections);
            let retired = specialized_retire_op(state, window.t3, window.retire);
            skip_specialized(retired, window.i3, rejections);
        }
        Ok(()) => match record_after_acquire(state, window.t2, node_id, kind, value) {
            Err(err) => {
                push_rejection(rejections, window.i2, SkipReason::Rejected(err));
                retire_after_acquire(state, window.t3, claim_id, node_id, holder, *expires_at);
            }
            Ok(()) => {
                retire_after_acquire(state, window.t3, claim_id, node_id, holder, *expires_at);
            }
        },
    }
}

fn specialized_record_op(state: &mut GraphState, now: i64, op: &WriteOp) -> Result<(), StoreError> {
    let WriteOp::RecordNode {
        node_id,
        kind,
        value,
    } = op
    else {
        return Ok(());
    };
    specialized_record(state, now, node_id, kind, value)
}

fn specialized_retire_op(state: &mut GraphState, now: i64, op: &WriteOp) -> Result<(), StoreError> {
    let WriteOp::RetireClaim { claim_id } = op else {
        return Ok(());
    };
    specialized_retire(state, now, claim_id)
}

fn apply_window(
    state: &mut GraphState,
    mode: Mode,
    pending: &[(usize, &EventRecord)],
    decoded: &[Option<WriteOp>],
    at: usize,
    rejections: &mut Option<&mut Vec<Rejection>>,
) {
    let (i1, e1) = pending[at];
    let (i2, e2) = pending[at + 1];
    let (i3, e3) = pending[at + 2];
    let (Some(op1), Some(op2), Some(op3)) = (&decoded[at], &decoded[at + 1], &decoded[at + 2])
    else {
        return;
    };
    bump_hits();
    let window = WindowCall {
        t1: e1.timestamp,
        t2: e2.timestamp,
        t3: e3.timestamp,
        acquire: op1,
        record: op2,
        retire: op3,
        i1,
        i2,
        i3,
    };
    match mode {
        Mode::A => compiled_window_a(state, &window, rejections),
        Mode::B => compiled_window_b(state, &window, rejections),
        Mode::Off => {}
    }
}

fn mixed_replay(
    state: &mut GraphState,
    applied_seq: &mut u64,
    pending: &[(usize, &EventRecord)],
    decoded: &[Option<WriteOp>],
    mode: Mode,
    rejections: &mut Option<&mut Vec<Rejection>>,
) {
    let mut at = 0usize;
    while at < pending.len() {
        if at + 2 < pending.len() && is_window(&decoded[at], &decoded[at + 1], &decoded[at + 2]) {
            apply_window(state, mode, pending, decoded, at, rejections);
            *applied_seq = pending[at + 2].1.id.0;
            at += 3;
        } else {
            let (index, event) = pending[at];
            apply_decoded(state, event.timestamp, &decoded[at], index, rejections);
            *applied_seq = event.id.0;
            at += 1;
        }
    }
}

fn interpret_pending(
    state: &mut GraphState,
    applied_seq: &mut u64,
    pending: &[(usize, &EventRecord)],
    decoded: &[Option<WriteOp>],
    rejections: &mut Option<&mut Vec<Rejection>>,
) {
    for (offset, (index, event)) in pending.iter().enumerate() {
        apply_decoded(state, event.timestamp, &decoded[offset], *index, rejections);
        *applied_seq = event.id.0;
    }
}

pub fn replay_from(
    state: &mut GraphState,
    applied_seq: &mut u64,
    events: &[EventRecord],
    mode: Mode,
    rejections: &mut Option<&mut Vec<Rejection>>,
) {
    let pending = pending(events, *applied_seq);
    let decoded = decode_pending(&pending);
    match mode {
        Mode::Off => interpret_pending(state, applied_seq, &pending, &decoded, rejections),
        Mode::A | Mode::B => mixed_replay(state, applied_seq, &pending, &decoded, mode, rejections),
    }
}

pub fn replay_production(state: &mut GraphState, applied_seq: &mut u64, events: &[EventRecord]) {
    let mut none = None;
    replay_from(state, applied_seq, events, current_mode(), &mut none);
}

pub fn replay_report(t0: i64, events: &[EventRecord], mode: Mode) -> ReplayReport {
    let mut state = implicit_genesis(t0);
    let mut applied_seq = 0u64;
    let mut rejections = Vec::new();
    {
        let mut slot = Some(&mut rejections);
        replay_from(&mut state, &mut applied_seq, events, mode, &mut slot);
    }
    ReplayReport {
        state,
        applied_seq,
        rejections,
    }
}

pub fn catch_up_report(
    mut state: GraphState,
    mut applied_seq: u64,
    events: &[EventRecord],
    mode: Mode,
) -> ReplayReport {
    let mut rejections = Vec::new();
    {
        let mut slot = Some(&mut rejections);
        replay_from(&mut state, &mut applied_seq, events, mode, &mut slot);
    }
    ReplayReport {
        state,
        applied_seq,
        rejections,
    }
}
