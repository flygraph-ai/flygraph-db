use std::cell::Cell;

use flygraph_db::EventRecord;

use crate::apply::{
    apply_acquire_claim, apply_record_node, apply_retire_claim, check_acquire, check_node_write,
    check_record_after_acquire, check_retire_claim, next_event, step_in_place,
};
use crate::codec::decode_graph_op;
use crate::error::StoreError;
use crate::model::{ClaimRec, GraphState, K_RETIRED, WriteOp, implicit_genesis};

const MODE_UNSET: u8 = 255;
const MODE_OFF: u8 = 0;
const MODE_A: u8 = 1;
const MODE_B: u8 = 2;

thread_local! {
    static MODE: Cell<u8> = const { Cell::new(MODE_UNSET) };
}

#[cfg(feature = "compiled-replay-hits")]
thread_local! {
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

struct Slot<'a> {
    index: usize,
    event: &'a EventRecord,
    decoded: Option<WriteOp>,
}

pub fn set_mode(mode: Mode) {
    MODE.with(|cell| cell.set(mode_code(mode)));
}

pub fn hits() -> u64 {
    #[cfg(feature = "compiled-replay-hits")]
    {
        HITS.with(Cell::get)
    }
    #[cfg(not(feature = "compiled-replay-hits"))]
    {
        0
    }
}

pub fn reset_hits() {
    #[cfg(feature = "compiled-replay-hits")]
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

fn bump_hits() {
    #[cfg(feature = "compiled-replay-hits")]
    HITS.with(|cell| cell.set(cell.get().saturating_add(1)));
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

fn apply_slot(
    state: &mut GraphState,
    slot: &Slot<'_>,
    rejections: &mut Option<&mut Vec<Rejection>>,
) {
    let Some(op) = slot.decoded.as_ref() else {
        push_rejection(rejections, slot.index, SkipReason::Undecodable);
        return;
    };
    if let Err(err) = step_in_place(state, slot.event.timestamp, op) {
        push_rejection(rejections, slot.index, SkipReason::Rejected(err));
    }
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

fn specialized_acquire(
    state: &mut GraphState,
    now: i64,
    node_id: &str,
    holder: &str,
    expires_at: i64,
    claim_id: &str,
) -> Result<(), StoreError> {
    let ev = next_event(state, now);
    check_acquire(state, &ev, node_id, expires_at, claim_id)?;
    state.push_event_row(ev.clone());
    apply_acquire_claim(state, &ev, node_id, holder, expires_at, claim_id);
    Ok(())
}

fn specialized_record(
    state: &mut GraphState,
    now: i64,
    node_id: &str,
    kind: &str,
    value: &Option<String>,
) -> Result<(), StoreError> {
    let ev = next_event(state, now);
    check_node_write(state, node_id, kind, value)?;
    state.push_event_row(ev.clone());
    apply_record_node(state, &ev, node_id, kind, value);
    Ok(())
}

fn specialized_retire(state: &mut GraphState, now: i64, claim_id: &str) -> Result<(), StoreError> {
    let ev = next_event(state, now);
    check_retire_claim(state, claim_id)?;
    state.push_event_row(ev.clone());
    apply_retire_claim(state, &ev, claim_id);
    Ok(())
}

fn compiled_window_a(
    state: &mut GraphState,
    a: &Slot<'_>,
    b: &Slot<'_>,
    c: &Slot<'_>,
    rejections: &mut Option<&mut Vec<Rejection>>,
) {
    let (
        Some(WriteOp::AcquireClaim {
            node_id,
            holder,
            expires_at,
            claim_id,
        }),
        Some(WriteOp::RecordNode {
            node_id: rec_node,
            kind,
            value,
        }),
        Some(WriteOp::RetireClaim {
            claim_id: ret_claim,
        }),
    ) = (a.decoded.as_ref(), b.decoded.as_ref(), c.decoded.as_ref())
    else {
        return;
    };
    skip_specialized(
        specialized_acquire(
            state,
            a.event.timestamp,
            node_id,
            holder,
            *expires_at,
            claim_id,
        ),
        a.index,
        rejections,
    );
    skip_specialized(
        specialized_record(state, b.event.timestamp, rec_node, kind, value),
        b.index,
        rejections,
    );
    skip_specialized(
        specialized_retire(state, c.event.timestamp, ret_claim),
        c.index,
        rejections,
    );
}

fn record_after_acquire(
    state: &mut GraphState,
    now: i64,
    node_id: &str,
    kind: &str,
    value: &Option<String>,
) -> Result<(), StoreError> {
    let ev = next_event(state, now);
    check_record_after_acquire(state, kind, value)?;
    state.push_event_row(ev.clone());
    apply_record_node(state, &ev, node_id, kind, value);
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
    a: &Slot<'_>,
    b: &Slot<'_>,
    c: &Slot<'_>,
    rejections: &mut Option<&mut Vec<Rejection>>,
) {
    let (
        Some(WriteOp::AcquireClaim {
            node_id,
            holder,
            expires_at,
            claim_id,
        }),
        Some(WriteOp::RecordNode {
            node_id: rec_node,
            kind,
            value,
        }),
        Some(WriteOp::RetireClaim {
            claim_id: ret_claim,
        }),
    ) = (a.decoded.as_ref(), b.decoded.as_ref(), c.decoded.as_ref())
    else {
        return;
    };
    match specialized_acquire(
        state,
        a.event.timestamp,
        node_id,
        holder,
        *expires_at,
        claim_id,
    ) {
        Err(err) => {
            push_rejection(rejections, a.index, SkipReason::Rejected(err));
            skip_specialized(
                specialized_record(state, b.event.timestamp, rec_node, kind, value),
                b.index,
                rejections,
            );
            skip_specialized(
                specialized_retire(state, c.event.timestamp, ret_claim),
                c.index,
                rejections,
            );
        }
        Ok(()) => match record_after_acquire(state, b.event.timestamp, node_id, kind, value) {
            Err(err) => {
                push_rejection(rejections, b.index, SkipReason::Rejected(err));
                retire_after_acquire(
                    state,
                    c.event.timestamp,
                    claim_id,
                    node_id,
                    holder,
                    *expires_at,
                );
            }
            Ok(()) => {
                retire_after_acquire(
                    state,
                    c.event.timestamp,
                    claim_id,
                    node_id,
                    holder,
                    *expires_at,
                );
            }
        },
    }
}

fn apply_window(
    state: &mut GraphState,
    mode: Mode,
    a: &Slot<'_>,
    b: &Slot<'_>,
    c: &Slot<'_>,
    rejections: &mut Option<&mut Vec<Rejection>>,
) {
    bump_hits();
    match mode {
        Mode::A => compiled_window_a(state, a, b, c, rejections),
        Mode::B => compiled_window_b(state, a, b, c, rejections),
        Mode::Off => {}
    }
}

fn eligible(
    events: &[EventRecord],
    applied_seq: u64,
) -> impl Iterator<Item = (usize, &EventRecord)> {
    let mut last = applied_seq;
    events.iter().enumerate().filter(move |(_, event)| {
        if event.id.0 > last {
            last = event.id.0;
            true
        } else {
            false
        }
    })
}

fn fill_slot<'a>(index: usize, event: &'a EventRecord) -> Slot<'a> {
    Slot {
        index,
        event,
        decoded: decode_graph_op(&event.payload),
    }
}

fn window_ready(buf: &[Slot<'_>]) -> bool {
    buf.len() == 3 && is_window(&buf[0].decoded, &buf[1].decoded, &buf[2].decoded)
}

fn drain_one(
    state: &mut GraphState,
    applied_seq: &mut u64,
    buf: &mut Vec<Slot<'_>>,
    rejections: &mut Option<&mut Vec<Rejection>>,
) {
    let slot = buf.remove(0);
    apply_slot(state, &slot, rejections);
    *applied_seq = slot.event.id.0;
}

fn drain_window(
    state: &mut GraphState,
    applied_seq: &mut u64,
    buf: &mut Vec<Slot<'_>>,
    mode: Mode,
    rejections: &mut Option<&mut Vec<Rejection>>,
) {
    apply_window(state, mode, &buf[0], &buf[1], &buf[2], rejections);
    *applied_seq = buf[2].event.id.0;
    buf.clear();
}

fn scan<'a>(
    state: &mut GraphState,
    applied_seq: &mut u64,
    pending: impl Iterator<Item = (usize, &'a EventRecord)>,
    mode: Mode,
    rejections: &mut Option<&mut Vec<Rejection>>,
) {
    let mut pending = pending;
    let mut buf: Vec<Slot<'a>> = Vec::with_capacity(3);
    let mut last = None;
    loop {
        while buf.len() < 3 {
            let Some((index, event)) = pending.next() else {
                break;
            };
            last = Some(event.id.0);
            buf.push(fill_slot(index, event));
        }
        if buf.is_empty() {
            break;
        }
        if mode != Mode::Off && window_ready(&buf) {
            drain_window(state, applied_seq, &mut buf, mode, rejections);
        } else {
            drain_one(state, applied_seq, &mut buf, rejections);
        }
    }
    if let Some(seq) = last {
        *applied_seq = seq;
    }
}

pub fn replay_from(
    state: &mut GraphState,
    applied_seq: &mut u64,
    events: &[EventRecord],
    mode: Mode,
    rejections: &mut Option<&mut Vec<Rejection>>,
) {
    scan(
        state,
        applied_seq,
        eligible(events, *applied_seq),
        mode,
        rejections,
    );
}

pub fn replay_production(
    state: &mut GraphState,
    applied_seq: &mut u64,
    events: &[EventRecord],
    mode: Mode,
) {
    let mut none = None;
    replay_from(state, applied_seq, events, mode, &mut none);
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
