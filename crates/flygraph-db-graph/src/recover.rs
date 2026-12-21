use flygraph_db::{EventRecord, Snapshot};

use crate::apply::{apply_payload, project_graph_state};
use crate::codec::decode_graph_state;
use crate::model::{GraphState, implicit_genesis};

pub fn recover_state(t0: i64, snapshot: Option<&Snapshot>, events: &[EventRecord]) -> GraphState {
    if let Some(snap) = snapshot
        && let Some(state) = decode_graph_state(&snap.payload)
        && genesis_t0(&state) == Some(t0)
        && snapshot_covers(snap.through_seq.0, events)
    {
        return replay_tail(state, snap.through_seq.0, events);
    }
    let pairs: Vec<(i64, Vec<u8>)> = events
        .iter()
        .map(|e| (e.timestamp, e.payload.clone()))
        .collect();
    project_graph_state(t0, &pairs)
}

fn genesis_t0(state: &GraphState) -> Option<i64> {
    state.events.last().map(|e| e.recorded_at)
}

fn snapshot_covers(through_seq: u64, events: &[EventRecord]) -> bool {
    match events.last() {
        Some(last) => through_seq <= last.id.0,
        None => through_seq == 0,
    }
}

fn replay_tail(mut state: GraphState, after: u64, events: &[EventRecord]) -> GraphState {
    for event in events {
        if event.id.0 > after {
            state = apply_payload(&state, event.timestamp, &event.payload);
        }
    }
    state
}

pub fn catch_up(state: &mut GraphState, applied_seq: &mut u64, events: &[EventRecord]) {
    for event in events {
        if event.id.0 > *applied_seq {
            *state = apply_payload(state, event.timestamp, &event.payload);
            *applied_seq = event.id.0;
        }
    }
}

pub fn empty_state(t0: i64) -> GraphState {
    implicit_genesis(t0)
}
