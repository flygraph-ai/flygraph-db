use flygraph_db::{EventRecord, Snapshot};

use crate::apply::apply_payload_in_place;
use crate::codec::decode_graph_state;
use crate::error::StoreError;
use crate::model::{GraphState, implicit_genesis};

pub fn fold_events(t0: i64, events: &[EventRecord]) -> GraphState {
    let mut state = implicit_genesis(t0);
    #[cfg(feature = "compiled-replay-experiment")]
    {
        let mode = crate::compiled::current_mode();
        if mode != crate::compiled::Mode::Off {
            let mut applied_seq = 0u64;
            crate::compiled::replay_production(&mut state, &mut applied_seq, events, mode);
            return state;
        }
    }
    for event in events {
        apply_payload_in_place(&mut state, event.timestamp, &event.payload);
    }
    state
}

fn genesis_t0(state: &GraphState) -> Option<i64> {
    state.events.first().map(|e| e.recorded_at)
}

fn replay_tail(mut state: GraphState, events: &[EventRecord]) -> GraphState {
    #[cfg(feature = "compiled-replay-experiment")]
    {
        let mode = crate::compiled::current_mode();
        if mode != crate::compiled::Mode::Off {
            let mut applied_seq = 0u64;
            crate::compiled::replay_production(&mut state, &mut applied_seq, events, mode);
            return state;
        }
    }
    for event in events {
        apply_payload_in_place(&mut state, event.timestamp, &event.payload);
    }
    state
}

pub fn recover_loaded(
    t0: i64,
    snapshot: Option<Snapshot>,
    last_seq: u64,
    load_all: impl FnOnce() -> Result<Vec<EventRecord>, StoreError>,
    load_tail: impl FnOnce(u64) -> Result<Vec<EventRecord>, StoreError>,
) -> Result<GraphState, StoreError> {
    match snapshot {
        None => Ok(fold_events(t0, &load_all()?)),
        Some(snap) => recover_snapshot(t0, snap, last_seq, load_all, load_tail),
    }
}

fn recover_snapshot(
    t0: i64,
    snap: Snapshot,
    last_seq: u64,
    load_all: impl FnOnce() -> Result<Vec<EventRecord>, StoreError>,
    load_tail: impl FnOnce(u64) -> Result<Vec<EventRecord>, StoreError>,
) -> Result<GraphState, StoreError> {
    let state = decode_graph_state(&snap.payload)
        .ok_or_else(|| StoreError::Storage("STORAGE: corrupt graph snapshot".into()))?;
    if genesis_t0(&state) != Some(t0) || snap.through_seq.0 > last_seq {
        return Ok(fold_events(t0, &load_all()?));
    }
    let tail = load_tail(snap.through_seq.0)?;
    Ok(replay_tail(state, &tail))
}

pub fn catch_up(state: &mut GraphState, applied_seq: &mut u64, events: &[EventRecord]) {
    #[cfg(feature = "compiled-replay-experiment")]
    {
        let mode = crate::compiled::current_mode();
        if mode != crate::compiled::Mode::Off {
            crate::compiled::replay_production(state, applied_seq, events, mode);
            return;
        }
    }
    for event in events {
        if event.id.0 > *applied_seq {
            apply_payload_in_place(state, event.timestamp, &event.payload);
            *applied_seq = event.id.0;
        }
    }
}

pub fn empty_state(t0: i64) -> GraphState {
    implicit_genesis(t0)
}
