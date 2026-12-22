#![forbid(unsafe_code)]

mod apply;
mod codec;
#[cfg(feature = "compiled-replay-experiment")]
mod compiled;
mod error;
mod index;
mod model;
mod query;
mod reader;
mod recover;
mod store;

#[cfg(feature = "compiled-replay-experiment")]
#[doc(hidden)]
pub mod compiled_replay_experiment {
    pub use crate::compiled::{
        Mode, Rejection, ReplayReport, SkipReason, catch_up_report, hits, replay_report,
        reset_hits, set_mode,
    };
}

pub use codec::{decode_graph_op, decode_graph_state, encode_graph_op, encode_graph_state};
pub use error::StoreError;
pub use model::{
    Change, ClaimRec, ClaimRow, EdgeRec, EdgeRow, EventId, EventRow, GraphState, K_LEASE,
    K_RETIRED, KindRow, NodeRec, NodeRow, Recorded, VocabAction, VocabRow, VocabState, WriteOp,
    implicit_genesis,
};
pub use reader::GraphReader;
pub use store::GraphStore;
