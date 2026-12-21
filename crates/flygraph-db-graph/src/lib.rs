#![forbid(unsafe_code)]

mod apply;
mod codec;
mod error;
mod model;
mod query;
mod reader;
mod recover;
mod store;

pub use codec::{decode_graph_op, decode_graph_state, encode_graph_op, encode_graph_state};
pub use error::StoreError;
pub use model::{
    Change, ClaimRec, ClaimRow, EdgeRec, EdgeRow, EventId, EventRow, GraphState, K_LEASE,
    K_RETIRED, KindRow, NodeRec, NodeRow, Recorded, VocabAction, VocabRow, VocabState, WriteOp,
    implicit_genesis,
};
pub use reader::GraphReader;
pub use store::GraphStore;

pub const RETIRED_KIND: &str = K_RETIRED;
pub const LEASE_KIND: &str = K_LEASE;
