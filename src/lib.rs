#![forbid(unsafe_code)]

pub(crate) mod codec;
pub(crate) mod crc32c;
mod error;
mod log;
mod segments;
pub(crate) mod snapshot;

pub use error::{LogError, RepairReport};
pub use log::{Durability, EventId, EventLog, EventLogReader, EventRecord, Snapshot};
