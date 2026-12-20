#![forbid(unsafe_code)]

mod codec;
mod crc32c;
mod error;
mod log;

pub use codec::{
    CodecError, FrameEvent, FrameRead, Header, MAX_FRAME_LEN, decode_frame_body, decode_header,
    encode_frame, encode_header, read_frame,
};
pub use crc32c::crc32c;
pub use error::{LogError, RepairReport};
pub use log::{Durability, EventId, EventLog, EventRecord};
