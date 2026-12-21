use crate::codec::CodecError;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LogError {
    EmptyBatch,
    ClockRewind,
    FrameTooLarge,
    SeqGap,
    CorruptHeader,
    BadVersion,
    CorruptBody,
    CorruptSnapshot,
    ReopenRequired,
    NotFound,
    Io(String),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RepairReport {
    pub valid_bytes: u64,
    pub discarded_bytes: u64,
    pub events_kept: usize,
}

impl From<CodecError> for LogError {
    fn from(value: CodecError) -> Self {
        match value {
            CodecError::CorruptHeader => Self::CorruptHeader,
            CodecError::BadVersion => Self::BadVersion,
            CodecError::CorruptBody => Self::CorruptBody,
            CodecError::SeqGap => Self::SeqGap,
            CodecError::ClockRewind => Self::ClockRewind,
            CodecError::FrameTooLarge => Self::FrameTooLarge,
        }
    }
}
