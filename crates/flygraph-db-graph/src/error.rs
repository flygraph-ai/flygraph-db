use std::fmt;

use flygraph_db::LogError;

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum StoreError {
    InvariantViolation(String),
    ClaimConflict(String),
    NotFound(String),
    Storage(String),
    ReopenRequired,
}

impl fmt::Display for StoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StoreError::InvariantViolation(message)
            | StoreError::ClaimConflict(message)
            | StoreError::NotFound(message)
            | StoreError::Storage(message) => f.write_str(message),
            StoreError::ReopenRequired => f.write_str("STORAGE: reopen required"),
        }
    }
}

impl std::error::Error for StoreError {}

pub fn map_log(err: LogError) -> StoreError {
    match err {
        LogError::ReopenRequired => StoreError::ReopenRequired,
        LogError::NotFound => {
            StoreError::NotFound("NOT_FOUND: database file does not exist".into())
        }
        other => StoreError::Storage(format!("STORAGE: {other:?}")),
    }
}
