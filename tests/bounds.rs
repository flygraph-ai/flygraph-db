#[path = "tempdir/mod.rs"]
mod tempdir;

use std::fs;

use flygraph_db::{
    CodecError, EventLog, FrameEvent, LogError, decode_frame_body, encode_frame, encode_header,
};
use tempdir::temp_dir;

fn record(seq: u64, timestamp: i64, payload: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&seq.to_le_bytes());
    out.extend_from_slice(&timestamp.to_le_bytes());
    out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    out.extend_from_slice(payload);
    out
}

#[test]
fn decode_prefers_corrupt_body_over_clock_or_seq() {
    let mut body = Vec::new();
    body.extend_from_slice(&2u32.to_le_bytes());
    body.extend_from_slice(&record(1, 5, b"a"));
    body.extend_from_slice(&record(2, 4, b"b")[..10]);
    let err = decode_frame_body(&body, Some(1), Some(5)).expect_err_code();
    assert_eq!(err, CodecError::CorruptBody);

    let mut gap = Vec::new();
    gap.extend_from_slice(&2u32.to_le_bytes());
    gap.extend_from_slice(&record(1, 5, b"a"));
    gap.extend_from_slice(&record(3, 6, b"b"));
    let err = decode_frame_body(&gap, Some(1), Some(5)).expect_err_code();
    assert_eq!(err, CodecError::SeqGap);
}

trait ExpectErrCode {
    fn expect_err_code(self) -> CodecError;
}

impl ExpectErrCode for Result<Vec<FrameEvent>, CodecError> {
    fn expect_err_code(self) -> CodecError {
        match self {
            Ok(_) => panic!("expected error"),
            Err(err) => err,
        }
    }
}

#[test]
fn first_seq_max_allows_single_append() {
    let dir = temp_dir("bounds");
    fs::write(dir.join("log.fglog"), encode_header(u64::MAX)).unwrap_or_else(|e| panic!("{e:?}"));
    let mut log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let rec = log.append(1, b"max").unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(rec.id.0, u64::MAX);
    assert_eq!(log.last_seq(), u64::MAX);
    let err = log.append(2, b"overflow");
    assert!(matches!(err, Err(LogError::SeqGap)));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn batch_overflow_past_max_fails() {
    let dir = temp_dir("bounds");
    fs::write(dir.join("log.fglog"), encode_header(u64::MAX)).unwrap_or_else(|e| panic!("{e:?}"));
    let mut log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let err = log.append_batch(&[(1, b"a"), (2, b"b")]);
    assert!(matches!(err, Err(LogError::SeqGap)));
    assert_eq!(log.last_seq(), u64::MAX - 1);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn duplicate_max_frame_is_rejected() {
    let events = [
        FrameEvent {
            seq: u64::MAX,
            timestamp: 1,
            payload: b"a".to_vec(),
        },
        FrameEvent {
            seq: u64::MAX,
            timestamp: 2,
            payload: b"b".to_vec(),
        },
    ];
    let frame = encode_frame(&events).unwrap_or_else(|e| panic!("{e:?}"));
    let body = &frame[8..];
    let err = decode_frame_body(body, Some(u64::MAX), None);
    assert!(matches!(err, Err(CodecError::SeqGap)));
}

#[test]
fn wrap_max_then_zero_frame_is_rejected() {
    let events = [
        FrameEvent {
            seq: u64::MAX,
            timestamp: 1,
            payload: b"a".to_vec(),
        },
        FrameEvent {
            seq: 0,
            timestamp: 2,
            payload: b"b".to_vec(),
        },
    ];
    let frame = encode_frame(&events).unwrap_or_else(|e| panic!("{e:?}"));
    let body = &frame[8..];
    let err = decode_frame_body(body, Some(u64::MAX), None);
    assert!(matches!(err, Err(CodecError::SeqGap)));
}

#[test]
fn disk_reopen_log_ending_at_max() {
    let dir = temp_dir("bounds");
    fs::write(dir.join("log.fglog"), encode_header(u64::MAX)).unwrap_or_else(|e| panic!("{e:?}"));
    {
        let mut log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        let rec = log.append(1, b"max").unwrap_or_else(|e| panic!("{e:?}"));
        assert_eq!(rec.id.0, u64::MAX);
    }
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let events = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(events.len(), 1);
    assert_eq!(events[0].id.0, u64::MAX);
    assert_eq!(log.last_seq(), u64::MAX);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn open_existing_empty_dir_leaves_no_lock() {
    let dir = temp_dir("bounds");
    let err = EventLog::open_existing(&dir);
    assert!(matches!(err, Err(LogError::NotFound)));
    assert!(!dir.join("LOCK").exists());
    let _ = fs::remove_dir_all(&dir);
}
