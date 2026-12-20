#[path = "tempdir/mod.rs"]
mod tempdir;

use std::fs;

use flygraph_db::{EventLog, LogError};
use tempdir::temp_dir;

fn crc32c(bytes: &[u8]) -> u32 {
    let mut crc = 0xFFFF_FFFFu32;
    for &b in bytes {
        crc ^= u32::from(b);
        for _ in 0..8 {
            crc = if crc & 1 == 1 {
                (crc >> 1) ^ 0x82F6_3B78
            } else {
                crc >> 1
            };
        }
    }
    crc ^ 0xFFFF_FFFF
}

fn encode_header(first_seq: u64) -> [u8; 32] {
    let mut hdr = [0u8; 32];
    hdr[..8].copy_from_slice(b"FLYG_LOG");
    hdr[8..12].copy_from_slice(&1u32.to_le_bytes());
    hdr[16..24].copy_from_slice(&first_seq.to_le_bytes());
    let crc = crc32c(&hdr[..28]);
    hdr[28..32].copy_from_slice(&crc.to_le_bytes());
    hdr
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
    let after = log
        .read_after(u64::MAX - 1, 8)
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(after.len(), 1);
    assert_eq!(after[0].id.0, u64::MAX);
    let empty = log
        .read_after(u64::MAX, 8)
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(empty.is_empty());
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
