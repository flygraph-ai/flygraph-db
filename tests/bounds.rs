#![forbid(unsafe_code)]
#[allow(dead_code)]
#[allow(clippy::cognitive_complexity)]
mod oracle;
#[path = "tempdir/mod.rs"]
mod tempdir;

use std::fs;

use flygraph_db::{EventLog, LogError};
use oracle::encode_header;
use tempdir::temp_dir;

fn first_segment(dir: &std::path::Path) -> std::path::PathBuf {
    dir.join("log").join("00000000000000000001.fglog")
}

fn write_first(dir: &std::path::Path, first_seq: u64) {
    fs::create_dir_all(dir.join("log")).unwrap_or_else(|e| panic!("{e:?}"));
    fs::write(first_segment(dir), encode_header(first_seq)).unwrap_or_else(|e| panic!("{e:?}"));
}

#[test]
fn first_seq_must_be_one() {
    let dir = temp_dir("bounds");
    write_first(&dir, u64::MAX);
    let err = EventLog::open_existing(&dir);
    assert!(matches!(err, Err(LogError::CorruptHeader)));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn read_after_max_is_empty() {
    let mut memory = EventLog::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
    memory.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
    let empty = memory
        .read_after(u64::MAX, 8)
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(empty.is_empty());
}

#[test]
fn disk_reopen_and_max_read() {
    let dir = temp_dir("bounds");
    {
        let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        let rec = log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
        assert_eq!(rec.id.0, 1);
    }
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let events = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(events.len(), 1);
    assert_eq!(events[0].id.0, 1);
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

#[test]
fn reopen_with_different_max_segment_bytes() {
    let dir = temp_dir("bounds");
    {
        let mut log =
            EventLog::open_with_max_segment_bytes(&dir, 40).unwrap_or_else(|e| panic!("{e:?}"));
        log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
        log.append(2, b"b").unwrap_or_else(|e| panic!("{e:?}"));
    }
    let log = EventLog::open_existing_with_max_segment_bytes(&dir, 64 * 1024 * 1024)
        .unwrap_or_else(|e| panic!("{e:?}"));
    let events = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(events.len(), 2);
    let _ = fs::remove_dir_all(&dir);
}
