#[allow(dead_code)]
#[allow(clippy::cognitive_complexity)]
mod oracle;
#[path = "tempdir/mod.rs"]
mod tempdir;

use std::fs;
use std::path::{Path, PathBuf};

use flygraph_db::{EventLog, LogError};
use oracle::encode_header;
use tempdir::temp_dir;

fn seg(dir: &Path, seq: u64) -> PathBuf {
    dir.join("log").join(format!("{seq:020}.fglog"))
}

fn write_rotated(dir: &Path) -> (Vec<u8>, Vec<u8>) {
    let mut log =
        EventLog::open_with_max_segment_bytes(dir, 40).unwrap_or_else(|e| panic!("{e:?}"));
    log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
    log.append(2, b"b").unwrap_or_else(|e| panic!("{e:?}"));
    drop(log);
    let closed = fs::read(seg(dir, 1)).unwrap_or_else(|e| panic!("{e:?}"));
    let active = fs::read(seg(dir, 2)).unwrap_or_else(|e| panic!("{e:?}"));
    (closed, active)
}

#[test]
fn closed_corruption_rejected_and_left_identical() {
    let dir = temp_dir("crash");
    let (closed, _) = write_rotated(&dir);
    let mut bad = closed.clone();
    let last = bad.len() - 1;
    bad[last] ^= 1;
    fs::write(seg(&dir, 1), &bad).unwrap_or_else(|e| panic!("{e:?}"));
    let open_err = EventLog::open_existing(&dir);
    assert!(matches!(open_err, Err(LogError::CorruptBody)));
    let repair_err = EventLog::repair(&dir);
    assert!(matches!(repair_err, Err(LogError::CorruptBody)));
    let after = fs::read(seg(&dir, 1)).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(after, bad);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn closed_truncation_and_empty_rejected() {
    let dir = temp_dir("crash");
    let (closed, _) = write_rotated(&dir);
    fs::write(seg(&dir, 1), &closed[..closed.len() - 1]).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(matches!(
        EventLog::open_existing(&dir),
        Err(LogError::CorruptBody)
    ));
    assert!(matches!(EventLog::repair(&dir), Err(LogError::CorruptBody)));
    fs::write(seg(&dir, 1), encode_header(1)).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(EventLog::open_existing(&dir).is_err());
    assert!(matches!(EventLog::repair(&dir), Err(LogError::CorruptBody)));
    let after = fs::read(seg(&dir, 1)).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(after, encode_header(1));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn active_torn_tail_open_fails_repair_truncates() {
    let dir = temp_dir("crash");
    let (closed, active) = write_rotated(&dir);
    let torn = &active[..active.len() - 1];
    fs::write(seg(&dir, 2), torn).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(matches!(
        EventLog::open_existing(&dir),
        Err(LogError::CorruptBody)
    ));
    let unchanged = fs::read(seg(&dir, 2)).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(unchanged, torn);
    let report = EventLog::repair(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(report.discarded_bytes > 0);
    let closed_after = fs::read(seg(&dir, 1)).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(closed_after, closed);
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let events = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(events.len(), 1);
    assert_eq!(events[0].payload, b"a");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn orphan_tmp_ignored_by_open_removed_by_repair() {
    let dir = temp_dir("crash");
    {
        let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
    }
    let tmp = dir.join("log").join("00000000000000000002.fglog.tmp");
    fs::write(&tmp, b"orphan").unwrap_or_else(|e| panic!("{e:?}"));
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let events = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(events.len(), 1);
    drop(log);
    assert!(tmp.exists());
    EventLog::repair(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(!tmp.exists());
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn short_header_rejected_loudly() {
    let dir = temp_dir("crash");
    fs::create_dir_all(dir.join("log")).unwrap_or_else(|e| panic!("{e:?}"));
    fs::write(seg(&dir, 1), [0u8; 16]).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(matches!(
        EventLog::open_existing(&dir),
        Err(LogError::CorruptHeader)
    ));
    assert!(matches!(
        EventLog::repair(&dir),
        Err(LogError::CorruptHeader)
    ));
    let after = fs::read(seg(&dir, 1)).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(after, [0u8; 16]);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn empty_active_tail_opens_and_appends() {
    let dir = temp_dir("crash");
    {
        let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
    }
    fs::write(seg(&dir, 2), encode_header(2)).unwrap_or_else(|e| panic!("{e:?}"));
    let mut log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let events = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(events.len(), 1);
    log.append(2, b"b").unwrap_or_else(|e| panic!("{e:?}"));
    let events = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(events.len(), 2);
    assert_eq!(events[1].payload, b"b");
    drop(log);
    EventLog::repair(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let _ = fs::remove_dir_all(&dir);
}

fn active_seg(dir: &Path) -> PathBuf {
    let mut seq = 1u64;
    loop {
        let next = dir.join("log").join(format!("{:020}.fglog", seq + 1));
        if !next.exists() {
            return seg(dir, seq);
        }
        seq += 1;
    }
}

fn extend_active(dir: &Path, extra: usize) {
    let path = active_seg(dir);
    let mut bytes = fs::read(&path).unwrap_or_else(|e| panic!("{e:?}"));
    bytes.extend(std::iter::repeat_n(0xff, extra));
    fs::write(&path, bytes).unwrap_or_else(|e| panic!("{e:?}"));
}

#[test]
fn leftover_tail_before_rotate_does_not_corrupt_closed_segment() {
    let dir = temp_dir("crash");
    let mut log =
        EventLog::open_with_max_segment_bytes(&dir, 40).unwrap_or_else(|e| panic!("{e:?}"));
    log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
    log.append(2, b"longer-payload")
        .unwrap_or_else(|e| panic!("{e:?}"));
    extend_active(&dir, 18);
    log.append(3, b"s").unwrap_or_else(|e| panic!("{e:?}"));
    log.append(4, b"t").unwrap_or_else(|e| panic!("{e:?}"));
    drop(log);
    let reopened = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let events = reopened.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(events.len(), 4);
    assert_eq!(events[2].payload, b"s");
    drop(reopened);
    EventLog::repair(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn leftover_tail_retry_keeps_single_segment_clean() {
    let dir = temp_dir("crash");
    let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    log.append(1, b"first").unwrap_or_else(|e| panic!("{e:?}"));
    extend_active(&dir, 18);
    log.append(2, b"s").unwrap_or_else(|e| panic!("{e:?}"));
    drop(log);
    let reopened = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let events = reopened.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(events.len(), 2);
    assert_eq!(events[1].payload, b"s");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn failed_repair_leaves_tmp_in_place() {
    let dir = temp_dir("crash");
    let (closed, _) = write_rotated(&dir);
    let mut bad = closed.clone();
    let last = bad.len() - 1;
    bad[last] ^= 1;
    fs::write(seg(&dir, 1), &bad).unwrap_or_else(|e| panic!("{e:?}"));
    let tmp = dir.join("log").join("00000000000000000003.fglog.tmp");
    fs::write(&tmp, b"orphan").unwrap_or_else(|e| panic!("{e:?}"));
    assert!(matches!(EventLog::repair(&dir), Err(LogError::CorruptBody)));
    assert!(tmp.exists());
    let after = fs::read(seg(&dir, 1)).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(after, bad);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn oversized_length_prefix_on_tiny_file_is_corrupt() {
    let dir = temp_dir("crash");
    fs::create_dir_all(dir.join("log")).unwrap_or_else(|e| panic!("{e:?}"));
    let mut bytes = encode_header(1);
    bytes.extend_from_slice(&16_777_216u32.to_le_bytes());
    bytes.extend_from_slice(&0u32.to_le_bytes());
    fs::write(seg(&dir, 1), &bytes).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(matches!(
        EventLog::open_existing(&dir),
        Err(LogError::CorruptBody)
    ));
    let after = fs::read(seg(&dir, 1)).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(after, bytes);
    let _ = fs::remove_dir_all(&dir);
}
