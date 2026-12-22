#![forbid(unsafe_code)]
#[path = "tempdir/mod.rs"]
mod tempdir;

use std::fs;
use std::path::{Path, PathBuf};

use flygraph_db::{EventLog, LogError};
use tempdir::temp_dir;

fn first_segment(dir: &Path) -> PathBuf {
    dir.join("log").join("00000000000000000001.fglog")
}

fn write_sample(dir: &PathBuf) -> Vec<u8> {
    let mut log = EventLog::open(dir).unwrap_or_else(|e| panic!("{e:?}"));
    log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
    log.append(2, b"b").unwrap_or_else(|e| panic!("{e:?}"));
    log.append(3, b"c").unwrap_or_else(|e| panic!("{e:?}"));
    log.append(4, b"d").unwrap_or_else(|e| panic!("{e:?}"));
    log.append(5, b"e").unwrap_or_else(|e| panic!("{e:?}"));
    drop(log);
    fs::read(first_segment(dir)).unwrap_or_else(|e| panic!("{e:?}"))
}

fn frame_starts(bytes: &[u8]) -> Vec<usize> {
    let mut starts = Vec::new();
    let mut off = 32usize;
    while off + 8 <= bytes.len() {
        let len = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap_or([0; 4])) as usize;
        starts.push(off);
        off += 8 + len;
    }
    starts
}

fn seed_bytes(dir: &Path, bytes: &[u8]) {
    fs::create_dir_all(dir.join("log")).unwrap_or_else(|e| panic!("{e:?}"));
    fs::write(first_segment(dir), bytes).unwrap_or_else(|e| panic!("{e:?}"));
}

#[test]
fn open_rejects_torn_prefix_without_mutation() {
    let dir = temp_dir("recovery");
    let original = write_sample(&dir);
    for k in 0..=original.len() {
        let case = temp_dir("recovery");
        seed_bytes(&case, &original[..k]);
        let opened = EventLog::open_existing(&case);
        if k < 32 {
            assert!(matches!(
                opened,
                Err(LogError::CorruptHeader) | Err(LogError::BadVersion)
            ));
        } else if frame_starts(&original).contains(&k) || k == original.len() {
            let log = opened.unwrap_or_else(|e| panic!("{e:?}"));
            let got = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
            assert!(got.len() <= 5);
        } else {
            assert!(matches!(opened, Err(LogError::CorruptBody)));
        }
        let after = fs::read(first_segment(&case)).unwrap_or_else(|e| panic!("{e:?}"));
        assert_eq!(after, original[..k]);
        let _ = fs::remove_dir_all(&case);
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn mid_log_bit_flip_leaves_file_unchanged() {
    let dir = temp_dir("recovery");
    let original = write_sample(&dir);
    let starts = frame_starts(&original);
    assert_eq!(starts.len(), 5);
    let mut flipped = original.clone();
    flipped[starts[1] + 8] ^= 0x01;
    fs::write(first_segment(&dir), &flipped).unwrap_or_else(|e| panic!("{e:?}"));
    let err = EventLog::open_existing(&dir);
    assert!(matches!(err, Err(LogError::CorruptBody)));
    let after = fs::read(first_segment(&dir)).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(after, flipped);
    let err_open = EventLog::open(&dir);
    assert!(matches!(err_open, Err(LogError::CorruptBody)));
    let after_open = fs::read(first_segment(&dir)).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(after_open, flipped);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn torn_tail_leaves_file_unchanged() {
    let dir = temp_dir("recovery");
    let original = write_sample(&dir);
    let torn = &original[..original.len() - 1];
    fs::write(first_segment(&dir), torn).unwrap_or_else(|e| panic!("{e:?}"));
    let err = EventLog::open_existing(&dir);
    assert!(matches!(err, Err(LogError::CorruptBody)));
    let after = fs::read(first_segment(&dir)).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(after, torn);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn repair_truncates_to_last_valid_frame() {
    let dir = temp_dir("recovery");
    let original = write_sample(&dir);
    let starts = frame_starts(&original);
    let mut flipped = original.clone();
    flipped[starts[1] + 8] ^= 0x01;
    fs::write(first_segment(&dir), &flipped).unwrap_or_else(|e| panic!("{e:?}"));
    let report = EventLog::repair(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(report.valid_bytes, starts[1] as u64);
    assert_eq!(report.discarded_bytes, (flipped.len() - starts[1]) as u64);
    assert_eq!(report.events_kept, 1);
    let repaired = fs::read(first_segment(&dir)).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(repaired, original[..starts[1]]);
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let events = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(events.len(), 1);
    assert_eq!(events[0].payload, b"a");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn repair_clean_log_is_noop() {
    let dir = temp_dir("recovery");
    let original = write_sample(&dir);
    let report = EventLog::repair(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(report.discarded_bytes, 0);
    assert_eq!(report.valid_bytes, original.len() as u64);
    assert_eq!(report.events_kept, 5);
    let after = fs::read(first_segment(&dir)).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(after, original);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn bad_header_does_not_mutate() {
    let dir = temp_dir("recovery");
    let original = write_sample(&dir);
    let mut bad = original.clone();
    bad[0] ^= 0xFF;
    fs::write(first_segment(&dir), &bad).unwrap_or_else(|e| panic!("{e:?}"));
    let err = EventLog::open_existing(&dir)
        .err()
        .unwrap_or_else(|| panic!("missing error"));
    assert_eq!(err, LogError::CorruptHeader);
    let repair_err = EventLog::repair(&dir)
        .err()
        .unwrap_or_else(|| panic!("missing repair error"));
    assert_eq!(repair_err, LogError::CorruptHeader);
    let after = fs::read(first_segment(&dir)).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(after, bad);
    let _ = fs::remove_dir_all(&dir);
}
