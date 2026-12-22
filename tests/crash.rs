#![forbid(unsafe_code)]
#[allow(dead_code)]
#[allow(clippy::cognitive_complexity)]
mod oracle;
#[path = "tempdir/mod.rs"]
mod tempdir;

use std::fs;
use std::path::{Path, PathBuf};

use flygraph_db::{Durability, EventId, EventLog, LogError};
use oracle::{Snapshot, encode_header, encode_snapshot};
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
    let err = log.append(3, b"s");
    assert!(matches!(err, Err(LogError::CorruptBody)));
    drop(log);
    EventLog::repair(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let mut log = EventLog::open_existing_with_max_segment_bytes(&dir, 40)
        .unwrap_or_else(|e| panic!("{e:?}"));
    log.append(3, b"s").unwrap_or_else(|e| panic!("{e:?}"));
    log.append(4, b"t").unwrap_or_else(|e| panic!("{e:?}"));
    drop(log);
    let reopened = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let events = reopened.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(events.len(), 4);
    assert_eq!(events[2].payload, b"s");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn leftover_tail_retry_keeps_single_segment_clean() {
    let dir = temp_dir("crash");
    let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    log.append(1, b"first").unwrap_or_else(|e| panic!("{e:?}"));
    extend_active(&dir, 18);
    let err = log.append(2, b"s");
    assert!(matches!(err, Err(LogError::CorruptBody)));
    drop(log);
    EventLog::repair(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let mut log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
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

fn snapshot_file(dir: &Path) -> PathBuf {
    dir.join("snapshot.fgsnap")
}

fn snapshot_tmp(dir: &Path) -> PathBuf {
    dir.join("snapshot.fgsnap.tmp")
}

fn write_two_with_snapshot(dir: &Path) -> Vec<u8> {
    let mut log = EventLog::open(dir).unwrap_or_else(|e| panic!("{e:?}"));
    log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
    log.append(2, b"b").unwrap_or_else(|e| panic!("{e:?}"));
    log.write_snapshot(EventId(2), b"ab")
        .unwrap_or_else(|e| panic!("{e:?}"));
    drop(log);
    fs::read(snapshot_file(dir)).unwrap_or_else(|e| panic!("{e:?}"))
}

fn assert_corrupt_load(dir: &Path) {
    let log = EventLog::open_existing(dir).unwrap_or_else(|e| panic!("{e:?}"));
    let err = log.load_snapshot();
    assert!(matches!(err, Err(LogError::CorruptSnapshot)));
    let events = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(events.len(), 2);
}

fn snapshot_fd_open(dir: &Path) -> bool {
    let published = snapshot_file(dir);
    let tmp = snapshot_tmp(dir);
    let entries = fs::read_dir("/proc/self/fd").unwrap_or_else(|e| panic!("{e:?}"));
    for entry in entries {
        let entry = entry.unwrap_or_else(|e| panic!("{e:?}"));
        if let Ok(target) = fs::read_link(entry.path())
            && (target == published || target == tmp)
        {
            return true;
        }
    }
    false
}

#[test]
fn snapshot_byte_corruption_rejected_open_unaffected() {
    let dir = temp_dir("snap-crash");
    let original = write_two_with_snapshot(&dir);
    for i in 0..original.len() {
        let mut bad = original.clone();
        bad[i] ^= 1;
        fs::write(snapshot_file(&dir), &bad).unwrap_or_else(|e| panic!("{e:?}"));
        assert_corrupt_load(&dir);
        let after = fs::read(snapshot_file(&dir)).unwrap_or_else(|e| panic!("{e:?}"));
        assert_eq!(after, bad);
    }
    fs::write(snapshot_file(&dir), &original).unwrap_or_else(|e| panic!("{e:?}"));
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let snap = log
        .load_snapshot()
        .unwrap_or_else(|e| panic!("{e:?}"))
        .unwrap_or_else(|| panic!("snapshot"));
    assert_eq!(snap.through_seq, EventId(2));
    assert_eq!(snap.payload, b"ab");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn snapshot_truncation_trailing_magic_crc_rejected() {
    let dir = temp_dir("snap-crash");
    let original = write_two_with_snapshot(&dir);
    fs::write(snapshot_file(&dir), &original[..original.len() - 1])
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_corrupt_load(&dir);
    let mut trailing = original.clone();
    trailing.push(0);
    fs::write(snapshot_file(&dir), &trailing).unwrap_or_else(|e| panic!("{e:?}"));
    assert_corrupt_load(&dir);
    let mut magic = original.clone();
    magic[0] ^= 1;
    fs::write(snapshot_file(&dir), &magic).unwrap_or_else(|e| panic!("{e:?}"));
    assert_corrupt_load(&dir);
    let mut header_crc = original.clone();
    header_crc[28] ^= 1;
    fs::write(snapshot_file(&dir), &header_crc).unwrap_or_else(|e| panic!("{e:?}"));
    assert_corrupt_load(&dir);
    let mut payload_crc = original.clone();
    let last = payload_crc.len() - 1;
    payload_crc[last] ^= 1;
    fs::write(snapshot_file(&dir), &payload_crc).unwrap_or_else(|e| panic!("{e:?}"));
    assert_corrupt_load(&dir);
    let mut version = original.clone();
    version[8] = 2;
    fs::write(snapshot_file(&dir), &version).unwrap_or_else(|e| panic!("{e:?}"));
    assert_corrupt_load(&dir);
    let mut flags = original;
    flags[12] = 1;
    fs::write(snapshot_file(&dir), &flags).unwrap_or_else(|e| panic!("{e:?}"));
    assert_corrupt_load(&dir);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn snapshot_oversize_header_on_tiny_file_is_corrupt() {
    let dir = temp_dir("snap-crash");
    {
        let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
    }
    let mut hdr = [0u8; 32];
    hdr[..8].copy_from_slice(b"FLYG_SNP");
    hdr[8..12].copy_from_slice(&1u32.to_le_bytes());
    hdr[16..24].copy_from_slice(&1u64.to_le_bytes());
    hdr[24..28].copy_from_slice(&(256 * 1024 * 1024u32).to_le_bytes());
    let crc = oracle::crc32c(&hdr[..28]);
    hdr[28..32].copy_from_slice(&crc.to_le_bytes());
    fs::write(snapshot_file(&dir), hdr).unwrap_or_else(|e| panic!("{e:?}"));
    assert_corrupt_load_one(&dir);
    let _ = fs::remove_dir_all(&dir);
}

fn assert_corrupt_load_one(dir: &Path) {
    let log = EventLog::open_existing(dir).unwrap_or_else(|e| panic!("{e:?}"));
    let err = log.load_snapshot();
    assert!(matches!(err, Err(LogError::CorruptSnapshot)));
    let events = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(events.len(), 1);
}

#[test]
fn orphan_snapshot_tmp_ignored_and_cleaned_by_repair() {
    let dir = temp_dir("snap-crash");
    let original = write_two_with_snapshot(&dir);
    fs::write(snapshot_tmp(&dir), b"orphan").unwrap_or_else(|e| panic!("{e:?}"));
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let snap = log
        .load_snapshot()
        .unwrap_or_else(|e| panic!("{e:?}"))
        .unwrap_or_else(|| panic!("snapshot"));
    assert_eq!(snap.payload, b"ab");
    drop(log);
    assert!(snapshot_tmp(&dir).exists());
    EventLog::repair(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(!snapshot_tmp(&dir).exists());
    let kept = fs::read(snapshot_file(&dir)).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(kept, original);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn repair_preserves_valid_snapshot_and_drops_corrupt() {
    let dir = temp_dir("snap-crash");
    let original = write_two_with_snapshot(&dir);
    EventLog::repair(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let kept = fs::read(snapshot_file(&dir)).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(kept, original);
    let mut bad = original;
    bad[0] ^= 1;
    fs::write(snapshot_file(&dir), &bad).unwrap_or_else(|e| panic!("{e:?}"));
    EventLog::repair(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(!snapshot_file(&dir).exists());
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(
        log.load_snapshot().unwrap_or_else(|e| panic!("{e:?}")),
        None
    );
    let events = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(events.len(), 2);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn torn_tail_repair_rejects_and_cleans_ahead_snapshot() {
    let dir = temp_dir("snap-crash");
    write_two_with_snapshot(&dir);
    let path = seg(&dir, 1);
    let bytes = fs::read(&path).unwrap_or_else(|e| panic!("{e:?}"));
    fs::write(&path, &bytes[..bytes.len() - 1]).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(matches!(
        EventLog::open_existing(&dir),
        Err(LogError::CorruptBody)
    ));
    EventLog::repair(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(!snapshot_file(&dir).exists());
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(log.last_seq(), 1);
    assert_eq!(
        log.load_snapshot().unwrap_or_else(|e| panic!("{e:?}")),
        None
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn write_snapshot_syncs_buffered_log_before_publish() {
    let dir = temp_dir("snap-crash");
    let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    log.set_durability(Durability::Buffered);
    log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
    log.write_snapshot(EventId(1), b"a")
        .unwrap_or_else(|e| panic!("{e:?}"));
    drop(log);
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let events = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(events.len(), 1);
    let snap = log
        .load_snapshot()
        .unwrap_or_else(|e| panic!("{e:?}"))
        .unwrap_or_else(|| panic!("snapshot"));
    assert_eq!(snap.payload, b"a");
    let encoded = encode_snapshot(&Snapshot {
        through_seq: 1,
        payload: b"a".to_vec(),
    });
    let bytes = fs::read(snapshot_file(&dir)).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(bytes, encoded);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn snapshot_open_fds_stay_constant() {
    let dir = temp_dir("snap-crash");
    let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
    log.write_snapshot(EventId(1), b"a")
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(!snapshot_fd_open(&dir));
    for _ in 0..16 {
        let snap = log
            .load_snapshot()
            .unwrap_or_else(|e| panic!("{e:?}"))
            .unwrap_or_else(|| panic!("snapshot"));
        assert_eq!(snap.payload, b"a");
        assert!(!snapshot_fd_open(&dir));
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn missing_snapshot_loads_none_and_open_ignores_corrupt() {
    let dir = temp_dir("snap-crash");
    {
        let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
        assert_eq!(
            log.load_snapshot().unwrap_or_else(|e| panic!("{e:?}")),
            None
        );
    }
    fs::write(snapshot_file(&dir), b"nope").unwrap_or_else(|e| panic!("{e:?}"));
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let events = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(events.len(), 1);
    let err = log.load_snapshot();
    assert!(matches!(err, Err(LogError::CorruptSnapshot)));
    let still = fs::read(snapshot_file(&dir)).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(still, b"nope");
    let _ = fs::remove_dir_all(&dir);
}
