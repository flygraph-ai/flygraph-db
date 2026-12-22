#![forbid(unsafe_code)]
#[path = "tempdir/mod.rs"]
mod tempdir;

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::time::Instant;

use flygraph_db::{Durability, EventLog, EventLogReader, LogError};
use tempdir::temp_dir;

fn active_path(dir: &std::path::Path) -> std::path::PathBuf {
    let mut best = 1u64;
    let entries = fs::read_dir(dir.join("log")).unwrap_or_else(|e| panic!("{e:?}"));
    for entry in entries {
        let entry = entry.unwrap_or_else(|e| panic!("{e:?}"));
        let name = entry.file_name();
        let Some(name) = name.to_str() else {
            continue;
        };
        if name.len() != 26 || !name.ends_with(".fglog") {
            continue;
        }
        let Ok(seq) = name[..20].parse::<u64>() else {
            continue;
        };
        if seq > best {
            best = seq;
        }
    }
    dir.join("log").join(format!("{best:020}.fglog"))
}

fn chmod_tree(dir: &std::path::Path, file_mode: u32, dir_mode: u32) {
    let entries = fs::read_dir(dir).unwrap_or_else(|e| panic!("{e:?}"));
    for entry in entries {
        let entry = entry.unwrap_or_else(|e| panic!("{e:?}"));
        let path = entry.path();
        if path.is_dir() {
            chmod_tree(&path, file_mode, dir_mode);
            fs::set_permissions(&path, fs::Permissions::from_mode(dir_mode))
                .unwrap_or_else(|e| panic!("{e:?}"));
        } else {
            fs::set_permissions(&path, fs::Permissions::from_mode(file_mode))
                .unwrap_or_else(|e| panic!("{e:?}"));
        }
    }
    fs::set_permissions(dir, fs::Permissions::from_mode(dir_mode))
        .unwrap_or_else(|e| panic!("{e:?}"));
}

#[test]
fn writer_refresh_and_append_fail_on_torn_tail() {
    let dir = temp_dir("rev-torn");
    let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
    log.append(2, b"b").unwrap_or_else(|e| panic!("{e:?}"));
    let path = active_path(&dir);
    let mut bytes = fs::read(&path).unwrap_or_else(|e| panic!("{e:?}"));
    bytes.extend_from_slice(&[1, 2, 3, 4, 5, 6, 7]);
    fs::write(&path, &bytes).unwrap_or_else(|e| panic!("{e:?}"));
    let refresh_err = log.refresh();
    assert!(matches!(refresh_err, Err(LogError::CorruptBody)));
    let append_err = log.append(3, b"c");
    assert!(matches!(append_err, Err(LogError::CorruptBody)));
    let after = fs::read(&path).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(after, bytes);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn reader_opens_read_only_store() {
    let dir = temp_dir("rev-ro");
    {
        let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
    }
    chmod_tree(&dir, 0o444, 0o555);
    let reader = EventLogReader::open_dir(&dir);
    chmod_tree(&dir, 0o644, 0o755);
    let reader = reader.unwrap_or_else(|e| panic!("{e:?}"));
    let rows = reader.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(rows.len(), 1);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn shrink_regrow_rotate_refresh_fails_loudly() {
    let dir = temp_dir("rev-rotate");
    let mut writer_a =
        EventLog::open_with_max_segment_bytes(&dir, 40).unwrap_or_else(|e| panic!("{e:?}"));
    writer_a
        .append(1, b"AAAA")
        .unwrap_or_else(|e| panic!("{e:?}"));
    let mut reader = EventLogReader::open_dir(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let path = active_path(&dir);
    let bytes = fs::read(&path).unwrap_or_else(|e| panic!("{e:?}"));
    fs::write(&path, &bytes[..32]).unwrap_or_else(|e| panic!("{e:?}"));
    {
        let mut writer_b = EventLog::open_existing_with_max_segment_bytes(&dir, 40)
            .unwrap_or_else(|e| panic!("{e:?}"));
        writer_b
            .append(1, b"ZZZZ")
            .unwrap_or_else(|e| panic!("{e:?}"));
        writer_b
            .append(2, b"BBBB")
            .unwrap_or_else(|e| panic!("{e:?}"));
    }
    let reader_err = reader.refresh();
    assert!(matches!(
        reader_err,
        Err(LogError::CorruptBody) | Err(LogError::ReopenRequired)
    ));
    let writer_err = writer_a.refresh();
    assert!(matches!(writer_err, Err(LogError::ReopenRequired)));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn refresh_error_does_not_mutate_reader_state() {
    let dir = temp_dir("rev-atomic");
    let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
    let mut reader = EventLogReader::open_dir(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    log.append(2, b"b").unwrap_or_else(|e| panic!("{e:?}"));
    fs::write(
        dir.join("log").join("00000000000000000003.fglog"),
        b"NOT_A_VALID_HEADER",
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    let before = reader.last_seq();
    let err = reader.refresh();
    assert!(err.is_err());
    assert_eq!(reader.last_seq(), before);
    let rows = reader.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(rows.len(), 1);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn repair_in_place_rescans_under_lock() {
    let dir = temp_dir("rev-repair");
    let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
    log.append(2, b"b").unwrap_or_else(|e| panic!("{e:?}"));
    let path = active_path(&dir);
    let bytes = fs::read(&path).unwrap_or_else(|e| panic!("{e:?}"));
    fs::write(&path, &bytes[..bytes.len() - 1]).unwrap_or_else(|e| panic!("{e:?}"));
    let report = log.repair_in_place().unwrap_or_else(|e| panic!("{e:?}"));
    assert!(report.discarded_bytes > 0);
    assert_eq!(log.last_seq(), 1);
    log.append(2, b"c").unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(log.last_seq(), 2);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn buffered_appends_stay_near_linear() {
    let dir = temp_dir("rev-scale");
    let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    log.set_durability(Durability::Buffered);
    let payload = [7u8; 4096];
    let start = Instant::now();
    for i in 0..200 {
        log.append(i, &payload).unwrap_or_else(|e| panic!("{e:?}"));
    }
    let elapsed = start.elapsed();
    assert!(elapsed.as_millis() < 1500, "{elapsed:?}");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn same_length_shrink_regrow_is_detected() {
    for _ in 0..50 {
        let dir = temp_dir("rev-same-len");
        let mut writer_a = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        writer_a
            .append(1, b"AAAA")
            .unwrap_or_else(|e| panic!("{e:?}"));
        let mut reader = EventLogReader::open_dir(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        let path = active_path(&dir);
        let bytes = fs::read(&path).unwrap_or_else(|e| panic!("{e:?}"));
        fs::write(&path, &bytes[..32]).unwrap_or_else(|e| panic!("{e:?}"));
        {
            let mut writer_b = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
            writer_b
                .append(1, b"ZZZZ")
                .unwrap_or_else(|e| panic!("{e:?}"));
        }
        let reader_err = reader.refresh();
        assert!(matches!(
            reader_err,
            Err(LogError::CorruptBody) | Err(LogError::ReopenRequired)
        ));
        let writer_err = writer_a.refresh();
        assert!(matches!(writer_err, Err(LogError::ReopenRequired)));
        let _ = fs::remove_dir_all(&dir);
    }
}
