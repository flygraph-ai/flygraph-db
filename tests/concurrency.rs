#![forbid(unsafe_code)]
#[path = "open_files/mod.rs"]
mod open_files;
#[path = "tempdir/mod.rs"]
mod tempdir;

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::Duration;

use flygraph_db::{EventId, EventLog, EventLogReader, LogError};
use open_files::open_handles;
use tempdir::temp_dir;

fn append_next(log: &mut EventLog, payload: &[u8]) {
    loop {
        log.refresh().unwrap_or_else(|e| panic!("{e:?}"));
        let ts = log.last_timestamp().unwrap_or(0) + 1;
        match log.append(ts, payload) {
            Ok(_) => return,
            Err(LogError::ClockRewind) => {}
            Err(err) => panic!("{err:?}"),
        }
    }
}

fn spawn_worker(test: &str, dir: &std::path::Path, role: &str) -> std::process::Child {
    let exe = env::current_exe().unwrap_or_else(|e| panic!("{e:?}"));
    Command::new(exe)
        .arg("--exact")
        .arg(test)
        .arg("--nocapture")
        .env("FLYGRAPH_CONC_WORKER", role)
        .env("FLYGRAPH_CONC_DIR", dir)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("{e:?}"))
}

fn wait_ok(child: std::process::Child) {
    let output = child.wait_with_output().unwrap_or_else(|e| panic!("{e:?}"));
    assert!(
        output.status.success(),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn store_paths(dir: &Path) -> Vec<PathBuf> {
    let log = dir.join("log");
    let mut paths = vec![dir.to_path_buf(), dir.join("LOCK"), log.clone()];
    for entry in fs::read_dir(&log).unwrap_or_else(|e| panic!("{e:?}")) {
        paths.push(entry.unwrap_or_else(|e| panic!("{e:?}")).path());
    }
    paths
}

#[test]
fn multiprocess_lock_serializes_appends() {
    if env::var("FLYGRAPH_CONC_WORKER").ok().as_deref() == Some("1") {
        let dir = env::var("FLYGRAPH_CONC_DIR").unwrap_or_else(|e| panic!("{e:?}"));
        let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        for i in 0..8 {
            append_next(&mut log, &[i]);
        }
        return;
    }
    let dir = temp_dir("conc");
    {
        let _ = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    }
    let mut children = Vec::new();
    for _ in 0..4 {
        children.push(spawn_worker(
            "multiprocess_lock_serializes_appends",
            &dir,
            "1",
        ));
    }
    for child in children {
        wait_ok(child);
    }
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let events = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(events.len(), 32);
    for (i, ev) in events.iter().enumerate() {
        assert_eq!(ev.id.0, (i as u64) + 1);
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn multiprocess_reader_refresh_sees_writer() {
    if env::var("FLYGRAPH_CONC_WORKER").ok().as_deref() == Some("writer") {
        let dir = env::var("FLYGRAPH_CONC_DIR").unwrap_or_else(|e| panic!("{e:?}"));
        let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        for _ in 0..12 {
            append_next(&mut log, b"w");
        }
        return;
    }
    if env::var("FLYGRAPH_CONC_WORKER").ok().as_deref() == Some("reader") {
        let dir = env::var("FLYGRAPH_CONC_DIR").unwrap_or_else(|e| panic!("{e:?}"));
        let mut reader = EventLogReader::open_dir(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        let mut seen = 0usize;
        for _ in 0..200 {
            reader.refresh().unwrap_or_else(|e| panic!("{e:?}"));
            let rows = reader.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
            for (i, ev) in rows.iter().enumerate() {
                assert_eq!(ev.id.0, (i as u64) + 1);
            }
            seen = rows.len();
            if seen >= 12 {
                break;
            }
            thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(seen, 12);
        return;
    }
    let dir = temp_dir("conc-reader");
    {
        let _ = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    }
    let writer = spawn_worker("multiprocess_reader_refresh_sees_writer", &dir, "writer");
    let reader = spawn_worker("multiprocess_reader_refresh_sees_writer", &dir, "reader");
    wait_ok(writer);
    wait_ok(reader);
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let events = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(events.len(), 12);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn multiprocess_rotation_and_snapshot_tail() {
    if env::var("FLYGRAPH_CONC_WORKER").ok().as_deref() == Some("writer") {
        let dir = env::var("FLYGRAPH_CONC_DIR").unwrap_or_else(|e| panic!("{e:?}"));
        let mut log =
            EventLog::open_with_max_segment_bytes(&dir, 40).unwrap_or_else(|e| panic!("{e:?}"));
        for _ in 0..6 {
            append_next(&mut log, b"rot");
        }
        log.refresh().unwrap_or_else(|e| panic!("{e:?}"));
        let seq = log.last_seq();
        log.write_snapshot(EventId(seq), b"snap")
            .unwrap_or_else(|e| panic!("{e:?}"));
        return;
    }
    if env::var("FLYGRAPH_CONC_WORKER").ok().as_deref() == Some("reader") {
        let dir = env::var("FLYGRAPH_CONC_DIR").unwrap_or_else(|e| panic!("{e:?}"));
        let mut reader = EventLogReader::open_dir(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        for _ in 0..40 {
            reader.refresh().unwrap_or_else(|e| panic!("{e:?}"));
            if reader.last_seq() >= 6 {
                break;
            }
        }
        assert_eq!(reader.last_seq(), 6);
        let snap = reader
            .load_snapshot()
            .unwrap_or_else(|e| panic!("{e:?}"))
            .unwrap_or_else(|| panic!("snapshot"));
        assert_eq!(snap.through_seq, EventId(6));
        let tail = reader
            .read_after(snap.through_seq.0, usize::MAX)
            .unwrap_or_else(|e| panic!("{e:?}"));
        assert!(tail.is_empty());
        let rows = reader.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
        assert_eq!(rows.len(), 6);
        return;
    }
    let dir = temp_dir("conc-rot");
    {
        let _ = EventLog::open_with_max_segment_bytes(&dir, 40).unwrap_or_else(|e| panic!("{e:?}"));
    }
    let writer = spawn_worker("multiprocess_rotation_and_snapshot_tail", &dir, "writer");
    wait_ok(writer);
    let reader = spawn_worker("multiprocess_rotation_and_snapshot_tail", &dir, "reader");
    wait_ok(reader);
    assert!(dir.join("log").join("00000000000000000002.fglog").exists());
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn multiprocess_repair_requires_reopen() {
    if env::var("FLYGRAPH_CONC_WORKER").ok().as_deref() == Some("reader") {
        let dir = env::var("FLYGRAPH_CONC_DIR").unwrap_or_else(|e| panic!("{e:?}"));
        let dir = std::path::PathBuf::from(dir);
        let mut reader = EventLogReader::open_dir(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        fs::write(dir.join("reader-ready"), b"1").unwrap_or_else(|e| panic!("{e:?}"));
        for _ in 0..200 {
            if dir.join("repaired").exists() {
                break;
            }
            thread::sleep(Duration::from_millis(5));
        }
        let err = reader.refresh();
        assert!(matches!(err, Err(LogError::ReopenRequired)));
        return;
    }
    let dir = temp_dir("conc-repair");
    {
        let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
        log.append(2, b"b").unwrap_or_else(|e| panic!("{e:?}"));
    }
    let reader = spawn_worker("multiprocess_repair_requires_reopen", &dir, "reader");
    for _ in 0..200 {
        if dir.join("reader-ready").exists() {
            break;
        }
        thread::sleep(Duration::from_millis(5));
    }
    let path = dir.join("log").join("00000000000000000001.fglog");
    let bytes = fs::read(&path).unwrap_or_else(|e| panic!("{e:?}"));
    fs::write(&path, &bytes[..bytes.len() - 1]).unwrap_or_else(|e| panic!("{e:?}"));
    EventLog::repair(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    fs::write(dir.join("repaired"), b"1").unwrap_or_else(|e| panic!("{e:?}"));
    wait_ok(reader);
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(log.last_seq(), 1);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn reader_open_fds_stay_constant() {
    let dir = temp_dir("conc-fds");
    let mut log =
        EventLog::open_with_max_segment_bytes(&dir, 40).unwrap_or_else(|e| panic!("{e:?}"));
    for i in 0..24 {
        log.append((i as i64) + 1, b"fd")
            .unwrap_or_else(|e| panic!("{e:?}"));
    }
    let mut reader = EventLogReader::open_dir(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let before = open_handles(&store_paths(&dir));
    assert!(before > 0);
    let probe = fs::File::open(dir.join("log").join("00000000000000000001.fglog"))
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(open_handles(&store_paths(&dir)), before + 1);
    drop(probe);
    for i in 24..48 {
        log.append((i as i64) + 1, b"fd")
            .unwrap_or_else(|e| panic!("{e:?}"));
        reader.refresh().unwrap_or_else(|e| panic!("{e:?}"));
        let _ = reader.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    }
    assert_eq!(open_handles(&store_paths(&dir)), before);
    let _ = fs::remove_dir_all(&dir);
}
