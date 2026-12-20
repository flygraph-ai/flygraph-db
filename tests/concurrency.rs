use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

use flygraph_db::EventLog;

fn temp_dir() -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_else(|e| panic!("{e:?}"))
        .as_nanos();
    let dir = env::temp_dir().join(format!("flygraph-db-conc-{nanos}"));
    fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    dir
}

#[test]
fn multiprocess_lock_serializes_appends() {
    if env::var("FLYGRAPH_CONC_WORKER").ok().as_deref() == Some("1") {
        let dir = env::var("FLYGRAPH_CONC_DIR").unwrap_or_else(|e| panic!("{e:?}"));
        let mut log = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        for i in 0..8 {
            let ts = log.last_timestamp().unwrap_or(0) + 1;
            let _ = log.append(ts, &[i]);
        }
        return;
    }
    let dir = temp_dir();
    {
        let _ = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    }
    let exe = env::current_exe().unwrap_or_else(|e| panic!("{e:?}"));
    let mut children = Vec::new();
    for _ in 0..4 {
        let child = Command::new(&exe)
            .arg("--exact")
            .arg("multiprocess_lock_serializes_appends")
            .arg("--nocapture")
            .env("FLYGRAPH_CONC_WORKER", "1")
            .env("FLYGRAPH_CONC_DIR", &dir)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap_or_else(|e| panic!("{e:?}"));
        children.push(child);
    }
    for mut child in children {
        let status = child.wait().unwrap_or_else(|e| panic!("{e:?}"));
        assert!(status.success());
    }
    let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    let events = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(events.len(), 32);
    for (i, ev) in events.iter().enumerate() {
        assert_eq!(ev.id.0, (i as u64) + 1);
    }
    let _ = fs::remove_dir_all(&dir);
}
