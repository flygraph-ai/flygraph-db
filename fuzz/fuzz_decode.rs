#![forbid(unsafe_code)]
use std::env;
use std::fs;
use std::path::PathBuf;

use flygraph_db::EventLog;

fn xorshift64(state: &mut u64) -> u64 {
    let mut x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    x
}

fn main() {
    let iters = env::var("FUZZ_ITERS")
        .ok()
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(256);
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    let dir = env::temp_dir().join("flygraph-db-fuzz");
    let _ = fs::create_dir_all(&dir);
    for i in 0..iters {
        let len = (xorshift64(&mut seed) % 128) as usize;
        let mut bytes = vec![0u8; len];
        for b in &mut bytes {
            *b = xorshift64(&mut seed) as u8;
        }
        let path: PathBuf = dir.join(format!("case-{i}"));
        let log_dir = path.join("log");
        let _ = fs::create_dir_all(&log_dir);
        let _ = fs::write(log_dir.join("00000000000000000001.fglog"), &bytes);
        let _ = fs::write(path.join("snapshot.fgsnap"), &bytes);
        if let Ok(log) = EventLog::open_existing(&path) {
            let _ = log.iter_all();
            let _ = log.read_after(0, 8);
            let _ = log.load_snapshot();
        } else {
            let _ = EventLog::repair(&path);
            if let Ok(mut log) = EventLog::open_existing(&path) {
                let ts = log.last_timestamp().unwrap_or(0);
                let _ = log.append(ts, b"fuzz");
                let _ = log.read_after(0, 8);
                let seq = log.last_seq();
                let _ = log.write_snapshot(flygraph_db::EventId(seq), b"fuzz");
                let _ = log.load_snapshot();
            }
        }
        let _ = fs::remove_dir_all(&path);
    }
    let live = dir.join("live");
    let _ = fs::create_dir_all(&live);
    if let Ok(mut log) = EventLog::open(&live) {
        for i in 0..iters.min(32) {
            let _ = log.append(i as i64, &[i as u8]);
            let _ = log.read_after(i / 2, 4);
            let seq = log.last_seq();
            let _ = log.write_snapshot(flygraph_db::EventId(seq), &[i as u8]);
            let _ = log.load_snapshot();
        }
        let _ = log.iter_all();
        let _ = log.load_snapshot();
    }
    let _ = fs::remove_dir_all(&dir);
}
