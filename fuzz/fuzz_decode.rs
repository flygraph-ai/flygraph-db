use std::env;
use std::fs;
use std::path::PathBuf;

use flygraph_db::{EventLog, FrameRead, decode_header, read_frame};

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
        let _ = decode_header(&bytes);
        let _ = read_frame(&bytes, 0, Some(1), None);
        match read_frame(&bytes, 0, Some(1), None) {
            FrameRead::Got { .. } | FrameRead::Eof | FrameRead::Torn | FrameRead::Bad(_) => {}
        }
        let path: PathBuf = dir.join(format!("case-{i}"));
        let _ = fs::create_dir_all(&path);
        let _ = fs::write(path.join("log.fglog"), &bytes);
        let _ = EventLog::open_existing(&path);
        let _ = fs::remove_dir_all(&path);
    }
    let _ = fs::remove_dir_all(&dir);
}
