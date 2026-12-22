#![forbid(unsafe_code)]
use std::time::Instant;

use flygraph_db::{Durability, EventId, EventLog};

fn main() {
    let mut log = EventLog::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
    let payload = [7u8; 32];
    let start = Instant::now();
    for i in 0..2000 {
        let _ = log.append(i, &payload);
    }
    let full = start.elapsed();
    log.set_durability(Durability::Buffered);
    let start = Instant::now();
    for i in 2000..4000 {
        let _ = log.append(i, &payload);
    }
    let buffered = start.elapsed();
    let batch: Vec<(i64, &[u8])> = (0..16).map(|i| (4000 + i, payload.as_slice())).collect();
    let start = Instant::now();
    for _ in 0..200 {
        let _ = log.append_batch(&batch);
    }
    let batched = start.elapsed();
    let start = Instant::now();
    let _ = log.iter_all();
    let replay = start.elapsed();
    let start = Instant::now();
    let seq = log.last_seq();
    let _ = log.write_snapshot(EventId(seq), &payload);
    let snap_write = start.elapsed();
    let start = Instant::now();
    let _ = log.load_snapshot();
    let snap_load = start.elapsed();
    println!("append_full_ns {}", full.as_nanos());
    println!("append_buffered_ns {}", buffered.as_nanos());
    println!("append_batch_ns {}", batched.as_nanos());
    println!("iter_all_ns {}", replay.as_nanos());
    println!("write_snapshot_ns {}", snap_write.as_nanos());
    println!("load_snapshot_ns {}", snap_load.as_nanos());
}
