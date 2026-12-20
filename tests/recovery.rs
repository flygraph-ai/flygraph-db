use std::fs;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use flygraph_db::{EventLog, LogError};

fn temp_dir() -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_else(|e| panic!("{e:?}"))
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("flygraph-db-recovery-{nanos}"));
    fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{e:?}"));
    dir
}

fn write_sample(dir: &PathBuf) -> Vec<u8> {
    let mut log = EventLog::open(dir).unwrap_or_else(|e| panic!("{e:?}"));
    log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
    log.append_batch(&[(2, b"b"), (3, b"c")])
        .unwrap_or_else(|e| panic!("{e:?}"));
    log.append(4, b"d").unwrap_or_else(|e| panic!("{e:?}"));
    drop(log);
    fs::read(dir.join("log.fglog")).unwrap_or_else(|e| panic!("{e:?}"))
}

#[test]
fn truncation_recovers_batch_aligned_prefix() {
    let dir = temp_dir();
    let original = write_sample(&dir);
    let baseline = {
        let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        log.iter_all().unwrap_or_else(|e| panic!("{e:?}"))
    };
    for k in 0..=original.len() {
        let case = temp_dir();
        fs::write(case.join("log.fglog"), &original[..k]).unwrap_or_else(|e| panic!("{e:?}"));
        let opened = EventLog::open_existing(&case);
        if k < 32 {
            assert!(matches!(
                opened,
                Err(LogError::CorruptHeader) | Err(LogError::BadVersion)
            ));
        } else {
            let log = opened.unwrap_or_else(|e| panic!("{e:?}"));
            let got = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
            assert!(got.len() <= baseline.len());
            assert_eq!(&baseline[..got.len()], got.as_slice());
            if !got.is_empty() {
                for (i, ev) in got.iter().enumerate() {
                    assert_eq!(ev.id.0, (i as u64) + 1);
                }
            }
        }
        let _ = fs::remove_dir_all(&case);
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn bit_flip_does_not_invent_events() {
    let dir = temp_dir();
    let original = write_sample(&dir);
    let baseline = {
        let log = EventLog::open_existing(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        log.iter_all().unwrap_or_else(|e| panic!("{e:?}"))
    };
    for i in 0..original.len() {
        let mut flipped = original.clone();
        flipped[i] ^= 0x01;
        let case = temp_dir();
        fs::write(case.join("log.fglog"), &flipped).unwrap_or_else(|e| panic!("{e:?}"));
        match EventLog::open_existing(&case) {
            Ok(log) => {
                let got = log.iter_all().unwrap_or_else(|e| panic!("{e:?}"));
                assert!(got.len() <= baseline.len());
            }
            Err(
                LogError::CorruptHeader
                | LogError::BadVersion
                | LogError::CorruptBody
                | LogError::SeqGap
                | LogError::ClockRewind,
            ) => {}
            Err(other) => panic!("unexpected {other:?}"),
        }
        let _ = fs::remove_dir_all(&case);
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn bad_header_does_not_mutate() {
    let dir = temp_dir();
    let original = write_sample(&dir);
    let mut bad = original.clone();
    bad[0] ^= 0xFF;
    fs::write(dir.join("log.fglog"), &bad).unwrap_or_else(|e| panic!("{e:?}"));
    let err = EventLog::open_existing(&dir)
        .err()
        .unwrap_or_else(|| panic!("missing error"));
    assert_eq!(err, LogError::CorruptHeader);
    let after = fs::read(dir.join("log.fglog")).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(after, bad);
    let _ = fs::remove_dir_all(&dir);
}
