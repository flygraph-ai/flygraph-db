#[allow(clippy::cognitive_complexity)]
mod oracle;

use oracle::{
    Input, LogError, LogState, SegmentFile, append_index, append_segments, build_index,
    decode_segment, decode_segments, empty_segment_file, empty_segmented_log, encode_segment,
    find_segment, indexed_events, open_segments, read_after, read_after_segments, repair_segments,
    rotate, segment_file_name, segment_files, stream_read_after,
};

fn append_one(log: &oracle::SegmentedLog, ts: i64, payload: &[u8]) -> oracle::SegmentedLog {
    append_segments(
        log,
        &[Input {
            timestamp: ts,
            payload: payload.to_vec(),
        }],
    )
    .unwrap_or_else(|e| panic!("{e:?}"))
}

#[test]
fn empty_log_opens_and_reads_nothing() {
    let log = empty_segmented_log(oracle::DEFAULT_MAX_SEGMENT_BYTES);
    let files = segment_files(&log);
    let decoded = decode_segments(&files).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(decoded.events().len(), 0);
    assert_eq!(
        read_after_segments(&files, 0, 8).unwrap_or_else(|e| panic!("{e:?}")),
        Vec::new()
    );
    assert_eq!(
        read_after_segments(&files, u64::MAX, 8).unwrap_or_else(|e| panic!("{e:?}")),
        Vec::new()
    );
    assert_eq!(
        read_after_segments(&files, 0, 0).unwrap_or_else(|e| panic!("{e:?}")),
        Vec::new()
    );
}

fn rotated_two() -> oracle::SegmentedLog {
    let mut log = empty_segmented_log(40);
    log = append_one(&log, 1, b"a");
    append_one(&log, 2, b"b")
}

#[test]
fn rotation_preserves_events_and_closed_bytes() {
    let mut log = empty_segmented_log(40);
    log = append_one(&log, 1, b"a");
    let closed_before = log.active.bytes.clone();
    log = append_one(&log, 2, b"b");
    assert_eq!(log.closed.len(), 1);
    assert_eq!(log.closed[0].bytes, closed_before);
    assert_eq!(log.active.file_seq, 2);
}

#[test]
fn rotated_reads_match_flattened_events() {
    let log = rotated_two();
    let decoded = decode_segments(&segment_files(&log)).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(decoded.events().len(), 2);
    assert_eq!(decoded.last_seq(), 2);
    let rows = read_after_segments(&segment_files(&log), 0, 8).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0].payload, b"a");
    assert_eq!(rows[1].payload, b"b");
    let opened = open_segments(&segment_files(&log)).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(find_segment(&opened, 0), 0);
    assert_eq!(find_segment(&opened, 1), 1);
}

#[test]
fn empty_active_accepts_frame_larger_than_max() {
    let log = empty_segmented_log(40);
    let next = append_one(&log, 1, b"a");
    assert!(next.active.bytes.len() > 40);
    assert!(next.closed.is_empty());
}

#[test]
fn crash_recovery_empty_active_tail() {
    let mut log = empty_segmented_log(oracle::DEFAULT_MAX_SEGMENT_BYTES);
    log = append_one(&log, 1, b"a");
    let rotated = rotate(&log, &decode_segments(&segment_files(&log)).unwrap()).unwrap();
    let files = segment_files(&rotated);
    let decoded = decode_segments(&files).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(decoded.events().len(), 1);
    assert_eq!(decoded.events()[0].payload, b"a");
    assert!(rotated.active.bytes.len() == 32);
}

#[test]
fn closed_corruption_fails_open_and_repair() {
    let mut log = empty_segmented_log(40);
    log = append_one(&log, 1, b"a");
    log = append_one(&log, 2, b"b");
    let mut files = segment_files(&log);
    let last = files[0].bytes.len() - 1;
    files[0].bytes[last] ^= 1;
    let open_err = open_segments(&files);
    assert!(matches!(open_err, Err(LogError::CorruptBody)));
    let repair_err = repair_segments(&files);
    assert!(matches!(repair_err, Err(LogError::CorruptBody)));
}

#[test]
fn empty_closed_segment_fails() {
    let files = vec![empty_segment_file(1), empty_segment_file(2)];
    let open_err = decode_segments(&files);
    assert!(open_err.is_err());
    let repair_err = repair_segments(&files);
    assert!(matches!(repair_err, Err(LogError::CorruptBody)));
}

#[test]
fn sequence_gap_and_timestamp_rewind_fail_open() {
    let mut first = empty_segmented_log(oracle::DEFAULT_MAX_SEGMENT_BYTES);
    first = append_one(&first, 5, b"a");
    let gap = vec![
        first.active.clone(),
        SegmentFile {
            file_seq: 3,
            bytes: oracle::encode_segment(&oracle::LogState {
                first_seq: 3,
                batches: vec![vec![oracle::Event {
                    seq: 3,
                    timestamp: 6,
                    payload: b"c".to_vec(),
                }]],
            }),
        },
    ];
    assert!(matches!(decode_segments(&gap), Err(LogError::SeqGap)));
    let rewind = vec![
        first.active.clone(),
        SegmentFile {
            file_seq: 2,
            bytes: oracle::encode_segment(&oracle::LogState {
                first_seq: 2,
                batches: vec![vec![oracle::Event {
                    seq: 2,
                    timestamp: 1,
                    payload: b"b".to_vec(),
                }]],
            }),
        },
    ];
    assert!(matches!(
        decode_segments(&rewind),
        Err(LogError::ClockRewind)
    ));
}

#[test]
fn repair_truncates_only_active_tail() {
    let mut log = empty_segmented_log(40);
    log = append_one(&log, 1, b"a");
    log = append_one(&log, 2, b"b");
    let closed = log.closed[0].bytes.clone();
    let mut files = segment_files(&log);
    files[1].bytes.push(0xff);
    let open_err = open_segments(&files);
    assert!(matches!(open_err, Err(LogError::CorruptBody)));
    let (repaired, _) = repair_segments(&files).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(repaired[0].bytes, closed);
    let decoded = decode_segments(&repaired).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(decoded.events().len(), 2);
}

#[test]
fn short_header_fails_open_and_repair() {
    let files = vec![SegmentFile {
        file_seq: 1,
        bytes: vec![0u8; 16],
    }];
    assert!(matches!(
        open_segments(&files),
        Err(LogError::CorruptHeader)
    ));
    assert!(matches!(
        repair_segments(&files),
        Err(LogError::CorruptHeader)
    ));
}

#[test]
fn max_seq_does_not_rotate() {
    let state = oracle::LogState {
        first_seq: u64::MAX,
        batches: vec![vec![oracle::Event {
            seq: u64::MAX,
            timestamp: 1,
            payload: b"max".to_vec(),
        }]],
    };
    let log = oracle::SegmentedLog {
        closed: Vec::new(),
        active: SegmentFile {
            file_seq: u64::MAX,
            bytes: oracle::encode_segment(&state),
        },
        max_segment_bytes: 40,
    };
    let err = rotate(&log, &state);
    assert!(matches!(err, Err(LogError::SeqGap)));
}

#[test]
fn filename_roundtrip() {
    assert_eq!(segment_file_name(1), "00000000000000000001.fglog");
}

#[test]
fn prior_oracle_entry_points_remain_linked() {
    let state = LogState::empty();
    let bytes = encode_segment(&state);
    let decoded = decode_segment(&bytes).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(decoded, state);
    assert!(read_after(&state, 0, 1).is_empty());
    let idx = build_index(&bytes).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(
        indexed_events(&bytes, &idx, 0)
            .unwrap_or_else(|e| panic!("{e:?}"))
            .is_empty()
    );
    assert!(
        stream_read_after(&bytes, 0, 1)
            .unwrap_or_else(|e| panic!("{e:?}"))
            .is_empty()
    );
    let _ = append_index(&idx, &[]);
}
