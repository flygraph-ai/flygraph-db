use std::fs::{self, File, OpenOptions};
use std::io::{BufReader, Cursor, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use crate::codec::{
    FrameEvent, HEADER_LEN, StreamFrame, decode_exact_frame, decode_header, encode_header,
    encode_inputs, fill, read_frame_from,
};
use crate::error::{LogError, RepairReport};
use crate::segments::{
    DEFAULT_MAX_SEGMENT_BYTES, create_segment_file, discover_segments, has_segments, io_err,
    log_dir, needs_rotate, remove_tmp_files, segment_path,
};
use crate::snapshot::{
    MAX_SNAPSHOT_LEN, decode_snapshot_bytes, encode_snapshot, load_published, publish,
    repair_snapshots, store_dir, validate_through,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EventId(pub u64);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EventRecord {
    pub id: EventId,
    pub timestamp: i64,
    pub payload: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Snapshot {
    pub through_seq: EventId,
    pub payload: Vec<u8>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Durability {
    Full,
    Buffered,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FrameEntry {
    first_seq: u64,
    last_seq: u64,
    last_ts: i64,
    offset: u64,
    byte_len: u64,
}

#[derive(Clone, Debug)]
struct SegmentMeta {
    first_seq: u64,
    first_ts: Option<i64>,
    entries: Vec<FrameEntry>,
    next_seq: Option<u64>,
    last_ts: Option<i64>,
    write_offset: u64,
    events_kept: usize,
}

enum Storage {
    Disk {
        log_dir: PathBuf,
        active: File,
    },
    Memory {
        closed: Vec<Vec<u8>>,
        active: Cursor<Vec<u8>>,
        snapshot: Option<Vec<u8>>,
    },
}

struct IoState {
    storage: Storage,
    scratch: Vec<u8>,
}

pub struct EventLog {
    io: Mutex<IoState>,
    _lock: Option<File>,
    durability: Durability,
    max_segment_bytes: u64,
    segments: Vec<SegmentMeta>,
    poisoned: bool,
}

trait SegmentIo: Read + Write + Seek {
    fn truncate_to(&mut self, len: u64) -> Result<(), LogError>;
    fn sync_store(&mut self) -> Result<(), LogError>;
}

impl SegmentIo for File {
    fn truncate_to(&mut self, len: u64) -> Result<(), LogError> {
        self.set_len(len).map_err(io_err)
    }

    fn sync_store(&mut self) -> Result<(), LogError> {
        self.sync_data().map_err(io_err)
    }
}

impl SegmentIo for Cursor<Vec<u8>> {
    fn truncate_to(&mut self, len: u64) -> Result<(), LogError> {
        let n = usize::try_from(len).map_err(|_| LogError::CorruptBody)?;
        self.get_mut().truncate(n);
        if self.position() > len {
            self.set_position(len);
        }
        Ok(())
    }

    fn sync_store(&mut self) -> Result<(), LogError> {
        Ok(())
    }
}

fn active_io(storage: &mut Storage) -> &mut dyn SegmentIo {
    match storage {
        Storage::Disk { active, .. } => active,
        Storage::Memory { active, .. } => active,
    }
}

fn lock_io(io: &Mutex<IoState>) -> Result<std::sync::MutexGuard<'_, IoState>, LogError> {
    io.lock()
        .map_err(|_| LogError::Io(String::from("poisoned lock")))
}

fn mk_entry(events: &[FrameEvent], offset: u64, byte_len: u64) -> FrameEntry {
    match (events.first(), events.last()) {
        (Some(first), Some(last)) => FrameEntry {
            first_seq: first.seq,
            last_seq: last.seq,
            last_ts: last.timestamp,
            offset,
            byte_len,
        },
        _ => FrameEntry {
            first_seq: 0,
            last_seq: 0,
            last_ts: 0,
            offset,
            byte_len,
        },
    }
}

impl SegmentMeta {
    fn last_seq(&self) -> u64 {
        match self.next_seq {
            Some(next) => next.saturating_sub(1),
            None => u64::MAX,
        }
    }

    fn from_scan(scanned: ScanOut) -> Self {
        Self {
            first_seq: scanned.first_seq,
            first_ts: scanned.first_ts,
            entries: scanned.entries,
            next_seq: scanned.next_seq,
            last_ts: scanned.last_ts,
            write_offset: scanned.write_offset,
            events_kept: scanned.events_kept,
        }
    }
}

struct ScanOut {
    first_seq: u64,
    first_ts: Option<i64>,
    entries: Vec<FrameEntry>,
    next_seq: Option<u64>,
    last_ts: Option<i64>,
    write_offset: u64,
    events_kept: usize,
}

fn find_start(entries: &[FrameEntry], after: u64) -> usize {
    entries.partition_point(|entry| entry.last_seq <= after)
}

fn seek_seq(first_seq: u64, entries: &[FrameEntry], start: usize) -> Option<u64> {
    if start == 0 {
        Some(first_seq)
    } else {
        entries
            .get(start - 1)
            .and_then(|prev| prev.last_seq.checked_add(1))
    }
}

fn seek_ts(prev_last_ts: Option<i64>, entries: &[FrameEntry], start: usize) -> Option<i64> {
    if start == 0 {
        prev_last_ts
    } else {
        entries.get(start - 1).map(|prev| prev.last_ts)
    }
}

fn to_record(event: FrameEvent) -> EventRecord {
    EventRecord {
        id: EventId(event.seq),
        timestamp: event.timestamp,
        payload: event.payload,
    }
}

fn take_after(
    out: &mut Vec<EventRecord>,
    batch: Vec<FrameEvent>,
    after: Option<u64>,
    limit: usize,
) -> bool {
    for event in batch {
        if after.is_none_or(|seq| event.seq > seq) {
            out.push(to_record(event));
            if out.len() == limit {
                return true;
            }
        }
    }
    false
}

fn apply_got(scan: &mut ScanOut, events: &[FrameEvent], offset: u64, byte_len: u64) {
    if scan.first_ts.is_none() {
        scan.first_ts = events.first().map(|event| event.timestamp);
    }
    scan.entries.push(mk_entry(events, offset, byte_len));
    scan.last_ts = events.last().map(|event| event.timestamp).or(scan.last_ts);
    scan.next_seq = events.last().and_then(|event| event.seq.checked_add(1));
    scan.events_kept = scan.events_kept.saturating_add(events.len());
    scan.write_offset = offset.saturating_add(byte_len);
}

fn scan_frames<T: Read + Seek>(
    io: &mut T,
    scratch: &mut Vec<u8>,
    repair: bool,
    file_len: u64,
    mut scan: ScanOut,
) -> Result<ScanOut, LogError> {
    io.seek(SeekFrom::Start(HEADER_LEN as u64))
        .map_err(io_err)?;
    let mut reader = BufReader::new(io);
    let mut offset = HEADER_LEN as u64;
    loop {
        let remaining = file_len.saturating_sub(offset);
        match read_frame_from(&mut reader, scratch, scan.next_seq, scan.last_ts, remaining)
            .map_err(io_err)?
        {
            StreamFrame::Eof => break,
            StreamFrame::Torn => {
                if repair {
                    break;
                }
                return Err(LogError::CorruptBody);
            }
            StreamFrame::Bad(err) => return Err(err.into()),
            StreamFrame::Got { events, byte_len } => {
                apply_got(&mut scan, &events, offset, byte_len as u64);
                offset = scan.write_offset;
            }
        }
    }
    drop(reader);
    Ok(scan)
}

fn read_header<T: Read + Seek>(io: &mut T) -> Result<(u64, u64), LogError> {
    let file_len = io.seek(SeekFrom::End(0)).map_err(io_err)?;
    io.seek(SeekFrom::Start(0)).map_err(io_err)?;
    let mut hdr = [0u8; HEADER_LEN];
    let n = fill(io, &mut hdr).map_err(io_err)?;
    if n < HEADER_LEN {
        return Err(LogError::CorruptHeader);
    }
    let (header, _) = decode_header(&hdr).map_err(LogError::from)?;
    Ok((header.first_seq, file_len))
}

fn scan_rw<T: Read + Seek>(
    io: &mut T,
    scratch: &mut Vec<u8>,
    repair: bool,
) -> Result<ScanOut, LogError> {
    let (first_seq, file_len) = read_header(io)?;
    let scan = ScanOut {
        first_seq,
        first_ts: None,
        entries: Vec::new(),
        next_seq: Some(first_seq),
        last_ts: None,
        write_offset: HEADER_LEN as u64,
        events_kept: 0,
    };
    let scanned = scan_frames(io, scratch, repair, file_len, scan)?;
    io.seek(SeekFrom::Start(scanned.write_offset))
        .map_err(io_err)?;
    Ok(scanned)
}

fn scan_path(path: &Path, scratch: &mut Vec<u8>, repair: bool) -> Result<ScanOut, LogError> {
    let mut file = OpenOptions::new()
        .read(true)
        .write(repair)
        .open(path)
        .map_err(io_err)?;
    scan_rw(&mut file, scratch, repair)
}

fn named_scan(
    seq: u64,
    path: &Path,
    scratch: &mut Vec<u8>,
    repair: bool,
) -> Result<SegmentMeta, LogError> {
    let scanned = scan_path(path, scratch, repair)?;
    if scanned.first_seq != seq {
        return Err(LogError::CorruptHeader);
    }
    Ok(SegmentMeta::from_scan(scanned))
}

fn closed_nonempty(segments: &[SegmentMeta]) -> bool {
    if segments.is_empty() {
        return true;
    }
    segments[..segments.len() - 1]
        .iter()
        .all(|seg| !seg.entries.is_empty())
}

fn seq_chain_ok(segments: &[SegmentMeta]) -> bool {
    let mut expected = Some(1u64);
    for seg in segments {
        let Some(want) = expected else {
            return false;
        };
        if seg.first_seq != want {
            return false;
        }
        expected = seg.next_seq;
    }
    true
}

fn timestamp_chain_ok(segments: &[SegmentMeta]) -> bool {
    let mut last = None;
    for seg in segments {
        if let (Some(prev), Some(first)) = (last, seg.first_ts)
            && first < prev
        {
            return false;
        }
        last = seg.last_ts.or(last);
    }
    true
}

fn verify_chain(segments: &[SegmentMeta]) -> Result<(), LogError> {
    let Some(first) = segments.first() else {
        return Err(LogError::CorruptHeader);
    };
    if first.first_seq != 1 {
        return Err(LogError::CorruptHeader);
    }
    if !closed_nonempty(segments) {
        return Err(LogError::CorruptBody);
    }
    if !seq_chain_ok(segments) {
        return Err(LogError::SeqGap);
    }
    if !timestamp_chain_ok(segments) {
        return Err(LogError::ClockRewind);
    }
    Ok(())
}

fn scan_closed(
    files: &[(u64, PathBuf)],
    scratch: &mut Vec<u8>,
    require_nonempty: bool,
) -> Result<Vec<SegmentMeta>, LogError> {
    let mut segments = Vec::new();
    for (seq, path) in files {
        let meta = named_scan(*seq, path, scratch, false)?;
        if require_nonempty && meta.entries.is_empty() {
            return Err(LogError::CorruptBody);
        }
        segments.push(meta);
    }
    Ok(segments)
}

fn open_active(path: &Path) -> Result<File, LogError> {
    OpenOptions::new()
        .read(true)
        .write(true)
        .open(path)
        .map_err(io_err)
}

fn lock_dir(dir: &Path) -> Result<File, LogError> {
    let lock_path = dir.join("LOCK");
    let lock = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(&lock_path)
        .map_err(io_err)?;
    lock.lock().map_err(io_err)?;
    Ok(lock)
}

fn prev_last_ts(segments: &[SegmentMeta], index: usize) -> Option<i64> {
    if index == 0 {
        None
    } else {
        segments[..index].iter().rev().find_map(|seg| seg.last_ts)
    }
}

fn read_exact_frame<T: Read + Seek>(
    io: &mut T,
    scratch: &mut Vec<u8>,
    entry: &FrameEntry,
    expected: Option<u64>,
    last_ts: Option<i64>,
) -> Result<Vec<FrameEvent>, LogError> {
    if expected != Some(entry.first_seq) {
        return Err(LogError::SeqGap);
    }
    let file_len = io.seek(SeekFrom::End(0)).map_err(io_err)?;
    let end = entry
        .offset
        .checked_add(entry.byte_len)
        .ok_or(LogError::CorruptBody)?;
    if end > file_len {
        return Err(LogError::CorruptBody);
    }
    io.seek(SeekFrom::Start(entry.offset)).map_err(io_err)?;
    let byte_len = usize::try_from(entry.byte_len).map_err(|_| LogError::CorruptBody)?;
    scratch.clear();
    scratch.resize(byte_len, 0);
    let n = fill(io, scratch).map_err(io_err)?;
    if n != byte_len {
        return Err(LogError::CorruptBody);
    }
    decode_exact_frame(scratch, expected, last_ts).map_err(LogError::from)
}

impl EventLog {
    pub fn open(dir: impl AsRef<Path>) -> Result<Self, LogError> {
        Self::open_with_max_segment_bytes(dir, DEFAULT_MAX_SEGMENT_BYTES)
    }

    pub fn open_with_max_segment_bytes(
        dir: impl AsRef<Path>,
        max_segment_bytes: u64,
    ) -> Result<Self, LogError> {
        let dir = dir.as_ref();
        fs::create_dir_all(dir).map_err(io_err)?;
        Self::open_dir(dir, true, max_segment_bytes)
    }

    pub fn open_existing(dir: impl AsRef<Path>) -> Result<Self, LogError> {
        Self::open_existing_with_max_segment_bytes(dir, DEFAULT_MAX_SEGMENT_BYTES)
    }

    pub fn open_existing_with_max_segment_bytes(
        dir: impl AsRef<Path>,
        max_segment_bytes: u64,
    ) -> Result<Self, LogError> {
        let dir = dir.as_ref();
        if !dir.exists() {
            return Err(LogError::NotFound);
        }
        if !has_segments(dir)? {
            return Err(LogError::NotFound);
        }
        Self::open_dir(dir, false, max_segment_bytes)
    }

    pub fn open_in_memory() -> Result<Self, LogError> {
        Self::open_in_memory_with_max_segment_bytes(DEFAULT_MAX_SEGMENT_BYTES)
    }

    pub fn open_in_memory_with_max_segment_bytes(max_segment_bytes: u64) -> Result<Self, LogError> {
        let mut cursor = Cursor::new(encode_header(1).to_vec());
        cursor.seek(SeekFrom::End(0)).map_err(io_err)?;
        Ok(Self {
            io: Mutex::new(IoState {
                storage: Storage::Memory {
                    closed: Vec::new(),
                    active: cursor,
                    snapshot: None,
                },
                scratch: Vec::new(),
            }),
            _lock: None,
            durability: Durability::Full,
            max_segment_bytes,
            segments: vec![empty_meta(1)],
            poisoned: false,
        })
    }

    fn open_dir(dir: &Path, create: bool, max_segment_bytes: u64) -> Result<Self, LogError> {
        let lock = lock_dir(dir)?;
        let log_dir = log_dir(dir);
        if create {
            fs::create_dir_all(&log_dir).map_err(io_err)?;
        }
        let mut files = discover_segments(&log_dir)?;
        if files.is_empty() {
            if !create {
                return Err(LogError::NotFound);
            }
            create_segment_file(&log_dir, 1)?;
            files = discover_segments(&log_dir)?;
        }
        Self::finish_open(lock, log_dir, files, max_segment_bytes)
    }

    fn finish_open(
        lock: File,
        log_dir: PathBuf,
        files: Vec<(u64, PathBuf)>,
        max_segment_bytes: u64,
    ) -> Result<Self, LogError> {
        let Some(((active_seq, active_path), closed_files)) = files.split_last() else {
            return Err(LogError::CorruptHeader);
        };
        let mut scratch = Vec::new();
        let mut segments = scan_closed(closed_files, &mut scratch, false)?;
        let mut active = open_active(active_path)?;
        let scanned = scan_rw(&mut active, &mut scratch, false)?;
        if scanned.first_seq != *active_seq {
            return Err(LogError::CorruptHeader);
        }
        segments.push(SegmentMeta::from_scan(scanned));
        verify_chain(&segments)?;
        Ok(Self {
            io: Mutex::new(IoState {
                storage: Storage::Disk { log_dir, active },
                scratch,
            }),
            _lock: Some(lock),
            durability: Durability::Full,
            max_segment_bytes,
            segments,
            poisoned: false,
        })
    }

    pub fn repair(dir: &Path) -> Result<RepairReport, LogError> {
        if !dir.exists() {
            return Err(LogError::NotFound);
        }
        let log_dir = log_dir(dir);
        if !log_dir.is_dir() {
            return Err(LogError::NotFound);
        }
        let lock = lock_dir(dir)?;
        let files = discover_segments(&log_dir)?;
        let Some(((active_seq, active_path), closed_files)) = files.split_last() else {
            return Err(LogError::NotFound);
        };
        let mut scratch = Vec::new();
        let mut segments = scan_closed(closed_files, &mut scratch, true)?;
        let mut active = open_active(active_path)?;
        let file_len = active.seek(SeekFrom::End(0)).map_err(io_err)?;
        let scanned = scan_rw(&mut active, &mut scratch, true)?;
        if scanned.first_seq != *active_seq {
            return Err(LogError::CorruptHeader);
        }
        let discarded = file_len.saturating_sub(scanned.write_offset);
        let valid_bytes = scanned.write_offset;
        segments.push(SegmentMeta::from_scan(scanned));
        verify_chain(&segments)?;
        if discarded > 0 {
            active.set_len(valid_bytes).map_err(io_err)?;
            active.sync_data().map_err(io_err)?;
        }
        remove_tmp_files(&log_dir)?;
        let last_seq = match segments.last() {
            Some(seg) => seg.last_seq(),
            None => 0,
        };
        repair_snapshots(dir, last_seq)?;
        let events_kept = segments.iter().map(|seg| seg.events_kept).sum();
        drop(lock);
        Ok(RepairReport {
            valid_bytes,
            discarded_bytes: discarded,
            events_kept,
        })
    }

    pub fn set_durability(&mut self, durability: Durability) {
        self.durability = durability;
    }

    pub fn durability(&self) -> Durability {
        self.durability
    }

    pub fn sync(&mut self) -> Result<(), LogError> {
        self.check_poisoned()?;
        let mut io = lock_io(&self.io)?;
        sync_active(&mut io.storage)
    }

    pub fn last_seq(&self) -> u64 {
        self.segments.last().map(SegmentMeta::last_seq).unwrap_or(0)
    }

    pub fn last_timestamp(&self) -> Option<i64> {
        self.segments.iter().rev().find_map(|seg| seg.last_ts)
    }

    pub fn append(&mut self, timestamp: i64, payload: &[u8]) -> Result<EventRecord, LogError> {
        let mut recs = self.append_batch(&[(timestamp, payload)])?;
        recs.pop().ok_or(LogError::EmptyBatch)
    }

    pub fn append_batch(&mut self, inputs: &[(i64, &[u8])]) -> Result<Vec<EventRecord>, LogError> {
        self.check_poisoned()?;
        if inputs.is_empty() {
            return Err(LogError::EmptyBatch);
        }
        self.check_clock(inputs)?;
        let start = self.batch_start_seq(inputs.len())?;
        let frame = encode_inputs(start, inputs).map_err(LogError::from)?;
        self.write_frame(&frame)?;
        let events = records_from(start, inputs);
        self.commit_events(&events, frame.len() as u64);
        Ok(events)
    }

    pub fn read_after(&self, after_seq: u64, limit: usize) -> Result<Vec<EventRecord>, LogError> {
        if limit == 0 || after_seq == u64::MAX {
            return Ok(Vec::new());
        }
        let start = self
            .segments
            .partition_point(|seg| after_seq >= seg.last_seq());
        self.decode_from(start, Some(after_seq), limit)
    }

    pub fn iter_all(&self) -> Result<Vec<EventRecord>, LogError> {
        self.decode_from(0, None, usize::MAX)
    }

    fn decode_from(
        &self,
        start_seg: usize,
        after: Option<u64>,
        limit: usize,
    ) -> Result<Vec<EventRecord>, LogError> {
        let mut io = lock_io(&self.io)?;
        let mut out = Vec::new();
        for index in start_seg..self.segments.len() {
            if self.decode_segment(&mut io, index, after, limit, &mut out)? {
                return Ok(out);
            }
        }
        Ok(out)
    }

    fn decode_segment(
        &self,
        io: &mut IoState,
        index: usize,
        after: Option<u64>,
        limit: usize,
        out: &mut Vec<EventRecord>,
    ) -> Result<bool, LogError> {
        let first_seq = self
            .segments
            .get(index)
            .map(|seg| seg.first_seq)
            .ok_or(LogError::CorruptBody)?;
        let after_seq = after.unwrap_or(0);
        let start = if after.is_some() {
            find_start(&self.segments[index].entries, after_seq)
        } else {
            0
        };
        let expected = seek_seq(first_seq, &self.segments[index].entries, start);
        let last_ts = seek_ts(
            prev_last_ts(&self.segments, index),
            &self.segments[index].entries,
            start,
        );
        decode_segment_entries(
            io,
            index,
            self.segments.len(),
            first_seq,
            DecodeWalk {
                entries: &self.segments[index].entries,
                start,
                expected,
                last_ts,
                after,
                limit,
            },
            out,
        )
    }

    fn check_clock(&self, inputs: &[(i64, &[u8])]) -> Result<(), LogError> {
        let mut prev = self.last_timestamp();
        for &(ts, _) in inputs {
            if let Some(last) = prev
                && ts < last
            {
                return Err(LogError::ClockRewind);
            }
            prev = Some(ts);
        }
        Ok(())
    }

    fn batch_start_seq(&self, count: usize) -> Result<u64, LogError> {
        let Some(next) = self.segments.last().and_then(|seg| seg.next_seq) else {
            return Err(LogError::SeqGap);
        };
        if count > 1 {
            next.checked_add((count as u64) - 1)
                .ok_or(LogError::SeqGap)?;
        }
        Ok(next)
    }

    fn write_frame(&mut self, frame: &[u8]) -> Result<(), LogError> {
        let durability = self.durability;
        let max_segment_bytes = self.max_segment_bytes;
        let active = self.segments.last().ok_or(LogError::CorruptBody)?;
        let rotate = needs_rotate(
            active.write_offset,
            frame.len() as u64,
            max_segment_bytes,
            active.next_seq,
        );
        let next_seq = active.next_seq;
        let current_offset = active.write_offset;
        let mut io = lock_io(&self.io)?;
        truncate_active(&mut io.storage, current_offset)?;
        if rotate {
            let next = next_seq.ok_or(LogError::SeqGap)?;
            if durability == Durability::Full {
                sync_active(&mut io.storage)?;
            }
            rotate_storage(&mut io.storage, next)?;
            self.segments.push(empty_meta(next));
        }
        let offset = self
            .segments
            .last()
            .map(|seg| seg.write_offset)
            .ok_or(LogError::CorruptBody)?;
        match write_and_sync(&mut io.storage, offset, frame, durability) {
            Ok(()) => Ok(()),
            Err(err) => {
                if truncate_active(&mut io.storage, offset).is_err() {
                    self.poisoned = true;
                }
                Err(err)
            }
        }
    }

    fn commit_events(&mut self, events: &[EventRecord], byte_len: u64) {
        let Some(active) = self.segments.last_mut() else {
            return;
        };
        if active.first_ts.is_none() {
            active.first_ts = events.first().map(|event| event.timestamp);
        }
        active
            .entries
            .push(mk_record_entry(events, active.write_offset, byte_len));
        active.next_seq = events.last().and_then(|event| event.id.0.checked_add(1));
        active.last_ts = events
            .last()
            .map(|event| event.timestamp)
            .or(active.last_ts);
        active.events_kept = active.events_kept.saturating_add(events.len());
        active.write_offset = active.write_offset.saturating_add(byte_len);
    }

    fn check_poisoned(&self) -> Result<(), LogError> {
        if self.poisoned {
            Err(LogError::Io(String::from("poisoned handle")))
        } else {
            Ok(())
        }
    }

    pub fn write_snapshot(&mut self, through_seq: EventId, payload: &[u8]) -> Result<(), LogError> {
        self.check_poisoned()?;
        validate_through(through_seq.0, self.last_seq())?;
        if payload.len() > MAX_SNAPSHOT_LEN {
            return Err(LogError::CorruptSnapshot);
        }
        self.sync()?;
        let bytes = encode_snapshot(through_seq.0, payload)?;
        let mut io = lock_io(&self.io)?;
        publish_snapshot(&mut io.storage, &bytes)
    }

    pub fn load_snapshot(&self) -> Result<Option<Snapshot>, LogError> {
        let last_seq = self.last_seq();
        let io = lock_io(&self.io)?;
        let decoded = match load_stored(&io.storage)? {
            None => return Ok(None),
            Some(decoded) => decoded,
        };
        validate_through(decoded.through_seq, last_seq)?;
        Ok(Some(Snapshot {
            through_seq: EventId(decoded.through_seq),
            payload: decoded.payload,
        }))
    }
}

fn publish_snapshot(storage: &mut Storage, bytes: &[u8]) -> Result<(), LogError> {
    match storage {
        Storage::Disk { log_dir, .. } => publish(store_dir(log_dir)?, bytes),
        Storage::Memory { snapshot, .. } => {
            *snapshot = Some(bytes.to_vec());
            Ok(())
        }
    }
}

fn load_stored(storage: &Storage) -> Result<Option<crate::snapshot::DecodedSnapshot>, LogError> {
    match storage {
        Storage::Disk { log_dir, .. } => load_published(store_dir(log_dir)?),
        Storage::Memory { snapshot, .. } => match snapshot {
            None => Ok(None),
            Some(bytes) => decode_snapshot_bytes(bytes).map(Some),
        },
    }
}

fn empty_meta(first_seq: u64) -> SegmentMeta {
    SegmentMeta::from_scan(ScanOut {
        first_seq,
        first_ts: None,
        entries: Vec::new(),
        next_seq: Some(first_seq),
        last_ts: None,
        write_offset: HEADER_LEN as u64,
        events_kept: 0,
    })
}

fn records_from(start: u64, inputs: &[(i64, &[u8])]) -> Vec<EventRecord> {
    let mut seq = start;
    let mut out = Vec::with_capacity(inputs.len());
    for (i, &(timestamp, payload)) in inputs.iter().enumerate() {
        out.push(EventRecord {
            id: EventId(seq),
            timestamp,
            payload: payload.to_vec(),
        });
        if i + 1 < inputs.len() {
            seq = seq.saturating_add(1);
        }
    }
    out
}

fn mk_record_entry(events: &[EventRecord], offset: u64, byte_len: u64) -> FrameEntry {
    match (events.first(), events.last()) {
        (Some(first), Some(last)) => FrameEntry {
            first_seq: first.id.0,
            last_seq: last.id.0,
            last_ts: last.timestamp,
            offset,
            byte_len,
        },
        _ => FrameEntry {
            first_seq: 0,
            last_seq: 0,
            last_ts: 0,
            offset,
            byte_len,
        },
    }
}

fn sync_active(storage: &mut Storage) -> Result<(), LogError> {
    active_io(storage).sync_store()
}

fn truncate_active(storage: &mut Storage, len: u64) -> Result<(), LogError> {
    active_io(storage).truncate_to(len)
}

fn write_active(storage: &mut Storage, offset: u64, frame: &[u8]) -> Result<(), LogError> {
    let io = active_io(storage);
    io.truncate_to(offset)?;
    io.seek(SeekFrom::Start(offset)).map_err(io_err)?;
    io.write_all(frame).map_err(io_err)?;
    Ok(())
}

fn write_and_sync(
    storage: &mut Storage,
    offset: u64,
    frame: &[u8],
    durability: Durability,
) -> Result<(), LogError> {
    write_active(storage, offset, frame)?;
    if durability == Durability::Full {
        sync_active(storage)?;
    }
    Ok(())
}

fn rotate_storage(storage: &mut Storage, next: u64) -> Result<(), LogError> {
    match storage {
        Storage::Disk { log_dir, active } => {
            let path = create_segment_file(log_dir, next)?;
            *active = open_active(&path)?;
            Ok(())
        }
        Storage::Memory { closed, active, .. } => {
            let bytes = std::mem::replace(active, Cursor::new(encode_header(next).to_vec()));
            closed.push(bytes.into_inner());
            active.seek(SeekFrom::End(0)).map_err(io_err)?;
            Ok(())
        }
    }
}

struct DecodeWalk<'a> {
    entries: &'a [FrameEntry],
    start: usize,
    expected: Option<u64>,
    last_ts: Option<i64>,
    after: Option<u64>,
    limit: usize,
}

fn decode_entries<T: Read + Seek>(
    reader: &mut T,
    scratch: &mut Vec<u8>,
    walk: DecodeWalk<'_>,
    out: &mut Vec<EventRecord>,
) -> Result<bool, LogError> {
    let mut expected = walk.expected;
    let mut last_ts = walk.last_ts;
    for entry in walk.entries.iter().skip(walk.start) {
        let batch = read_exact_frame(reader, scratch, entry, expected, last_ts)?;
        expected = batch.last().and_then(|event| event.seq.checked_add(1));
        last_ts = batch.last().map(|event| event.timestamp).or(last_ts);
        if take_after(out, batch, walk.after, walk.limit) {
            return Ok(true);
        }
    }
    Ok(false)
}

fn decode_segment_entries(
    io: &mut IoState,
    index: usize,
    total: usize,
    seq: u64,
    walk: DecodeWalk<'_>,
    out: &mut Vec<EventRecord>,
) -> Result<bool, LogError> {
    let IoState { storage, scratch } = io;
    match storage {
        Storage::Disk { log_dir, active } => {
            if index + 1 == total {
                decode_entries(active, scratch, walk, out)
            } else {
                let mut file = File::open(segment_path(log_dir, seq)).map_err(io_err)?;
                decode_entries(&mut file, scratch, walk, out)
            }
        }
        Storage::Memory { closed, active, .. } => {
            if index + 1 == total {
                decode_entries(active, scratch, walk, out)
            } else {
                let bytes = closed.get(index).ok_or(LogError::CorruptBody)?;
                let mut cursor = Cursor::new(bytes.as_slice());
                decode_entries(&mut cursor, scratch, walk, out)
            }
        }
    }
}
