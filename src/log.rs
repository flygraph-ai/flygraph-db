use std::fs::{self, File, OpenOptions};
use std::io::{BufReader, Cursor, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard};

#[cfg(unix)]
use std::os::unix::fs::MetadataExt;

use crate::codec::{
    FrameEvent, HEADER_LEN, StreamFrame, decode_exact_frame, decode_header, encode_header,
    encode_inputs, fill, read_frame_from,
};
use crate::crc32c::{crc32c, crc32c_update};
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

struct MemStore {
    closed: Vec<Vec<u8>>,
    active: Vec<u8>,
    snapshot: Option<Vec<u8>>,
    generation: u64,
}

enum Storage {
    Disk {
        log_dir: PathBuf,
        active: File,
        writable: bool,
    },
    Memory {
        store: Arc<Mutex<MemStore>>,
    },
}

struct IoState {
    storage: Storage,
    scratch: Vec<u8>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct FileStamp {
    len: u64,
    modified_secs: i64,
    modified_nsecs: u32,
    dev: u64,
    ino: u64,
}

struct Handle {
    io: Mutex<IoState>,
    durability: Durability,
    max_segment_bytes: u64,
    segments: Vec<SegmentMeta>,
    prefix_crc: u32,
    stamp: FileStamp,
    generation: u64,
    poisoned: bool,
    writable: bool,
}

pub struct EventLog {
    handle: Handle,
    lock_file: Option<File>,
}

pub struct EventLogReader {
    handle: Handle,
    lock_file: Option<File>,
}

trait SegmentIo: Read + Write + Seek {
    fn truncate_to(&mut self, len: u64) -> Result<(), LogError>;
}

impl SegmentIo for File {
    fn truncate_to(&mut self, len: u64) -> Result<(), LogError> {
        self.set_len(len).map_err(io_err)
    }
}

struct FileLockGuard<'a> {
    file: &'a File,
}

impl Drop for FileLockGuard<'_> {
    fn drop(&mut self) {
        let _ = self.file.unlock();
    }
}

fn lock_io(io: &Mutex<IoState>) -> Result<MutexGuard<'_, IoState>, LogError> {
    io.lock()
        .map_err(|_| LogError::Io(String::from("poisoned lock")))
}

fn lock_mem(store: &Mutex<MemStore>) -> Result<MutexGuard<'_, MemStore>, LogError> {
    store
        .lock()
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
    start: u64,
) -> Result<ScanOut, LogError> {
    io.seek(SeekFrom::Start(start)).map_err(io_err)?;
    let mut reader = BufReader::new(io);
    let mut offset = start;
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
    let scanned = scan_frames(io, scratch, repair, file_len, scan, HEADER_LEN as u64)?;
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

fn open_active(path: &Path, writable: bool) -> Result<File, LogError> {
    OpenOptions::new()
        .read(true)
        .write(writable)
        .open(path)
        .map_err(io_err)
}

fn open_lock_file(dir: &Path, create: bool) -> Result<File, LogError> {
    let lock_path = dir.join("LOCK");
    if !create {
        return File::open(&lock_path).map_err(|err| {
            if err.kind() == std::io::ErrorKind::NotFound {
                LogError::NotFound
            } else {
                io_err(err)
            }
        });
    }
    OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(&lock_path)
        .map_err(io_err)
}

fn crc_extend(prev: u32, bytes: &[u8]) -> u32 {
    crc32c_update(prev ^ 0xFFFF_FFFF, bytes) ^ 0xFFFF_FFFF
}

fn read_generation(file: &mut File) -> Result<u64, LogError> {
    let len = file.seek(SeekFrom::End(0)).map_err(io_err)?;
    if len < 8 {
        return Ok(0);
    }
    file.seek(SeekFrom::Start(0)).map_err(io_err)?;
    let mut buf = [0u8; 8];
    let n = fill(file, &mut buf).map_err(io_err)?;
    if n < 8 {
        return Ok(0);
    }
    Ok(u64::from_le_bytes(buf))
}

fn write_generation(file: &mut File, generation: u64) -> Result<(), LogError> {
    file.seek(SeekFrom::Start(0)).map_err(io_err)?;
    file.write_all(&generation.to_le_bytes()).map_err(io_err)?;
    Ok(())
}

fn memory_generation(store: &Arc<Mutex<MemStore>>) -> Result<u64, LogError> {
    Ok(lock_mem(store)?.generation)
}

fn bump_memory_generation(store: &Arc<Mutex<MemStore>>) -> Result<u64, LogError> {
    let mut mem = lock_mem(store)?;
    mem.generation = mem.generation.saturating_add(1);
    Ok(mem.generation)
}

struct OwnedLockGuard {
    file: File,
}

impl Drop for OwnedLockGuard {
    fn drop(&mut self) {
        let _ = self.file.unlock();
    }
}

fn lock_owned(
    lock_file: &Option<File>,
    exclusive: bool,
) -> Result<Option<OwnedLockGuard>, LogError> {
    match lock_file {
        None => Ok(None),
        Some(file) => {
            let cloned = file.try_clone().map_err(io_err)?;
            if exclusive {
                cloned.lock().map_err(io_err)?;
            } else {
                cloned.lock_shared().map_err(io_err)?;
            }
            Ok(Some(OwnedLockGuard { file: cloned }))
        }
    }
}

fn stamp_from_meta(meta: &fs::Metadata) -> FileStamp {
    #[cfg(unix)]
    {
        FileStamp {
            len: meta.len(),
            modified_secs: meta.mtime(),
            modified_nsecs: meta.mtime_nsec() as u32,
            dev: meta.dev(),
            ino: meta.ino(),
        }
    }
    #[cfg(not(unix))]
    {
        let modified = meta.modified().ok();
        let (modified_secs, modified_nsecs) = match modified {
            Some(time) => match time.duration_since(std::time::UNIX_EPOCH) {
                Ok(d) => (d.as_secs() as i64, d.subsec_nanos()),
                Err(_) => (0, 0),
            },
            None => (0, 0),
        };
        FileStamp {
            len: meta.len(),
            modified_secs,
            modified_nsecs,
            dev: 0,
            ino: 0,
        }
    }
}

fn stamp_of(storage: &Storage) -> Result<FileStamp, LogError> {
    match storage {
        Storage::Disk { active, .. } => {
            let meta = active.metadata().map_err(io_err)?;
            Ok(stamp_from_meta(&meta))
        }
        Storage::Memory { store } => {
            let mem = lock_mem(store)?;
            Ok(FileStamp {
                len: mem.active.len() as u64,
                modified_secs: mem.closed.len() as i64,
                modified_nsecs: 0,
                dev: 0,
                ino: 0,
            })
        }
    }
}

fn lock_exclusive(file: &File) -> Result<FileLockGuard<'_>, LogError> {
    file.lock().map_err(io_err)?;
    Ok(FileLockGuard { file })
}

fn lock_shared(file: &File) -> Result<FileLockGuard<'_>, LogError> {
    file.lock_shared().map_err(io_err)?;
    Ok(FileLockGuard { file })
}

fn crc_reader_prefix<T: Read + Seek>(io: &mut T, len: u64) -> Result<u32, LogError> {
    io.seek(SeekFrom::Start(0)).map_err(io_err)?;
    let mut crc = 0xFFFF_FFFFu32;
    let mut left = len;
    let mut buf = [0u8; 8192];
    while left > 0 {
        let want = usize::try_from(left.min(8192)).map_err(|_| LogError::CorruptBody)?;
        let got = fill(io, &mut buf[..want]).map_err(io_err)?;
        if got != want {
            return Err(LogError::CorruptBody);
        }
        crc = crc32c_update(crc, &buf[..want]);
        left -= want as u64;
    }
    Ok(crc ^ 0xFFFF_FFFF)
}

fn crc_bytes_prefix(bytes: &[u8], len: u64) -> Result<u32, LogError> {
    let n = usize::try_from(len).map_err(|_| LogError::CorruptBody)?;
    let prefix = bytes.get(..n).ok_or(LogError::CorruptBody)?;
    Ok(crc32c(prefix))
}

fn prefix_crc_of(storage: &mut Storage, len: u64) -> Result<u32, LogError> {
    match storage {
        Storage::Disk { active, .. } => crc_reader_prefix(active, len),
        Storage::Memory { store } => {
            let mem = lock_mem(store)?;
            crc_bytes_prefix(&mem.active, len)
        }
    }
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

fn absorb_tail(meta: &mut SegmentMeta, tail: ScanOut) {
    if meta.first_ts.is_none() {
        meta.first_ts = tail.first_ts;
    }
    meta.entries.extend(tail.entries);
    meta.next_seq = tail.next_seq.or(meta.next_seq);
    meta.last_ts = tail.last_ts.or(meta.last_ts);
    meta.write_offset = tail.write_offset;
    meta.events_kept = meta.events_kept.saturating_add(tail.events_kept);
}

fn scan_tail_io<T: Read + Seek>(
    io: &mut T,
    scratch: &mut Vec<u8>,
    meta: &SegmentMeta,
    file_len: u64,
    repair: bool,
) -> Result<ScanOut, LogError> {
    let scan = ScanOut {
        first_seq: meta.first_seq,
        first_ts: meta.first_ts,
        entries: Vec::new(),
        next_seq: meta.next_seq,
        last_ts: meta.last_ts,
        write_offset: meta.write_offset,
        events_kept: 0,
    };
    scan_frames(io, scratch, repair, file_len, scan, meta.write_offset)
}

fn scan_memory_bytes(bytes: &[u8], scratch: &mut Vec<u8>) -> Result<ScanOut, LogError> {
    let mut cursor = Cursor::new(bytes.to_vec());
    scan_rw(&mut cursor, scratch, false)
}

fn header_seq(bytes: &[u8]) -> Result<u64, LogError> {
    if bytes.len() < HEADER_LEN {
        return Err(LogError::CorruptHeader);
    }
    let mut hdr = [0u8; HEADER_LEN];
    hdr.copy_from_slice(&bytes[..HEADER_LEN]);
    let (header, _) = decode_header(&hdr).map_err(LogError::from)?;
    Ok(header.first_seq)
}

fn memory_seqs(store: &MemStore) -> Result<Vec<u64>, LogError> {
    let mut seqs = Vec::new();
    for bytes in &store.closed {
        seqs.push(header_seq(bytes)?);
    }
    seqs.push(header_seq(&store.active)?);
    Ok(seqs)
}

fn reopen_active(storage: &mut Storage, seq: u64) -> Result<(), LogError> {
    match storage {
        Storage::Disk {
            log_dir,
            active,
            writable,
        } => {
            *active = open_active(&segment_path(log_dir, seq), *writable)?;
            Ok(())
        }
        Storage::Memory { .. } => Ok(()),
    }
}

fn prefix_mismatch(writer: bool) -> LogError {
    if writer {
        LogError::ReopenRequired
    } else {
        LogError::CorruptBody
    }
}

fn check_prefix(
    storage: &mut Storage,
    cached: u64,
    prefix_crc: u32,
    writer: bool,
    stamp: FileStamp,
    cached_gen: u64,
    current_gen: u64,
) -> Result<(u64, FileStamp), LogError> {
    let current = stamp_of(storage)?;
    let file_len = current.len;
    if file_len < cached {
        return Err(LogError::ReopenRequired);
    }
    if file_len == cached && current_gen == cached_gen && current == stamp {
        return Ok((file_len, current));
    }
    let got = prefix_crc_of(storage, cached)?;
    if got != prefix_crc {
        return Err(prefix_mismatch(writer));
    }
    Ok((file_len, current))
}

fn crc_extend_range(
    storage: &mut Storage,
    start: u64,
    end: u64,
    prev: u32,
) -> Result<u32, LogError> {
    if end <= start {
        return Ok(prev);
    }
    match storage {
        Storage::Disk { active, .. } => {
            active.seek(SeekFrom::Start(start)).map_err(io_err)?;
            let mut crc = prev ^ 0xFFFF_FFFF;
            let mut left = end - start;
            let mut buf = [0u8; 8192];
            while left > 0 {
                let want = usize::try_from(left.min(8192)).map_err(|_| LogError::CorruptBody)?;
                let got = fill(active, &mut buf[..want]).map_err(io_err)?;
                if got != want {
                    return Err(LogError::CorruptBody);
                }
                crc = crc32c_update(crc, &buf[..want]);
                left -= want as u64;
            }
            Ok(crc ^ 0xFFFF_FFFF)
        }
        Storage::Memory { store } => {
            let mem = lock_mem(store)?;
            let s = usize::try_from(start).map_err(|_| LogError::CorruptBody)?;
            let e = usize::try_from(end).map_err(|_| LogError::CorruptBody)?;
            let slice = mem.active.get(s..e).ok_or(LogError::CorruptBody)?;
            Ok(crc_extend(prev, slice))
        }
    }
}

fn scan_active_tail(
    storage: &mut Storage,
    scratch: &mut Vec<u8>,
    meta: &SegmentMeta,
    file_len: u64,
    repair: bool,
) -> Result<ScanOut, LogError> {
    match storage {
        Storage::Disk { active, .. } => scan_tail_io(active, scratch, meta, file_len, repair),
        Storage::Memory { store } => {
            let mem = lock_mem(store)?;
            let mut cursor = Cursor::new(mem.active.clone());
            scan_tail_io(&mut cursor, scratch, meta, file_len, repair)
        }
    }
}

fn scan_named_storage(
    storage: &Storage,
    scratch: &mut Vec<u8>,
    seq: u64,
    path: &Path,
) -> Result<SegmentMeta, LogError> {
    match storage {
        Storage::Disk { .. } => named_scan(seq, path, scratch, false),
        Storage::Memory { store } => {
            let mem = lock_mem(store)?;
            let bytes = if seq == 0 {
                return Err(LogError::CorruptHeader);
            } else {
                memory_bytes_for_seq(&mem, seq)?
            };
            let scanned = scan_memory_bytes(&bytes, scratch)?;
            if scanned.first_seq != seq {
                return Err(LogError::CorruptHeader);
            }
            Ok(SegmentMeta::from_scan(scanned))
        }
    }
}

fn memory_bytes_for_seq(mem: &MemStore, seq: u64) -> Result<Vec<u8>, LogError> {
    for bytes in &mem.closed {
        if header_seq(bytes)? == seq {
            return Ok(bytes.clone());
        }
    }
    if header_seq(&mem.active)? == seq {
        Ok(mem.active.clone())
    } else {
        Err(LogError::CorruptHeader)
    }
}

fn listed_seqs(storage: &Storage) -> Result<Vec<(u64, PathBuf)>, LogError> {
    match storage {
        Storage::Disk { log_dir, .. } => discover_segments(log_dir),
        Storage::Memory { store } => {
            let mem = lock_mem(store)?;
            let seqs = memory_seqs(&mem)?;
            Ok(seqs
                .into_iter()
                .map(|seq| (seq, PathBuf::from(format!("{seq}"))))
                .collect())
        }
    }
}

fn scan_old_active(
    storage: &Storage,
    scratch: &mut Vec<u8>,
    old_active: &SegmentMeta,
    prefix_crc: u32,
    writer: bool,
) -> Result<ScanOut, LogError> {
    let cached = old_active.write_offset;
    match storage {
        Storage::Disk { log_dir, .. } => {
            let mut file =
                File::open(segment_path(log_dir, old_active.first_seq)).map_err(io_err)?;
            let old_len = file.seek(SeekFrom::End(0)).map_err(io_err)?;
            if old_len < cached {
                return Err(LogError::ReopenRequired);
            }
            let got = crc_reader_prefix(&mut file, cached)?;
            if got != prefix_crc {
                return Err(prefix_mismatch(writer));
            }
            scan_tail_io(&mut file, scratch, old_active, old_len, false)
        }
        Storage::Memory { store } => {
            let mem = lock_mem(store)?;
            let bytes = memory_bytes_for_seq(&mem, old_active.first_seq)?;
            let old_len = bytes.len() as u64;
            if old_len < cached {
                return Err(LogError::ReopenRequired);
            }
            let got = crc_bytes_prefix(&bytes, cached)?;
            if got != prefix_crc {
                return Err(prefix_mismatch(writer));
            }
            let mut cursor = Cursor::new(bytes);
            scan_tail_io(&mut cursor, scratch, old_active, old_len, false)
        }
    }
}

fn refresh_rotated(
    storage: &mut Storage,
    scratch: &mut Vec<u8>,
    segments: &[SegmentMeta],
    files: &[(u64, PathBuf)],
    cached_closed: usize,
    prefix_crc: u32,
    writer: bool,
) -> Result<(Vec<SegmentMeta>, u32, FileStamp), LogError> {
    let old_active = segments.last().cloned().ok_or(LogError::CorruptHeader)?;
    let tail = scan_old_active(storage, scratch, &old_active, prefix_crc, writer)?;
    let mut next = segments.to_vec();
    if let Some(active) = next.last_mut() {
        absorb_tail(active, tail);
    }
    let newer = files
        .get(cached_closed + 1..)
        .ok_or(LogError::CorruptHeader)?;
    for (seq, path) in newer {
        let meta = scan_named_storage(storage, scratch, *seq, path)?;
        next.push(meta);
    }
    verify_chain(&next)?;
    let new_seq = next
        .last()
        .map(|seg| seg.first_seq)
        .ok_or(LogError::CorruptHeader)?;
    reopen_active(storage, new_seq)?;
    let new_len = next
        .last()
        .map(|seg| seg.write_offset)
        .ok_or(LogError::CorruptHeader)?;
    let crc = prefix_crc_of(storage, new_len)?;
    let stamp = stamp_of(storage)?;
    Ok((next, crc, stamp))
}

struct RefreshView<'a> {
    prefix_crc: &'a mut u32,
    stamp: &'a mut FileStamp,
    writer: bool,
    cached_gen: u64,
    current_gen: u64,
}

fn refresh_same_active(
    storage: &mut Storage,
    scratch: &mut Vec<u8>,
    segments: &mut [SegmentMeta],
    view: &mut RefreshView<'_>,
) -> Result<bool, LogError> {
    let active = segments.last().ok_or(LogError::CorruptHeader)?;
    let cached = active.write_offset;
    let before = active.events_kept;
    let (file_len, current) = check_prefix(
        storage,
        cached,
        *view.prefix_crc,
        view.writer,
        *view.stamp,
        view.cached_gen,
        view.current_gen,
    )?;
    if file_len == cached {
        *view.stamp = current;
        return Ok(false);
    }
    let meta = segments.last().cloned().ok_or(LogError::CorruptHeader)?;
    let tail = scan_active_tail(storage, scratch, &meta, file_len, false)?;
    if let Some(active) = segments.last_mut() {
        absorb_tail(active, tail);
    }
    let new_len = segments
        .last()
        .map(|seg| seg.write_offset)
        .ok_or(LogError::CorruptHeader)?;
    *view.prefix_crc = crc_extend_range(storage, cached, new_len, *view.prefix_crc)?;
    *view.stamp = stamp_of(storage)?;
    let after = segments.last().map(|seg| seg.events_kept).unwrap_or(before);
    Ok(after != before || new_len != cached)
}

fn refresh_handle(
    io: &mut IoState,
    segments: &mut Vec<SegmentMeta>,
    prefix_crc: &mut u32,
    stamp: &mut FileStamp,
    writer: bool,
    cached_gen: u64,
    current_gen: u64,
) -> Result<bool, LogError> {
    let files = listed_seqs(&io.storage)?;
    let cached_closed = segments.len().saturating_sub(1);
    if files.len() < cached_closed + 1 {
        return Err(LogError::CorruptHeader);
    }
    for (i, seg) in segments.iter().take(cached_closed).enumerate() {
        let Some((seq, _)) = files.get(i) else {
            return Err(LogError::CorruptHeader);
        };
        if *seq != seg.first_seq {
            return Err(LogError::CorruptHeader);
        }
    }
    let current_seq = files
        .get(cached_closed)
        .map(|(seq, _)| *seq)
        .ok_or(LogError::CorruptHeader)?;
    let active_seq = segments
        .last()
        .map(|seg| seg.first_seq)
        .ok_or(LogError::CorruptHeader)?;
    if current_seq != active_seq {
        return Err(LogError::CorruptHeader);
    }
    if files.len() == cached_closed + 1 {
        refresh_same_active(
            &mut io.storage,
            &mut io.scratch,
            segments,
            &mut RefreshView {
                prefix_crc,
                stamp,
                writer,
                cached_gen,
                current_gen,
            },
        )
    } else {
        let before = segments.len();
        let (next, crc, next_stamp) = refresh_rotated(
            &mut io.storage,
            &mut io.scratch,
            segments,
            &files,
            cached_closed,
            *prefix_crc,
            writer,
        )?;
        *segments = next;
        *prefix_crc = crc;
        *stamp = next_stamp;
        Ok(segments.len() != before)
    }
}

fn sync_closed_disk(log_dir: &Path, segments: &[SegmentMeta]) -> Result<(), LogError> {
    if segments.len() < 2 {
        return Ok(());
    }
    for seg in &segments[..segments.len() - 1] {
        let file = File::open(segment_path(log_dir, seg.first_seq)).map_err(io_err)?;
        file.sync_data().map_err(io_err)?;
    }
    Ok(())
}

fn sync_storage(storage: &mut Storage, segments: &[SegmentMeta]) -> Result<(), LogError> {
    match storage {
        Storage::Disk {
            log_dir, active, ..
        } => {
            sync_closed_disk(log_dir, segments)?;
            active.sync_data().map_err(io_err)
        }
        Storage::Memory { .. } => Ok(()),
    }
}

fn truncate_memory(store: &Arc<Mutex<MemStore>>, len: u64) -> Result<(), LogError> {
    let mut mem = lock_mem(store)?;
    let n = usize::try_from(len).map_err(|_| LogError::CorruptBody)?;
    mem.active.truncate(n);
    Ok(())
}

fn write_memory(store: &Arc<Mutex<MemStore>>, offset: u64, frame: &[u8]) -> Result<(), LogError> {
    let mut mem = lock_mem(store)?;
    let n = usize::try_from(offset).map_err(|_| LogError::CorruptBody)?;
    mem.active.truncate(n);
    mem.active.extend_from_slice(frame);
    Ok(())
}

fn rotate_memory(store: &Arc<Mutex<MemStore>>, next: u64) -> Result<(), LogError> {
    let mut mem = lock_mem(store)?;
    let prev = std::mem::replace(&mut mem.active, encode_header(next).to_vec());
    mem.closed.push(prev);
    Ok(())
}

fn truncate_active(storage: &mut Storage, len: u64) -> Result<(), LogError> {
    match storage {
        Storage::Disk {
            active, writable, ..
        } => {
            if !*writable {
                return Err(LogError::Io(String::from("read-only handle")));
            }
            active.truncate_to(len)
        }
        Storage::Memory { store } => truncate_memory(store, len),
    }
}

fn write_active(storage: &mut Storage, offset: u64, frame: &[u8]) -> Result<(), LogError> {
    match storage {
        Storage::Disk {
            active, writable, ..
        } => {
            if !*writable {
                return Err(LogError::Io(String::from("read-only handle")));
            }
            active.truncate_to(offset)?;
            active.seek(SeekFrom::Start(offset)).map_err(io_err)?;
            active.write_all(frame).map_err(io_err)?;
            Ok(())
        }
        Storage::Memory { store } => write_memory(store, offset, frame),
    }
}

fn write_and_sync(
    storage: &mut Storage,
    offset: u64,
    frame: &[u8],
    durability: Durability,
) -> Result<(), LogError> {
    write_active(storage, offset, frame)?;
    if durability == Durability::Full {
        match storage {
            Storage::Disk { active, .. } => active.sync_data().map_err(io_err),
            Storage::Memory { .. } => Ok(()),
        }
    } else {
        Ok(())
    }
}

fn rotate_storage(storage: &mut Storage, next: u64) -> Result<(), LogError> {
    match storage {
        Storage::Disk {
            log_dir,
            active,
            writable,
        } => {
            if !*writable {
                return Err(LogError::Io(String::from("read-only handle")));
            }
            let path = create_segment_file(log_dir, next)?;
            *active = open_active(&path, true)?;
            Ok(())
        }
        Storage::Memory { store } => rotate_memory(store, next),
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
        Storage::Disk {
            log_dir, active, ..
        } => {
            if index + 1 == total {
                decode_entries(active, scratch, walk, out)
            } else {
                let mut file = File::open(segment_path(log_dir, seq)).map_err(io_err)?;
                decode_entries(&mut file, scratch, walk, out)
            }
        }
        Storage::Memory { store } => {
            let mem = lock_mem(store)?;
            if index + 1 == total {
                let mut cursor = Cursor::new(mem.active.as_slice());
                decode_entries(&mut cursor, scratch, walk, out)
            } else {
                let bytes = mem.closed.get(index).ok_or(LogError::CorruptBody)?;
                let mut cursor = Cursor::new(bytes.as_slice());
                decode_entries(&mut cursor, scratch, walk, out)
            }
        }
    }
}

fn publish_snapshot(storage: &mut Storage, bytes: &[u8]) -> Result<(), LogError> {
    match storage {
        Storage::Disk {
            log_dir, writable, ..
        } => {
            if !*writable {
                return Err(LogError::Io(String::from("read-only handle")));
            }
            publish(store_dir(log_dir)?, bytes)
        }
        Storage::Memory { store } => {
            let mut mem = lock_mem(store)?;
            mem.snapshot = Some(bytes.to_vec());
            Ok(())
        }
    }
}

fn load_stored(storage: &Storage) -> Result<Option<crate::snapshot::DecodedSnapshot>, LogError> {
    match storage {
        Storage::Disk { log_dir, .. } => load_published(store_dir(log_dir)?),
        Storage::Memory { store } => {
            let mem = lock_mem(store)?;
            match &mem.snapshot {
                None => Ok(None),
                Some(bytes) => decode_snapshot_bytes(bytes).map(Some),
            }
        }
    }
}

fn acquire_lock(
    lock_file: &Option<File>,
    exclusive: bool,
) -> Result<Option<FileLockGuard<'_>>, LogError> {
    match lock_file {
        None => Ok(None),
        Some(file) => {
            if exclusive {
                Ok(Some(lock_exclusive(file)?))
            } else {
                Ok(Some(lock_shared(file)?))
            }
        }
    }
}

impl Handle {
    fn last_seq(&self) -> u64 {
        self.segments.last().map(SegmentMeta::last_seq).unwrap_or(0)
    }

    fn last_timestamp(&self) -> Option<i64> {
        self.segments.iter().rev().find_map(|seg| seg.last_ts)
    }

    fn check_poisoned(&self) -> Result<(), LogError> {
        if self.poisoned {
            Err(LogError::Io(String::from("poisoned handle")))
        } else {
            Ok(())
        }
    }

    fn refresh_locked(&mut self, current_gen: u64) -> Result<bool, LogError> {
        let mut io = lock_io(&self.io)?;
        let changed = refresh_handle(
            &mut io,
            &mut self.segments,
            &mut self.prefix_crc,
            &mut self.stamp,
            self.writable,
            self.generation,
            current_gen,
        )?;
        self.generation = current_gen;
        Ok(changed)
    }

    fn current_generation(&self, lock_file: &mut Option<File>) -> Result<u64, LogError> {
        match lock_file {
            Some(file) => read_generation(file),
            None => {
                let io = lock_io(&self.io)?;
                match &io.storage {
                    Storage::Memory { store } => memory_generation(store),
                    Storage::Disk { .. } => Ok(self.generation),
                }
            }
        }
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

    fn read_after(&self, after_seq: u64, limit: usize) -> Result<Vec<EventRecord>, LogError> {
        if limit == 0 || after_seq == u64::MAX {
            return Ok(Vec::new());
        }
        let start = self
            .segments
            .partition_point(|seg| after_seq >= seg.last_seq());
        self.decode_from(start, Some(after_seq), limit)
    }

    fn iter_all(&self) -> Result<Vec<EventRecord>, LogError> {
        self.decode_from(0, None, usize::MAX)
    }

    fn load_snapshot(&self) -> Result<Option<Snapshot>, LogError> {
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

struct DiskScan {
    segments: Vec<SegmentMeta>,
    prefix_crc: u32,
    active: File,
    scratch: Vec<u8>,
    stamp: FileStamp,
}

fn scan_disk_segments(files: Vec<(u64, PathBuf)>, writable: bool) -> Result<DiskScan, LogError> {
    let Some(((active_seq, active_path), closed_files)) = files.split_last() else {
        return Err(LogError::CorruptHeader);
    };
    let mut scratch = Vec::new();
    let mut segments = scan_closed(closed_files, &mut scratch, false)?;
    let mut active = open_active(active_path, writable)?;
    let scanned = scan_rw(&mut active, &mut scratch, false)?;
    if scanned.first_seq != *active_seq {
        return Err(LogError::CorruptHeader);
    }
    let write_offset = scanned.write_offset;
    segments.push(SegmentMeta::from_scan(scanned));
    verify_chain(&segments)?;
    let prefix_crc = crc_reader_prefix(&mut active, write_offset)?;
    let stamp = stamp_from_meta(&active.metadata().map_err(io_err)?);
    Ok(DiskScan {
        segments,
        prefix_crc,
        active,
        scratch,
        stamp,
    })
}

fn finish_open_disk(
    lock: File,
    log_dir: PathBuf,
    files: Vec<(u64, PathBuf)>,
    max_segment_bytes: u64,
    writable: bool,
) -> Result<(Handle, File), LogError> {
    let scanned = scan_disk_segments(files, writable)?;
    Ok((
        Handle {
            io: Mutex::new(IoState {
                storage: Storage::Disk {
                    log_dir,
                    active: scanned.active,
                    writable,
                },
                scratch: scanned.scratch,
            }),
            durability: Durability::Full,
            max_segment_bytes,
            segments: scanned.segments,
            prefix_crc: scanned.prefix_crc,
            stamp: scanned.stamp,
            generation: 0,
            poisoned: false,
            writable,
        },
        lock,
    ))
}

fn scan_memory_store(
    store: &Arc<Mutex<MemStore>>,
) -> Result<(Vec<SegmentMeta>, u32, Vec<u8>), LogError> {
    let mem = lock_mem(store)?;
    let mut scratch = Vec::new();
    let mut segments = Vec::new();
    for bytes in &mem.closed {
        let scanned = scan_memory_bytes(bytes, &mut scratch)?;
        if scanned.entries.is_empty() {
            return Err(LogError::CorruptBody);
        }
        segments.push(SegmentMeta::from_scan(scanned));
    }
    let scanned = scan_memory_bytes(&mem.active, &mut scratch)?;
    let write_offset = scanned.write_offset;
    let prefix_crc = crc_bytes_prefix(&mem.active, write_offset)?;
    segments.push(SegmentMeta::from_scan(scanned));
    verify_chain(&segments)?;
    Ok((segments, prefix_crc, scratch))
}

fn open_memory_handle(
    store: Arc<Mutex<MemStore>>,
    max_segment_bytes: u64,
    writable: bool,
) -> Result<Handle, LogError> {
    let (segments, prefix_crc, scratch) = scan_memory_store(&store)?;
    let stamp = stamp_of(&Storage::Memory {
        store: Arc::clone(&store),
    })?;
    let generation = memory_generation(&store)?;
    Ok(Handle {
        io: Mutex::new(IoState {
            storage: Storage::Memory { store },
            scratch,
        }),
        durability: Durability::Full,
        max_segment_bytes,
        segments,
        prefix_crc,
        stamp,
        generation,
        poisoned: false,
        writable,
    })
}

fn repair_memory_store(store: &Arc<Mutex<MemStore>>) -> Result<RepairReport, LogError> {
    let mut mem = lock_mem(store)?;
    let mut scratch = Vec::new();
    let mut segments = Vec::new();
    for bytes in &mem.closed {
        let scanned = scan_memory_bytes(bytes, &mut scratch)?;
        if scanned.entries.is_empty() {
            return Err(LogError::CorruptBody);
        }
        segments.push(SegmentMeta::from_scan(scanned));
    }
    let file_len = mem.active.len() as u64;
    let mut cursor = Cursor::new(mem.active.clone());
    let scanned = scan_rw(&mut cursor, &mut scratch, true)?;
    let discarded = file_len.saturating_sub(scanned.write_offset);
    let valid_bytes = scanned.write_offset;
    if discarded > 0 {
        let n = usize::try_from(valid_bytes).map_err(|_| LogError::CorruptBody)?;
        mem.active.truncate(n);
    }
    segments.push(SegmentMeta::from_scan(scanned));
    verify_chain(&segments)?;
    let last_seq = match segments.last() {
        Some(seg) => seg.last_seq(),
        None => 0,
    };
    if let Some(bytes) = &mem.snapshot {
        match decode_snapshot_bytes(bytes) {
            Ok(snap) if snap.through_seq <= last_seq => {}
            _ => mem.snapshot = None,
        }
    }
    let events_kept = segments.iter().map(|seg| seg.events_kept).sum();
    Ok(RepairReport {
        valid_bytes,
        discarded_bytes: discarded,
        events_kept,
    })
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
        let store = Arc::new(Mutex::new(MemStore {
            closed: Vec::new(),
            active: encode_header(1).to_vec(),
            snapshot: None,
            generation: 0,
        }));
        Ok(Self {
            handle: open_memory_handle(store, max_segment_bytes, true)?,
            lock_file: None,
        })
    }

    fn open_dir(dir: &Path, create: bool, max_segment_bytes: u64) -> Result<Self, LogError> {
        let lock = open_lock_file(dir, true)?;
        lock.lock().map_err(io_err)?;
        let opened = (|| {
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
            finish_open_disk(lock, log_dir, files, max_segment_bytes, true)
        })();
        match opened {
            Ok((mut handle, mut lock_file)) => {
                handle.generation = read_generation(&mut lock_file)?;
                let _ = lock_file.unlock();
                Ok(Self {
                    handle,
                    lock_file: Some(lock_file),
                })
            }
            Err(err) => Err(err),
        }
    }
}

fn repair_dir_locked(dir: &Path) -> Result<RepairReport, LogError> {
    let log_dir = log_dir(dir);
    let files = discover_segments(&log_dir)?;
    let Some(((active_seq, active_path), closed_files)) = files.split_last() else {
        return Err(LogError::NotFound);
    };
    let mut scratch = Vec::new();
    let mut segments = scan_closed(closed_files, &mut scratch, true)?;
    let mut active = open_active(active_path, true)?;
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
    Ok(RepairReport {
        valid_bytes,
        discarded_bytes: discarded,
        events_kept,
    })
}

impl EventLog {
    pub fn repair(dir: &Path) -> Result<RepairReport, LogError> {
        if !dir.exists() {
            return Err(LogError::NotFound);
        }
        let log_dir = log_dir(dir);
        if !log_dir.is_dir() {
            return Err(LogError::NotFound);
        }
        let lock = open_lock_file(dir, true)?;
        let mut lock = lock;
        let report = {
            let _guard = lock_exclusive(&lock)?;
            repair_dir_locked(dir)?
        };
        let next = read_generation(&mut lock)?.saturating_add(1);
        write_generation(&mut lock, next)?;
        Ok(report)
    }

    pub fn repair_in_place(&mut self) -> Result<RepairReport, LogError> {
        self.handle.check_poisoned()?;
        let io = lock_io(&self.handle.io)?;
        match &io.storage {
            Storage::Memory { store } => {
                let store = Arc::clone(store);
                drop(io);
                let report = repair_memory_store(&store)?;
                bump_memory_generation(&store)?;
                self.rescan_locked()?;
                Ok(report)
            }
            Storage::Disk { log_dir, .. } => {
                let dir = store_dir(log_dir)?.to_path_buf();
                drop(io);
                let _guard = lock_owned(&self.lock_file, true)?;
                let report = repair_dir_locked(&dir)?;
                if let Some(file) = &mut self.lock_file {
                    let next = read_generation(file)?.saturating_add(1);
                    write_generation(file, next)?;
                }
                self.rescan_locked()?;
                Ok(report)
            }
        }
    }

    pub fn reader(&self) -> Result<EventLogReader, LogError> {
        let io = lock_io(&self.handle.io)?;
        match &io.storage {
            Storage::Memory { store } => {
                let store = Arc::clone(store);
                drop(io);
                Ok(EventLogReader {
                    handle: open_memory_handle(store, self.handle.max_segment_bytes, false)?,
                    lock_file: None,
                })
            }
            Storage::Disk { log_dir, .. } => {
                let dir = store_dir(log_dir)?.to_path_buf();
                drop(io);
                EventLogReader::open_dir(dir)
            }
        }
    }

    pub fn set_max_segment_bytes(&mut self, max_segment_bytes: u64) {
        self.handle.max_segment_bytes = max_segment_bytes;
    }

    pub fn set_durability(&mut self, durability: Durability) {
        self.handle.durability = durability;
    }

    pub fn durability(&self) -> Durability {
        self.handle.durability
    }

    pub fn refresh(&mut self) -> Result<bool, LogError> {
        self.handle.check_poisoned()?;
        let _guard = lock_owned(&self.lock_file, true)?;
        let generation = self.handle.current_generation(&mut self.lock_file)?;
        self.handle.refresh_locked(generation)
    }

    pub fn sync(&mut self) -> Result<(), LogError> {
        self.handle.check_poisoned()?;
        let _guard = lock_owned(&self.lock_file, true)?;
        let generation = self.handle.current_generation(&mut self.lock_file)?;
        self.handle.refresh_locked(generation)?;
        let mut io = lock_io(&self.handle.io)?;
        sync_storage(&mut io.storage, &self.handle.segments)
    }

    pub fn last_seq(&self) -> u64 {
        self.handle.last_seq()
    }

    pub fn last_timestamp(&self) -> Option<i64> {
        self.handle.last_timestamp()
    }

    pub fn append(&mut self, timestamp: i64, payload: &[u8]) -> Result<EventRecord, LogError> {
        let mut recs = self.append_batch(&[(timestamp, payload)])?;
        recs.pop().ok_or(LogError::EmptyBatch)
    }

    pub fn append_batch(&mut self, inputs: &[(i64, &[u8])]) -> Result<Vec<EventRecord>, LogError> {
        self.handle.check_poisoned()?;
        if inputs.is_empty() {
            return Err(LogError::EmptyBatch);
        }
        let _guard = lock_owned(&self.lock_file, true)?;
        let generation = self.handle.current_generation(&mut self.lock_file)?;
        self.handle.refresh_locked(generation)?;
        self.handle.check_clock(inputs)?;
        let start = self.handle.batch_start_seq(inputs.len())?;
        let frame = encode_inputs(start, inputs).map_err(LogError::from)?;
        write_frame(&mut self.handle, &frame)?;
        let events = records_from(start, inputs);
        commit_events(&mut self.handle, &events, &frame);
        self.bump_generation()?;
        Ok(events)
    }

    fn bump_generation(&mut self) -> Result<(), LogError> {
        match &mut self.lock_file {
            Some(file) => {
                let next = read_generation(file)?.saturating_add(1);
                write_generation(file, next)?;
                self.handle.generation = next;
                Ok(())
            }
            None => {
                let io = lock_io(&self.handle.io)?;
                match &io.storage {
                    Storage::Memory { store } => {
                        let store = Arc::clone(store);
                        drop(io);
                        self.handle.generation = bump_memory_generation(&store)?;
                        Ok(())
                    }
                    Storage::Disk { .. } => Ok(()),
                }
            }
        }
    }

    pub fn read_after(&self, after_seq: u64, limit: usize) -> Result<Vec<EventRecord>, LogError> {
        let _guard = acquire_lock(&self.lock_file, false)?;
        self.handle.read_after(after_seq, limit)
    }

    pub fn iter_all(&self) -> Result<Vec<EventRecord>, LogError> {
        let _guard = acquire_lock(&self.lock_file, false)?;
        self.handle.iter_all()
    }

    pub fn write_snapshot(&mut self, through_seq: EventId, payload: &[u8]) -> Result<(), LogError> {
        self.handle.check_poisoned()?;
        let _guard = lock_owned(&self.lock_file, true)?;
        let generation = self.handle.current_generation(&mut self.lock_file)?;
        self.handle.refresh_locked(generation)?;
        validate_through(through_seq.0, self.handle.last_seq())?;
        if payload.len() > MAX_SNAPSHOT_LEN {
            return Err(LogError::CorruptSnapshot);
        }
        {
            let mut io = lock_io(&self.handle.io)?;
            sync_storage(&mut io.storage, &self.handle.segments)?;
        }
        let bytes = encode_snapshot(through_seq.0, payload)?;
        let mut io = lock_io(&self.handle.io)?;
        publish_snapshot(&mut io.storage, &bytes)
    }

    pub fn load_snapshot(&self) -> Result<Option<Snapshot>, LogError> {
        let _guard = acquire_lock(&self.lock_file, false)?;
        self.handle.load_snapshot()
    }

    fn rescan_locked(&mut self) -> Result<(), LogError> {
        let io = lock_io(&self.handle.io)?;
        match &io.storage {
            Storage::Memory { store } => {
                let store = Arc::clone(store);
                drop(io);
                let (segments, prefix_crc, scratch) = scan_memory_store(&store)?;
                self.handle.segments = segments;
                self.handle.prefix_crc = prefix_crc;
                self.handle.stamp = stamp_of(&Storage::Memory {
                    store: Arc::clone(&store),
                })?;
                self.handle.generation = memory_generation(&store)?;
                let mut io = lock_io(&self.handle.io)?;
                io.scratch = scratch;
                Ok(())
            }
            Storage::Disk {
                log_dir, writable, ..
            } => {
                let log_dir = log_dir.clone();
                let writable = *writable;
                drop(io);
                let files = discover_segments(&log_dir)?;
                let scanned = scan_disk_segments(files, writable)?;
                self.handle.segments = scanned.segments;
                self.handle.prefix_crc = scanned.prefix_crc;
                self.handle.stamp = scanned.stamp;
                if let Some(file) = &mut self.lock_file {
                    self.handle.generation = read_generation(file)?;
                }
                let mut io = lock_io(&self.handle.io)?;
                io.scratch = scanned.scratch;
                if let Storage::Disk {
                    active: current, ..
                } = &mut io.storage
                {
                    *current = scanned.active;
                }
                Ok(())
            }
        }
    }
}

fn write_frame(handle: &mut Handle, frame: &[u8]) -> Result<(), LogError> {
    let durability = handle.durability;
    let max_segment_bytes = handle.max_segment_bytes;
    let active = handle.segments.last().ok_or(LogError::CorruptBody)?;
    let rotate = needs_rotate(
        active.write_offset,
        frame.len() as u64,
        max_segment_bytes,
        active.next_seq,
    );
    let next_seq = active.next_seq;
    let current_offset = active.write_offset;
    let mut io = lock_io(&handle.io)?;
    truncate_active(&mut io.storage, current_offset)?;
    if rotate {
        let next = next_seq.ok_or(LogError::SeqGap)?;
        if durability == Durability::Full {
            sync_storage(&mut io.storage, &handle.segments)?;
        }
        rotate_storage(&mut io.storage, next)?;
        handle.segments.push(empty_meta(next));
        handle.prefix_crc = crc32c(&encode_header(next));
        handle.stamp = stamp_of(&io.storage)?;
    }
    let offset = handle
        .segments
        .last()
        .map(|seg| seg.write_offset)
        .ok_or(LogError::CorruptBody)?;
    match write_and_sync(&mut io.storage, offset, frame, durability) {
        Ok(()) => Ok(()),
        Err(err) => {
            if truncate_active(&mut io.storage, offset).is_err() {
                handle.poisoned = true;
            }
            Err(err)
        }
    }
}

fn commit_events(handle: &mut Handle, events: &[EventRecord], frame: &[u8]) {
    let byte_len = frame.len() as u64;
    let Some(active) = handle.segments.last_mut() else {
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
    handle.prefix_crc = crc_extend(handle.prefix_crc, frame);
    if let Ok(io) = lock_io(&handle.io)
        && let Ok(stamp) = stamp_of(&io.storage)
    {
        handle.stamp = stamp;
    }
}

impl Handle {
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
}

impl EventLogReader {
    pub fn open_dir(dir: impl AsRef<Path>) -> Result<Self, LogError> {
        let dir = dir.as_ref();
        if !dir.exists() {
            return Err(LogError::NotFound);
        }
        if !has_segments(dir)? {
            return Err(LogError::NotFound);
        }
        let lock = open_lock_file(dir, false)?;
        lock.lock_shared().map_err(io_err)?;
        let log_dir = log_dir(dir);
        let files = discover_segments(&log_dir)?;
        if files.is_empty() {
            return Err(LogError::NotFound);
        }
        let (mut handle, mut lock_file) =
            finish_open_disk(lock, log_dir, files, DEFAULT_MAX_SEGMENT_BYTES, false)?;
        handle.generation = read_generation(&mut lock_file)?;
        let _ = lock_file.unlock();
        Ok(Self {
            handle,
            lock_file: Some(lock_file),
        })
    }

    pub fn refresh(&mut self) -> Result<bool, LogError> {
        let _guard = lock_owned(&self.lock_file, false)?;
        let generation = self.handle.current_generation(&mut self.lock_file)?;
        self.handle.refresh_locked(generation)
    }

    pub fn last_seq(&self) -> u64 {
        self.handle.last_seq()
    }

    pub fn last_timestamp(&self) -> Option<i64> {
        self.handle.last_timestamp()
    }

    pub fn read_after(&self, after_seq: u64, limit: usize) -> Result<Vec<EventRecord>, LogError> {
        let _guard = acquire_lock(&self.lock_file, false)?;
        self.handle.read_after(after_seq, limit)
    }

    pub fn iter_all(&self) -> Result<Vec<EventRecord>, LogError> {
        let _guard = acquire_lock(&self.lock_file, false)?;
        self.handle.iter_all()
    }

    pub fn load_snapshot(&self) -> Result<Option<Snapshot>, LogError> {
        let _guard = acquire_lock(&self.lock_file, false)?;
        self.handle.load_snapshot()
    }
}

#[cfg(test)]
mod tests {
    use super::{EventLog, MemStore};
    use crate::error::LogError;
    use std::sync::{Arc, Mutex};

    fn memory_store(log: &EventLog) -> Arc<Mutex<MemStore>> {
        let io = log.handle.io.lock().unwrap_or_else(|e| panic!("{e:?}"));
        match &io.storage {
            super::Storage::Memory { store } => Arc::clone(store),
            super::Storage::Disk { .. } => panic!("disk"),
        }
    }

    #[test]
    fn memory_refresh_and_reopen_required() {
        let mut log = EventLog::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
        log.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
        let mut reader = log.reader().unwrap_or_else(|e| panic!("{e:?}"));
        log.append(2, b"b").unwrap_or_else(|e| panic!("{e:?}"));
        assert!(reader.refresh().unwrap_or_else(|e| panic!("{e:?}")));
        assert_eq!(reader.last_seq(), 2);
        let store = memory_store(&log);
        {
            let mut mem = store.lock().unwrap_or_else(|e| panic!("{e:?}"));
            mem.active.truncate(32);
        }
        let err = reader.refresh();
        assert!(matches!(err, Err(LogError::ReopenRequired)));
        let err = log.refresh();
        assert!(matches!(err, Err(LogError::ReopenRequired)));
    }

    #[test]
    fn disk_two_writers_refresh_sees_appends() {
        let dir = std::env::temp_dir().join(format!(
            "flygraph-refresh-{}",
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap_or_else(|e| panic!("{e:?}"))
                .as_nanos()
        ));
        std::fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        let mut a = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        let mut b = EventLog::open(&dir).unwrap_or_else(|e| panic!("{e:?}"));
        a.append(1, b"a").unwrap_or_else(|e| panic!("{e:?}"));
        b.refresh().unwrap_or_else(|e| panic!("{e:?}"));
        assert_eq!(b.last_seq(), 1);
        assert_eq!(b.last_timestamp(), Some(1));
        b.append(2, b"b").unwrap_or_else(|e| panic!("{e:?}"));
        a.refresh().unwrap_or_else(|e| panic!("{e:?}"));
        assert_eq!(a.last_seq(), 2);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn memory_shrink_and_regrow_writer_reopen() {
        let mut log = EventLog::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
        log.append(1, b"aaaa").unwrap_or_else(|e| panic!("{e:?}"));
        log.append(2, b"bbbb").unwrap_or_else(|e| panic!("{e:?}"));
        let cached = {
            let store = memory_store(&log);
            let mem = store.lock().unwrap_or_else(|e| panic!("{e:?}"));
            mem.active.len()
        };
        {
            let store = memory_store(&log);
            let mut mem = store.lock().unwrap_or_else(|e| panic!("{e:?}"));
            mem.active.truncate(32);
            mem.active.extend_from_slice(&vec![7u8; cached]);
            mem.generation = mem.generation.saturating_add(1);
        }
        let err = log.refresh();
        assert!(matches!(err, Err(LogError::ReopenRequired)));
    }

    #[test]
    fn memory_same_length_regrow_caught_in_loop() {
        for _ in 0..50 {
            let mut writer = EventLog::open_in_memory().unwrap_or_else(|e| panic!("{e:?}"));
            writer
                .append(1, b"AAAA")
                .unwrap_or_else(|e| panic!("{e:?}"));
            let mut reader = writer.reader().unwrap_or_else(|e| panic!("{e:?}"));
            let cached = {
                let store = memory_store(&writer);
                let mem = store.lock().unwrap_or_else(|e| panic!("{e:?}"));
                mem.active.len()
            };
            {
                let store = memory_store(&writer);
                let mut mem = store.lock().unwrap_or_else(|e| panic!("{e:?}"));
                mem.active.truncate(32);
                let frame_len = cached.saturating_sub(32);
                mem.active.extend_from_slice(&vec![9u8; frame_len]);
                mem.generation = mem.generation.saturating_add(1);
            }
            let reader_err = reader.refresh();
            assert!(matches!(
                reader_err,
                Err(LogError::CorruptBody) | Err(LogError::ReopenRequired)
            ));
            let writer_err = writer.refresh();
            assert!(matches!(writer_err, Err(LogError::ReopenRequired)));
        }
    }
}
