use std::fs::{self, File, OpenOptions};
use std::io::{BufReader, Cursor, Read, Seek, SeekFrom, Write};
use std::path::Path;
use std::sync::Mutex;

use crate::codec::{
    FrameEvent, HEADER_LEN, StreamFrame, decode_exact_frame, decode_header, encode_frame,
    encode_header, fill, read_frame_from,
};
use crate::error::{LogError, RepairReport};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EventId(pub u64);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EventRecord {
    pub id: EventId,
    pub timestamp: i64,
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

enum Backend {
    Disk(File),
    Memory(Cursor<Vec<u8>>),
}

struct IoState {
    backend: Backend,
    scratch: Vec<u8>,
}

struct ScanOut {
    first_seq: u64,
    entries: Vec<FrameEntry>,
    next_seq: Option<u64>,
    last_ts: Option<i64>,
    write_offset: u64,
    events_kept: usize,
}

pub struct EventLog {
    io: Mutex<IoState>,
    _lock: Option<File>,
    durability: Durability,
    first_seq: u64,
    entries: Vec<FrameEntry>,
    next_seq: Option<u64>,
    last_ts: Option<i64>,
    write_offset: u64,
}

fn io_err(err: std::io::Error) -> LogError {
    LogError::Io(err.to_string())
}

fn lock_io(io: &Mutex<IoState>) -> Result<std::sync::MutexGuard<'_, IoState>, LogError> {
    io.lock()
        .map_err(|_| LogError::Io(String::from("poisoned lock")))
}

impl Read for Backend {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        match self {
            Self::Disk(file) => file.read(buf),
            Self::Memory(cursor) => cursor.read(buf),
        }
    }
}

impl Seek for Backend {
    fn seek(&mut self, pos: SeekFrom) -> std::io::Result<u64> {
        match self {
            Self::Disk(file) => file.seek(pos),
            Self::Memory(cursor) => cursor.seek(pos),
        }
    }
}

impl Write for Backend {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        match self {
            Self::Disk(file) => file.write(buf),
            Self::Memory(cursor) => cursor.write(buf),
        }
    }

    fn flush(&mut self) -> std::io::Result<()> {
        match self {
            Self::Disk(file) => file.flush(),
            Self::Memory(cursor) => cursor.flush(),
        }
    }
}

impl Backend {
    fn sync_data(&mut self) -> Result<(), LogError> {
        match self {
            Self::Disk(file) => file.sync_data().map_err(io_err),
            Self::Memory(_) => Ok(()),
        }
    }

    fn set_len(&mut self, len: u64) -> Result<(), LogError> {
        match self {
            Self::Disk(file) => file.set_len(len).map_err(io_err),
            Self::Memory(cursor) => {
                let n = usize::try_from(len).map_err(|_| LogError::CorruptBody)?;
                cursor.get_mut().truncate(n);
                Ok(())
            }
        }
    }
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

fn seek_ts(entries: &[FrameEntry], start: usize) -> Option<i64> {
    if start == 0 {
        None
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

fn scan_backend(
    backend: &mut Backend,
    scratch: &mut Vec<u8>,
    repair: bool,
) -> Result<ScanOut, LogError> {
    backend.seek(SeekFrom::Start(0)).map_err(io_err)?;
    let mut reader = BufReader::new(&mut *backend);
    let mut hdr = [0u8; HEADER_LEN];
    let n = fill(&mut reader, &mut hdr).map_err(io_err)?;
    if n < HEADER_LEN {
        return Err(LogError::CorruptHeader);
    }
    let (header, _) = decode_header(&hdr).map_err(LogError::from)?;
    let mut expected = Some(header.first_seq);
    let mut last_ts = None;
    let mut entries = Vec::new();
    let mut events_kept = 0usize;
    let mut offset = HEADER_LEN as u64;
    loop {
        match read_frame_from(&mut reader, scratch, expected, last_ts).map_err(io_err)? {
            StreamFrame::Eof => break,
            StreamFrame::Torn => {
                if repair {
                    break;
                }
                return Err(LogError::CorruptBody);
            }
            StreamFrame::Bad(err) => return Err(err.into()),
            StreamFrame::Got { events, byte_len } => {
                entries.push(mk_entry(&events, offset, byte_len as u64));
                last_ts = events.last().map(|event| event.timestamp).or(last_ts);
                expected = events.last().and_then(|event| event.seq.checked_add(1));
                events_kept = events_kept.saturating_add(events.len());
                offset = offset.saturating_add(byte_len as u64);
            }
        }
    }
    drop(reader);
    backend.seek(SeekFrom::Start(offset)).map_err(io_err)?;
    Ok(ScanOut {
        first_seq: header.first_seq,
        entries,
        next_seq: expected,
        last_ts,
        write_offset: offset,
        events_kept,
    })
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

impl EventLog {
    pub fn open(dir: impl AsRef<Path>) -> Result<Self, LogError> {
        let dir = dir.as_ref();
        fs::create_dir_all(dir).map_err(io_err)?;
        Self::open_dir(dir, true)
    }

    pub fn open_existing(dir: impl AsRef<Path>) -> Result<Self, LogError> {
        let dir = dir.as_ref();
        if !dir.exists() {
            return Err(LogError::NotFound);
        }
        Self::open_dir(dir, false)
    }

    pub fn open_in_memory() -> Result<Self, LogError> {
        let mut cursor = Cursor::new(encode_header(1).to_vec());
        cursor.seek(SeekFrom::End(0)).map_err(io_err)?;
        Ok(Self {
            io: Mutex::new(IoState {
                backend: Backend::Memory(cursor),
                scratch: Vec::new(),
            }),
            _lock: None,
            durability: Durability::Full,
            first_seq: 1,
            entries: Vec::new(),
            next_seq: Some(1),
            last_ts: None,
            write_offset: HEADER_LEN as u64,
        })
    }

    fn create_header(dir: &Path, log_path: &Path) -> Result<(), LogError> {
        let tmp = dir.join("log.fglog.tmp");
        let result = (|| {
            let mut file = OpenOptions::new()
                .read(true)
                .write(true)
                .create(true)
                .truncate(true)
                .open(&tmp)
                .map_err(io_err)?;
            file.write_all(&encode_header(1)).map_err(io_err)?;
            file.sync_data().map_err(io_err)?;
            fs::rename(&tmp, log_path).map_err(io_err)?;
            File::open(dir).and_then(|d| d.sync_all()).map_err(io_err)?;
            Ok(())
        })();
        if result.is_err() {
            let _ = fs::remove_file(&tmp);
        }
        result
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

    fn open_dir(dir: &Path, create: bool) -> Result<Self, LogError> {
        let log_path = dir.join("log.fglog");
        if !log_path.exists() && !create {
            return Err(LogError::NotFound);
        }
        let lock = Self::lock_dir(dir)?;
        if !log_path.exists() {
            Self::create_header(dir, &log_path)?;
        }
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .open(&log_path)
            .map_err(io_err)?;
        let mut io = IoState {
            backend: Backend::Disk(file),
            scratch: Vec::new(),
        };
        let scanned = scan_backend(&mut io.backend, &mut io.scratch, false)?;
        Ok(Self {
            io: Mutex::new(io),
            _lock: Some(lock),
            durability: Durability::Full,
            first_seq: scanned.first_seq,
            entries: scanned.entries,
            next_seq: scanned.next_seq,
            last_ts: scanned.last_ts,
            write_offset: scanned.write_offset,
        })
    }

    pub fn repair(dir: &Path) -> Result<RepairReport, LogError> {
        if !dir.exists() {
            return Err(LogError::NotFound);
        }
        let log_path = dir.join("log.fglog");
        if !log_path.exists() {
            return Err(LogError::NotFound);
        }
        let lock = Self::lock_dir(dir)?;
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .open(&log_path)
            .map_err(io_err)?;
        let mut backend = Backend::Disk(file);
        let file_len = backend.seek(SeekFrom::End(0)).map_err(io_err)?;
        let mut scratch = Vec::new();
        let scanned = scan_backend(&mut backend, &mut scratch, true)?;
        let discarded = file_len.saturating_sub(scanned.write_offset);
        if discarded > 0 {
            backend.set_len(scanned.write_offset)?;
            backend.sync_data()?;
        }
        drop(lock);
        Ok(RepairReport {
            valid_bytes: scanned.write_offset,
            discarded_bytes: discarded,
            events_kept: scanned.events_kept,
        })
    }

    pub fn set_durability(&mut self, durability: Durability) {
        self.durability = durability;
    }

    pub fn durability(&self) -> Durability {
        self.durability
    }

    pub fn sync(&mut self) -> Result<(), LogError> {
        let mut io = lock_io(&self.io)?;
        io.backend.sync_data()
    }

    pub fn last_seq(&self) -> u64 {
        match self.next_seq {
            Some(next) => next.saturating_sub(1),
            None => u64::MAX,
        }
    }

    pub fn last_timestamp(&self) -> Option<i64> {
        self.last_ts
    }

    pub fn append(&mut self, timestamp: i64, payload: &[u8]) -> Result<EventRecord, LogError> {
        let mut recs = self.append_batch(&[(timestamp, payload)])?;
        recs.pop().ok_or(LogError::EmptyBatch)
    }

    pub fn append_batch(&mut self, inputs: &[(i64, &[u8])]) -> Result<Vec<EventRecord>, LogError> {
        if inputs.is_empty() {
            return Err(LogError::EmptyBatch);
        }
        self.check_clock(inputs)?;
        let events = self.assign_events(inputs)?;
        let frame_events: Vec<FrameEvent> = events
            .iter()
            .map(|event| FrameEvent {
                seq: event.id.0,
                timestamp: event.timestamp,
                payload: event.payload.clone(),
            })
            .collect();
        let frame = encode_frame(&frame_events)?;
        self.write_frame(&frame)?;
        if self.durability == Durability::Full {
            self.sync()?;
        }
        self.commit_frame(&frame_events, frame.len() as u64);
        Ok(events)
    }

    pub fn read_after(&self, after_seq: u64, limit: usize) -> Result<Vec<EventRecord>, LogError> {
        if limit == 0 {
            return Ok(Vec::new());
        }
        self.decode_from(find_start(&self.entries, after_seq), Some(after_seq), limit)
    }

    pub fn iter_all(&self) -> Result<Vec<EventRecord>, LogError> {
        self.decode_from(0, None, usize::MAX)
    }

    fn decode_from(
        &self,
        start: usize,
        after: Option<u64>,
        limit: usize,
    ) -> Result<Vec<EventRecord>, LogError> {
        let mut expected = seek_seq(self.first_seq, &self.entries, start);
        let mut last_ts = seek_ts(&self.entries, start);
        let mut io = lock_io(&self.io)?;
        let mut out = Vec::new();
        for entry in self.entries.iter().skip(start) {
            io.backend
                .seek(SeekFrom::Start(entry.offset))
                .map_err(io_err)?;
            let byte_len = usize::try_from(entry.byte_len).map_err(|_| LogError::CorruptBody)?;
            if expected != Some(entry.first_seq) {
                return Err(LogError::SeqGap);
            }
            let IoState { backend, scratch } = &mut *io;
            scratch.clear();
            scratch.resize(byte_len, 0);
            let n = fill(backend, scratch).map_err(io_err)?;
            if n != byte_len {
                return Err(LogError::CorruptBody);
            }
            let batch = decode_exact_frame(scratch, expected, last_ts).map_err(LogError::from)?;
            expected = batch.last().and_then(|event| event.seq.checked_add(1));
            last_ts = batch.last().map(|event| event.timestamp).or(last_ts);
            if take_after(&mut out, batch, after, limit) {
                return Ok(out);
            }
        }
        Ok(out)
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

    fn assign_events(&self, inputs: &[(i64, &[u8])]) -> Result<Vec<EventRecord>, LogError> {
        let Some(mut next) = self.next_seq else {
            return Err(LogError::SeqGap);
        };
        let mut out = Vec::with_capacity(inputs.len());
        for (i, &(timestamp, payload)) in inputs.iter().enumerate() {
            out.push(EventRecord {
                id: EventId(next),
                timestamp,
                payload: payload.to_vec(),
            });
            if i + 1 < inputs.len() {
                next = next.checked_add(1).ok_or(LogError::SeqGap)?;
            }
        }
        Ok(out)
    }

    fn write_frame(&mut self, frame: &[u8]) -> Result<(), LogError> {
        let mut io = lock_io(&self.io)?;
        io.backend
            .seek(SeekFrom::Start(self.write_offset))
            .map_err(io_err)?;
        io.backend.write_all(frame).map_err(io_err)?;
        Ok(())
    }

    fn commit_frame(&mut self, events: &[FrameEvent], byte_len: u64) {
        self.entries
            .push(mk_entry(events, self.write_offset, byte_len));
        self.next_seq = events.last().and_then(|event| event.seq.checked_add(1));
        self.last_ts = events.last().map(|event| event.timestamp).or(self.last_ts);
        self.write_offset = self.write_offset.saturating_add(byte_len);
    }
}
