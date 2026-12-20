use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::Path;

use crate::codec::{FrameEvent, FrameRead, decode_header, encode_frame, encode_header, read_frame};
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

fn io_err(err: std::io::Error) -> LogError {
    LogError::Io(err.to_string())
}

struct DiskFiles {
    file: File,
    _lock: File,
}

pub struct EventLog {
    disk: Option<DiskFiles>,
    durability: Durability,
    first_seq: u64,
    events: Vec<EventRecord>,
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
        Ok(Self {
            disk: None,
            durability: Durability::Full,
            first_seq: 1,
            events: Vec::new(),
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

    fn open_dir(dir: &Path, create: bool) -> Result<Self, LogError> {
        let log_path = dir.join("log.fglog");
        if !log_path.exists() && !create {
            return Err(LogError::NotFound);
        }
        let lock_path = dir.join("LOCK");
        let lock = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(&lock_path)
            .map_err(io_err)?;
        lock.lock().map_err(io_err)?;
        if !log_path.exists() {
            Self::create_header(dir, &log_path)?;
        }
        let mut file = OpenOptions::new()
            .read(true)
            .write(true)
            .open(&log_path)
            .map_err(io_err)?;
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes).map_err(io_err)?;
        let (first_seq, events, _) = scan_log(&bytes, false)?;
        Ok(Self {
            disk: Some(DiskFiles { file, _lock: lock }),
            durability: Durability::Full,
            first_seq,
            events,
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
        let lock_path = dir.join("LOCK");
        let lock = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(&lock_path)
            .map_err(io_err)?;
        lock.lock().map_err(io_err)?;
        let mut file = OpenOptions::new()
            .read(true)
            .write(true)
            .open(&log_path)
            .map_err(io_err)?;
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes).map_err(io_err)?;
        let (_, events, valid_len) = scan_log(&bytes, true)?;
        let discarded = bytes.len().saturating_sub(valid_len);
        if discarded > 0 {
            file.set_len(valid_len as u64).map_err(io_err)?;
            file.sync_data().map_err(io_err)?;
        }
        drop(lock);
        Ok(RepairReport {
            valid_bytes: valid_len as u64,
            discarded_bytes: discarded as u64,
            events_kept: events.len(),
        })
    }

    pub fn set_durability(&mut self, durability: Durability) {
        self.durability = durability;
    }

    pub fn durability(&self) -> Durability {
        self.durability
    }

    pub fn sync(&mut self) -> Result<(), LogError> {
        match &mut self.disk {
            Some(disk) => disk.file.sync_data().map_err(io_err),
            None => Ok(()),
        }
    }

    pub fn last_seq(&self) -> u64 {
        self.events
            .last()
            .map(|e| e.id.0)
            .unwrap_or(self.first_seq.saturating_sub(1))
    }

    pub fn last_timestamp(&self) -> Option<i64> {
        self.events.last().map(|e| e.timestamp)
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
            .map(|e| FrameEvent {
                seq: e.id.0,
                timestamp: e.timestamp,
                payload: e.payload.clone(),
            })
            .collect();
        let frame = encode_frame(&frame_events)?;
        self.write_frame(&frame)?;
        if self.durability == Durability::Full {
            self.sync()?;
        }
        self.events.extend(events.iter().cloned());
        Ok(events)
    }

    pub fn read_after(&self, after_seq: u64, limit: usize) -> Result<Vec<EventRecord>, LogError> {
        Ok(self
            .events
            .iter()
            .filter(|e| e.id.0 > after_seq)
            .take(limit)
            .cloned()
            .collect())
    }

    pub fn iter_all(&self) -> Result<Vec<EventRecord>, LogError> {
        Ok(self.events.clone())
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

    fn next_seq(&self) -> Option<u64> {
        match self.events.last() {
            Some(e) => e.id.0.checked_add(1),
            None => Some(self.first_seq),
        }
    }

    fn assign_events(&self, inputs: &[(i64, &[u8])]) -> Result<Vec<EventRecord>, LogError> {
        let Some(mut next) = self.next_seq() else {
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
        match &mut self.disk {
            Some(disk) => {
                disk.file.seek(SeekFrom::End(0)).map_err(io_err)?;
                disk.file.write_all(frame).map_err(io_err)?;
                Ok(())
            }
            None => Ok(()),
        }
    }
}

fn scan_log(bytes: &[u8], repair: bool) -> Result<(u64, Vec<EventRecord>, usize), LogError> {
    let (header, mut off) = decode_header(bytes)?;
    if header.first_seq == 0 {
        return Err(LogError::CorruptHeader);
    }
    let mut expected = Some(header.first_seq);
    let mut last_ts = None;
    let mut events = Vec::new();
    loop {
        match read_frame(bytes, off, expected, last_ts) {
            FrameRead::Eof => return Ok((header.first_seq, events, off)),
            FrameRead::Torn => {
                if repair {
                    return Ok((header.first_seq, events, off));
                }
                return Err(LogError::CorruptBody);
            }
            FrameRead::Bad(err) => return Err(err.into()),
            FrameRead::Got {
                events: batch,
                next,
            } => {
                for e in &batch {
                    last_ts = Some(e.timestamp);
                    events.push(EventRecord {
                        id: EventId(e.seq),
                        timestamp: e.timestamp,
                        payload: e.payload.clone(),
                    });
                }
                expected = batch.last().and_then(|e| e.seq.checked_add(1));
                off = next;
            }
        }
    }
}
