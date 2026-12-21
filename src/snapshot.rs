use std::fs::{self, File, OpenOptions};
use std::io::{BufReader, Cursor, ErrorKind, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

use crate::crc32c::{crc32c, crc32c_update};
use crate::error::LogError;
use crate::segments::io_err;

pub const MAX_SNAPSHOT_LEN: usize = 256 * 1024 * 1024;
pub const SNAPSHOT_HEADER_LEN: usize = 32;
pub const SNAPSHOT_TRAILER_LEN: usize = 4;
pub const SNAPSHOT_MAGIC: &[u8; 8] = b"FLYG_SNP";
pub const SNAPSHOT_FILE_NAME: &str = "snapshot.fgsnap";
pub const SNAPSHOT_TMP_NAME: &str = "snapshot.fgsnap.tmp";
const SNAPSHOT_CHUNK: usize = 8192;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodedSnapshot {
    pub through_seq: u64,
    pub payload: Vec<u8>,
}

pub fn snapshot_path(dir: &Path) -> PathBuf {
    dir.join(SNAPSHOT_FILE_NAME)
}

pub fn snapshot_tmp_path(dir: &Path) -> PathBuf {
    dir.join(SNAPSHOT_TMP_NAME)
}

pub fn store_dir(log_dir: &Path) -> Result<&Path, LogError> {
    log_dir
        .parent()
        .ok_or_else(|| LogError::Io(String::from("missing store dir")))
}

fn map_read(err: std::io::Error) -> LogError {
    if err.kind() == ErrorKind::UnexpectedEof {
        LogError::CorruptSnapshot
    } else {
        io_err(err)
    }
}

fn read_u32_at(bs: &[u8], off: usize) -> Option<u32> {
    let slice = bs.get(off..off + 4)?;
    Some(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64_at(bs: &[u8], off: usize) -> Option<u64> {
    let slice = bs.get(off..off + 8)?;
    let mut raw = [0u8; 8];
    raw.copy_from_slice(slice);
    Some(u64::from_le_bytes(raw))
}

fn header_prefix(through_seq: u64, payload_len: u32) -> [u8; 28] {
    let mut pre = [0u8; 28];
    pre[..8].copy_from_slice(SNAPSHOT_MAGIC);
    pre[8..12].copy_from_slice(&1u32.to_le_bytes());
    pre[16..24].copy_from_slice(&through_seq.to_le_bytes());
    pre[24..28].copy_from_slice(&payload_len.to_le_bytes());
    pre
}

pub fn encode_snapshot(through_seq: u64, payload: &[u8]) -> Result<Vec<u8>, LogError> {
    if payload.len() > MAX_SNAPSHOT_LEN {
        return Err(LogError::CorruptSnapshot);
    }
    let payload_len = u32::try_from(payload.len()).map_err(|_| LogError::CorruptSnapshot)?;
    let pre = header_prefix(through_seq, payload_len);
    let mut out = Vec::with_capacity(SNAPSHOT_HEADER_LEN + payload.len() + SNAPSHOT_TRAILER_LEN);
    out.extend_from_slice(&pre);
    out.extend_from_slice(&crc32c(&pre).to_le_bytes());
    out.extend_from_slice(payload);
    let crc = crc32c(&out);
    out.extend_from_slice(&crc.to_le_bytes());
    Ok(out)
}

fn decode_header(hdr: &[u8; SNAPSHOT_HEADER_LEN]) -> Result<(u64, u32), LogError> {
    if &hdr[..8] != SNAPSHOT_MAGIC {
        return Err(LogError::CorruptSnapshot);
    }
    let ver = read_u32_at(hdr, 8).ok_or(LogError::CorruptSnapshot)?;
    if ver != 1 {
        return Err(LogError::CorruptSnapshot);
    }
    let flags = read_u32_at(hdr, 12).ok_or(LogError::CorruptSnapshot)?;
    if flags != 0 {
        return Err(LogError::CorruptSnapshot);
    }
    let through_seq = read_u64_at(hdr, 16).ok_or(LogError::CorruptSnapshot)?;
    let payload_len = read_u32_at(hdr, 24).ok_or(LogError::CorruptSnapshot)?;
    let crc = read_u32_at(hdr, 28).ok_or(LogError::CorruptSnapshot)?;
    if crc != crc32c(&hdr[..28]) {
        return Err(LogError::CorruptSnapshot);
    }
    if payload_len as usize > MAX_SNAPSHOT_LEN {
        return Err(LogError::CorruptSnapshot);
    }
    Ok((through_seq, payload_len))
}

fn expected_file_len(payload_len: u32) -> Result<u64, LogError> {
    let n = u64::from(payload_len);
    (SNAPSHOT_HEADER_LEN as u64)
        .checked_add(n)
        .and_then(|v| v.checked_add(SNAPSHOT_TRAILER_LEN as u64))
        .ok_or(LogError::CorruptSnapshot)
}

fn payload_fits_file(file_len: u64, payload_len: u32) -> bool {
    match expected_file_len(payload_len) {
        Ok(want) => file_len == want && u64::from(payload_len) <= file_len.saturating_sub(36),
        Err(_) => false,
    }
}

fn read_payload<R: Read>(
    reader: &mut R,
    payload_len: usize,
    crc: &mut u32,
) -> Result<Vec<u8>, LogError> {
    let mut payload = vec![0u8; payload_len];
    let mut off = 0usize;
    while off < payload_len {
        let end = off.saturating_add(SNAPSHOT_CHUNK).min(payload_len);
        reader
            .read_exact(&mut payload[off..end])
            .map_err(map_read)?;
        *crc = crc32c_update(*crc, &payload[off..end]);
        off = end;
    }
    Ok(payload)
}

fn finish_crc(crc: u32) -> u32 {
    crc ^ 0xFFFF_FFFF
}

pub fn decode_snapshot_from<R: Read>(
    reader: &mut R,
    file_len: u64,
) -> Result<DecodedSnapshot, LogError> {
    if file_len < (SNAPSHOT_HEADER_LEN + SNAPSHOT_TRAILER_LEN) as u64 {
        return Err(LogError::CorruptSnapshot);
    }
    let mut hdr = [0u8; SNAPSHOT_HEADER_LEN];
    reader.read_exact(&mut hdr).map_err(map_read)?;
    let (through_seq, payload_len) = decode_header(&hdr)?;
    if !payload_fits_file(file_len, payload_len) {
        return Err(LogError::CorruptSnapshot);
    }
    let n = payload_len as usize;
    let mut crc = crc32c_update(0xFFFF_FFFF, &hdr);
    let payload = read_payload(reader, n, &mut crc)?;
    let mut trailer = [0u8; SNAPSHOT_TRAILER_LEN];
    reader.read_exact(&mut trailer).map_err(map_read)?;
    let got = u32::from_le_bytes(trailer);
    if got != finish_crc(crc) {
        return Err(LogError::CorruptSnapshot);
    }
    Ok(DecodedSnapshot {
        through_seq,
        payload,
    })
}

pub fn decode_snapshot_bytes(bs: &[u8]) -> Result<DecodedSnapshot, LogError> {
    let mut cursor = Cursor::new(bs);
    decode_snapshot_from(&mut cursor, bs.len() as u64)
}

fn open_snapshot_file(path: &Path) -> Result<Option<File>, LogError> {
    match File::open(path) {
        Ok(file) => Ok(Some(file)),
        Err(err) if err.kind() == ErrorKind::NotFound => Ok(None),
        Err(err) => Err(io_err(err)),
    }
}

pub fn load_published(dir: &Path) -> Result<Option<DecodedSnapshot>, LogError> {
    let path = snapshot_path(dir);
    let Some(mut file) = open_snapshot_file(&path)? else {
        return Ok(None);
    };
    let file_len = file.seek(SeekFrom::End(0)).map_err(io_err)?;
    file.seek(SeekFrom::Start(0)).map_err(io_err)?;
    let mut reader = BufReader::new(file);
    decode_snapshot_from(&mut reader, file_len).map(Some)
}

fn write_tmp(tmp: &Path, bytes: &[u8]) -> Result<(), LogError> {
    let mut file = OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(true)
        .open(tmp)
        .map_err(io_err)?;
    file.write_all(bytes).map_err(io_err)?;
    file.sync_data().map_err(io_err)?;
    Ok(())
}

fn publish_tmp(dir: &Path, tmp: &Path, dest: &Path) -> Result<(), LogError> {
    fs::rename(tmp, dest).map_err(io_err)?;
    File::open(dir).and_then(|d| d.sync_all()).map_err(io_err)?;
    Ok(())
}

pub fn publish(dir: &Path, bytes: &[u8]) -> Result<(), LogError> {
    let tmp = snapshot_tmp_path(dir);
    let dest = snapshot_path(dir);
    let result = (|| {
        write_tmp(&tmp, bytes)?;
        publish_tmp(dir, &tmp, &dest)
    })();
    if result.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    result
}

fn snapshot_keep(dir: &Path, last_seq: u64) -> Result<bool, LogError> {
    match load_published(dir) {
        Ok(None) => Ok(true),
        Ok(Some(snap)) => Ok(snap.through_seq <= last_seq),
        Err(LogError::CorruptSnapshot) => Ok(false),
        Err(err) => Err(err),
    }
}

fn sync_dir(dir: &Path) -> Result<(), LogError> {
    File::open(dir).and_then(|d| d.sync_all()).map_err(io_err)
}

fn unlinked(path: &Path) -> Result<bool, LogError> {
    match fs::remove_file(path) {
        Ok(()) => Ok(true),
        Err(err) if err.kind() == ErrorKind::NotFound => Ok(false),
        Err(err) => Err(io_err(err)),
    }
}

pub fn repair_snapshots(dir: &Path, last_seq: u64) -> Result<(), LogError> {
    let removed_tmp = unlinked(&snapshot_tmp_path(dir))?;
    let keep = snapshot_keep(dir, last_seq)?;
    let removed_snap = if keep {
        false
    } else {
        unlinked(&snapshot_path(dir))?
    };
    if removed_tmp || removed_snap {
        sync_dir(dir)?;
    }
    Ok(())
}

pub fn validate_through(through_seq: u64, last_seq: u64) -> Result<(), LogError> {
    if through_seq > last_seq {
        Err(LogError::CorruptSnapshot)
    } else {
        Ok(())
    }
}
