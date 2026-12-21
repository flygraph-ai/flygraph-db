use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};

use crate::codec::{HEADER_LEN, encode_header};
use crate::error::LogError;

pub const DEFAULT_MAX_SEGMENT_BYTES: u64 = 64 * 1024 * 1024;
pub const LOG_DIR_NAME: &str = "log";

pub fn io_err(err: std::io::Error) -> LogError {
    LogError::Io(err.to_string())
}

pub fn segment_file_name(seq: u64) -> String {
    format!("{seq:020}.fglog")
}

pub fn segment_path(log_dir: &Path, seq: u64) -> PathBuf {
    log_dir.join(segment_file_name(seq))
}

pub fn parse_segment_file_name(name: &str) -> Option<u64> {
    if name.len() != 26 {
        return None;
    }
    let digits = name.get(..20)?;
    if name.get(20..) != Some(".fglog") {
        return None;
    }
    if !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let seq = digits.parse::<u64>().ok()?;
    if seq == 0 { None } else { Some(seq) }
}

fn is_tmp_name(name: &str) -> bool {
    name.ends_with(".tmp")
}

fn is_fglog_name(name: &str) -> bool {
    name.ends_with(".fglog")
}

fn push_named(files: &mut Vec<(u64, PathBuf)>, path: PathBuf, name: &str) -> Result<(), LogError> {
    if is_tmp_name(name) || !is_fglog_name(name) {
        return Ok(());
    }
    let seq = parse_segment_file_name(name).ok_or(LogError::CorruptHeader)?;
    files.push((seq, path));
    Ok(())
}

pub fn discover_segments(log_dir: &Path) -> Result<Vec<(u64, PathBuf)>, LogError> {
    let mut files = Vec::new();
    let entries = fs::read_dir(log_dir).map_err(io_err)?;
    for entry in entries {
        let entry = entry.map_err(io_err)?;
        let path = entry.path();
        if !path.is_file() {
            continue;
        }
        let name = entry.file_name();
        let Some(name) = name.to_str() else {
            continue;
        };
        push_named(&mut files, path, name)?;
    }
    files.sort_by_key(|(seq, _)| *seq);
    Ok(files)
}

pub fn log_dir(dir: &Path) -> PathBuf {
    dir.join(LOG_DIR_NAME)
}

pub fn has_segments(dir: &Path) -> Result<bool, LogError> {
    let log_dir = log_dir(dir);
    if !log_dir.is_dir() {
        return Ok(false);
    }
    Ok(!discover_segments(&log_dir)?.is_empty())
}

pub fn needs_rotate(
    write_offset: u64,
    frame_len: u64,
    max_segment_bytes: u64,
    next_seq: Option<u64>,
) -> bool {
    write_offset > HEADER_LEN as u64
        && write_offset.saturating_add(frame_len) > max_segment_bytes
        && next_seq.is_some()
}

fn write_tmp_header(tmp: &Path, first_seq: u64) -> Result<(), LogError> {
    let mut file = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(true)
        .open(tmp)
        .map_err(io_err)?;
    file.write_all(&encode_header(first_seq)).map_err(io_err)?;
    file.sync_data().map_err(io_err)?;
    Ok(())
}

pub fn create_segment_file(log_dir: &Path, first_seq: u64) -> Result<PathBuf, LogError> {
    let dest = segment_path(log_dir, first_seq);
    let tmp = log_dir.join(format!("{}.tmp", segment_file_name(first_seq)));
    let result = (|| {
        write_tmp_header(&tmp, first_seq)?;
        fs::rename(&tmp, &dest).map_err(io_err)?;
        File::open(log_dir)
            .and_then(|d| d.sync_all())
            .map_err(io_err)?;
        Ok(dest.clone())
    })();
    if result.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    result
}

pub fn remove_tmp_files(log_dir: &Path) -> Result<(), LogError> {
    if !log_dir.is_dir() {
        return Ok(());
    }
    let entries = fs::read_dir(log_dir).map_err(io_err)?;
    let mut removed = false;
    for entry in entries {
        let entry = entry.map_err(io_err)?;
        let path = entry.path();
        let name = entry.file_name();
        let Some(name) = name.to_str() else {
            continue;
        };
        if path.is_file() && is_tmp_name(name) {
            fs::remove_file(&path).map_err(io_err)?;
            removed = true;
        }
    }
    if removed {
        File::open(log_dir)
            .and_then(|d| d.sync_all())
            .map_err(io_err)?;
    }
    Ok(())
}
