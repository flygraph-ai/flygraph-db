use crate::crc32c::{crc32c, crc32c_update};

pub const MAGIC: &[u8; 8] = b"FLYG_LOG";
pub const HEADER_LEN: usize = 32;
pub const MAX_FRAME_LEN: usize = 16_777_216;
pub const FORMAT_VERSION: u32 = 1;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Header {
    pub first_seq: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrameEvent {
    pub seq: u64,
    pub timestamp: i64,
    pub payload: Vec<u8>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CodecError {
    CorruptHeader,
    BadVersion,
    CorruptBody,
    SeqGap,
    ClockRewind,
    FrameTooLarge,
}

pub fn encode_header(first_seq: u64) -> [u8; 32] {
    let mut hdr = [0u8; 32];
    hdr[..8].copy_from_slice(MAGIC);
    hdr[8..12].copy_from_slice(&FORMAT_VERSION.to_le_bytes());
    hdr[16..24].copy_from_slice(&first_seq.to_le_bytes());
    let crc = crc32c(&hdr[..28]);
    hdr[28..32].copy_from_slice(&crc.to_le_bytes());
    hdr
}

fn read_u32(bs: &[u8], off: usize) -> Option<u32> {
    let slice = bs.get(off..off + 4)?;
    Some(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64(bs: &[u8], off: usize) -> Option<u64> {
    let slice = bs.get(off..off + 8)?;
    let mut raw = [0u8; 8];
    raw.copy_from_slice(slice);
    Some(u64::from_le_bytes(raw))
}

fn read_i64(bs: &[u8], off: usize) -> Option<i64> {
    let slice = bs.get(off..off + 8)?;
    let mut raw = [0u8; 8];
    raw.copy_from_slice(slice);
    Some(i64::from_le_bytes(raw))
}

pub fn decode_header(bs: &[u8]) -> Result<(Header, usize), CodecError> {
    if bs.len() < HEADER_LEN {
        return Err(CodecError::CorruptHeader);
    }
    if &bs[..8] != MAGIC {
        return Err(CodecError::CorruptHeader);
    }
    let ver = read_u32(bs, 8).ok_or(CodecError::CorruptHeader)?;
    if ver != FORMAT_VERSION {
        return Err(CodecError::BadVersion);
    }
    let flags = read_u32(bs, 12).ok_or(CodecError::CorruptHeader)?;
    if flags != 0 {
        return Err(CodecError::CorruptHeader);
    }
    let first_seq = read_u64(bs, 16).ok_or(CodecError::CorruptHeader)?;
    if first_seq == 0 {
        return Err(CodecError::CorruptHeader);
    }
    let reserved = read_u32(bs, 24).ok_or(CodecError::CorruptHeader)?;
    if reserved != 0 {
        return Err(CodecError::CorruptHeader);
    }
    let crc = read_u32(bs, 28).ok_or(CodecError::CorruptHeader)?;
    if crc != crc32c(&bs[..28]) {
        return Err(CodecError::CorruptHeader);
    }
    Ok((Header { first_seq }, HEADER_LEN))
}

pub fn encode_record(seq: u64, timestamp: i64, payload: &[u8]) -> Result<Vec<u8>, CodecError> {
    if payload.len() > u32::MAX as usize {
        return Err(CodecError::FrameTooLarge);
    }
    let mut out = Vec::with_capacity(20 + payload.len());
    out.extend_from_slice(&seq.to_le_bytes());
    out.extend_from_slice(&timestamp.to_le_bytes());
    out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    out.extend_from_slice(payload);
    Ok(out)
}

fn frame_crc(len: u32, body: &[u8]) -> u32 {
    let crc = crc32c_update(0xFFFF_FFFF, &len.to_le_bytes());
    crc32c_update(crc, body) ^ 0xFFFF_FFFF
}

fn projected_frame_len(payloads: impl IntoIterator<Item = usize>) -> Result<usize, CodecError> {
    let mut projected = 4usize;
    for plen in payloads {
        if plen > u32::MAX as usize {
            return Err(CodecError::FrameTooLarge);
        }
        projected = projected
            .checked_add(20 + plen)
            .ok_or(CodecError::FrameTooLarge)?;
        if projected > MAX_FRAME_LEN {
            return Err(CodecError::FrameTooLarge);
        }
    }
    Ok(projected)
}

fn finish_frame(body: Vec<u8>) -> Vec<u8> {
    let len = body.len() as u32;
    let crc = frame_crc(len, &body);
    let mut out = Vec::with_capacity(8 + body.len());
    out.extend_from_slice(&len.to_le_bytes());
    out.extend_from_slice(&crc.to_le_bytes());
    out.extend_from_slice(&body);
    out
}

#[cfg(test)]
pub fn encode_frame(events: &[FrameEvent]) -> Result<Vec<u8>, CodecError> {
    if events.is_empty() {
        return Err(CodecError::CorruptBody);
    }
    let projected = projected_frame_len(events.iter().map(|e| e.payload.len()))?;
    let mut body = Vec::with_capacity(projected);
    body.extend_from_slice(&(events.len() as u32).to_le_bytes());
    for e in events {
        body.extend_from_slice(&encode_record(e.seq, e.timestamp, &e.payload)?);
    }
    Ok(finish_frame(body))
}

pub fn encode_inputs(start_seq: u64, inputs: &[(i64, &[u8])]) -> Result<Vec<u8>, CodecError> {
    if inputs.is_empty() {
        return Err(CodecError::CorruptBody);
    }
    let projected = projected_frame_len(inputs.iter().map(|(_, payload)| payload.len()))?;
    let mut body = Vec::with_capacity(projected);
    body.extend_from_slice(&(inputs.len() as u32).to_le_bytes());
    let mut seq = start_seq;
    for (i, &(timestamp, payload)) in inputs.iter().enumerate() {
        body.extend_from_slice(&encode_record(seq, timestamp, payload)?);
        if i + 1 < inputs.len() {
            seq = seq.checked_add(1).ok_or(CodecError::SeqGap)?;
        }
    }
    Ok(finish_frame(body))
}

fn decode_record(bs: &[u8], off: usize) -> Result<(FrameEvent, usize), CodecError> {
    let seq = read_u64(bs, off).ok_or(CodecError::CorruptBody)?;
    let timestamp = read_i64(bs, off + 8).ok_or(CodecError::CorruptBody)?;
    let plen = read_u32(bs, off + 16).ok_or(CodecError::CorruptBody)? as usize;
    let start = off + 20;
    let end = start.checked_add(plen).ok_or(CodecError::CorruptBody)?;
    let payload = bs.get(start..end).ok_or(CodecError::CorruptBody)?.to_vec();
    Ok((
        FrameEvent {
            seq,
            timestamp,
            payload,
        },
        end,
    ))
}

pub fn decode_frame_body(
    body: &[u8],
    expected_seq: Option<u64>,
    last_ts: Option<i64>,
) -> Result<Vec<FrameEvent>, CodecError> {
    let count = read_u32(body, 0).ok_or(CodecError::CorruptBody)?;
    if count == 0 {
        return Err(CodecError::CorruptBody);
    }
    let mut off = 4usize;
    let mut events = Vec::new();
    for _ in 0..count {
        let (event, next_off) = decode_record(body, off)?;
        events.push(event);
        off = next_off;
    }
    if off != body.len() {
        return Err(CodecError::CorruptBody);
    }
    let Some(mut next) = expected_seq else {
        return Err(CodecError::SeqGap);
    };
    if next == 0 {
        return Err(CodecError::SeqGap);
    }
    for (i, event) in events.iter().enumerate() {
        if event.seq != next {
            return Err(CodecError::SeqGap);
        }
        if i + 1 < events.len() {
            next = next.checked_add(1).ok_or(CodecError::SeqGap)?;
        }
    }
    let mut prev_ts = last_ts;
    for event in &events {
        if let Some(prev) = prev_ts
            && event.timestamp < prev
        {
            return Err(CodecError::ClockRewind);
        }
        prev_ts = Some(event.timestamp);
    }
    Ok(events)
}

pub enum FrameRead {
    Eof,
    Torn,
    Bad(CodecError),
    Got {
        events: Vec<FrameEvent>,
        next: usize,
    },
}

pub fn read_frame(
    bs: &[u8],
    off: usize,
    expected_seq: Option<u64>,
    last_ts: Option<i64>,
) -> FrameRead {
    if off == bs.len() {
        return FrameRead::Eof;
    }
    if off > bs.len() {
        return FrameRead::Torn;
    }
    let rest = &bs[off..];
    let Some(len) = read_u32(rest, 0) else {
        return FrameRead::Torn;
    };
    let n = len as usize;
    if !(4..=MAX_FRAME_LEN).contains(&n) {
        return FrameRead::Torn;
    }
    let Some(crc) = read_u32(rest, 4) else {
        return FrameRead::Torn;
    };
    if rest.len() < 8 + n {
        return FrameRead::Torn;
    }
    let body = &rest[8..8 + n];
    if crc != frame_crc(len, body) {
        return FrameRead::Torn;
    }
    match decode_frame_body(body, expected_seq, last_ts) {
        Ok(events) => FrameRead::Got {
            events,
            next: off + 8 + n,
        },
        Err(err) => FrameRead::Bad(err),
    }
}

pub enum StreamFrame {
    Eof,
    Torn,
    Bad(CodecError),
    Got {
        events: Vec<FrameEvent>,
        byte_len: usize,
    },
}

pub fn fill<R: std::io::Read>(r: &mut R, buf: &mut [u8]) -> std::io::Result<usize> {
    let mut n = 0;
    while n < buf.len() {
        match r.read(&mut buf[n..]) {
            Ok(0) => break,
            Ok(k) => n += k,
            Err(err) if err.kind() == std::io::ErrorKind::Interrupted => {}
            Err(err) => return Err(err),
        }
    }
    Ok(n)
}

fn prefix_len(prefix: &[u8; 8]) -> usize {
    u32::from_le_bytes([prefix[0], prefix[1], prefix[2], prefix[3]]) as usize
}

fn stream_from_scratch(
    scratch: &[u8],
    expected_seq: Option<u64>,
    last_ts: Option<i64>,
) -> StreamFrame {
    match read_frame(scratch, 0, expected_seq, last_ts) {
        FrameRead::Eof => StreamFrame::Eof,
        FrameRead::Torn => StreamFrame::Torn,
        FrameRead::Bad(err) => StreamFrame::Bad(err),
        FrameRead::Got { events, next } => StreamFrame::Got {
            events,
            byte_len: next,
        },
    }
}

pub fn read_frame_from<R: std::io::Read>(
    r: &mut R,
    scratch: &mut Vec<u8>,
    expected_seq: Option<u64>,
    last_ts: Option<i64>,
    remaining: u64,
) -> std::io::Result<StreamFrame> {
    if remaining == 0 {
        return Ok(StreamFrame::Eof);
    }
    let mut prefix = [0u8; 8];
    let n = fill(r, &mut prefix)?;
    if n == 0 {
        return Ok(StreamFrame::Torn);
    }
    if n < 8 {
        return Ok(StreamFrame::Torn);
    }
    let len = prefix_len(&prefix);
    if !(4..=MAX_FRAME_LEN).contains(&len) {
        return Ok(StreamFrame::Torn);
    }
    let need = 8 + len;
    if remaining < need as u64 {
        return Ok(StreamFrame::Torn);
    }
    scratch.clear();
    scratch.extend_from_slice(&prefix);
    scratch.resize(need, 0);
    let got = fill(r, &mut scratch[8..])?;
    if got < len {
        return Ok(StreamFrame::Torn);
    }
    Ok(stream_from_scratch(scratch, expected_seq, last_ts))
}

pub fn decode_exact_frame(
    scratch: &[u8],
    expected_seq: Option<u64>,
    last_ts: Option<i64>,
) -> Result<Vec<FrameEvent>, CodecError> {
    match read_frame(scratch, 0, expected_seq, last_ts) {
        FrameRead::Got { events, next } if next == scratch.len() => Ok(events),
        FrameRead::Bad(err) => Err(err),
        _ => Err(CodecError::CorruptBody),
    }
}

#[cfg(test)]
mod tests {
    use super::{CodecError, FrameEvent, decode_frame_body, encode_frame};

    fn record(seq: u64, timestamp: i64, payload: &[u8]) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&seq.to_le_bytes());
        out.extend_from_slice(&timestamp.to_le_bytes());
        out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        out.extend_from_slice(payload);
        out
    }

    #[test]
    fn decode_prefers_corrupt_body_over_clock_or_seq() {
        let mut body = Vec::new();
        body.extend_from_slice(&2u32.to_le_bytes());
        body.extend_from_slice(&record(1, 5, b"a"));
        body.extend_from_slice(&record(2, 4, b"b")[..10]);
        let err = decode_frame_body(&body, Some(1), Some(5));
        assert_eq!(err, Err(CodecError::CorruptBody));

        let mut gap = Vec::new();
        gap.extend_from_slice(&2u32.to_le_bytes());
        gap.extend_from_slice(&record(1, 5, b"a"));
        gap.extend_from_slice(&record(3, 6, b"b"));
        let err = decode_frame_body(&gap, Some(1), Some(5));
        assert_eq!(err, Err(CodecError::SeqGap));
    }

    #[test]
    fn duplicate_max_frame_is_rejected() {
        let events = [
            FrameEvent {
                seq: u64::MAX,
                timestamp: 1,
                payload: b"a".to_vec(),
            },
            FrameEvent {
                seq: u64::MAX,
                timestamp: 2,
                payload: b"b".to_vec(),
            },
        ];
        let frame = encode_frame(&events).unwrap_or_else(|e| panic!("{e:?}"));
        let body = &frame[8..];
        let err = decode_frame_body(body, Some(u64::MAX), None);
        assert!(matches!(err, Err(CodecError::SeqGap)));
    }

    #[test]
    fn wrap_max_then_zero_frame_is_rejected() {
        let events = [
            FrameEvent {
                seq: u64::MAX,
                timestamp: 1,
                payload: b"a".to_vec(),
            },
            FrameEvent {
                seq: 0,
                timestamp: 2,
                payload: b"b".to_vec(),
            },
        ];
        let frame = encode_frame(&events).unwrap_or_else(|e| panic!("{e:?}"));
        let body = &frame[8..];
        let err = decode_frame_body(body, Some(u64::MAX), None);
        assert!(matches!(err, Err(CodecError::SeqGap)));
    }
}
