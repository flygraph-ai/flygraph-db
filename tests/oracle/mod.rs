#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LogError {
    EmptyBatch,
    ClockRewind,
    FrameTooLarge,
    SeqGap,
    CorruptHeader,
    BadVersion,
    CorruptBody,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Header {
    pub first_seq: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Event {
    pub seq: u64,
    pub timestamp: i64,
    pub payload: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Input {
    pub timestamp: i64,
    pub payload: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogState {
    pub first_seq: u64,
    pub batches: Vec<Vec<Event>>,
}

pub const MAX_FRAME_LEN: usize = 16_777_216;
pub const HEADER_LEN: usize = 32;
pub const MAGIC: &[u8; 8] = b"FLYG_LOG";

pub fn crc32c(bytes: &[u8]) -> u32 {
    let mut crc = 0xFFFF_FFFFu32;
    for &b in bytes {
        crc ^= u32::from(b);
        for _ in 0..8 {
            crc = if crc & 1 == 1 {
                (crc >> 1) ^ 0x82F6_3B78
            } else {
                crc >> 1
            };
        }
    }
    crc ^ 0xFFFF_FFFF
}

fn encode_u32(n: u32) -> Vec<u8> {
    n.to_le_bytes().to_vec()
}

fn decode_u32(bs: &[u8]) -> Option<(u32, &[u8])> {
    if bs.len() < 4 {
        None
    } else {
        Some((u32::from_le_bytes([bs[0], bs[1], bs[2], bs[3]]), &bs[4..]))
    }
}

fn encode_u64(n: u64) -> Vec<u8> {
    n.to_le_bytes().to_vec()
}

fn decode_u64(bs: &[u8]) -> Option<(u64, &[u8])> {
    if bs.len() < 8 {
        None
    } else {
        let mut raw = [0u8; 8];
        raw.copy_from_slice(&bs[..8]);
        Some((u64::from_le_bytes(raw), &bs[8..]))
    }
}

fn encode_i64(n: i64) -> Vec<u8> {
    n.to_le_bytes().to_vec()
}

fn decode_i64(bs: &[u8]) -> Option<(i64, &[u8])> {
    if bs.len() < 8 {
        None
    } else {
        let mut raw = [0u8; 8];
        raw.copy_from_slice(&bs[..8]);
        Some((i64::from_le_bytes(raw), &bs[8..]))
    }
}

pub fn encode_header(first_seq: u64) -> Vec<u8> {
    let mut pre = Vec::with_capacity(28);
    pre.extend_from_slice(MAGIC);
    pre.extend_from_slice(&1u32.to_le_bytes());
    pre.extend_from_slice(&0u32.to_le_bytes());
    pre.extend_from_slice(&first_seq.to_le_bytes());
    pre.extend_from_slice(&0u32.to_le_bytes());
    let crc = crc32c(&pre);
    pre.extend_from_slice(&crc.to_le_bytes());
    pre
}

pub fn decode_header(bs: &[u8]) -> Result<(Header, &[u8]), LogError> {
    if bs.len() < HEADER_LEN {
        return Err(LogError::CorruptHeader);
    }
    let hdr = &bs[..HEADER_LEN];
    let rest = &bs[HEADER_LEN..];
    if &hdr[..8] != MAGIC {
        return Err(LogError::CorruptHeader);
    }
    let ver = u32::from_le_bytes([hdr[8], hdr[9], hdr[10], hdr[11]]);
    if ver != 1 {
        return Err(LogError::BadVersion);
    }
    let flags = u32::from_le_bytes([hdr[12], hdr[13], hdr[14], hdr[15]]);
    if flags != 0 {
        return Err(LogError::CorruptHeader);
    }
    let mut seq_raw = [0u8; 8];
    seq_raw.copy_from_slice(&hdr[16..24]);
    let first_seq = u64::from_le_bytes(seq_raw);
    if first_seq == 0 {
        return Err(LogError::CorruptHeader);
    }
    let reserved = u32::from_le_bytes([hdr[24], hdr[25], hdr[26], hdr[27]]);
    if reserved != 0 {
        return Err(LogError::CorruptHeader);
    }
    let crc = u32::from_le_bytes([hdr[28], hdr[29], hdr[30], hdr[31]]);
    if crc != crc32c(&hdr[..28]) {
        return Err(LogError::CorruptHeader);
    }
    Ok((Header { first_seq }, rest))
}

fn encode_record(e: &Event) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&encode_u64(e.seq));
    out.extend_from_slice(&encode_i64(e.timestamp));
    out.extend_from_slice(&encode_u32(e.payload.len() as u32));
    out.extend_from_slice(&e.payload);
    out
}

fn decode_record(bs: &[u8]) -> Option<(Event, &[u8])> {
    let (seq, r1) = decode_u64(bs)?;
    let (timestamp, r2) = decode_i64(r1)?;
    let (plen, r3) = decode_u32(r2)?;
    let n = plen as usize;
    if r3.len() < n {
        return None;
    }
    Some((
        Event {
            seq,
            timestamp,
            payload: r3[..n].to_vec(),
        },
        &r3[n..],
    ))
}

fn timestamps_ok(last: Option<i64>, stamps: &[i64]) -> bool {
    let mut prev = last;
    for &t in stamps {
        if let Some(p) = prev
            && t < p
        {
            return false;
        }
        prev = Some(t);
    }
    true
}

fn seqs_ok(expected: Option<u64>, events: &[Event]) -> bool {
    let Some(mut next) = expected else {
        return events.is_empty();
    };
    if next == 0 {
        return false;
    }
    for (i, e) in events.iter().enumerate() {
        if e.seq != next {
            return false;
        }
        if i + 1 < events.len() {
            let Some(succ) = next.checked_add(1) else {
                return false;
            };
            next = succ;
        }
    }
    true
}

fn next_seq_after(events: &[Event]) -> Option<u64> {
    events.last().and_then(|e| e.seq.checked_add(1))
}

fn frame_body(events: &[Event]) -> Vec<u8> {
    let mut body = encode_u32(events.len() as u32);
    for e in events {
        body.extend_from_slice(&encode_record(e));
    }
    body
}

pub fn encode_frame(events: &[Event]) -> Vec<u8> {
    let body = frame_body(events);
    let len = body.len() as u32;
    let mut crc_src = encode_u32(len);
    crc_src.extend_from_slice(&body);
    let crc = crc32c(&crc_src);
    let mut out = encode_u32(len);
    out.extend_from_slice(&encode_u32(crc));
    out.extend_from_slice(&body);
    out
}

fn decode_frame_body(
    expected_seq: Option<u64>,
    last_ts: Option<i64>,
    body: &[u8],
) -> Result<Vec<Event>, LogError> {
    let (count, rest) = decode_u32(body).ok_or(LogError::CorruptBody)?;
    if count == 0 {
        return Err(LogError::CorruptBody);
    }
    let mut cursor = rest;
    let mut events = Vec::new();
    for _ in 0..count {
        let (e, next) = decode_record(cursor).ok_or(LogError::CorruptBody)?;
        events.push(e);
        cursor = next;
    }
    if !cursor.is_empty() || events.len() != count as usize {
        return Err(LogError::CorruptBody);
    }
    if !seqs_ok(expected_seq, &events) {
        return Err(LogError::SeqGap);
    }
    let stamps: Vec<i64> = events.iter().map(|e| e.timestamp).collect();
    if !timestamps_ok(last_ts, &stamps) {
        return Err(LogError::ClockRewind);
    }
    Ok(events)
}

enum FrameRead<'a> {
    Eof,
    Torn,
    Bad(LogError),
    Got(Vec<Event>, &'a [u8]),
}

fn read_frame<'a>(expected_seq: Option<u64>, last_ts: Option<i64>, bs: &'a [u8]) -> FrameRead<'a> {
    if bs.is_empty() {
        return FrameRead::Eof;
    }
    let Some((len, after_len)) = decode_u32(bs) else {
        return FrameRead::Torn;
    };
    let n = len as usize;
    if !(4..=MAX_FRAME_LEN).contains(&n) {
        return FrameRead::Torn;
    }
    let Some((crc, after_crc)) = decode_u32(after_len) else {
        return FrameRead::Torn;
    };
    if after_crc.len() < n {
        return FrameRead::Torn;
    }
    let body = &after_crc[..n];
    let rest = &after_crc[n..];
    let mut crc_src = encode_u32(len);
    crc_src.extend_from_slice(body);
    if crc != crc32c(&crc_src) {
        return FrameRead::Torn;
    }
    match decode_frame_body(expected_seq, last_ts, body) {
        Ok(events) => FrameRead::Got(events, rest),
        Err(err) => FrameRead::Bad(err),
    }
}

fn last_ts_after(last: Option<i64>, events: &[Event]) -> Option<i64> {
    events.last().map(|e| e.timestamp).or(last)
}

pub fn decode_segment(bs: &[u8]) -> Result<LogState, LogError> {
    let (header, mut rest) = decode_header(bs)?;
    if header.first_seq == 0 {
        return Err(LogError::CorruptHeader);
    }
    let mut expected = Some(header.first_seq);
    let mut last_ts = None;
    let mut batches = Vec::new();
    loop {
        match read_frame(expected, last_ts, rest) {
            FrameRead::Eof => break,
            FrameRead::Torn => return Err(LogError::CorruptBody),
            FrameRead::Bad(err) => return Err(err),
            FrameRead::Got(events, next) => {
                expected = next_seq_after(&events);
                last_ts = last_ts_after(last_ts, &events);
                batches.push(events);
                rest = next;
            }
        }
    }
    Ok(LogState {
        first_seq: header.first_seq,
        batches,
    })
}

pub fn repair_segment(bs: &[u8]) -> Result<(LogState, usize), LogError> {
    let (header, mut rest) = decode_header(bs)?;
    if header.first_seq == 0 {
        return Err(LogError::CorruptHeader);
    }
    let mut expected = Some(header.first_seq);
    let mut last_ts = None;
    let mut batches = Vec::new();
    let mut valid_len = HEADER_LEN;
    loop {
        match read_frame(expected, last_ts, rest) {
            FrameRead::Eof | FrameRead::Torn => break,
            FrameRead::Bad(err) => return Err(err),
            FrameRead::Got(events, next) => {
                valid_len += rest.len() - next.len();
                expected = next_seq_after(&events);
                last_ts = last_ts_after(last_ts, &events);
                batches.push(events);
                rest = next;
            }
        }
    }
    Ok((
        LogState {
            first_seq: header.first_seq,
            batches,
        },
        valid_len,
    ))
}

pub fn encode_segment(state: &LogState) -> Vec<u8> {
    let mut out = encode_header(state.first_seq);
    for batch in &state.batches {
        out.extend_from_slice(&encode_frame(batch));
    }
    out
}

impl LogState {
    pub fn empty() -> Self {
        Self {
            first_seq: 1,
            batches: Vec::new(),
        }
    }

    pub fn events(&self) -> Vec<Event> {
        self.batches.iter().flatten().cloned().collect()
    }

    pub fn last_seq(&self) -> u64 {
        self.events()
            .last()
            .map(|e| e.seq)
            .unwrap_or_else(|| self.first_seq.saturating_sub(1))
    }

    pub fn last_timestamp(&self) -> Option<i64> {
        self.events().last().map(|e| e.timestamp)
    }

    pub fn next_seq(&self) -> Option<u64> {
        match self.events().last() {
            Some(e) => e.seq.checked_add(1),
            None => Some(self.first_seq),
        }
    }
}

pub fn step_append_batch(state: &LogState, inputs: &[Input]) -> Result<LogState, LogError> {
    if inputs.is_empty() {
        return Err(LogError::EmptyBatch);
    }
    if inputs.iter().any(|i| i.payload.len() > u32::MAX as usize) {
        return Err(LogError::FrameTooLarge);
    }
    let stamps: Vec<i64> = inputs.iter().map(|i| i.timestamp).collect();
    if !timestamps_ok(state.last_timestamp(), &stamps) {
        return Err(LogError::ClockRewind);
    }
    let Some(mut next) = state.next_seq() else {
        return Err(LogError::SeqGap);
    };
    let mut events = Vec::new();
    for (i, input) in inputs.iter().enumerate() {
        events.push(Event {
            seq: next,
            timestamp: input.timestamp,
            payload: input.payload.clone(),
        });
        if i + 1 < inputs.len() {
            next = next.checked_add(1).ok_or(LogError::SeqGap)?;
        }
    }
    if frame_body(&events).len() > MAX_FRAME_LEN {
        return Err(LogError::FrameTooLarge);
    }
    let mut batches = state.batches.clone();
    batches.push(events);
    Ok(LogState {
        first_seq: state.first_seq,
        batches,
    })
}

pub fn read_after(state: &LogState, after: u64, limit: usize) -> Vec<Event> {
    state
        .events()
        .into_iter()
        .filter(|e| e.seq > after)
        .take(limit)
        .collect()
}
