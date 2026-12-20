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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrameEntry {
    pub first_seq: u64,
    pub last_seq: u64,
    pub last_ts: i64,
    pub offset: usize,
    pub byte_len: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TailState {
    pub next_seq: Option<u64>,
    pub last_ts: Option<i64>,
    pub valid_bytes: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrameIndex {
    pub first_seq: u64,
    pub entries: Vec<FrameEntry>,
    pub tail: TailState,
}

fn mk_entry(events: &[Event], offset: usize, byte_len: usize) -> FrameEntry {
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

fn index_tail(first_seq: u64, batches: &[Vec<Event>], valid_bytes: usize) -> TailState {
    let last = batches.iter().flatten().last();
    TailState {
        next_seq: match last {
            Some(e) => e.seq.checked_add(1),
            None => Some(first_seq),
        },
        last_ts: last.map(|e| e.timestamp),
        valid_bytes,
    }
}

pub fn stream_scan(bs: &[u8]) -> Result<(LogState, FrameIndex), LogError> {
    let (header, mut rest) = decode_header(bs)?;
    if header.first_seq == 0 {
        return Err(LogError::CorruptHeader);
    }
    let mut expected = Some(header.first_seq);
    let mut last_ts = None;
    let mut batches = Vec::new();
    let mut entries = Vec::new();
    let mut offset = HEADER_LEN;
    loop {
        match read_frame(expected, last_ts, rest) {
            FrameRead::Eof => break,
            FrameRead::Torn => return Err(LogError::CorruptBody),
            FrameRead::Bad(err) => return Err(err),
            FrameRead::Got(events, next) => {
                let consumed = rest.len() - next.len();
                entries.push(mk_entry(&events, offset, consumed));
                expected = next_seq_after(&events);
                last_ts = last_ts_after(last_ts, &events);
                offset += consumed;
                batches.push(events);
                rest = next;
            }
        }
    }
    let state = LogState {
        first_seq: header.first_seq,
        batches,
    };
    let idx = FrameIndex {
        first_seq: header.first_seq,
        entries,
        tail: index_tail(header.first_seq, &state.batches, bs.len()),
    };
    Ok((state, idx))
}

pub fn build_index(bs: &[u8]) -> Result<FrameIndex, LogError> {
    stream_scan(bs).map(|(_, idx)| idx)
}

fn read_frame_at(
    expected_seq: Option<u64>,
    last_ts: Option<i64>,
    bs: &[u8],
    entry: &FrameEntry,
) -> Result<Vec<Event>, LogError> {
    let end = entry
        .offset
        .checked_add(entry.byte_len)
        .ok_or(LogError::CorruptBody)?;
    let slice = bs.get(entry.offset..end).ok_or(LogError::CorruptBody)?;
    match read_frame(expected_seq, last_ts, slice) {
        FrameRead::Got(events, []) => Ok(events),
        FrameRead::Bad(err) => Err(err),
        _ => Err(LogError::CorruptBody),
    }
}

fn seek_seq(idx: &FrameIndex, start: usize) -> Option<u64> {
    if start == 0 {
        Some(idx.first_seq)
    } else {
        idx.entries
            .get(start - 1)
            .and_then(|prev| prev.last_seq.checked_add(1))
    }
}

fn seek_ts(idx: &FrameIndex, start: usize) -> Option<i64> {
    if start == 0 {
        None
    } else {
        idx.entries.get(start - 1).map(|prev| prev.last_ts)
    }
}

pub fn find_start(entries: &[FrameEntry], after: u64) -> usize {
    entries
        .iter()
        .position(|e| after < e.last_seq)
        .unwrap_or(entries.len())
}

pub fn indexed_events(bs: &[u8], idx: &FrameIndex, after: u64) -> Result<Vec<Event>, LogError> {
    let start = find_start(&idx.entries, after);
    let mut expected = seek_seq(idx, start);
    let mut last_ts = seek_ts(idx, start);
    let mut events = Vec::new();
    for entry in idx.entries.iter().skip(start) {
        let batch = read_frame_at(expected, last_ts, bs, entry)?;
        expected = next_seq_after(&batch);
        last_ts = last_ts_after(last_ts, &batch);
        events.extend(batch);
    }
    Ok(events)
}

fn push_after(out: &mut Vec<Event>, batch: Vec<Event>, after: u64, limit: usize) -> bool {
    for event in batch {
        if event.seq > after {
            out.push(event);
            if out.len() == limit {
                return true;
            }
        }
    }
    false
}

pub fn indexed_read_after(
    bs: &[u8],
    idx: &FrameIndex,
    after: u64,
    limit: usize,
) -> Result<Vec<Event>, LogError> {
    if limit == 0 {
        return Ok(Vec::new());
    }
    let start = find_start(&idx.entries, after);
    let mut expected = seek_seq(idx, start);
    let mut last_ts = seek_ts(idx, start);
    let mut out = Vec::new();
    for entry in idx.entries.iter().skip(start) {
        let batch = read_frame_at(expected, last_ts, bs, entry)?;
        expected = next_seq_after(&batch);
        last_ts = last_ts_after(last_ts, &batch);
        if push_after(&mut out, batch, after, limit) {
            return Ok(out);
        }
    }
    Ok(out)
}

pub fn stream_read_after(bs: &[u8], after: u64, limit: usize) -> Result<Vec<Event>, LogError> {
    let (_, idx) = stream_scan(bs)?;
    indexed_read_after(bs, &idx, after, limit)
}

pub fn append_index(idx: &FrameIndex, events: &[Event]) -> FrameIndex {
    let entry = mk_entry(events, idx.tail.valid_bytes, encode_frame(events).len());
    let mut entries = idx.entries.clone();
    entries.push(entry.clone());
    FrameIndex {
        first_seq: idx.first_seq,
        entries,
        tail: TailState {
            next_seq: events
                .last()
                .map_or(idx.tail.next_seq, |e| e.seq.checked_add(1)),
            last_ts: last_ts_after(idx.tail.last_ts, events),
            valid_bytes: idx.tail.valid_bytes + entry.byte_len,
        },
    }
}
