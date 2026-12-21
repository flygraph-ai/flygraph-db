#[allow(dead_code)]
pub mod graph;
#[allow(unused_imports)]
pub use graph::{
    GraphState, VocabAction, WriteOp, apply_payload, decode_graph_op, decode_graph_state,
    encode_graph_op, encode_graph_state, implicit_genesis, project_graph_state, replay_core,
};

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

pub const DEFAULT_MAX_SEGMENT_BYTES: usize = 67_108_864;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SegmentFile {
    pub file_seq: u64,
    pub bytes: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenSegment {
    pub file: SegmentFile,
    pub state: LogState,
    pub index: FrameIndex,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SegmentedLog {
    pub closed: Vec<SegmentFile>,
    pub active: SegmentFile,
    pub max_segment_bytes: usize,
}

pub fn segment_file_name(seq: u64) -> String {
    format!("{seq:020}.fglog")
}

pub fn empty_segment_file(first_seq: u64) -> SegmentFile {
    SegmentFile {
        file_seq: first_seq,
        bytes: encode_header(first_seq),
    }
}

pub fn empty_segmented_log(max_segment_bytes: usize) -> SegmentedLog {
    SegmentedLog {
        closed: Vec::new(),
        active: empty_segment_file(1),
        max_segment_bytes,
    }
}

pub fn segment_files(log: &SegmentedLog) -> Vec<SegmentFile> {
    let mut files = log.closed.clone();
    files.push(log.active.clone());
    files
}

fn sort_segments(files: &[SegmentFile]) -> Vec<SegmentFile> {
    let mut ordered = files.to_vec();
    ordered.sort_by_key(|f| f.file_seq);
    ordered
}

fn decode_named_segment(file: &SegmentFile) -> Result<OpenSegment, LogError> {
    let (state, index) = stream_scan(&file.bytes)?;
    if state.first_seq != file.file_seq {
        return Err(LogError::CorruptHeader);
    }
    Ok(OpenSegment {
        file: file.clone(),
        state,
        index,
    })
}

fn timestamp_chain_ok(states: &[LogState]) -> bool {
    let mut last = None;
    for state in states {
        let stamps: Vec<i64> = state.events().iter().map(|e| e.timestamp).collect();
        if !timestamps_ok(last, &stamps) {
            return false;
        }
        last = last_ts_after(last, &state.events());
    }
    true
}

fn seq_chain_ok(states: &[LogState]) -> bool {
    let mut expected = Some(1u64);
    for state in states {
        let Some(want) = expected else {
            return false;
        };
        if state.first_seq != want {
            return false;
        }
        expected = state.next_seq();
    }
    true
}

fn closed_nonempty(states: &[LogState]) -> bool {
    if states.is_empty() {
        return true;
    }
    states[..states.len() - 1]
        .iter()
        .all(|s| !s.batches.is_empty())
}

fn chain_ok(states: &[LogState]) -> bool {
    match states.first() {
        Some(first) => {
            first.first_seq == 1
                && closed_nonempty(states)
                && seq_chain_ok(states)
                && timestamp_chain_ok(states)
        }
        None => false,
    }
}

fn chain_error(states: &[LogState]) -> LogError {
    match states.first() {
        None => LogError::CorruptHeader,
        Some(first) if first.first_seq != 1 => LogError::CorruptHeader,
        Some(_) if !closed_nonempty(states) => LogError::CorruptBody,
        Some(_) if !seq_chain_ok(states) => LogError::SeqGap,
        Some(_) if !timestamp_chain_ok(states) => LogError::ClockRewind,
        Some(_) => LogError::CorruptBody,
    }
}

fn flatten_states(states: &[LogState]) -> LogState {
    match states.first() {
        None => LogState::empty(),
        Some(first) => LogState {
            first_seq: first.first_seq,
            batches: states.iter().flat_map(|s| s.batches.clone()).collect(),
        },
    }
}

fn open_named_segments(files: &[SegmentFile]) -> Result<Vec<OpenSegment>, LogError> {
    let mut opened = Vec::new();
    for file in files {
        opened.push(decode_named_segment(file)?);
    }
    Ok(opened)
}

pub fn open_segments(files: &[SegmentFile]) -> Result<Vec<OpenSegment>, LogError> {
    let ordered = sort_segments(files);
    if ordered.is_empty() {
        return Err(LogError::CorruptHeader);
    }
    let opened = open_named_segments(&ordered)?;
    let states: Vec<LogState> = opened.iter().map(|s| s.state.clone()).collect();
    if chain_ok(&states) {
        Ok(opened)
    } else {
        Err(chain_error(&states))
    }
}

pub fn decode_segments(files: &[SegmentFile]) -> Result<LogState, LogError> {
    let opened = open_segments(files)?;
    let states: Vec<LogState> = opened.iter().map(|s| s.state.clone()).collect();
    Ok(flatten_states(&states))
}

fn repair_named_active(file: &SegmentFile) -> Result<(SegmentFile, OpenSegment), LogError> {
    let (state, valid_len) = repair_segment(&file.bytes)?;
    if state.first_seq != file.file_seq {
        return Err(LogError::CorruptHeader);
    }
    let trimmed = SegmentFile {
        file_seq: file.file_seq,
        bytes: file.bytes[..valid_len].to_vec(),
    };
    let opened = decode_named_segment(&trimmed)?;
    Ok((trimmed, opened))
}

fn repair_closed(files: &[SegmentFile]) -> Result<Vec<OpenSegment>, LogError> {
    let mut opened = Vec::new();
    for file in files {
        let one = decode_named_segment(file)?;
        if one.state.batches.is_empty() {
            return Err(LogError::CorruptBody);
        }
        opened.push(one);
    }
    Ok(opened)
}

pub fn repair_segments(
    files: &[SegmentFile],
) -> Result<(Vec<SegmentFile>, Vec<OpenSegment>), LogError> {
    let ordered = sort_segments(files);
    let Some((active, closed)) = ordered.split_last() else {
        return Err(LogError::CorruptHeader);
    };
    let closed_opened = repair_closed(closed)?;
    let (trimmed, active_opened) = repair_named_active(active)?;
    let mut opened = closed_opened;
    opened.push(active_opened);
    let states: Vec<LogState> = opened.iter().map(|s| s.state.clone()).collect();
    if !chain_ok(&states) {
        return Err(chain_error(&states));
    }
    let mut out_files: Vec<SegmentFile> = opened[..opened.len() - 1]
        .iter()
        .map(|s| s.file.clone())
        .collect();
    out_files.push(trimmed);
    Ok((out_files, opened))
}

pub fn find_segment(opened: &[OpenSegment], after: u64) -> usize {
    opened
        .iter()
        .position(|s| after < s.state.last_seq())
        .unwrap_or(opened.len())
}

fn read_open_segments(
    opened: &[OpenSegment],
    after: u64,
    limit: usize,
) -> Result<Vec<Event>, LogError> {
    let mut out = Vec::new();
    for segment in opened {
        if out.len() == limit {
            break;
        }
        let remain = limit - out.len();
        let rows = indexed_read_after(&segment.file.bytes, &segment.index, after, remain)?;
        let filled = rows.len() == remain;
        out.extend(rows);
        if filled {
            break;
        }
    }
    Ok(out)
}

pub fn segmented_read_after(
    opened: &[OpenSegment],
    after: u64,
    limit: usize,
) -> Result<Vec<Event>, LogError> {
    if limit == 0 || after == u64::MAX {
        return Ok(Vec::new());
    }
    let start = find_segment(opened, after);
    read_open_segments(&opened[start..], after, limit)
}

pub fn read_after_segments(
    files: &[SegmentFile],
    after: u64,
    limit: usize,
) -> Result<Vec<Event>, LogError> {
    let opened = open_segments(files)?;
    segmented_read_after(&opened, after, limit)
}

fn active_nonempty(log: &SegmentedLog) -> bool {
    log.active.bytes.len() > HEADER_LEN
}

fn needs_rotate(log: &SegmentedLog, next_seq: Option<u64>, frame_len: usize) -> bool {
    active_nonempty(log)
        && log.active.bytes.len() + frame_len > log.max_segment_bytes
        && next_seq.is_some()
}

pub fn rotate(log: &SegmentedLog, active_state: &LogState) -> Result<SegmentedLog, LogError> {
    if !active_nonempty(log) {
        return Err(LogError::CorruptBody);
    }
    let Some(next) = active_state.next_seq() else {
        return Err(LogError::SeqGap);
    };
    let mut closed = log.closed.clone();
    closed.push(log.active.clone());
    Ok(SegmentedLog {
        closed,
        active: empty_segment_file(next),
        max_segment_bytes: log.max_segment_bytes,
    })
}

fn append_active_bytes(active: &SegmentFile, events: &[Event]) -> SegmentFile {
    let mut bytes = active.bytes.clone();
    bytes.extend_from_slice(&encode_frame(events));
    SegmentFile {
        file_seq: active.file_seq,
        bytes,
    }
}

pub fn append_segments(log: &SegmentedLog, inputs: &[Input]) -> Result<SegmentedLog, LogError> {
    let files = segment_files(log);
    let flat = decode_segments(&files)?;
    let appended = step_append_batch(&flat, inputs)?;
    let events = appended
        .events()
        .into_iter()
        .skip(flat.events().len())
        .collect::<Vec<_>>();
    let frame_len = encode_frame(&events).len();
    if needs_rotate(log, flat.next_seq(), frame_len) {
        let rotated = rotate(log, &flat)?;
        Ok(SegmentedLog {
            closed: rotated.closed,
            active: append_active_bytes(&rotated.active, &events),
            max_segment_bytes: rotated.max_segment_bytes,
        })
    } else {
        Ok(SegmentedLog {
            closed: log.closed.clone(),
            active: append_active_bytes(&log.active, &events),
            max_segment_bytes: log.max_segment_bytes,
        })
    }
}

pub const MAX_SNAPSHOT_LEN: usize = 256 * 1024 * 1024;
pub const SNAPSHOT_HEADER_LEN: usize = 32;
pub const SNAPSHOT_TRAILER_LEN: usize = 4;
pub const SNAPSHOT_MAGIC: &[u8; 8] = b"FLYG_SNP";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SnapshotError {
    CorruptSnapshot,
    Log(LogError),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Snapshot {
    pub through_seq: u64,
    pub payload: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SnapshotStore {
    pub log: SegmentedLog,
    pub snapshot: Option<Vec<u8>>,
    pub tmp: Option<Vec<u8>>,
}

pub fn empty_snapshot_store(max_segment_bytes: usize) -> SnapshotStore {
    SnapshotStore {
        log: empty_segmented_log(max_segment_bytes),
        snapshot: None,
        tmp: None,
    }
}

fn snapshot_header_prefix(through_seq: u64, payload_len: u32) -> Vec<u8> {
    let mut pre = Vec::with_capacity(28);
    pre.extend_from_slice(SNAPSHOT_MAGIC);
    pre.extend_from_slice(&1u32.to_le_bytes());
    pre.extend_from_slice(&0u32.to_le_bytes());
    pre.extend_from_slice(&through_seq.to_le_bytes());
    pre.extend_from_slice(&payload_len.to_le_bytes());
    pre
}

pub fn encode_snapshot(snap: &Snapshot) -> Vec<u8> {
    let payload_len = snap.payload.len() as u32;
    let pre = snapshot_header_prefix(snap.through_seq, payload_len);
    let mut hdr = pre.clone();
    hdr.extend_from_slice(&crc32c(&pre).to_le_bytes());
    let mut body = hdr;
    body.extend_from_slice(&snap.payload);
    let crc = crc32c(&body);
    body.extend_from_slice(&crc.to_le_bytes());
    body
}

fn decode_snapshot_header(bs: &[u8]) -> Result<(u64, u32, &[u8]), SnapshotError> {
    if bs.len() < SNAPSHOT_HEADER_LEN {
        return Err(SnapshotError::CorruptSnapshot);
    }
    let hdr = &bs[..SNAPSHOT_HEADER_LEN];
    let rest = &bs[SNAPSHOT_HEADER_LEN..];
    if &hdr[..8] != SNAPSHOT_MAGIC {
        return Err(SnapshotError::CorruptSnapshot);
    }
    let ver = u32::from_le_bytes([hdr[8], hdr[9], hdr[10], hdr[11]]);
    if ver != 1 {
        return Err(SnapshotError::CorruptSnapshot);
    }
    let flags = u32::from_le_bytes([hdr[12], hdr[13], hdr[14], hdr[15]]);
    if flags != 0 {
        return Err(SnapshotError::CorruptSnapshot);
    }
    let mut seq_raw = [0u8; 8];
    seq_raw.copy_from_slice(&hdr[16..24]);
    let through_seq = u64::from_le_bytes(seq_raw);
    let payload_len = u32::from_le_bytes([hdr[24], hdr[25], hdr[26], hdr[27]]);
    let crc = u32::from_le_bytes([hdr[28], hdr[29], hdr[30], hdr[31]]);
    if crc != crc32c(&hdr[..28]) {
        return Err(SnapshotError::CorruptSnapshot);
    }
    if payload_len as usize > MAX_SNAPSHOT_LEN {
        return Err(SnapshotError::CorruptSnapshot);
    }
    Ok((through_seq, payload_len, rest))
}

pub fn decode_snapshot(bs: &[u8]) -> Result<Snapshot, SnapshotError> {
    let (through_seq, payload_len, rest) = decode_snapshot_header(bs)?;
    let n = payload_len as usize;
    if bs.len() != SNAPSHOT_HEADER_LEN + n + SNAPSHOT_TRAILER_LEN {
        return Err(SnapshotError::CorruptSnapshot);
    }
    if rest.len() < n + SNAPSHOT_TRAILER_LEN {
        return Err(SnapshotError::CorruptSnapshot);
    }
    let payload = rest[..n].to_vec();
    let trailer = &rest[n..];
    if trailer.len() != 4 {
        return Err(SnapshotError::CorruptSnapshot);
    }
    let crc = u32::from_le_bytes([trailer[0], trailer[1], trailer[2], trailer[3]]);
    let mut body = bs[..SNAPSHOT_HEADER_LEN].to_vec();
    body.extend_from_slice(&payload);
    if crc != crc32c(&body) {
        return Err(SnapshotError::CorruptSnapshot);
    }
    Ok(Snapshot {
        through_seq,
        payload,
    })
}

pub fn validate_snapshot(snap: &Snapshot, last_seq: u64) -> Result<Snapshot, SnapshotError> {
    if snap.through_seq > last_seq {
        Err(SnapshotError::CorruptSnapshot)
    } else {
        Ok(snap.clone())
    }
}

pub fn load_snapshot(
    snap_bytes: Option<&[u8]>,
    last_seq: u64,
) -> Result<Option<Snapshot>, SnapshotError> {
    match snap_bytes {
        None => Ok(None),
        Some(bs) => {
            let snap = decode_snapshot(bs)?;
            Ok(Some(validate_snapshot(&snap, last_seq)?))
        }
    }
}

pub fn write_snapshot(last_seq: u64, snap: &Snapshot) -> Result<Vec<u8>, SnapshotError> {
    if snap.through_seq > last_seq {
        return Err(SnapshotError::CorruptSnapshot);
    }
    if snap.payload.len() > MAX_SNAPSHOT_LEN {
        return Err(SnapshotError::CorruptSnapshot);
    }
    Ok(encode_snapshot(snap))
}

pub fn save_snapshot(
    store: &SnapshotStore,
    through_seq: u64,
    payload: &[u8],
) -> Result<SnapshotStore, SnapshotError> {
    let flat = decode_segments(&segment_files(&store.log)).map_err(SnapshotError::Log)?;
    let bytes = write_snapshot(
        flat.last_seq(),
        &Snapshot {
            through_seq,
            payload: payload.to_vec(),
        },
    )?;
    Ok(SnapshotStore {
        log: store.log.clone(),
        snapshot: Some(bytes),
        tmp: None,
    })
}

fn snapshot_acceptable(bs: &[u8], last_seq: u64) -> bool {
    matches!(load_snapshot(Some(bs), last_seq), Ok(Some(_)))
}

pub fn repair_snapshot(snap_bytes: Option<&[u8]>, last_seq: u64) -> Option<Vec<u8>> {
    match snap_bytes {
        None => None,
        Some(bs) => {
            if snapshot_acceptable(bs, last_seq) {
                Some(bs.to_vec())
            } else {
                None
            }
        }
    }
}

pub fn repair_snapshot_store(store: &SnapshotStore) -> Result<SnapshotStore, SnapshotError> {
    let (files, _) = repair_segments(&segment_files(&store.log)).map_err(SnapshotError::Log)?;
    let Some(active) = files.last().cloned() else {
        return Err(SnapshotError::Log(LogError::CorruptHeader));
    };
    let closed = files[..files.len() - 1].to_vec();
    let flat = decode_segments(&files).map_err(SnapshotError::Log)?;
    Ok(SnapshotStore {
        log: SegmentedLog {
            closed,
            active,
            max_segment_bytes: store.log.max_segment_bytes,
        },
        snapshot: repair_snapshot(store.snapshot.as_deref(), flat.last_seq()),
        tmp: None,
    })
}

pub fn replay_plan(
    files: &[SegmentFile],
    snap_bytes: Option<&[u8]>,
) -> Result<(Option<Snapshot>, Vec<Event>), SnapshotError> {
    let flat = decode_segments(files).map_err(SnapshotError::Log)?;
    let loaded = load_snapshot(snap_bytes, flat.last_seq())?;
    let after = loaded.as_ref().map(|s| s.through_seq).unwrap_or(0);
    let tail =
        read_after_segments(files, after, flat.events().len()).map_err(SnapshotError::Log)?;
    Ok((loaded, tail))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReaderError {
    ReopenRequired,
    Log(LogError),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReaderState {
    pub closed: Vec<OpenSegment>,
    pub active: OpenSegment,
    pub cached_write_offset: usize,
    pub observed: Vec<Event>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WriterState {
    pub closed: Vec<SegmentFile>,
    pub active_seq: u64,
    pub cached_write_offset: usize,
}

pub fn open_writer(store: &SnapshotStore) -> WriterState {
    WriterState {
        closed: store.log.closed.clone(),
        active_seq: store.log.active.file_seq,
        cached_write_offset: store.log.active.bytes.len(),
    }
}

pub fn refresh_writer(
    writer: &WriterState,
    store: &SnapshotStore,
) -> Result<WriterState, ReaderError> {
    if store.log.active.file_seq == writer.active_seq {
        if store.log.active.bytes.len() < writer.cached_write_offset {
            Err(ReaderError::ReopenRequired)
        } else {
            Ok(open_writer(store))
        }
    } else if writer.closed.len() < store.log.closed.len() {
        Ok(open_writer(store))
    } else {
        Err(ReaderError::Log(LogError::CorruptHeader))
    }
}

pub fn reader_opened(reader: &ReaderState) -> Vec<OpenSegment> {
    let mut opened = reader.closed.clone();
    opened.push(reader.active.clone());
    opened
}

pub fn reader_from_opened(opened: &[OpenSegment]) -> Result<ReaderState, LogError> {
    let Some(active) = opened.last().cloned() else {
        return Err(LogError::CorruptHeader);
    };
    let closed = opened[..opened.len() - 1].to_vec();
    let states: Vec<LogState> = opened.iter().map(|s| s.state.clone()).collect();
    Ok(ReaderState {
        cached_write_offset: active.file.bytes.len(),
        observed: flatten_states(&states).events(),
        closed,
        active,
    })
}

pub fn open_reader(files: &[SegmentFile]) -> Result<ReaderState, LogError> {
    let opened = open_segments(files)?;
    reader_from_opened(&opened)
}

fn is_tmp_name(name: &str) -> bool {
    name.ends_with(".tmp")
}

fn is_fglog_name(name: &str) -> bool {
    name.ends_with(".fglog")
}

pub fn discover_reader_segments(named: &[(String, Vec<u8>)]) -> Result<Vec<SegmentFile>, LogError> {
    let mut files = Vec::new();
    for (name, bytes) in named {
        if is_tmp_name(name) || !is_fglog_name(name) {
            continue;
        }
        let Some(seq) = parse_reader_segment_name(name) else {
            return Err(LogError::CorruptHeader);
        };
        files.push(SegmentFile {
            file_seq: seq,
            bytes: bytes.clone(),
        });
    }
    files.sort_by_key(|f| f.file_seq);
    Ok(files)
}

fn parse_reader_segment_name(name: &str) -> Option<u64> {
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

pub fn log_named(store: &SnapshotStore, extras: &[(String, Vec<u8>)]) -> Vec<(String, Vec<u8>)> {
    let mut named: Vec<(String, Vec<u8>)> = segment_files(&store.log)
        .into_iter()
        .map(|f| (segment_file_name(f.file_seq), f.bytes))
        .collect();
    named.extend(extras.iter().cloned());
    named
}

pub fn open_reader_disk(
    store: &SnapshotStore,
    extras: &[(String, Vec<u8>)],
) -> Result<ReaderState, LogError> {
    let files = discover_reader_segments(&log_named(store, extras))?;
    open_reader(&files)
}

fn scan_tail_frames(
    opened: &OpenSegment,
    bytes: &[u8],
) -> Result<(Vec<Vec<Event>>, Vec<FrameEntry>), LogError> {
    let valid = opened.index.tail.valid_bytes;
    if bytes.len() < valid {
        return Err(LogError::CorruptBody);
    }
    if bytes.get(..valid) != Some(opened.file.bytes.as_slice()) {
        return Err(LogError::CorruptBody);
    }
    let rest = &bytes[valid..];
    let mut expected = opened.index.tail.next_seq;
    let mut last_ts = opened.index.tail.last_ts;
    let mut batches = Vec::new();
    let mut entries = Vec::new();
    let mut offset = valid;
    let mut cursor = rest;
    loop {
        match read_frame(expected, last_ts, cursor) {
            FrameRead::Eof => break,
            FrameRead::Torn => return Err(LogError::CorruptBody),
            FrameRead::Bad(err) => return Err(err),
            FrameRead::Got(events, next) => {
                let consumed = cursor.len() - next.len();
                entries.push(mk_entry(&events, offset, consumed));
                expected = next_seq_after(&events);
                last_ts = last_ts_after(last_ts, &events);
                offset += consumed;
                batches.push(events);
                cursor = next;
            }
        }
    }
    Ok((batches, entries))
}

pub fn append_scan(opened: &OpenSegment, bytes: &[u8]) -> Result<OpenSegment, LogError> {
    let (batches, entries) = scan_tail_frames(opened, bytes)?;
    let mut state_batches = opened.state.batches.clone();
    state_batches.extend(batches);
    let state = LogState {
        first_seq: opened.state.first_seq,
        batches: state_batches,
    };
    let mut index_entries = opened.index.entries.clone();
    index_entries.extend(entries);
    Ok(OpenSegment {
        file: SegmentFile {
            file_seq: opened.file.file_seq,
            bytes: bytes.to_vec(),
        },
        index: FrameIndex {
            first_seq: opened.index.first_seq,
            entries: index_entries,
            tail: index_tail(opened.state.first_seq, &state.batches, bytes.len()),
        },
        state,
    })
}

fn closed_files_match(cached: &[OpenSegment], files: &[SegmentFile]) -> bool {
    if files.len() < cached.len() {
        return false;
    }
    cached
        .iter()
        .zip(files.iter())
        .all(|(opened, file)| opened.file == *file)
}

pub fn refresh_reader(
    reader: &ReaderState,
    files: &[SegmentFile],
) -> Result<ReaderState, ReaderError> {
    let mut ordered = files.to_vec();
    ordered.sort_by_key(|f| f.file_seq);
    if ordered.len() < reader.closed.len() + 1 {
        return Err(ReaderError::Log(LogError::CorruptHeader));
    }
    if !closed_files_match(&reader.closed, &ordered) {
        return Err(ReaderError::Log(LogError::CorruptBody));
    }
    let current = &ordered[reader.closed.len()];
    let newer = &ordered[reader.closed.len() + 1..];
    if current.file_seq != reader.active.file.file_seq {
        return Err(ReaderError::Log(LogError::CorruptHeader));
    }
    if current.bytes.len() < reader.cached_write_offset {
        return Err(ReaderError::ReopenRequired);
    }
    let scanned = append_scan(&reader.active, &current.bytes).map_err(ReaderError::Log)?;
    let mut opened = reader.closed.clone();
    opened.push(scanned);
    if !newer.is_empty() {
        for file in newer {
            opened.push(decode_named_segment(file).map_err(ReaderError::Log)?);
        }
        let states: Vec<LogState> = opened.iter().map(|s| s.state.clone()).collect();
        if !chain_ok(&states) {
            return Err(ReaderError::Log(chain_error(&states)));
        }
    }
    reader_from_opened(&opened).map_err(ReaderError::Log)
}

pub fn refresh_reader_disk(
    reader: &ReaderState,
    store: &SnapshotStore,
    extras: &[(String, Vec<u8>)],
) -> Result<ReaderState, ReaderError> {
    let files = discover_reader_segments(&log_named(store, extras)).map_err(ReaderError::Log)?;
    refresh_reader(reader, &files)
}

pub fn reader_read_after(
    reader: &ReaderState,
    after: u64,
    limit: usize,
) -> Result<Vec<Event>, LogError> {
    segmented_read_after(&reader_opened(reader), after, limit)
}

pub fn reader_load_snapshot(
    reader: &ReaderState,
    snap_bytes: Option<&[u8]>,
) -> Result<(Option<Snapshot>, Vec<Event>), SnapshotError> {
    let states: Vec<LogState> = reader_opened(reader)
        .iter()
        .map(|s| s.state.clone())
        .collect();
    let flat = flatten_states(&states);
    let loaded = load_snapshot(snap_bytes, flat.last_seq())?;
    let after = loaded.as_ref().map(|s| s.through_seq).unwrap_or(0);
    let tail =
        reader_read_after(reader, after, reader.observed.len()).map_err(SnapshotError::Log)?;
    Ok((loaded, tail))
}
