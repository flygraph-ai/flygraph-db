#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EventRow {
    pub event_id: u64,
    pub recorded_at: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VocabAction {
    Add,
    Retire,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VocabRow {
    pub event_id: u64,
    pub kind: String,
    pub action: VocabAction,
    pub version: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NodeRow {
    pub event_id: u64,
    pub node_id: String,
    pub kind: String,
    pub value: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EdgeRow {
    pub event_id: u64,
    pub edge_id: String,
    pub src_node_id: String,
    pub dst_node_id: String,
    pub kind: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimRow {
    pub event_id: u64,
    pub claim_id: String,
    pub node_id: String,
    pub holder: String,
    pub kind: String,
    pub expires_at: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GraphState {
    pub events: Vec<EventRow>,
    pub vocab: Vec<VocabRow>,
    pub nodes: Vec<NodeRow>,
    pub edges: Vec<EdgeRow>,
    pub claims: Vec<ClaimRow>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WriteOp {
    AddKind {
        kind: String,
    },
    RetireKind {
        kind: String,
    },
    RecordNode {
        node_id: String,
        kind: String,
        value: Option<String>,
    },
    RecordEdge {
        edge_id: String,
        src: String,
        dst: String,
        kind: String,
    },
    AcquireClaim {
        node_id: String,
        holder: String,
        expires_at: i64,
        claim_id: String,
    },
    RetireClaim {
        claim_id: String,
    },
    TransferClaim {
        old_claim_id: String,
        new_holder: String,
        new_expires_at: i64,
        new_claim_id: String,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StoreError {
    InvariantViolation(String),
    ClaimConflict(String),
    NotFound(String),
}

pub const K_RETIRED: &str = "flygraph:retired";
pub const K_LEASE: &str = "flygraph:lease";

fn max_ts(a: i64, b: i64) -> i64 {
    if a <= b { b } else { a }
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

fn encode_string(s: &str) -> Vec<u8> {
    let raw = s.as_bytes();
    let mut out = encode_u32(raw.len() as u32);
    out.extend_from_slice(raw);
    out
}

fn decode_string(bs: &[u8]) -> Option<(String, &[u8])> {
    let (n, rest) = decode_u32(bs)?;
    let n = n as usize;
    if rest.len() < n {
        return None;
    }
    let s = std::str::from_utf8(&rest[..n]).ok()?.to_string();
    Some((s, &rest[n..]))
}

fn encode_opt_string(v: &Option<String>) -> Vec<u8> {
    match v {
        None => vec![0],
        Some(s) => {
            let mut out = vec![1];
            out.extend(encode_string(s));
            out
        }
    }
}

fn decode_opt_string(bs: &[u8]) -> Option<(Option<String>, &[u8])> {
    let tag = *bs.first()?;
    if tag == 0 {
        Some((None, &bs[1..]))
    } else if tag == 1 {
        let (s, rest) = decode_string(&bs[1..])?;
        Some((Some(s), rest))
    } else {
        None
    }
}

fn encode_action(a: VocabAction) -> Vec<u8> {
    match a {
        VocabAction::Add => vec![0],
        VocabAction::Retire => vec![1],
    }
}

fn decode_action(bs: &[u8]) -> Option<(VocabAction, &[u8])> {
    let tag = *bs.first()?;
    if tag == 0 {
        Some((VocabAction::Add, &bs[1..]))
    } else if tag == 1 {
        Some((VocabAction::Retire, &bs[1..]))
    } else {
        None
    }
}

pub fn encode_graph_op(op: &WriteOp) -> Vec<u8> {
    match op {
        WriteOp::AddKind { kind } => {
            let mut out = vec![0];
            out.extend(encode_string(kind));
            out
        }
        WriteOp::RetireKind { kind } => {
            let mut out = vec![1];
            out.extend(encode_string(kind));
            out
        }
        WriteOp::RecordNode {
            node_id,
            kind,
            value,
        } => {
            let mut out = vec![2];
            out.extend(encode_string(node_id));
            out.extend(encode_string(kind));
            out.extend(encode_opt_string(value));
            out
        }
        WriteOp::RecordEdge {
            edge_id,
            src,
            dst,
            kind,
        } => {
            let mut out = vec![3];
            out.extend(encode_string(edge_id));
            out.extend(encode_string(src));
            out.extend(encode_string(dst));
            out.extend(encode_string(kind));
            out
        }
        WriteOp::AcquireClaim {
            node_id,
            holder,
            expires_at,
            claim_id,
        } => {
            let mut out = vec![4];
            out.extend(encode_string(node_id));
            out.extend(encode_string(holder));
            out.extend(encode_i64(*expires_at));
            out.extend(encode_string(claim_id));
            out
        }
        WriteOp::RetireClaim { claim_id } => {
            let mut out = vec![5];
            out.extend(encode_string(claim_id));
            out
        }
        WriteOp::TransferClaim {
            old_claim_id,
            new_holder,
            new_expires_at,
            new_claim_id,
        } => {
            let mut out = vec![6];
            out.extend(encode_string(old_claim_id));
            out.extend(encode_string(new_holder));
            out.extend(encode_i64(*new_expires_at));
            out.extend(encode_string(new_claim_id));
            out
        }
    }
}

fn decode_graph_op_rest(bs: &[u8]) -> Option<(WriteOp, &[u8])> {
    let tag = *bs.first()?;
    let rest = &bs[1..];
    match tag {
        0 => {
            let (kind, r) = decode_string(rest)?;
            Some((WriteOp::AddKind { kind }, r))
        }
        1 => {
            let (kind, r) = decode_string(rest)?;
            Some((WriteOp::RetireKind { kind }, r))
        }
        2 => {
            let (node_id, r1) = decode_string(rest)?;
            let (kind, r2) = decode_string(r1)?;
            let (value, r3) = decode_opt_string(r2)?;
            Some((
                WriteOp::RecordNode {
                    node_id,
                    kind,
                    value,
                },
                r3,
            ))
        }
        3 => {
            let (edge_id, r1) = decode_string(rest)?;
            let (src, r2) = decode_string(r1)?;
            let (dst, r3) = decode_string(r2)?;
            let (kind, r4) = decode_string(r3)?;
            Some((
                WriteOp::RecordEdge {
                    edge_id,
                    src,
                    dst,
                    kind,
                },
                r4,
            ))
        }
        4 => {
            let (node_id, r1) = decode_string(rest)?;
            let (holder, r2) = decode_string(r1)?;
            let (expires_at, r3) = decode_i64(r2)?;
            let (claim_id, r4) = decode_string(r3)?;
            Some((
                WriteOp::AcquireClaim {
                    node_id,
                    holder,
                    expires_at,
                    claim_id,
                },
                r4,
            ))
        }
        5 => {
            let (claim_id, r) = decode_string(rest)?;
            Some((WriteOp::RetireClaim { claim_id }, r))
        }
        6 => {
            let (old_claim_id, r1) = decode_string(rest)?;
            let (new_holder, r2) = decode_string(r1)?;
            let (new_expires_at, r3) = decode_i64(r2)?;
            let (new_claim_id, r4) = decode_string(r3)?;
            Some((
                WriteOp::TransferClaim {
                    old_claim_id,
                    new_holder,
                    new_expires_at,
                    new_claim_id,
                },
                r4,
            ))
        }
        _ => None,
    }
}

pub fn decode_graph_op(bs: &[u8]) -> Option<WriteOp> {
    match decode_graph_op_rest(bs) {
        Some((op, [])) => Some(op),
        _ => None,
    }
}

fn encode_event_row(r: &EventRow) -> Vec<u8> {
    let mut out = encode_u64(r.event_id);
    out.extend(encode_i64(r.recorded_at));
    out
}

fn decode_event_row(bs: &[u8]) -> Option<(EventRow, &[u8])> {
    let (event_id, r1) = decode_u64(bs)?;
    let (recorded_at, r2) = decode_i64(r1)?;
    Some((
        EventRow {
            event_id,
            recorded_at,
        },
        r2,
    ))
}

fn encode_vocab_row(r: &VocabRow) -> Vec<u8> {
    let mut out = encode_u64(r.event_id);
    out.extend(encode_string(&r.kind));
    out.extend(encode_action(r.action));
    out.extend(encode_u64(r.version));
    out
}

fn decode_vocab_row(bs: &[u8]) -> Option<(VocabRow, &[u8])> {
    let (event_id, r1) = decode_u64(bs)?;
    let (kind, r2) = decode_string(r1)?;
    let (action, r3) = decode_action(r2)?;
    let (version, r4) = decode_u64(r3)?;
    Some((
        VocabRow {
            event_id,
            kind,
            action,
            version,
        },
        r4,
    ))
}

fn encode_node_row(r: &NodeRow) -> Vec<u8> {
    let mut out = encode_u64(r.event_id);
    out.extend(encode_string(&r.node_id));
    out.extend(encode_string(&r.kind));
    out.extend(encode_opt_string(&r.value));
    out
}

fn decode_node_row(bs: &[u8]) -> Option<(NodeRow, &[u8])> {
    let (event_id, r1) = decode_u64(bs)?;
    let (node_id, r2) = decode_string(r1)?;
    let (kind, r3) = decode_string(r2)?;
    let (value, r4) = decode_opt_string(r3)?;
    Some((
        NodeRow {
            event_id,
            node_id,
            kind,
            value,
        },
        r4,
    ))
}

fn encode_edge_row(r: &EdgeRow) -> Vec<u8> {
    let mut out = encode_u64(r.event_id);
    out.extend(encode_string(&r.edge_id));
    out.extend(encode_string(&r.src_node_id));
    out.extend(encode_string(&r.dst_node_id));
    out.extend(encode_string(&r.kind));
    out
}

fn decode_edge_row(bs: &[u8]) -> Option<(EdgeRow, &[u8])> {
    let (event_id, r1) = decode_u64(bs)?;
    let (edge_id, r2) = decode_string(r1)?;
    let (src_node_id, r3) = decode_string(r2)?;
    let (dst_node_id, r4) = decode_string(r3)?;
    let (kind, r5) = decode_string(r4)?;
    Some((
        EdgeRow {
            event_id,
            edge_id,
            src_node_id,
            dst_node_id,
            kind,
        },
        r5,
    ))
}

fn encode_claim_row(r: &ClaimRow) -> Vec<u8> {
    let mut out = encode_u64(r.event_id);
    out.extend(encode_string(&r.claim_id));
    out.extend(encode_string(&r.node_id));
    out.extend(encode_string(&r.holder));
    out.extend(encode_string(&r.kind));
    out.extend(encode_i64(r.expires_at));
    out
}

fn decode_claim_row(bs: &[u8]) -> Option<(ClaimRow, &[u8])> {
    let (event_id, r1) = decode_u64(bs)?;
    let (claim_id, r2) = decode_string(r1)?;
    let (node_id, r3) = decode_string(r2)?;
    let (holder, r4) = decode_string(r3)?;
    let (kind, r5) = decode_string(r4)?;
    let (expires_at, r6) = decode_i64(r5)?;
    Some((
        ClaimRow {
            event_id,
            claim_id,
            node_id,
            holder,
            kind,
            expires_at,
        },
        r6,
    ))
}

fn encode_list<T>(rows: &[T], enc: fn(&T) -> Vec<u8>) -> Vec<u8> {
    let mut out = encode_u32(rows.len() as u32);
    for row in rows {
        out.extend(enc(row));
    }
    out
}

type RowDecoder<T> = fn(&[u8]) -> Option<(T, &[u8])>;

fn decode_list<T>(bs: &[u8], dec: RowDecoder<T>) -> Option<(Vec<T>, &[u8])> {
    let (n, mut rest) = decode_u32(bs)?;
    let mut rows = Vec::new();
    for _ in 0..n {
        let (row, next) = dec(rest)?;
        rows.push(row);
        rest = next;
    }
    Some((rows, rest))
}

pub fn encode_graph_state(s: &GraphState) -> Vec<u8> {
    let mut out = encode_list(&s.events, encode_event_row);
    out.extend(encode_list(&s.vocab, encode_vocab_row));
    out.extend(encode_list(&s.nodes, encode_node_row));
    out.extend(encode_list(&s.edges, encode_edge_row));
    out.extend(encode_list(&s.claims, encode_claim_row));
    out
}

fn consecutive_event_ids(events: &[EventRow]) -> bool {
    let n = events.len() as u64;
    events
        .iter()
        .enumerate()
        .all(|(i, event)| event.event_id == n - i as u64)
}

pub fn decode_graph_state(bs: &[u8]) -> Option<GraphState> {
    let (events, r1) = decode_list(bs, decode_event_row)?;
    let (vocab, r2) = decode_list(r1, decode_vocab_row)?;
    let (nodes, r3) = decode_list(r2, decode_node_row)?;
    let (edges, r4) = decode_list(r3, decode_edge_row)?;
    let (claims, r5) = decode_list(r4, decode_claim_row)?;
    if r5.is_empty() && consecutive_event_ids(&events) {
        Some(GraphState {
            events,
            vocab,
            nodes,
            edges,
            claims,
        })
    } else {
        None
    }
}

pub fn implicit_genesis(t0: i64) -> GraphState {
    GraphState {
        events: vec![EventRow {
            event_id: 1,
            recorded_at: t0,
        }],
        vocab: vec![
            VocabRow {
                event_id: 1,
                kind: K_LEASE.into(),
                action: VocabAction::Add,
                version: 1,
            },
            VocabRow {
                event_id: 1,
                kind: K_RETIRED.into(),
                action: VocabAction::Add,
                version: 1,
            },
        ],
        nodes: Vec::new(),
        edges: Vec::new(),
        claims: Vec::new(),
    }
}

impl GraphState {
    pub fn last_event_id(&self) -> u64 {
        self.events.first().map(|e| e.event_id).unwrap_or(0)
    }

    pub fn last_recorded_at(&self) -> i64 {
        self.events.first().map(|e| e.recorded_at).unwrap_or(0)
    }

    pub fn vocab_version(&self) -> u64 {
        self.vocab.first().map(|v| v.version).unwrap_or(0)
    }

    pub fn kind_exists(&self, k: &str) -> bool {
        self.vocab.iter().any(|v| v.kind == k)
    }

    pub fn kind_retired(&self, k: &str) -> bool {
        self.vocab
            .iter()
            .any(|v| v.kind == k && v.action == VocabAction::Retire)
    }

    pub fn kind_active(&self, k: &str) -> bool {
        self.kind_exists(k) && !self.kind_retired(k)
    }

    pub fn node_exists(&self, nid: &str) -> bool {
        self.nodes.iter().any(|n| n.node_id == nid)
    }

    pub fn node_retired(&self, nid: &str) -> bool {
        self.nodes
            .iter()
            .any(|n| n.node_id == nid && n.kind == K_RETIRED)
    }

    pub fn edge_exists(&self, eid: &str) -> bool {
        self.edges.iter().any(|e| e.edge_id == eid)
    }

    pub fn edge_retired(&self, eid: &str) -> bool {
        self.edges
            .iter()
            .any(|e| e.edge_id == eid && e.kind == K_RETIRED)
    }

    pub fn edge_endpoints(&self, eid: &str) -> Option<(String, String)> {
        self.edges
            .iter()
            .find(|e| e.edge_id == eid)
            .map(|e| (e.src_node_id.clone(), e.dst_node_id.clone()))
    }

    pub fn edge_endpoints_mismatch(&self, eid: &str, src: &str, dst: &str) -> bool {
        match self.edge_endpoints(eid) {
            Some((esrc, edst)) => esrc != src || edst != dst,
            None => false,
        }
    }

    pub fn claim_exists(&self, cid: &str) -> bool {
        self.claims.iter().any(|c| c.claim_id == cid)
    }

    pub fn claim_retired(&self, cid: &str) -> bool {
        self.claims
            .iter()
            .any(|c| c.claim_id == cid && c.kind == K_RETIRED)
    }

    pub fn claim_lease(&self, cid: &str) -> Option<&ClaimRow> {
        self.claims
            .iter()
            .find(|c| c.claim_id == cid && c.kind == K_LEASE)
    }

    pub fn active_claims(&self, now: i64) -> Vec<ClaimRow> {
        self.claims
            .iter()
            .filter(|c| {
                c.kind == K_LEASE
                    && !self.claim_retired(&c.claim_id)
                    && !self.node_retired(&c.node_id)
                    && max_ts(self.last_recorded_at(), now) < c.expires_at
            })
            .cloned()
            .collect()
    }

    pub fn node_has_active_claim(&self, nid: &str, now: i64) -> bool {
        self.active_claims(now).iter().any(|c| c.node_id == nid)
    }

    pub fn active_vocabulary(&self) -> Vec<String> {
        self.vocab
            .iter()
            .filter(|v| v.action == VocabAction::Add && !self.kind_retired(&v.kind))
            .map(|v| v.kind.clone())
            .collect()
    }

    pub fn active_nodes(&self) -> Vec<NodeRow> {
        let mut seen = Vec::new();
        let mut out = Vec::new();
        for r in &self.nodes {
            if self.node_retired(&r.node_id)
                || seen
                    .iter()
                    .any(|s| s == &(r.node_id.clone(), r.kind.clone()))
            {
                continue;
            }
            seen.push((r.node_id.clone(), r.kind.clone()));
            out.push(r.clone());
        }
        out
    }

    pub fn active_edges(&self) -> Vec<EdgeRow> {
        let mut seen = Vec::new();
        let mut out = Vec::new();
        for r in &self.edges {
            if self.edge_retired(&r.edge_id) || seen.iter().any(|s| s == &r.edge_id) {
                seen.push(r.edge_id.clone());
                continue;
            }
            seen.push(r.edge_id.clone());
            if !self.node_retired(&r.src_node_id)
                && self.node_exists(&r.src_node_id)
                && !self.node_retired(&r.dst_node_id)
                && self.node_exists(&r.dst_node_id)
            {
                out.push(r.clone());
            }
        }
        out
    }
}

fn is_reserved(k: &str) -> bool {
    k.starts_with("flygraph:")
}

fn is_seed_kind(k: &str) -> bool {
    k == K_RETIRED || k == K_LEASE
}

fn next_event(s: &GraphState, now: i64) -> EventRow {
    EventRow {
        event_id: s.last_event_id() + 1,
        recorded_at: max_ts(s.last_recorded_at(), now),
    }
}

pub fn step(s: &GraphState, now: i64, op: &WriteOp) -> Result<(u64, GraphState), StoreError> {
    let ev = next_event(s, now);
    match op {
        WriteOp::AddKind { kind } => step_add_kind(s, ev, kind),
        WriteOp::RetireKind { kind } => step_retire_kind(s, ev, kind),
        WriteOp::RecordNode {
            node_id,
            kind,
            value,
        } => step_record_node(s, ev, node_id, kind, value),
        WriteOp::RecordEdge {
            edge_id,
            src,
            dst,
            kind,
        } => step_record_edge(s, ev, edge_id, src, dst, kind),
        WriteOp::AcquireClaim {
            node_id,
            holder,
            expires_at,
            claim_id,
        } => step_acquire_claim(s, ev, node_id, holder, *expires_at, claim_id),
        WriteOp::RetireClaim { claim_id } => step_retire_claim(s, ev, claim_id),
        WriteOp::TransferClaim {
            old_claim_id,
            new_holder,
            new_expires_at,
            new_claim_id,
        } => step_transfer_claim(
            s,
            ev,
            old_claim_id,
            new_holder,
            *new_expires_at,
            new_claim_id,
        ),
    }
}

fn push_event(s: &GraphState, ev: EventRow) -> GraphState {
    let mut events = vec![ev];
    events.extend(s.events.clone());
    GraphState {
        events,
        vocab: s.vocab.clone(),
        nodes: s.nodes.clone(),
        edges: s.edges.clone(),
        claims: s.claims.clone(),
    }
}

fn step_add_kind(
    s: &GraphState,
    ev: EventRow,
    kind: &str,
) -> Result<(u64, GraphState), StoreError> {
    if is_reserved(kind) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: kind name is reserved".into(),
        ));
    }
    if s.kind_retired(kind) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: cannot re-add retired kind".into(),
        ));
    }
    if s.kind_exists(kind) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: kind already exists".into(),
        ));
    }
    let mut next = push_event(s, ev.clone());
    next.vocab.insert(
        0,
        VocabRow {
            event_id: ev.event_id,
            kind: kind.into(),
            action: VocabAction::Add,
            version: s.vocab_version() + 1,
        },
    );
    Ok((ev.event_id, next))
}

fn step_retire_kind(
    s: &GraphState,
    ev: EventRow,
    kind: &str,
) -> Result<(u64, GraphState), StoreError> {
    if is_seed_kind(kind) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: seed kind is permanently locked".into(),
        ));
    }
    if !s.kind_exists(kind) {
        return Err(StoreError::NotFound("NOT_FOUND: unknown kind".into()));
    }
    if s.kind_retired(kind) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: kind already retired".into(),
        ));
    }
    let mut next = push_event(s, ev.clone());
    next.vocab.insert(
        0,
        VocabRow {
            event_id: ev.event_id,
            kind: kind.into(),
            action: VocabAction::Retire,
            version: s.vocab_version() + 1,
        },
    );
    Ok((ev.event_id, next))
}

fn step_record_node(
    s: &GraphState,
    ev: EventRow,
    nid: &str,
    kind: &str,
    value: &Option<String>,
) -> Result<(u64, GraphState), StoreError> {
    if !s.kind_active(kind) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: kind unknown or retired".into(),
        ));
    }
    if kind == K_LEASE {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: flygraph:lease cannot label a node or an edge".into(),
        ));
    }
    if s.node_retired(nid) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: node is permanently retired".into(),
        ));
    }
    if kind == K_RETIRED && !s.node_exists(nid) {
        return Err(StoreError::NotFound(
            "NOT_FOUND: cannot retire unknown node".into(),
        ));
    }
    if kind == K_RETIRED && value.is_some() {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: node retirement value must be None".into(),
        ));
    }
    let mut next = push_event(s, ev.clone());
    next.nodes.insert(
        0,
        NodeRow {
            event_id: ev.event_id,
            node_id: nid.into(),
            kind: kind.into(),
            value: value.clone(),
        },
    );
    Ok((ev.event_id, next))
}

fn step_record_edge(
    s: &GraphState,
    ev: EventRow,
    eid: &str,
    src: &str,
    dst: &str,
    kind: &str,
) -> Result<(u64, GraphState), StoreError> {
    if !s.kind_active(kind) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: kind unknown or retired".into(),
        ));
    }
    if kind == K_LEASE {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: flygraph:lease cannot label a node or an edge".into(),
        ));
    }
    if s.edge_retired(eid) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: edge is permanently retired".into(),
        ));
    }
    if !s.node_exists(src) || !s.node_exists(dst) {
        return Err(StoreError::NotFound(
            "NOT_FOUND: edge endpoint node does not exist".into(),
        ));
    }
    if s.node_retired(src) || s.node_retired(dst) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: edge endpoint node is retired".into(),
        ));
    }
    if s.edge_endpoints_mismatch(eid, src, dst) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: edge endpoints are immutable".into(),
        ));
    }
    if kind == K_RETIRED && !s.edge_exists(eid) {
        return Err(StoreError::NotFound(
            "NOT_FOUND: cannot retire unknown edge".into(),
        ));
    }
    let mut next = push_event(s, ev.clone());
    next.edges.insert(
        0,
        EdgeRow {
            event_id: ev.event_id,
            edge_id: eid.into(),
            src_node_id: src.into(),
            dst_node_id: dst.into(),
            kind: kind.into(),
        },
    );
    Ok((ev.event_id, next))
}

fn step_acquire_claim(
    s: &GraphState,
    ev: EventRow,
    nid: &str,
    holder: &str,
    exp: i64,
    cid: &str,
) -> Result<(u64, GraphState), StoreError> {
    if !s.node_exists(nid) {
        return Err(StoreError::NotFound(
            "NOT_FOUND: claim target node does not exist".into(),
        ));
    }
    if s.node_retired(nid) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: cannot claim retired node".into(),
        ));
    }
    if s.claim_exists(cid) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: claim_id must be fresh".into(),
        ));
    }
    if exp <= ev.recorded_at {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: expires_at must be > recorded_at".into(),
        ));
    }
    if s.node_has_active_claim(nid, ev.recorded_at) {
        return Err(StoreError::ClaimConflict(
            "CONFLICT: node already holds an active lease".into(),
        ));
    }
    let mut next = push_event(s, ev.clone());
    next.claims.insert(
        0,
        ClaimRow {
            event_id: ev.event_id,
            claim_id: cid.into(),
            node_id: nid.into(),
            holder: holder.into(),
            kind: K_LEASE.into(),
            expires_at: exp,
        },
    );
    Ok((ev.event_id, next))
}

fn step_retire_claim(
    s: &GraphState,
    ev: EventRow,
    cid: &str,
) -> Result<(u64, GraphState), StoreError> {
    let Some(old) = s.claim_lease(cid) else {
        return Err(StoreError::NotFound("NOT_FOUND: unknown claim_id".into()));
    };
    if s.claim_retired(cid) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: claim already retired".into(),
        ));
    }
    let mut next = push_event(s, ev.clone());
    next.claims.insert(
        0,
        ClaimRow {
            event_id: ev.event_id,
            claim_id: cid.into(),
            node_id: old.node_id.clone(),
            holder: old.holder.clone(),
            kind: K_RETIRED.into(),
            expires_at: old.expires_at,
        },
    );
    Ok((ev.event_id, next))
}

fn step_transfer_claim(
    s: &GraphState,
    ev: EventRow,
    old_cid: &str,
    new_holder: &str,
    new_exp: i64,
    new_cid: &str,
) -> Result<(u64, GraphState), StoreError> {
    let Some(old) = s.claim_lease(old_cid) else {
        return Err(StoreError::NotFound("NOT_FOUND: unknown claim_id".into()));
    };
    if s.claim_retired(old_cid) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: claim already retired".into(),
        ));
    }
    if s.node_retired(&old.node_id) {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: target node is retired".into(),
        ));
    }
    if ev.recorded_at >= old.expires_at {
        return Err(StoreError::ClaimConflict(
            "CONFLICT: old claim expired at recorded_at".into(),
        ));
    }
    if s.claim_exists(new_cid) || new_cid == old_cid {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: new_claim_id must be fresh".into(),
        ));
    }
    if new_exp <= ev.recorded_at {
        return Err(StoreError::InvariantViolation(
            "INVARIANT: new_expires_at must be > recorded_at".into(),
        ));
    }
    let mut next = push_event(s, ev.clone());
    next.claims.insert(
        0,
        ClaimRow {
            event_id: ev.event_id,
            claim_id: old_cid.into(),
            node_id: old.node_id.clone(),
            holder: old.holder.clone(),
            kind: K_RETIRED.into(),
            expires_at: old.expires_at,
        },
    );
    next.claims.insert(
        0,
        ClaimRow {
            event_id: ev.event_id,
            claim_id: new_cid.into(),
            node_id: old.node_id.clone(),
            holder: new_holder.into(),
            kind: K_LEASE.into(),
            expires_at: new_exp,
        },
    );
    Ok((ev.event_id, next))
}

pub fn apply_payload(s: &GraphState, timestamp: i64, payload: &[u8]) -> GraphState {
    match decode_graph_op(payload) {
        None => s.clone(),
        Some(op) => match step(s, timestamp, &op) {
            Ok((_, next)) => next,
            Err(_) => s.clone(),
        },
    }
}

pub fn project_graph_state(t0: i64, events: &[super::Event]) -> GraphState {
    let mut state = implicit_genesis(t0);
    for e in events {
        state = apply_payload(&state, e.timestamp, &e.payload);
    }
    state
}

pub fn replay_core(t0: i64, ops: &[(i64, WriteOp)]) -> GraphState {
    let mut state = implicit_genesis(t0);
    for (now, op) in ops {
        if let Ok((_, next)) = step(&state, *now, op) {
            state = next;
        }
    }
    state
}
