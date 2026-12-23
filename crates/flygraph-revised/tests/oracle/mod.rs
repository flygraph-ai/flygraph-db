#![forbid(unsafe_code)]

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Kind(pub String);

impl Kind {
    pub fn name(&self) -> &str {
        &self.0
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Op {
    AddKind {
        kind: Kind,
    },
    RetireKind {
        kind: Kind,
    },
    CreateNode {
        kind: Kind,
        value: Option<String>,
    },
    LabelNode {
        node: u64,
        kind: Kind,
        value: Option<String>,
    },
    RetireNode {
        node: u64,
    },
    CreateEdge {
        src: u64,
        dst: u64,
        kind: Kind,
    },
    LabelEdge {
        edge: u64,
        kind: Kind,
    },
    RetireEdge {
        edge: u64,
    },
    AcquireClaim {
        node: u64,
        holder: String,
        expires_at: i64,
    },
    RetireClaim {
        claim: u64,
    },
    TransferClaim {
        old: u64,
        holder: String,
        expires_at: i64,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Record {
    Genesis,
    Op(Op),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RejectReason {
    TooLarge,
    IdsExhausted,
    ClockRewind,
    KindWasRetired,
    KindExists,
    KindUnknown,
    KindAlreadyRetired,
    KindInactive,
    NodeUnknown,
    NodeRetired,
    EdgeUnknown,
    EdgeRetired,
    EndpointUnknown,
    EndpointRetired,
    ClaimNodeUnknown,
    ClaimNodeRetired,
    ExpiryNotFuture,
    NodeHeld,
    ClaimUnknown,
    ClaimAlreadyRetired,
    TransferNodeRetired,
    ClaimExpired,
}

impl RejectReason {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::TooLarge => "tooLarge",
            Self::IdsExhausted => "idsExhausted",
            Self::ClockRewind => "clockRewind",
            Self::KindWasRetired => "kindWasRetired",
            Self::KindExists => "kindExists",
            Self::KindUnknown => "kindUnknown",
            Self::KindAlreadyRetired => "kindAlreadyRetired",
            Self::KindInactive => "kindInactive",
            Self::NodeUnknown => "nodeUnknown",
            Self::NodeRetired => "nodeRetired",
            Self::EdgeUnknown => "edgeUnknown",
            Self::EdgeRetired => "edgeRetired",
            Self::EndpointUnknown => "endpointUnknown",
            Self::EndpointRetired => "endpointRetired",
            Self::ClaimNodeUnknown => "claimNodeUnknown",
            Self::ClaimNodeRetired => "claimNodeRetired",
            Self::ExpiryNotFuture => "expiryNotFuture",
            Self::NodeHeld => "nodeHeld",
            Self::ClaimUnknown => "claimUnknown",
            Self::ClaimAlreadyRetired => "claimAlreadyRetired",
            Self::TransferNodeRetired => "transferNodeRetired",
            Self::ClaimExpired => "claimExpired",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    WrongSeq,
    Undecodable,
    MissingGenesis,
    RepeatedGenesis,
    Rejected(RejectReason),
}

impl Fault {
    pub fn render(self) -> String {
        match self {
            Self::WrongSeq => "wrongSeq".into(),
            Self::Undecodable => "undecodable".into(),
            Self::MissingGenesis => "missingGenesis".into(),
            Self::RepeatedGenesis => "repeatedGenesis".into(),
            Self::Rejected(reason) => format!("rejected {}", reason.as_str()),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Event {
    pub id: u64,
    pub time: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KindAction {
    Add,
    Retire,
}

impl KindAction {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Add => "add",
            Self::Retire => "retire",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KindRow {
    pub event_id: u64,
    pub kind: Kind,
    pub action: KindAction,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NodeEntry {
    Labeled { kind: Kind, value: Option<String> },
    Retired,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EdgeEntry {
    Linked { kind: Kind },
    Retired,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimStatus {
    Leased,
    Retired,
}

impl ClaimStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Leased => "leased",
            Self::Retired => "retired",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NodeRow {
    pub event_id: u64,
    pub node: u64,
    pub entry: NodeEntry,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EdgeRow {
    pub event_id: u64,
    pub edge: u64,
    pub src: u64,
    pub dst: u64,
    pub entry: EdgeEntry,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimRow {
    pub event_id: u64,
    pub claim: u64,
    pub node: u64,
    pub holder: String,
    pub status: ClaimStatus,
    pub expires_at: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    pub events: Vec<Event>,
    pub kinds: Vec<KindRow>,
    pub nodes: Vec<NodeRow>,
    pub edges: Vec<EdgeRow>,
    pub claims: Vec<ClaimRow>,
}

impl State {
    pub fn last_id(&self) -> u64 {
        self.events.last().map(|e| e.id).unwrap_or(0)
    }

    pub fn last_time(&self) -> i64 {
        self.events.last().map(|e| e.time).unwrap_or(0)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogEvent {
    pub sequence: u64,
    pub timestamp: i64,
    pub payload: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Outcome {
    pub state: Option<State>,
    pub fault: Option<(u64, Fault)>,
}

pub const FRAME_LIMIT: usize = 16_777_216;
pub const FRAME_COUNT_BYTES: usize = 4;
pub const RECORD_HEADER_BYTES: usize = 20;
pub const GENESIS_PAYLOAD_BYTES: usize = 1;
pub const MAX_PAYLOAD: usize = FRAME_LIMIT
    - FRAME_COUNT_BYTES
    - (RECORD_HEADER_BYTES + GENESIS_PAYLOAD_BYTES)
    - RECORD_HEADER_BYTES;
pub const MAX_EVENT_ID: u64 = i64::MAX as u64;

pub fn genesis(t0: i64) -> State {
    State {
        events: vec![Event { id: 1, time: t0 }],
        kinds: Vec::new(),
        nodes: Vec::new(),
        edges: Vec::new(),
        claims: Vec::new(),
    }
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

pub fn encode_record(record: &Record) -> Vec<u8> {
    match record {
        Record::Genesis => vec![0x10],
        Record::Op(op) => encode_op(op),
    }
}

fn encode_op(op: &Op) -> Vec<u8> {
    match op {
        Op::AddKind { kind } => tagged_string(0x11, kind.name()),
        Op::RetireKind { kind } => tagged_string(0x12, kind.name()),
        Op::CreateNode { kind, value } => {
            let mut out = tagged_string(0x13, kind.name());
            out.extend(encode_opt_string(value));
            out
        }
        Op::LabelNode { node, kind, value } => {
            let mut out = vec![0x14];
            out.extend(encode_u64(*node));
            out.extend(encode_string(kind.name()));
            out.extend(encode_opt_string(value));
            out
        }
        Op::RetireNode { node } => tagged_u64(0x15, *node),
        Op::CreateEdge { src, dst, kind } => {
            let mut out = vec![0x16];
            out.extend(encode_u64(*src));
            out.extend(encode_u64(*dst));
            out.extend(encode_string(kind.name()));
            out
        }
        Op::LabelEdge { edge, kind } => {
            let mut out = tagged_u64(0x17, *edge);
            out.extend(encode_string(kind.name()));
            out
        }
        Op::RetireEdge { edge } => tagged_u64(0x18, *edge),
        Op::AcquireClaim {
            node,
            holder,
            expires_at,
        } => tagged_claim(0x19, *node, holder, *expires_at),
        Op::RetireClaim { claim } => tagged_u64(0x1A, *claim),
        Op::TransferClaim {
            old,
            holder,
            expires_at,
        } => tagged_claim(0x1B, *old, holder, *expires_at),
    }
}

fn tagged_string(tag: u8, text: &str) -> Vec<u8> {
    let mut out = vec![tag];
    out.extend(encode_string(text));
    out
}

fn tagged_u64(tag: u8, id: u64) -> Vec<u8> {
    let mut out = vec![tag];
    out.extend(encode_u64(id));
    out
}

fn tagged_claim(tag: u8, id: u64, holder: &str, expires_at: i64) -> Vec<u8> {
    let mut out = tagged_u64(tag, id);
    out.extend(encode_string(holder));
    out.extend(encode_i64(expires_at));
    out
}

fn decode_body(tag: u8, rest: &[u8]) -> Option<(Record, &[u8])> {
    match tag {
        0x10 => Some((Record::Genesis, rest)),
        0x11 => decode_kind_op(rest, |kind| Op::AddKind { kind }),
        0x12 => decode_kind_op(rest, |kind| Op::RetireKind { kind }),
        0x13 => decode_create_node(rest),
        0x14 => decode_label_node(rest),
        0x15 => decode_u64_op(rest, |node| Op::RetireNode { node }),
        0x16 => decode_create_edge(rest),
        0x17 => decode_label_edge(rest),
        0x18 => decode_u64_op(rest, |edge| Op::RetireEdge { edge }),
        0x19 => decode_acquire_claim(rest),
        0x1A => decode_u64_op(rest, |claim| Op::RetireClaim { claim }),
        0x1B => decode_transfer_claim(rest),
        _ => None,
    }
}

fn decode_kind_op(rest: &[u8], wrap: fn(Kind) -> Op) -> Option<(Record, &[u8])> {
    let (name, tail) = decode_string(rest)?;
    Some((Record::Op(wrap(Kind(name))), tail))
}

fn decode_u64_op(rest: &[u8], wrap: fn(u64) -> Op) -> Option<(Record, &[u8])> {
    let (id, tail) = decode_u64(rest)?;
    Some((Record::Op(wrap(id)), tail))
}

fn decode_create_node(rest: &[u8]) -> Option<(Record, &[u8])> {
    let (name, after_kind) = decode_string(rest)?;
    let (value, tail) = decode_opt_string(after_kind)?;
    Some((
        Record::Op(Op::CreateNode {
            kind: Kind(name),
            value,
        }),
        tail,
    ))
}

fn decode_label_node(rest: &[u8]) -> Option<(Record, &[u8])> {
    let (node, after_node) = decode_u64(rest)?;
    let (name, after_kind) = decode_string(after_node)?;
    let (value, tail) = decode_opt_string(after_kind)?;
    Some((
        Record::Op(Op::LabelNode {
            node,
            kind: Kind(name),
            value,
        }),
        tail,
    ))
}

fn decode_create_edge(rest: &[u8]) -> Option<(Record, &[u8])> {
    let (src, after_src) = decode_u64(rest)?;
    let (dst, after_dst) = decode_u64(after_src)?;
    let (name, tail) = decode_string(after_dst)?;
    Some((
        Record::Op(Op::CreateEdge {
            src,
            dst,
            kind: Kind(name),
        }),
        tail,
    ))
}

fn decode_label_edge(rest: &[u8]) -> Option<(Record, &[u8])> {
    let (edge, after_edge) = decode_u64(rest)?;
    let (name, tail) = decode_string(after_edge)?;
    Some((
        Record::Op(Op::LabelEdge {
            edge,
            kind: Kind(name),
        }),
        tail,
    ))
}

fn decode_acquire_claim(rest: &[u8]) -> Option<(Record, &[u8])> {
    let (node, after_node) = decode_u64(rest)?;
    let (holder, after_holder) = decode_string(after_node)?;
    let (expires_at, tail) = decode_i64(after_holder)?;
    Some((
        Record::Op(Op::AcquireClaim {
            node,
            holder,
            expires_at,
        }),
        tail,
    ))
}

fn decode_transfer_claim(rest: &[u8]) -> Option<(Record, &[u8])> {
    let (old, after_old) = decode_u64(rest)?;
    let (holder, after_holder) = decode_string(after_old)?;
    let (expires_at, tail) = decode_i64(after_holder)?;
    Some((
        Record::Op(Op::TransferClaim {
            old,
            holder,
            expires_at,
        }),
        tail,
    ))
}

pub fn decode_record(bs: &[u8]) -> Option<Record> {
    if bs.len() > MAX_PAYLOAD {
        return None;
    }
    let tag = *bs.first()?;
    let (record, rest) = decode_body(tag, &bs[1..])?;
    if rest.is_empty() { Some(record) } else { None }
}

fn text_size(s: &str) -> usize {
    4 + s.len()
}

fn value_size(v: &Option<String>) -> usize {
    match v {
        None => 1,
        Some(s) => 1 + text_size(s),
    }
}

pub fn op_size(op: &Op) -> usize {
    match op {
        Op::AddKind { kind } | Op::RetireKind { kind } => 1 + text_size(kind.name()),
        Op::CreateNode { kind, value } => 1 + text_size(kind.name()) + value_size(value),
        Op::LabelNode { kind, value, .. } => 1 + 8 + text_size(kind.name()) + value_size(value),
        Op::RetireNode { .. } | Op::RetireEdge { .. } | Op::RetireClaim { .. } => 1 + 8,
        Op::CreateEdge { kind, .. } => 1 + 8 + 8 + text_size(kind.name()),
        Op::LabelEdge { kind, .. } => 1 + 8 + text_size(kind.name()),
        Op::AcquireClaim { holder, .. } | Op::TransferClaim { holder, .. } => {
            1 + 8 + text_size(holder) + 8
        }
    }
}

fn kind_known(kinds: &[KindRow], kind: &Kind) -> bool {
    kinds.iter().any(|r| r.kind == *kind)
}

fn kind_retired(kinds: &[KindRow], kind: &Kind) -> bool {
    kinds
        .iter()
        .any(|r| r.kind == *kind && r.action == KindAction::Retire)
}

fn node_known(nodes: &[NodeRow], node: u64) -> bool {
    nodes.iter().any(|r| r.node == node)
}

fn node_retired(nodes: &[NodeRow], node: u64) -> bool {
    nodes
        .iter()
        .any(|r| r.node == node && r.entry == NodeEntry::Retired)
}

fn edge_known(edges: &[EdgeRow], edge: u64) -> bool {
    edges.iter().any(|r| r.edge == edge)
}

fn edge_retired(edges: &[EdgeRow], edge: u64) -> bool {
    edges
        .iter()
        .any(|r| r.edge == edge && r.entry == EdgeEntry::Retired)
}

fn edge_endpoints(edges: &[EdgeRow], edge: u64) -> Option<(u64, u64)> {
    edges
        .iter()
        .find(|r| r.edge == edge)
        .map(|r| (r.src, r.dst))
}

fn stored_endpoint_retired(state: &State, edge: u64) -> bool {
    match edge_endpoints(&state.edges, edge) {
        None => false,
        Some((src, dst)) => node_retired(&state.nodes, src) || node_retired(&state.nodes, dst),
    }
}

fn claim_retired(claims: &[ClaimRow], claim: u64) -> bool {
    claims
        .iter()
        .any(|r| r.claim == claim && r.status == ClaimStatus::Retired)
}

fn lease_of(claims: &[ClaimRow], claim: u64) -> Option<&ClaimRow> {
    claims
        .iter()
        .find(|r| r.claim == claim && r.status == ClaimStatus::Leased)
}

fn node_held(claims: &[ClaimRow], node: u64, ts: i64) -> bool {
    claims.iter().any(|r| {
        r.node == node
            && r.status == ClaimStatus::Leased
            && !claim_retired(claims, r.claim)
            && ts < r.expires_at
    })
}

fn first_broken(rules: &[(RejectReason, bool)]) -> Option<RejectReason> {
    for (reason, broken) in rules {
        if *broken {
            return Some(*reason);
        }
    }
    None
}

fn limit_rules(state: &State, ts: i64, op: &Op) -> Vec<(RejectReason, bool)> {
    vec![
        (RejectReason::TooLarge, MAX_PAYLOAD < op_size(op)),
        (RejectReason::IdsExhausted, MAX_EVENT_ID <= state.last_id()),
        (RejectReason::ClockRewind, ts < state.last_time()),
    ]
}

fn kind_inactive(kinds: &[KindRow], kind: &Kind) -> bool {
    !kind_known(kinds, kind) || kind_retired(kinds, kind)
}

fn kind_rules(kinds: &[KindRow], op: &Op) -> Vec<(RejectReason, bool)> {
    match op {
        Op::AddKind { kind } => vec![
            (RejectReason::KindWasRetired, kind_retired(kinds, kind)),
            (RejectReason::KindExists, kind_known(kinds, kind)),
        ],
        Op::RetireKind { kind } => vec![
            (RejectReason::KindUnknown, !kind_known(kinds, kind)),
            (RejectReason::KindAlreadyRetired, kind_retired(kinds, kind)),
        ],
        Op::CreateNode { kind, .. }
        | Op::LabelNode { kind, .. }
        | Op::CreateEdge { kind, .. }
        | Op::LabelEdge { kind, .. } => {
            vec![(RejectReason::KindInactive, kind_inactive(kinds, kind))]
        }
        _ => Vec::new(),
    }
}

fn graph_rules(state: &State, ts: i64, op: &Op) -> Vec<(RejectReason, bool)> {
    match op {
        Op::AddKind { .. } | Op::RetireKind { .. } | Op::CreateNode { .. } => Vec::new(),
        Op::LabelNode { node, .. } | Op::RetireNode { node } => vec![
            (RejectReason::NodeUnknown, !node_known(&state.nodes, *node)),
            (RejectReason::NodeRetired, node_retired(&state.nodes, *node)),
        ],
        Op::CreateEdge { src, dst, .. } => vec![
            (
                RejectReason::EndpointUnknown,
                !node_known(&state.nodes, *src) || !node_known(&state.nodes, *dst),
            ),
            (
                RejectReason::EndpointRetired,
                node_retired(&state.nodes, *src) || node_retired(&state.nodes, *dst),
            ),
        ],
        Op::LabelEdge { edge, .. } => vec![
            (RejectReason::EdgeUnknown, !edge_known(&state.edges, *edge)),
            (RejectReason::EdgeRetired, edge_retired(&state.edges, *edge)),
            (
                RejectReason::EndpointRetired,
                stored_endpoint_retired(state, *edge),
            ),
        ],
        Op::RetireEdge { edge } => vec![
            (RejectReason::EdgeUnknown, !edge_known(&state.edges, *edge)),
            (RejectReason::EdgeRetired, edge_retired(&state.edges, *edge)),
        ],
        Op::AcquireClaim {
            node, expires_at, ..
        } => vec![
            (
                RejectReason::ClaimNodeUnknown,
                !node_known(&state.nodes, *node),
            ),
            (
                RejectReason::ClaimNodeRetired,
                node_retired(&state.nodes, *node),
            ),
            (RejectReason::ExpiryNotFuture, *expires_at <= ts),
            (RejectReason::NodeHeld, node_held(&state.claims, *node, ts)),
        ],
        Op::RetireClaim { claim } => match lease_of(&state.claims, *claim) {
            None => vec![(RejectReason::ClaimUnknown, true)],
            Some(_) => vec![(
                RejectReason::ClaimAlreadyRetired,
                claim_retired(&state.claims, *claim),
            )],
        },
        Op::TransferClaim {
            old, expires_at, ..
        } => match lease_of(&state.claims, *old) {
            None => vec![(RejectReason::ClaimUnknown, true)],
            Some(lease) => vec![
                (
                    RejectReason::ClaimAlreadyRetired,
                    claim_retired(&state.claims, *old),
                ),
                (
                    RejectReason::TransferNodeRetired,
                    node_retired(&state.nodes, lease.node),
                ),
                (RejectReason::ClaimExpired, lease.expires_at <= ts),
                (RejectReason::ExpiryNotFuture, *expires_at <= ts),
            ],
        },
    }
}

pub fn check(state: &State, ts: i64, op: &Op) -> Option<RejectReason> {
    let mut rules = limit_rules(state, ts, op);
    rules.extend(kind_rules(&state.kinds, op));
    rules.extend(graph_rules(state, ts, op));
    first_broken(&rules)
}

fn retired_row(id: u64, old: &ClaimRow) -> ClaimRow {
    ClaimRow {
        event_id: id,
        claim: old.claim,
        node: old.node,
        holder: old.holder.clone(),
        status: ClaimStatus::Retired,
        expires_at: old.expires_at,
    }
}

pub fn apply(state: &State, ts: i64, op: &Op) -> State {
    let id = state.last_id() + 1;
    let mut next = state.clone();
    next.events.push(Event { id, time: ts });
    apply_kinds(&mut next, id, op);
    apply_graph(&mut next, id, op);
    next
}

fn apply_kinds(state: &mut State, id: u64, op: &Op) {
    match op {
        Op::AddKind { kind } => state.kinds.push(KindRow {
            event_id: id,
            kind: kind.clone(),
            action: KindAction::Add,
        }),
        Op::RetireKind { kind } => state.kinds.push(KindRow {
            event_id: id,
            kind: kind.clone(),
            action: KindAction::Retire,
        }),
        _ => {}
    }
}

fn apply_graph(state: &mut State, id: u64, op: &Op) {
    match op {
        Op::AddKind { .. } | Op::RetireKind { .. } => {}
        Op::CreateNode { kind, value } => state.nodes.push(NodeRow {
            event_id: id,
            node: id,
            entry: NodeEntry::Labeled {
                kind: kind.clone(),
                value: value.clone(),
            },
        }),
        Op::LabelNode { node, kind, value } => state.nodes.push(NodeRow {
            event_id: id,
            node: *node,
            entry: NodeEntry::Labeled {
                kind: kind.clone(),
                value: value.clone(),
            },
        }),
        Op::RetireNode { node } => state.nodes.push(NodeRow {
            event_id: id,
            node: *node,
            entry: NodeEntry::Retired,
        }),
        Op::CreateEdge { src, dst, kind } => state.edges.push(EdgeRow {
            event_id: id,
            edge: id,
            src: *src,
            dst: *dst,
            entry: EdgeEntry::Linked { kind: kind.clone() },
        }),
        Op::LabelEdge { edge, kind } => {
            if let Some((src, dst)) = edge_endpoints(&state.edges, *edge) {
                state.edges.push(EdgeRow {
                    event_id: id,
                    edge: *edge,
                    src,
                    dst,
                    entry: EdgeEntry::Linked { kind: kind.clone() },
                });
            }
        }
        Op::RetireEdge { edge } => {
            if let Some((src, dst)) = edge_endpoints(&state.edges, *edge) {
                state.edges.push(EdgeRow {
                    event_id: id,
                    edge: *edge,
                    src,
                    dst,
                    entry: EdgeEntry::Retired,
                });
            }
        }
        Op::AcquireClaim {
            node,
            holder,
            expires_at,
        } => state.claims.push(ClaimRow {
            event_id: id,
            claim: id,
            node: *node,
            holder: holder.clone(),
            status: ClaimStatus::Leased,
            expires_at: *expires_at,
        }),
        Op::RetireClaim { claim } => {
            if let Some(old) = lease_of(&state.claims, *claim).cloned() {
                state.claims.push(retired_row(id, &old));
            }
        }
        Op::TransferClaim {
            old,
            holder,
            expires_at,
        } => {
            if let Some(lease) = lease_of(&state.claims, *old).cloned() {
                state.claims.push(retired_row(id, &lease));
                state.claims.push(ClaimRow {
                    event_id: id,
                    claim: id,
                    node: lease.node,
                    holder: holder.clone(),
                    status: ClaimStatus::Leased,
                    expires_at: *expires_at,
                });
            }
        }
    }
}

pub fn step(state: &State, ts: i64, op: &Op) -> Result<State, RejectReason> {
    match check(state, ts, op) {
        Some(reason) => Err(reason),
        None => Ok(apply(state, ts, op)),
    }
}

fn expected_seq(state: &Option<State>) -> u64 {
    match state {
        None => 1,
        Some(s) => s.last_id() + 1,
    }
}

fn read_one(current: &Option<State>, event: &LogEvent) -> Result<State, Fault> {
    if event.sequence != expected_seq(current) {
        return Err(Fault::WrongSeq);
    }
    match (decode_record(&event.payload), current) {
        (None, _) => Err(Fault::Undecodable),
        (Some(Record::Genesis), None) => Ok(genesis(event.timestamp)),
        (Some(Record::Genesis), Some(_)) => Err(Fault::RepeatedGenesis),
        (Some(Record::Op(_)), None) => Err(Fault::MissingGenesis),
        (Some(Record::Op(op)), Some(state)) => match step(state, event.timestamp, &op) {
            Ok(next) => Ok(next),
            Err(reason) => Err(Fault::Rejected(reason)),
        },
    }
}

pub fn replay(log: &[LogEvent]) -> Outcome {
    let mut current: Option<State> = None;
    for event in log {
        match read_one(&current, event) {
            Ok(next) => current = Some(next),
            Err(reason) => {
                return Outcome {
                    fault: Some((expected_seq(&current), reason)),
                    state: current,
                };
            }
        }
    }
    Outcome {
        state: current,
        fault: None,
    }
}

fn hex_encode_bytes(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".into();
    }
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::new();
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn text_hex(s: &str) -> String {
    hex_encode_bytes(s.as_bytes())
}

fn render_value(v: &Option<String>) -> String {
    match v {
        None => "none".into(),
        Some(s) => format!("some:{}", text_hex(s)),
    }
}

fn render_node_entry(entry: &NodeEntry) -> String {
    match entry {
        NodeEntry::Labeled { kind, value } => {
            format!("labeled {} {}", text_hex(kind.name()), render_value(value))
        }
        NodeEntry::Retired => "retired".into(),
    }
}

fn render_edge_entry(entry: &EdgeEntry) -> String {
    match entry {
        EdgeEntry::Linked { kind } => format!("linked {}", text_hex(kind.name())),
        EdgeEntry::Retired => "retired".into(),
    }
}

pub fn render_state(state: &State) -> Vec<String> {
    let mut lines = vec![format!(
        "state {} {} {} {} {} {} {}",
        state.last_id(),
        state.last_time(),
        state.events.len(),
        state.kinds.len(),
        state.nodes.len(),
        state.edges.len(),
        state.claims.len()
    )];
    for e in &state.events {
        lines.push(format!("event {} {}", e.id, e.time));
    }
    for r in &state.kinds {
        lines.push(format!(
            "kind {} {} {}",
            r.event_id,
            text_hex(r.kind.name()),
            r.action.as_str()
        ));
    }
    for r in &state.nodes {
        lines.push(format!(
            "node {} {} {}",
            r.event_id,
            r.node,
            render_node_entry(&r.entry)
        ));
    }
    for r in &state.edges {
        lines.push(format!(
            "edge {} {} {} {} {}",
            r.event_id,
            r.edge,
            r.src,
            r.dst,
            render_edge_entry(&r.entry)
        ));
    }
    for r in &state.claims {
        lines.push(format!(
            "claim {} {} {} {} {} {}",
            r.event_id,
            r.claim,
            r.node,
            text_hex(&r.holder),
            r.status.as_str(),
            r.expires_at
        ));
    }
    lines
}

pub fn render_outcome(outcome: &Outcome) -> Vec<String> {
    let mut lines = match &outcome.state {
        None => vec!["empty".into()],
        Some(state) => render_state(state),
    };
    match outcome.fault {
        None => lines.push("ok".into()),
        Some((position, reason)) => lines.push(format!("fault {position} {}", reason.render())),
    }
    lines
}

pub fn hex_payload(bytes: &[u8]) -> String {
    hex_encode_bytes(bytes)
}
