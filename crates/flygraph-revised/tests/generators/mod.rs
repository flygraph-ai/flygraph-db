#![forbid(unsafe_code)]

use crate::oracle::{
    ClaimStatus, Kind, KindAction, LogEvent, NodeEntry, Op, Record, State, encode_record, replay,
};

pub const SEED: u64 = 0xC0FF_EE00_D15C_A5E5;
pub const PARITY_LOGS: usize = 10_000;
pub const COVERAGE_MIN: usize = 100;
pub const LEAN_PAYLOAD_CEILING: usize = 200_000;

pub struct Rng {
    state: u64,
}

impl Rng {
    pub fn new(seed: u64) -> Self {
        Self {
            state: if seed == 0 {
                0x9E37_79B9_7F4A_7C15
            } else {
                seed
            },
        }
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.state = x;
        x
    }

    pub fn usize(&mut self, n: usize) -> usize {
        if n == 0 {
            0
        } else {
            (self.next_u64() as usize) % n
        }
    }

    pub fn u64_below(&mut self, n: u64) -> u64 {
        if n == 0 { 0 } else { self.next_u64() % n }
    }

    pub fn flag(&mut self, denom: usize) -> bool {
        self.usize(denom) == 0
    }
}

pub fn kind(name: &str) -> Kind {
    Kind(name.to_string())
}

pub fn raw(sequence: u64, timestamp: i64, payload: Vec<u8>) -> LogEvent {
    LogEvent {
        sequence,
        timestamp,
        payload,
    }
}

pub fn event(sequence: u64, timestamp: i64, record: Record) -> LogEvent {
    raw(sequence, timestamp, encode_record(&record))
}

pub fn genesis(timestamp: i64) -> LogEvent {
    event(1, timestamp, Record::Genesis)
}

pub fn op_event(sequence: u64, timestamp: i64, operation: Op) -> LogEvent {
    event(sequence, timestamp, Record::Op(operation))
}

fn kind_pool() -> [&'static str; 6] {
    ["", "person", "link", "org", "flygraph:x", "flygraph:k"]
}

fn holder_pool() -> [&'static str; 4] {
    ["", "ann", "bob", "cy"]
}

fn pick_kind(rng: &mut Rng) -> Kind {
    kind(kind_pool()[rng.usize(kind_pool().len())])
}

fn pick_holder(rng: &mut Rng) -> String {
    holder_pool()[rng.usize(holder_pool().len())].to_string()
}

fn pick_value(rng: &mut Rng) -> Option<String> {
    match rng.usize(3) {
        0 => None,
        1 => Some(String::new()),
        _ => Some(pick_holder(rng)),
    }
}

fn last_id(log: &[LogEvent]) -> u64 {
    replay(log).state.map(|s| s.last_id()).unwrap_or(0)
}

fn last_time(log: &[LogEvent]) -> i64 {
    replay(log).state.map(|s| s.last_time()).unwrap_or(0)
}

fn next_seq(log: &[LogEvent]) -> u64 {
    last_id(log) + 1
}

fn next_time(rng: &mut Rng, log: &[LogEvent]) -> i64 {
    last_time(log) + rng.u64_below(3) as i64
}

fn kind_retired(state: &State, name: &Kind) -> bool {
    state
        .kinds
        .iter()
        .any(|r| r.kind == *name && r.action == KindAction::Retire)
}

fn kind_known(state: &State, name: &Kind) -> bool {
    state.kinds.iter().any(|r| r.kind == *name)
}

fn live_kinds(state: &State) -> Vec<Kind> {
    let mut out = Vec::new();
    for row in &state.kinds {
        if row.action == KindAction::Add && !kind_retired(state, &row.kind) {
            out.push(row.kind.clone());
        }
    }
    out
}

fn node_retired(state: &State, node: u64) -> bool {
    state
        .nodes
        .iter()
        .any(|r| r.node == node && r.entry == NodeEntry::Retired)
}

fn live_nodes(state: &State) -> Vec<u64> {
    let mut out = Vec::new();
    for row in &state.nodes {
        if !node_retired(state, row.node) && !out.contains(&row.node) {
            out.push(row.node);
        }
    }
    out
}

fn retired_nodes(state: &State) -> Vec<u64> {
    let mut out = Vec::new();
    for row in &state.nodes {
        if node_retired(state, row.node) && !out.contains(&row.node) {
            out.push(row.node);
        }
    }
    out
}

fn edge_retired(state: &State, edge: u64) -> bool {
    state
        .edges
        .iter()
        .any(|r| r.edge == edge && r.entry == crate::oracle::EdgeEntry::Retired)
}

fn live_edges(state: &State) -> Vec<u64> {
    let mut out = Vec::new();
    for row in &state.edges {
        if !edge_retired(state, row.edge) && !out.contains(&row.edge) {
            out.push(row.edge);
        }
    }
    out
}

fn retired_edges(state: &State) -> Vec<u64> {
    let mut out = Vec::new();
    for row in &state.edges {
        if edge_retired(state, row.edge) && !out.contains(&row.edge) {
            out.push(row.edge);
        }
    }
    out
}

fn claim_retired(state: &State, claim: u64) -> bool {
    state
        .claims
        .iter()
        .any(|r| r.claim == claim && r.status == ClaimStatus::Retired)
}

fn live_claims(state: &State, ts: i64) -> Vec<u64> {
    let mut out = Vec::new();
    for row in &state.claims {
        if row.status == ClaimStatus::Leased
            && !claim_retired(state, row.claim)
            && ts < row.expires_at
            && !out.contains(&row.claim)
        {
            out.push(row.claim);
        }
    }
    out
}

fn retired_claims(state: &State) -> Vec<u64> {
    let mut out = Vec::new();
    for row in &state.claims {
        if claim_retired(state, row.claim) && !out.contains(&row.claim) {
            out.push(row.claim);
        }
    }
    out
}

fn pick_u64(rng: &mut Rng, items: &[u64], fallback: u64) -> u64 {
    if items.is_empty() {
        fallback
    } else {
        items[rng.usize(items.len())]
    }
}

fn pick_kind_from(rng: &mut Rng, items: &[Kind]) -> Kind {
    if items.is_empty() {
        pick_kind(rng)
    } else {
        items[rng.usize(items.len())].clone()
    }
}

fn weird_id(rng: &mut Rng, state: &State) -> u64 {
    match rng.usize(8) {
        0 => 0,
        1 => 1,
        2 => state.last_id(),
        3 => state.last_id() + 1,
        4 => state.last_id() + 7,
        5 => pick_u64(rng, &live_nodes(state), 0),
        6 => pick_u64(rng, &live_edges(state), 1),
        _ => pick_u64(
            rng,
            &live_claims(state, state.last_time()),
            state.last_id() + 3,
        ),
    }
}

fn unused_kind(state: &State, i: usize) -> Kind {
    let name = format!("fresh{i}");
    if kind_known(state, &Kind(name.clone())) {
        Kind(format!("{name}x"))
    } else {
        Kind(name)
    }
}

fn valid_add_kind(rng: &mut Rng, state: &State) -> Op {
    for name in kind_pool() {
        let k = kind(name);
        if !kind_known(state, &k) {
            return Op::AddKind { kind: k };
        }
    }
    Op::AddKind {
        kind: unused_kind(state, rng.usize(1000)),
    }
}

fn valid_create_node(rng: &mut Rng, state: &State) -> Option<Op> {
    let kinds = live_kinds(state);
    if kinds.is_empty() {
        None
    } else {
        Some(Op::CreateNode {
            kind: pick_kind_from(rng, &kinds),
            value: pick_value(rng),
        })
    }
}

fn valid_label_node(rng: &mut Rng, state: &State) -> Option<Op> {
    let kinds = live_kinds(state);
    let nodes = live_nodes(state);
    if kinds.is_empty() || nodes.is_empty() {
        None
    } else {
        Some(Op::LabelNode {
            node: pick_u64(rng, &nodes, 0),
            kind: pick_kind_from(rng, &kinds),
            value: pick_value(rng),
        })
    }
}

fn valid_create_edge(rng: &mut Rng, state: &State) -> Option<Op> {
    let kinds = live_kinds(state);
    let nodes = live_nodes(state);
    if kinds.is_empty() || nodes.is_empty() {
        None
    } else {
        Some(Op::CreateEdge {
            src: pick_u64(rng, &nodes, 0),
            dst: pick_u64(rng, &nodes, 0),
            kind: pick_kind_from(rng, &kinds),
        })
    }
}

fn held_nodes(state: &State, ts: i64) -> Vec<u64> {
    let mut out = Vec::new();
    for claim in live_claims(state, ts) {
        if let Some(row) = state.claims.iter().find(|r| r.claim == claim) {
            out.push(row.node);
        }
    }
    out
}

fn free_nodes(state: &State, ts: i64) -> Vec<u64> {
    live_nodes(state)
        .into_iter()
        .filter(|n| !held_nodes(state, ts).contains(n))
        .collect()
}

fn valid_acquire(rng: &mut Rng, state: &State, ts: i64) -> Option<Op> {
    let nodes = free_nodes(state, ts);
    if nodes.is_empty() {
        None
    } else {
        Some(Op::AcquireClaim {
            node: pick_u64(rng, &nodes, 0),
            holder: pick_holder(rng),
            expires_at: ts + 5 + rng.u64_below(20) as i64,
        })
    }
}

fn fallback_valid(rng: &mut Rng, state: &State, ts: i64) -> Op {
    if let Some(op) = valid_label_node(rng, state) {
        op
    } else if let Some(op) = valid_create_node(rng, state) {
        op
    } else if let Some(op) = valid_create_edge(rng, state) {
        op
    } else if let Some(op) = valid_acquire(rng, state, ts) {
        op
    } else {
        valid_add_kind(rng, state)
    }
}

fn valid_label_edge(rng: &mut Rng, state: &State) -> Option<Op> {
    let edges = live_edges(state);
    let kinds = live_kinds(state);
    if edges.is_empty() || kinds.is_empty() {
        None
    } else {
        Some(Op::LabelEdge {
            edge: pick_u64(rng, &edges, 0),
            kind: pick_kind_from(rng, &kinds),
        })
    }
}

fn valid_op(rng: &mut Rng, state: &State, ts: i64) -> Op {
    match rng.usize(16) {
        0 => valid_add_kind(rng, state),
        1 => {
            let kinds = live_kinds(state);
            if kinds.is_empty() {
                fallback_valid(rng, state, ts)
            } else {
                Op::RetireKind {
                    kind: pick_kind_from(rng, &kinds),
                }
            }
        }
        2 | 3 => valid_create_node(rng, state).unwrap_or_else(|| fallback_valid(rng, state, ts)),
        4 | 5 => valid_label_node(rng, state).unwrap_or_else(|| fallback_valid(rng, state, ts)),
        6 => {
            let nodes = live_nodes(state);
            if nodes.is_empty() {
                fallback_valid(rng, state, ts)
            } else {
                Op::RetireNode {
                    node: pick_u64(rng, &nodes, 0),
                }
            }
        }
        7 | 8 => valid_create_edge(rng, state).unwrap_or_else(|| fallback_valid(rng, state, ts)),
        9 | 10 => valid_label_edge(rng, state).unwrap_or_else(|| fallback_valid(rng, state, ts)),
        11 => {
            let edges = live_edges(state);
            if edges.is_empty() {
                fallback_valid(rng, state, ts)
            } else {
                Op::RetireEdge {
                    edge: pick_u64(rng, &edges, 0),
                }
            }
        }
        12 | 13 => valid_acquire(rng, state, ts).unwrap_or_else(|| fallback_valid(rng, state, ts)),
        14 | 15 => {
            let claims = live_claims(state, ts);
            if claims.is_empty() {
                fallback_valid(rng, state, ts)
            } else if rng.flag(2) {
                Op::RetireClaim {
                    claim: pick_u64(rng, &claims, 0),
                }
            } else {
                Op::TransferClaim {
                    old: pick_u64(rng, &claims, 0),
                    holder: pick_holder(rng),
                    expires_at: ts + 8,
                }
            }
        }
        _ => valid_label_edge(rng, state).unwrap_or_else(|| fallback_valid(rng, state, ts)),
    }
}

fn random_op(rng: &mut Rng, state: &State) -> Op {
    let id = weird_id(rng, state);
    let k = pick_kind(rng);
    match rng.usize(11) {
        0 => Op::AddKind { kind: k },
        1 => Op::RetireKind { kind: k },
        2 => Op::CreateNode {
            kind: k,
            value: pick_value(rng),
        },
        3 => Op::LabelNode {
            node: id,
            kind: k,
            value: pick_value(rng),
        },
        4 => Op::RetireNode { node: id },
        5 => Op::CreateEdge {
            src: weird_id(rng, state),
            dst: weird_id(rng, state),
            kind: k,
        },
        6 => Op::LabelEdge { edge: id, kind: k },
        7 => Op::RetireEdge { edge: id },
        8 => Op::AcquireClaim {
            node: id,
            holder: pick_holder(rng),
            expires_at: state.last_time() + rng.u64_below(5) as i64 - 1,
        },
        9 => Op::RetireClaim { claim: id },
        _ => Op::TransferClaim {
            old: id,
            holder: pick_holder(rng),
            expires_at: state.last_time() + rng.u64_below(5) as i64 - 1,
        },
    }
}

fn break_kind(rng: &mut Rng, state: &State) -> Op {
    match rng.usize(5) {
        0 => {
            let retired = state
                .kinds
                .iter()
                .find(|r| r.action == KindAction::Retire)
                .map(|r| r.kind.clone())
                .unwrap_or_else(|| pick_kind(rng));
            Op::AddKind { kind: retired }
        }
        1 => {
            let known = state
                .kinds
                .iter()
                .find(|r| r.action == KindAction::Add)
                .map(|r| r.kind.clone())
                .unwrap_or_else(|| pick_kind(rng));
            Op::AddKind { kind: known }
        }
        2 => Op::RetireKind {
            kind: unused_kind(state, 99),
        },
        3 => {
            let retired = state
                .kinds
                .iter()
                .find(|r| r.action == KindAction::Retire)
                .map(|r| r.kind.clone())
                .unwrap_or_else(|| pick_kind(rng));
            Op::RetireKind { kind: retired }
        }
        _ => Op::CreateNode {
            kind: unused_kind(state, 7),
            value: None,
        },
    }
}

fn break_graph(rng: &mut Rng, state: &State, ts: i64) -> Op {
    let k = pick_kind_from(rng, &live_kinds(state));
    match rng.usize(20) {
        0 => Op::LabelNode {
            node: state.last_id() + 9,
            kind: k,
            value: None,
        },
        1 | 2 => Op::LabelNode {
            node: pick_u64(rng, &retired_nodes(state), 0),
            kind: k,
            value: None,
        },
        3 => Op::RetireNode {
            node: pick_u64(rng, &retired_nodes(state), 0),
        },
        4 => Op::CreateEdge {
            src: 0,
            dst: pick_u64(rng, &live_nodes(state), 1),
            kind: k,
        },
        5 | 6 => Op::CreateEdge {
            src: pick_u64(rng, &retired_nodes(state), 0),
            dst: pick_u64(rng, &live_nodes(state), 1),
            kind: k,
        },
        7 => Op::LabelEdge {
            edge: state.last_id() + 11,
            kind: k.clone(),
        },
        8 | 9 => Op::LabelEdge {
            edge: pick_u64(rng, &retired_edges(state), 0),
            kind: k.clone(),
        },
        10 => Op::LabelEdge {
            edge: pick_u64(rng, &live_edges(state), 0),
            kind: k,
        },
        11 => Op::RetireEdge {
            edge: pick_u64(rng, &retired_edges(state), state.last_id() + 4),
        },
        12 => Op::AcquireClaim {
            node: state.last_id() + 13,
            holder: pick_holder(rng),
            expires_at: ts + 4,
        },
        13 => Op::AcquireClaim {
            node: pick_u64(rng, &retired_nodes(state), 0),
            holder: pick_holder(rng),
            expires_at: ts + 4,
        },
        14 | 15 => Op::AcquireClaim {
            node: pick_u64(rng, &held_nodes(state, ts), 0),
            holder: pick_holder(rng),
            expires_at: ts + 8,
        },
        16 => Op::RetireClaim {
            claim: pick_u64(rng, &retired_claims(state), 0),
        },
        17 => Op::TransferClaim {
            old: pick_u64(rng, &retired_claims(state), 0),
            holder: pick_holder(rng),
            expires_at: ts + 8,
        },
        18 => Op::TransferClaim {
            old: pick_u64(rng, &live_claims(state, ts), 0),
            holder: pick_holder(rng),
            expires_at: ts,
        },
        _ => Op::TransferClaim {
            old: pick_u64(rng, &live_claims(state, ts), 0),
            holder: pick_holder(rng),
            expires_at: ts + 8,
        },
    }
}

fn break_op(rng: &mut Rng, state: &State, ts: i64) -> Op {
    if rng.flag(2) {
        break_kind(rng, state)
    } else {
        break_graph(rng, state, ts)
    }
}

fn stamp_option_tag_two(payload: &mut [u8], value: &str) {
    if payload.len() < value.len() + 5 {
        return;
    }
    let idx = payload.len() - value.len() - 5;
    if payload[idx] == 1 {
        payload[idx] = 2;
    }
}

pub fn option_marker_two_create_node() -> Vec<u8> {
    let value = "ann";
    let mut payload = encode_record(&Record::Op(Op::CreateNode {
        kind: kind("person"),
        value: Some(value.into()),
    }));
    stamp_option_tag_two(&mut payload, value);
    payload
}

pub fn option_marker_two_label_node(node: u64) -> Vec<u8> {
    let value = "ann";
    let mut payload = encode_record(&Record::Op(Op::LabelNode {
        node,
        kind: kind("person"),
        value: Some(value.into()),
    }));
    stamp_option_tag_two(&mut payload, value);
    payload
}

fn bad_utf8_payload() -> Vec<u8> {
    let mut payload = vec![0x11];
    payload.extend_from_slice(&4u32.to_le_bytes());
    payload.extend_from_slice(&[0xff, 0xff, 0xff, 0xff]);
    payload
}

fn malformed_payload(rng: &mut Rng) -> Vec<u8> {
    match rng.usize(8) {
        0 => Vec::new(),
        1 => vec![0x00],
        2 => vec![0x1c],
        3 => bad_utf8_payload(),
        4 => vec![0x11],
        5 => {
            let mut payload = encode_record(&Record::Op(Op::AddKind {
                kind: kind("person"),
            }));
            payload.push(0);
            payload
        }
        6 => {
            if rng.flag(2) {
                option_marker_two_create_node()
            } else {
                option_marker_two_label_node(3)
            }
        }
        _ => vec![0x10, 0x00],
    }
}

fn push_valid(rng: &mut Rng, log: &mut Vec<LogEvent>, state: &State) {
    let ts = next_time(rng, log);
    let seq = next_seq(log);
    log.push(op_event(seq, ts, valid_op(rng, state, ts)));
}

fn expired_claim(state: &State) -> Option<(u64, i64)> {
    for row in &state.claims {
        if row.status == crate::oracle::ClaimStatus::Leased
            && !claim_retired(state, row.claim)
            && row.expires_at > state.last_time()
        {
            return Some((row.claim, row.expires_at));
        }
    }
    None
}

fn push_break(rng: &mut Rng, log: &mut Vec<LogEvent>, state: &State) {
    let seq = next_seq(log);
    if rng.flag(5)
        && let Some((claim, expires_at)) = expired_claim(state)
    {
        log.push(op_event(
            seq,
            expires_at,
            Op::TransferClaim {
                old: claim,
                holder: pick_holder(rng),
                expires_at: expires_at + 8,
            },
        ));
        return;
    }
    let ts = next_time(rng, log);
    let retired = retired_claims(state);
    if rng.flag(3) && !retired.is_empty() {
        let claim = pick_u64(rng, &retired, 0);
        let op = if rng.flag(2) {
            Op::RetireClaim { claim }
        } else {
            Op::TransferClaim {
                old: claim,
                holder: pick_holder(rng),
                expires_at: ts + 8,
            }
        };
        log.push(op_event(seq, ts, op));
        return;
    }
    log.push(op_event(seq, ts, break_op(rng, state, ts)));
}

fn push_random(rng: &mut Rng, log: &mut Vec<LogEvent>, state: &State) {
    let ts = next_time(rng, log);
    let seq = next_seq(log);
    log.push(op_event(seq, ts, random_op(rng, state)));
}

fn push_faulty(rng: &mut Rng, log: &mut Vec<LogEvent>) {
    let ts = next_time(rng, log);
    let seq = next_seq(log);
    match rng.usize(6) {
        0 => log.push(raw(seq + 2, ts, encode_record(&Record::Genesis))),
        1 => log.push(raw(seq, ts, malformed_payload(rng))),
        2 => log.push(event(seq, ts, Record::Genesis)),
        3 => log.push(op_event(
            seq,
            last_time(log) - 1,
            Op::AddKind {
                kind: kind("person"),
            },
        )),
        4 => log.push(raw(seq, ts, malformed_payload(rng))),
        _ => log.push(raw(seq + 1, ts, malformed_payload(rng))),
    }
}

fn start_log(rng: &mut Rng) -> Vec<LogEvent> {
    match rng.usize(12) {
        0 => Vec::new(),
        1 => vec![op_event(
            1,
            0,
            Op::AddKind {
                kind: kind("person"),
            },
        )],
        2 => vec![raw(2, 0, encode_record(&Record::Genesis))],
        _ => vec![genesis(rng.u64_below(5) as i64 - 2)],
    }
}

pub fn generate_log(rng: &mut Rng) -> Vec<LogEvent> {
    let mut log = start_log(rng);
    let steps = 4 + rng.usize(12);
    for _ in 0..steps {
        let outcome = replay(&log);
        if outcome.fault.is_some() {
            if rng.flag(3) {
                push_faulty(rng, &mut log);
            }
            break;
        }
        match outcome.state {
            None => log.push(genesis(0)),
            Some(state) => match rng.usize(10) {
                0..=5 => push_valid(rng, &mut log, &state),
                6..=7 => push_break(rng, &mut log, &state),
                8 => push_random(rng, &mut log, &state),
                _ => push_faulty(rng, &mut log),
            },
        }
    }
    log
}

pub fn generate_corpus(seed: u64, n: usize) -> Vec<Vec<LogEvent>> {
    let mut rng = Rng::new(seed);
    let mut logs = Vec::with_capacity(n);
    for _ in 0..n {
        logs.push(generate_log(&mut rng));
    }
    logs
}

fn t(i: usize) -> i64 {
    (i % 5) as i64
}

fn kn(i: usize) -> String {
    kind_pool()[i % kind_pool().len()].to_string()
}

fn hn(i: usize) -> String {
    holder_pool()[i % holder_pool().len()].to_string()
}

fn prefix_nodes(i: usize) -> Vec<LogEvent> {
    let k = kn(i);
    vec![
        genesis(t(i)),
        op_event(2, t(i) + 1, Op::AddKind { kind: kind(&k) }),
        op_event(
            3,
            t(i) + 2,
            Op::CreateNode {
                kind: kind(&k),
                value: None,
            },
        ),
        op_event(
            4,
            t(i) + 3,
            Op::CreateNode {
                kind: kind(&k),
                value: Some(String::new()),
            },
        ),
    ]
}

fn prefix_edge(i: usize) -> Vec<LogEvent> {
    let mut log = prefix_nodes(i);
    let ek = format!("e{}", i % 3);
    log.push(op_event(5, t(i) + 4, Op::AddKind { kind: kind(&ek) }));
    log.push(op_event(
        6,
        t(i) + 5,
        Op::CreateEdge {
            src: 3,
            dst: 4,
            kind: kind(&ek),
        },
    ));
    log
}

fn accepted_logs(i: usize) -> Vec<Vec<LogEvent>> {
    let k = kn(i);
    let h = hn(i);
    let mut out = vec![vec![genesis(t(i))]];
    out.push(vec![
        genesis(t(i)),
        op_event(2, t(i) + 1, Op::AddKind { kind: kind(&k) }),
    ]);
    out.push(vec![
        genesis(t(i)),
        op_event(2, t(i) + 1, Op::AddKind { kind: kind(&k) }),
        op_event(3, t(i) + 2, Op::RetireKind { kind: kind(&k) }),
    ]);
    let mut create = prefix_nodes(i);
    create.pop();
    out.push(create);
    let mut label = prefix_nodes(i);
    label.push(op_event(
        5,
        t(i) + 4,
        Op::LabelNode {
            node: 3,
            kind: kind(&k),
            value: Some(h.clone()),
        },
    ));
    out.push(label);
    let mut retire_n = prefix_nodes(i);
    retire_n.push(op_event(5, t(i) + 4, Op::RetireNode { node: 3 }));
    out.push(retire_n);
    out.push(prefix_edge(i));
    let mut label_e = prefix_edge(i);
    label_e.push(op_event(
        7,
        t(i) + 6,
        Op::LabelEdge {
            edge: 6,
            kind: kind(&format!("e{}", i % 3)),
        },
    ));
    out.push(label_e);
    let mut retire_e = prefix_edge(i);
    retire_e.push(op_event(7, t(i) + 6, Op::RetireEdge { edge: 6 }));
    out.push(retire_e);
    let mut acq = prefix_nodes(i);
    acq.push(op_event(
        5,
        t(i) + 4,
        Op::AcquireClaim {
            node: 3,
            holder: h.clone(),
            expires_at: t(i) + 40,
        },
    ));
    out.push(acq.clone());
    let mut ret_c = acq.clone();
    ret_c.push(op_event(6, t(i) + 5, Op::RetireClaim { claim: 5 }));
    out.push(ret_c);
    acq.push(op_event(
        6,
        t(i) + 5,
        Op::TransferClaim {
            old: 5,
            holder: hn(i + 1),
            expires_at: t(i) + 50,
        },
    ));
    out.push(acq);
    out
}

fn reject_kind_logs(i: usize) -> Vec<Vec<LogEvent>> {
    let k = kn(i);
    vec![
        vec![
            genesis(t(i) + 3),
            op_event(2, t(i) + 1, Op::AddKind { kind: kind(&k) }),
        ],
        vec![
            genesis(t(i)),
            op_event(2, t(i) + 1, Op::AddKind { kind: kind(&k) }),
            op_event(3, t(i) + 2, Op::RetireKind { kind: kind(&k) }),
            op_event(4, t(i) + 3, Op::AddKind { kind: kind(&k) }),
        ],
        vec![
            genesis(t(i)),
            op_event(2, t(i) + 1, Op::AddKind { kind: kind(&k) }),
            op_event(3, t(i) + 2, Op::AddKind { kind: kind(&k) }),
        ],
        vec![
            genesis(t(i)),
            op_event(2, t(i) + 1, Op::RetireKind { kind: kind(&k) }),
        ],
        vec![
            genesis(t(i)),
            op_event(2, t(i) + 1, Op::AddKind { kind: kind(&k) }),
            op_event(3, t(i) + 2, Op::RetireKind { kind: kind(&k) }),
            op_event(4, t(i) + 3, Op::RetireKind { kind: kind(&k) }),
        ],
        vec![
            genesis(t(i)),
            op_event(
                2,
                t(i) + 1,
                Op::CreateNode {
                    kind: kind(&k),
                    value: None,
                },
            ),
        ],
    ]
}

fn reject_graph_logs(i: usize) -> Vec<Vec<LogEvent>> {
    let k = kn(i);
    let mut node_unknown = prefix_nodes(i);
    node_unknown.push(op_event(
        5,
        t(i) + 4,
        Op::LabelNode {
            node: 99,
            kind: kind(&k),
            value: None,
        },
    ));
    let mut node_retired = prefix_nodes(i);
    node_retired.push(op_event(5, t(i) + 4, Op::RetireNode { node: 3 }));
    node_retired.push(op_event(
        6,
        t(i) + 5,
        Op::LabelNode {
            node: 3,
            kind: kind(&k),
            value: None,
        },
    ));
    let mut edge_unknown = prefix_edge(i);
    edge_unknown.push(op_event(7, t(i) + 6, Op::RetireEdge { edge: 99 }));
    let mut edge_retired = prefix_edge(i);
    edge_retired.push(op_event(7, t(i) + 6, Op::RetireEdge { edge: 6 }));
    edge_retired.push(op_event(
        8,
        t(i) + 7,
        Op::LabelEdge {
            edge: 6,
            kind: kind(&format!("e{}", i % 3)),
        },
    ));
    let mut endpoint_unknown = prefix_nodes(i);
    endpoint_unknown.push(op_event(5, t(i) + 4, Op::AddKind { kind: kind("link") }));
    endpoint_unknown.push(op_event(
        6,
        t(i) + 5,
        Op::CreateEdge {
            src: 3,
            dst: 0,
            kind: kind("link"),
        },
    ));
    let mut endpoint_retired = prefix_edge(i);
    endpoint_retired.push(op_event(7, t(i) + 6, Op::RetireNode { node: 3 }));
    endpoint_retired.push(op_event(
        8,
        t(i) + 7,
        Op::CreateEdge {
            src: 3,
            dst: 4,
            kind: kind(&format!("e{}", i % 3)),
        },
    ));
    vec![
        node_unknown,
        node_retired,
        edge_unknown,
        edge_retired,
        endpoint_unknown,
        endpoint_retired,
    ]
}

fn reject_claim_logs(i: usize) -> Vec<Vec<LogEvent>> {
    let h = hn(i);
    let mut claim_node_unknown = prefix_nodes(i);
    claim_node_unknown.push(op_event(
        5,
        t(i) + 4,
        Op::AcquireClaim {
            node: 99,
            holder: h.clone(),
            expires_at: t(i) + 20,
        },
    ));
    let mut claim_node_retired = prefix_nodes(i);
    claim_node_retired.push(op_event(5, t(i) + 4, Op::RetireNode { node: 3 }));
    claim_node_retired.push(op_event(
        6,
        t(i) + 5,
        Op::AcquireClaim {
            node: 3,
            holder: h.clone(),
            expires_at: t(i) + 20,
        },
    ));
    let mut expiry = prefix_nodes(i);
    expiry.push(op_event(
        5,
        t(i) + 4,
        Op::AcquireClaim {
            node: 3,
            holder: h.clone(),
            expires_at: t(i) + 4,
        },
    ));
    let mut held = prefix_nodes(i);
    held.push(op_event(
        5,
        t(i) + 4,
        Op::AcquireClaim {
            node: 3,
            holder: h.clone(),
            expires_at: t(i) + 40,
        },
    ));
    held.push(op_event(
        6,
        t(i) + 5,
        Op::AcquireClaim {
            node: 3,
            holder: hn(i + 1),
            expires_at: t(i) + 50,
        },
    ));
    let mut claim_unknown = prefix_nodes(i);
    claim_unknown.push(op_event(5, t(i) + 4, Op::RetireClaim { claim: 99 }));
    let mut already = prefix_nodes(i);
    already.push(op_event(
        5,
        t(i) + 4,
        Op::AcquireClaim {
            node: 3,
            holder: h.clone(),
            expires_at: t(i) + 40,
        },
    ));
    already.push(op_event(
        6,
        t(i) + 5,
        Op::TransferClaim {
            old: 5,
            holder: hn(i + 1),
            expires_at: t(i) + 50,
        },
    ));
    already.push(op_event(7, t(i) + 6, Op::RetireClaim { claim: 5 }));
    let mut transfer_retired = prefix_nodes(i);
    transfer_retired.push(op_event(
        5,
        t(i) + 4,
        Op::AcquireClaim {
            node: 3,
            holder: h.clone(),
            expires_at: t(i) + 40,
        },
    ));
    transfer_retired.push(op_event(6, t(i) + 5, Op::RetireNode { node: 3 }));
    transfer_retired.push(op_event(
        7,
        t(i) + 6,
        Op::TransferClaim {
            old: 5,
            holder: hn(i + 1),
            expires_at: t(i) + 50,
        },
    ));
    let mut expired = prefix_nodes(i);
    expired.push(op_event(
        5,
        t(i) + 4,
        Op::AcquireClaim {
            node: 3,
            holder: h,
            expires_at: t(i) + 6,
        },
    ));
    expired.push(op_event(
        6,
        t(i) + 6,
        Op::TransferClaim {
            old: 5,
            holder: hn(i + 1),
            expires_at: t(i) + 50,
        },
    ));
    vec![
        claim_node_unknown,
        claim_node_retired,
        expiry,
        held,
        claim_unknown,
        already,
        transfer_retired,
        expired,
    ]
}

fn fault_logs(i: usize) -> Vec<Vec<LogEvent>> {
    vec![
        vec![raw(2, t(i), encode_record(&Record::Genesis))],
        vec![genesis(t(i)), raw(2, t(i) + 1, vec![0x1c])],
        vec![op_event(1, t(i), Op::AddKind { kind: kind(&kn(i)) })],
        vec![genesis(t(i)), event(2, t(i) + 1, Record::Genesis)],
        vec![
            genesis(t(i)),
            op_event(2, t(i) + 1, Op::RetireKind { kind: kind(&kn(i)) }),
        ],
        vec![
            genesis(t(i) + 4),
            op_event(2, t(i), Op::AddKind { kind: kind(&kn(i)) }),
        ],
    ]
}

pub fn coverage_logs() -> Vec<Vec<LogEvent>> {
    let mut logs = Vec::new();
    for i in 0..COVERAGE_MIN {
        logs.extend(accepted_logs(i));
        logs.extend(reject_kind_logs(i));
        logs.extend(reject_graph_logs(i));
        logs.extend(reject_claim_logs(i));
        logs.extend(fault_logs(i));
    }
    logs
}

pub fn parity_corpus() -> Vec<Vec<LogEvent>> {
    let mut logs = generate_corpus(SEED, PARITY_LOGS);
    logs.extend(coverage_logs());
    logs
}

pub fn sized_add_kind(payload_len: usize) -> Vec<u8> {
    encode_record(&Record::Op(Op::AddKind {
        kind: kind(&"a".repeat(payload_len.saturating_sub(5))),
    }))
}
