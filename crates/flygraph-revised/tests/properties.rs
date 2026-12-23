#![forbid(unsafe_code)]

mod generators;
mod lean_runner;
mod oracle;

use generators::{
    COVERAGE_MIN, LEAN_PAYLOAD_CEILING, PARITY_LOGS, SEED, coverage_logs, generate_corpus, genesis,
    kind, op_event, option_marker_two_create_node, option_marker_two_label_node, parity_corpus,
    raw, sized_add_kind,
};
use lean_runner::{assert_match, assert_match_batched, run_lean};
use oracle::{
    Fault, LogEvent, MAX_PAYLOAD, Op, Record, RejectReason, check, decode_record, encode_record,
    genesis as genesis_state, op_size, replay,
};

const REJECT_REASONS: [RejectReason; 20] = [
    RejectReason::ClockRewind,
    RejectReason::KindWasRetired,
    RejectReason::KindExists,
    RejectReason::KindUnknown,
    RejectReason::KindAlreadyRetired,
    RejectReason::KindInactive,
    RejectReason::NodeUnknown,
    RejectReason::NodeRetired,
    RejectReason::EdgeUnknown,
    RejectReason::EdgeRetired,
    RejectReason::EndpointUnknown,
    RejectReason::EndpointRetired,
    RejectReason::ClaimNodeUnknown,
    RejectReason::ClaimNodeRetired,
    RejectReason::ExpiryNotFuture,
    RejectReason::NodeHeld,
    RejectReason::ClaimUnknown,
    RejectReason::ClaimAlreadyRetired,
    RejectReason::TransferNodeRetired,
    RejectReason::ClaimExpired,
];

#[derive(Default)]
struct Coverage {
    genesis: usize,
    ops: [usize; 11],
    reasons: [usize; 20],
    wrong_seq: usize,
    undecodable: usize,
    missing_genesis: usize,
    repeated_genesis: usize,
    rejected_op: usize,
    time_backwards: usize,
}

fn op_index(op: &Op) -> usize {
    match op {
        Op::AddKind { .. } => 0,
        Op::RetireKind { .. } => 1,
        Op::CreateNode { .. } => 2,
        Op::LabelNode { .. } => 3,
        Op::RetireNode { .. } => 4,
        Op::CreateEdge { .. } => 5,
        Op::LabelEdge { .. } => 6,
        Op::RetireEdge { .. } => 7,
        Op::AcquireClaim { .. } => 8,
        Op::RetireClaim { .. } => 9,
        Op::TransferClaim { .. } => 10,
    }
}

fn reason_index(reason: RejectReason) -> Option<usize> {
    REJECT_REASONS.iter().position(|r| *r == reason)
}

fn tally_fault(coverage: &mut Coverage, fault: Fault) {
    match fault {
        Fault::WrongSeq => coverage.wrong_seq += 1,
        Fault::Undecodable => coverage.undecodable += 1,
        Fault::MissingGenesis => coverage.missing_genesis += 1,
        Fault::RepeatedGenesis => coverage.repeated_genesis += 1,
        Fault::Rejected(reason) => {
            coverage.rejected_op += 1;
            if reason == RejectReason::ClockRewind {
                coverage.time_backwards += 1;
            }
            if let Some(idx) = reason_index(reason) {
                coverage.reasons[idx] += 1;
            }
        }
    }
}

fn tally_accepted(coverage: &mut Coverage, event: &LogEvent) {
    match decode_record(&event.payload) {
        Some(Record::Genesis) => coverage.genesis += 1,
        Some(Record::Op(op)) => coverage.ops[op_index(&op)] += 1,
        None => {}
    }
}

fn tally_log(coverage: &mut Coverage, log: &[LogEvent]) {
    let mut prefix = Vec::new();
    for event in log {
        prefix.push(event.clone());
        let outcome = replay(&prefix);
        if let Some((_, fault)) = outcome.fault {
            tally_fault(coverage, fault);
            break;
        }
        tally_accepted(coverage, event);
    }
}

fn tally_corpus(logs: &[Vec<LogEvent>]) -> Coverage {
    let mut coverage = Coverage::default();
    for log in logs {
        tally_log(&mut coverage, log);
    }
    coverage
}

fn assert_at_least(count: usize, label: &str) {
    assert!(count >= COVERAGE_MIN, "{label} {count}");
}

fn assert_op_counts(coverage: &Coverage) {
    for (idx, count) in coverage.ops.iter().enumerate() {
        assert_at_least(*count, &format!("op {idx}"));
    }
}

fn assert_reason_counts(coverage: &Coverage) {
    for (idx, count) in coverage.reasons.iter().enumerate() {
        assert_at_least(*count, REJECT_REASONS[idx].as_str());
    }
}

fn assert_fault_counts(coverage: &Coverage) {
    assert_at_least(coverage.wrong_seq, "wrongSeq");
    assert_at_least(coverage.undecodable, "undecodable");
    assert_at_least(coverage.missing_genesis, "missingGenesis");
    assert_at_least(coverage.repeated_genesis, "repeatedGenesis");
    assert_at_least(coverage.rejected_op, "rejected");
    assert_at_least(coverage.time_backwards, "clockRewind");
}

fn assert_coverage(coverage: &Coverage) {
    assert_at_least(coverage.genesis, "genesis");
    assert_op_counts(coverage);
    assert_reason_counts(coverage);
    assert_fault_counts(coverage);
}

fn sized_kind_op(payload_len: usize) -> Op {
    Op::AddKind {
        kind: kind(&"a".repeat(payload_len.saturating_sub(5))),
    }
}

#[test]
fn generators_are_deterministic() {
    let a = generate_corpus(SEED, 32);
    let b = generate_corpus(SEED, 32);
    assert_eq!(a, b);
    assert_eq!(generate_corpus(SEED, 8), generate_corpus(SEED, 8));
}

#[test]
fn lean_parity_ten_thousand_logs() {
    let logs = parity_corpus();
    assert!(logs.len() >= PARITY_LOGS);
    assert_match_batched(&logs, 250);
}

#[test]
fn fixed_seed_coverage_counts() {
    let mut logs = generate_corpus(SEED, PARITY_LOGS);
    logs.extend(coverage_logs());
    let coverage = tally_corpus(&logs);
    assert_coverage(&coverage);
}

fn assert_max_payload_accepted() {
    let state = genesis_state(0);
    let valid = sized_kind_op(MAX_PAYLOAD);
    assert_eq!(op_size(&valid), MAX_PAYLOAD);
    assert_eq!(encode_record(&Record::Op(valid.clone())).len(), MAX_PAYLOAD);
    assert_eq!(check(&state, 1, &valid), None);
    let valid_log = vec![genesis(0), raw(2, 1, encode_record(&Record::Op(valid)))];
    let valid_out = replay(&valid_log);
    assert!(valid_out.fault.is_none());
    match valid_out.state {
        Some(state) => assert_eq!(state.last_id(), 2),
        None => panic!("state"),
    }
}

fn assert_max_payload_rejected() {
    let state = genesis_state(0);
    let over = sized_kind_op(MAX_PAYLOAD + 1);
    assert_eq!(op_size(&over), MAX_PAYLOAD + 1);
    assert_eq!(check(&state, 1, &over), Some(RejectReason::TooLarge));
    let over_payload = encode_record(&Record::Op(over));
    assert_eq!(over_payload.len(), MAX_PAYLOAD + 1);
    assert_eq!(decode_record(&over_payload), None);
    let over_log = vec![genesis(0), raw(2, 1, over_payload)];
    assert_eq!(replay(&over_log).fault, Some((2, Fault::Undecodable)));
}

#[test]
fn max_payload_limit_direct() {
    assert_eq!(MAX_PAYLOAD, 16_777_171);
    assert_max_payload_accepted();
    assert_max_payload_rejected();
}

#[test]
fn lean_runner_accepts_exact_ceiling_payload() {
    let payload = sized_add_kind(LEAN_PAYLOAD_CEILING);
    assert_eq!(payload.len(), LEAN_PAYLOAD_CEILING);
    let log = vec![genesis(0), raw(2, 1, payload)];
    assert_match(std::slice::from_ref(&log));
    let lines = run_lean(std::slice::from_ref(&log));
    assert!(lines.iter().any(|line| line == "ok"));
}

#[test]
fn directed_claim_node_retired() {
    let log = vec![
        genesis(0),
        op_event(
            2,
            1,
            Op::AddKind {
                kind: kind("person"),
            },
        ),
        op_event(
            3,
            2,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ),
        op_event(4, 3, Op::RetireNode { node: 3 }),
        op_event(
            5,
            4,
            Op::AcquireClaim {
                node: 3,
                holder: "ann".into(),
                expires_at: 20,
            },
        ),
    ];
    assert_match(std::slice::from_ref(&log));
    assert_eq!(
        replay(&log).fault,
        Some((5, Fault::Rejected(RejectReason::ClaimNodeRetired)))
    );
}

fn assert_option_tag_two_undecodable(payload: Vec<u8>, seq: u64) {
    let mut log = vec![
        genesis(0),
        op_event(
            2,
            1,
            Op::AddKind {
                kind: kind("person"),
            },
        ),
    ];
    if seq == 4 {
        log.push(op_event(
            3,
            2,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ));
    }
    log.push(raw(seq, seq as i64 - 1, payload));
    assert_match(std::slice::from_ref(&log));
    assert_eq!(replay(&log).fault, Some((seq, Fault::Undecodable)));
}

#[test]
fn directed_option_tag_two_is_undecodable() {
    assert_option_tag_two_undecodable(option_marker_two_create_node(), 3);
    assert_option_tag_two_undecodable(option_marker_two_label_node(3), 4);
}

#[test]
fn directed_label_edge_retired() {
    let log = vec![
        genesis(0),
        op_event(
            2,
            1,
            Op::AddKind {
                kind: kind("person"),
            },
        ),
        op_event(3, 2, Op::AddKind { kind: kind("link") }),
        op_event(
            4,
            3,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ),
        op_event(
            5,
            4,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ),
        op_event(
            6,
            5,
            Op::CreateEdge {
                src: 4,
                dst: 5,
                kind: kind("link"),
            },
        ),
        op_event(7, 6, Op::RetireEdge { edge: 6 }),
        op_event(
            8,
            7,
            Op::LabelEdge {
                edge: 6,
                kind: kind("link"),
            },
        ),
    ];
    assert_match(std::slice::from_ref(&log));
    assert_eq!(
        replay(&log).fault,
        Some((8, Fault::Rejected(RejectReason::EdgeRetired)))
    );
}

#[test]
fn directed_transfer_claim_state_before_expiry() {
    let log = vec![
        genesis(0),
        op_event(
            2,
            1,
            Op::AddKind {
                kind: kind("person"),
            },
        ),
        op_event(
            3,
            2,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ),
        op_event(
            4,
            3,
            Op::AcquireClaim {
                node: 3,
                holder: "ann".into(),
                expires_at: 10,
            },
        ),
        op_event(5, 4, Op::RetireNode { node: 3 }),
        op_event(
            6,
            10,
            Op::TransferClaim {
                old: 4,
                holder: "bob".into(),
                expires_at: 10,
            },
        ),
    ];
    assert_match(std::slice::from_ref(&log));
    assert_eq!(
        replay(&log).fault,
        Some((6, Fault::Rejected(RejectReason::TransferNodeRetired)))
    );
}

#[test]
fn directed_transfer_expired_before_new_expiry() {
    let log = vec![
        genesis(0),
        op_event(
            2,
            1,
            Op::AddKind {
                kind: kind("person"),
            },
        ),
        op_event(
            3,
            2,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ),
        op_event(
            4,
            3,
            Op::AcquireClaim {
                node: 3,
                holder: "ann".into(),
                expires_at: 8,
            },
        ),
        op_event(
            5,
            8,
            Op::TransferClaim {
                old: 4,
                holder: "bob".into(),
                expires_at: 8,
            },
        ),
    ];
    assert_match(std::slice::from_ref(&log));
    assert_eq!(
        replay(&log).fault,
        Some((5, Fault::Rejected(RejectReason::ClaimExpired)))
    );
}

#[test]
fn directed_edge_unknown_and_retired() {
    let unknown = vec![genesis(0), op_event(2, 1, Op::RetireEdge { edge: 9 })];
    assert_match(std::slice::from_ref(&unknown));
    assert_eq!(
        replay(&unknown).fault,
        Some((2, Fault::Rejected(RejectReason::EdgeUnknown)))
    );
    let retired = vec![
        genesis(0),
        op_event(
            2,
            1,
            Op::AddKind {
                kind: kind("person"),
            },
        ),
        op_event(3, 2, Op::AddKind { kind: kind("link") }),
        op_event(
            4,
            3,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ),
        op_event(
            5,
            4,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ),
        op_event(
            6,
            5,
            Op::CreateEdge {
                src: 4,
                dst: 5,
                kind: kind("link"),
            },
        ),
        op_event(7, 6, Op::RetireEdge { edge: 6 }),
        op_event(8, 7, Op::RetireEdge { edge: 6 }),
    ];
    assert_match(std::slice::from_ref(&retired));
    assert_eq!(
        replay(&retired).fault,
        Some((8, Fault::Rejected(RejectReason::EdgeRetired)))
    );
}

#[test]
fn directed_create_edge_endpoint_retired() {
    let log = vec![
        genesis(0),
        op_event(
            2,
            1,
            Op::AddKind {
                kind: kind("person"),
            },
        ),
        op_event(3, 2, Op::AddKind { kind: kind("link") }),
        op_event(
            4,
            3,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ),
        op_event(
            5,
            4,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ),
        op_event(6, 5, Op::RetireNode { node: 4 }),
        op_event(
            7,
            6,
            Op::CreateEdge {
                src: 4,
                dst: 5,
                kind: kind("link"),
            },
        ),
    ];
    assert_match(std::slice::from_ref(&log));
    assert_eq!(
        replay(&log).fault,
        Some((7, Fault::Rejected(RejectReason::EndpointRetired)))
    );
}

#[test]
fn directed_create_edge_unknown_before_retired() {
    let log = vec![
        genesis(0),
        op_event(
            2,
            1,
            Op::AddKind {
                kind: kind("person"),
            },
        ),
        op_event(3, 2, Op::AddKind { kind: kind("link") }),
        op_event(
            4,
            3,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ),
        op_event(5, 4, Op::RetireNode { node: 4 }),
        op_event(
            6,
            5,
            Op::CreateEdge {
                src: 4,
                dst: 99,
                kind: kind("link"),
            },
        ),
    ];
    assert_match(std::slice::from_ref(&log));
    assert_eq!(
        replay(&log).fault,
        Some((6, Fault::Rejected(RejectReason::EndpointUnknown)))
    );
}

#[test]
fn directed_label_node_kind_before_node() {
    let log = vec![
        genesis(0),
        op_event(
            2,
            1,
            Op::LabelNode {
                node: 99,
                kind: kind("missing"),
                value: None,
            },
        ),
    ];
    assert_match(std::slice::from_ref(&log));
    assert_eq!(
        replay(&log).fault,
        Some((2, Fault::Rejected(RejectReason::KindInactive)))
    );
}

#[test]
fn directed_empty_and_flygraph_kinds_and_holders() {
    let log = vec![
        genesis(0),
        op_event(2, 1, Op::AddKind { kind: kind("") }),
        op_event(
            3,
            2,
            Op::AddKind {
                kind: kind("flygraph:x"),
            },
        ),
        op_event(
            4,
            3,
            Op::CreateNode {
                kind: kind(""),
                value: Some(String::new()),
            },
        ),
        op_event(
            5,
            4,
            Op::AcquireClaim {
                node: 4,
                holder: String::new(),
                expires_at: 20,
            },
        ),
    ];
    assert_match(std::slice::from_ref(&log));
    assert!(replay(&log).fault.is_none());
}

#[test]
fn directed_lease_expiry_equals_now_is_free() {
    let log = vec![
        genesis(0),
        op_event(
            2,
            1,
            Op::AddKind {
                kind: kind("person"),
            },
        ),
        op_event(
            3,
            2,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ),
        op_event(
            4,
            3,
            Op::AcquireClaim {
                node: 3,
                holder: "ann".into(),
                expires_at: 10,
            },
        ),
        op_event(
            5,
            10,
            Op::AcquireClaim {
                node: 3,
                holder: "bob".into(),
                expires_at: 20,
            },
        ),
    ];
    assert_match(std::slice::from_ref(&log));
    assert!(replay(&log).fault.is_none());
}

#[test]
fn directed_wrong_seq_reports_expected_position() {
    let log = vec![genesis(0), raw(4, 1, encode_record(&Record::Genesis))];
    assert_match(std::slice::from_ref(&log));
    assert_eq!(replay(&log).fault, Some((2, Fault::WrongSeq)));
}

#[test]
fn directed_stops_at_first_fault() {
    let log = vec![
        genesis(0),
        op_event(
            2,
            1,
            Op::AddKind {
                kind: kind("person"),
            },
        ),
        raw(3, 2, vec![0x00]),
        op_event(4, 3, Op::AddKind { kind: kind("link") }),
    ];
    assert_match(std::slice::from_ref(&log));
    let outcome = replay(&log);
    assert_eq!(outcome.fault, Some((3, Fault::Undecodable)));
    assert_eq!(outcome.state.expect("prefix").last_id(), 2);
}

#[test]
fn directed_trailing_bytes_undecodable() {
    let mut payload = encode_record(&Record::Op(Op::AddKind {
        kind: kind("person"),
    }));
    payload.push(0);
    let log = vec![genesis(0), raw(2, 1, payload)];
    assert_match(std::slice::from_ref(&log));
    assert_eq!(replay(&log).fault, Some((2, Fault::Undecodable)));
}

#[test]
fn directed_label_node_does_not_create_unknown() {
    let log = vec![
        genesis(0),
        op_event(
            2,
            1,
            Op::AddKind {
                kind: kind("person"),
            },
        ),
        op_event(
            3,
            2,
            Op::LabelNode {
                node: 99,
                kind: kind("person"),
                value: None,
            },
        ),
    ];
    assert_match(std::slice::from_ref(&log));
    assert_eq!(
        replay(&log).fault,
        Some((3, Fault::Rejected(RejectReason::NodeUnknown)))
    );
}

#[test]
fn directed_edge_or_claim_id_is_not_a_node() {
    let log = vec![
        genesis(0),
        op_event(
            2,
            1,
            Op::AddKind {
                kind: kind("person"),
            },
        ),
        op_event(3, 2, Op::AddKind { kind: kind("link") }),
        op_event(
            4,
            3,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ),
        op_event(
            5,
            4,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ),
        op_event(
            6,
            5,
            Op::CreateEdge {
                src: 4,
                dst: 5,
                kind: kind("link"),
            },
        ),
        op_event(
            7,
            6,
            Op::LabelNode {
                node: 6,
                kind: kind("person"),
                value: None,
            },
        ),
    ];
    assert_match(std::slice::from_ref(&log));
    assert_eq!(
        replay(&log).fault,
        Some((7, Fault::Rejected(RejectReason::NodeUnknown)))
    );
}

#[test]
fn directed_retired_kind_cannot_label() {
    let log = vec![
        genesis(0),
        op_event(
            2,
            1,
            Op::AddKind {
                kind: kind("person"),
            },
        ),
        op_event(
            3,
            2,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ),
        op_event(
            4,
            3,
            Op::RetireKind {
                kind: kind("person"),
            },
        ),
        op_event(
            5,
            4,
            Op::LabelNode {
                node: 3,
                kind: kind("person"),
                value: None,
            },
        ),
    ];
    assert_match(std::slice::from_ref(&log));
    assert_eq!(
        replay(&log).fault,
        Some((5, Fault::Rejected(RejectReason::KindInactive)))
    );
}

#[test]
fn directed_retire_edge_after_endpoint_retired() {
    let log = vec![
        genesis(0),
        op_event(
            2,
            1,
            Op::AddKind {
                kind: kind("person"),
            },
        ),
        op_event(3, 2, Op::AddKind { kind: kind("link") }),
        op_event(
            4,
            3,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ),
        op_event(
            5,
            4,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ),
        op_event(
            6,
            5,
            Op::CreateEdge {
                src: 4,
                dst: 5,
                kind: kind("link"),
            },
        ),
        op_event(7, 6, Op::RetireNode { node: 4 }),
        op_event(8, 7, Op::RetireEdge { edge: 6 }),
    ];
    assert_match(std::slice::from_ref(&log));
    let outcome = replay(&log);
    assert!(outcome.fault.is_none());
    let state = outcome.state.expect("state");
    let retired = state
        .edges
        .iter()
        .find(|r| r.event_id == 8)
        .expect("retired row");
    assert_eq!(retired.src, 4);
    assert_eq!(retired.dst, 5);
}

#[test]
fn directed_label_edge_retired_endpoint() {
    let log = vec![
        genesis(0),
        op_event(
            2,
            1,
            Op::AddKind {
                kind: kind("person"),
            },
        ),
        op_event(3, 2, Op::AddKind { kind: kind("link") }),
        op_event(
            4,
            3,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ),
        op_event(
            5,
            4,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ),
        op_event(
            6,
            5,
            Op::CreateEdge {
                src: 4,
                dst: 5,
                kind: kind("link"),
            },
        ),
        op_event(7, 6, Op::RetireNode { node: 4 }),
        op_event(
            8,
            7,
            Op::LabelEdge {
                edge: 6,
                kind: kind("link"),
            },
        ),
    ];
    assert_match(std::slice::from_ref(&log));
    assert_eq!(
        replay(&log).fault,
        Some((8, Fault::Rejected(RejectReason::EndpointRetired)))
    );
}

#[test]
fn directed_transfer_replaces_lease() {
    let log = vec![
        genesis(0),
        op_event(
            2,
            1,
            Op::AddKind {
                kind: kind("person"),
            },
        ),
        op_event(
            3,
            2,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ),
        op_event(
            4,
            3,
            Op::AcquireClaim {
                node: 3,
                holder: "ann".into(),
                expires_at: 40,
            },
        ),
        op_event(
            5,
            4,
            Op::TransferClaim {
                old: 4,
                holder: "bob".into(),
                expires_at: 50,
            },
        ),
        op_event(
            6,
            5,
            Op::AcquireClaim {
                node: 3,
                holder: "cy".into(),
                expires_at: 60,
            },
        ),
    ];
    assert_match(std::slice::from_ref(&log));
    assert_eq!(
        replay(&log).fault,
        Some((6, Fault::Rejected(RejectReason::NodeHeld)))
    );
    let prefix = &log[..5];
    let state = replay(prefix).state.expect("state");
    assert!(
        state
            .claims
            .iter()
            .any(|r| r.claim == 4 && r.status == oracle::ClaimStatus::Retired && r.event_id == 5)
    );
    assert!(
        state
            .claims
            .iter()
            .any(|r| r.claim == 5 && r.status == oracle::ClaimStatus::Leased && r.holder == "bob")
    );
}

#[test]
fn directed_new_entity_id_equals_event_id() {
    let log = vec![
        genesis(0),
        op_event(
            2,
            1,
            Op::AddKind {
                kind: kind("person"),
            },
        ),
        op_event(
            3,
            2,
            Op::CreateNode {
                kind: kind("person"),
                value: None,
            },
        ),
    ];
    assert_match(std::slice::from_ref(&log));
    let state = replay(&log).state.expect("state");
    assert_eq!(state.nodes[0].node, 3);
    assert_eq!(state.nodes[0].event_id, 3);
}
