pub const K_RETIRED: &str = "flygraph:retired";
pub const K_LEASE: &str = "flygraph:lease";

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EventId(pub i64);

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
pub struct NodeRec {
    pub event_id: u64,
    pub node_id: String,
    pub kind: String,
    pub value: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EdgeRec {
    pub event_id: u64,
    pub edge_id: String,
    pub src_node_id: String,
    pub dst_node_id: String,
    pub kind: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimRec {
    pub event_id: u64,
    pub claim_id: String,
    pub node_id: String,
    pub holder: String,
    pub kind: String,
    pub expires_at: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NodeRow {
    pub event_id: EventId,
    pub node_id: String,
    pub kind: String,
    pub value: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EdgeRow {
    pub event_id: EventId,
    pub edge_id: String,
    pub src_node_id: String,
    pub dst_node_id: String,
    pub kind: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimRow {
    pub event_id: EventId,
    pub claim_id: String,
    pub node_id: String,
    pub holder: String,
    pub kind: String,
    pub expires_at: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KindRow {
    pub event_id: EventId,
    pub kind: String,
    pub version: i64,
    pub retired: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Change {
    Kind(KindRow),
    Node(NodeRow),
    Edge(EdgeRow),
    Claim(ClaimRow),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Recorded<T> {
    pub event_id: EventId,
    pub recorded_at: i64,
    pub row: T,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VocabState {
    pub version: i64,
    pub kinds: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct GraphState {
    pub(crate) events: Vec<EventRow>,
    pub(crate) vocab: Vec<VocabRow>,
    pub(crate) nodes: Vec<NodeRec>,
    pub(crate) edges: Vec<EdgeRec>,
    pub(crate) claims: Vec<ClaimRec>,
    pub(crate) index: Box<crate::index::GraphIndex>,
}

impl GraphState {
    pub fn events(&self) -> &[EventRow] {
        &self.events
    }

    pub fn vocab(&self) -> &[VocabRow] {
        &self.vocab
    }

    pub fn nodes(&self) -> &[NodeRec] {
        &self.nodes
    }

    pub fn edges(&self) -> &[EdgeRec] {
        &self.edges
    }

    pub fn claims(&self) -> &[ClaimRec] {
        &self.claims
    }
}

impl PartialEq for GraphState {
    fn eq(&self, other: &Self) -> bool {
        self.events == other.events
            && self.vocab == other.vocab
            && self.nodes == other.nodes
            && self.edges == other.edges
            && self.claims == other.claims
    }
}

impl Eq for GraphState {}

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

pub fn implicit_genesis(t0: i64) -> GraphState {
    GraphState::assemble(
        vec![EventRow {
            event_id: 1,
            recorded_at: t0,
        }],
        vec![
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
        Vec::new(),
        Vec::new(),
        Vec::new(),
    )
}

pub fn to_event_id(n: u64) -> EventId {
    EventId(n as i64)
}

impl NodeRec {
    pub fn to_row(&self) -> NodeRow {
        NodeRow {
            event_id: to_event_id(self.event_id),
            node_id: self.node_id.clone(),
            kind: self.kind.clone(),
            value: self.value.clone(),
        }
    }
}

impl EdgeRec {
    pub fn to_row(&self) -> EdgeRow {
        EdgeRow {
            event_id: to_event_id(self.event_id),
            edge_id: self.edge_id.clone(),
            src_node_id: self.src_node_id.clone(),
            dst_node_id: self.dst_node_id.clone(),
            kind: self.kind.clone(),
        }
    }
}

impl ClaimRec {
    pub fn to_row(&self) -> ClaimRow {
        ClaimRow {
            event_id: to_event_id(self.event_id),
            claim_id: self.claim_id.clone(),
            node_id: self.node_id.clone(),
            holder: self.holder.clone(),
            kind: self.kind.clone(),
            expires_at: self.expires_at,
        }
    }
}
