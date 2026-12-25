set_option linter.unusedSimpArgs false

namespace RevisedAlgebra

abbrev EventId := UInt64
abbrev Timestamp := Int
abbrev NodeId := UInt64
abbrev EdgeId := UInt64
abbrev ClaimId := UInt64
abbrev KindName := String

inductive Op (L : Type) where
  | addKind (kind : L)
  | retireKind (kind : L)
  | createNode (kind : L) (value : Option String)
  | labelNode (node : NodeId) (kind : L) (value : Option String)
  | retireNode (node : NodeId)
  | createEdge (src dst : NodeId) (kind : L)
  | labelEdge (edge : EdgeId) (kind : L)
  | retireEdge (edge : EdgeId)
  | acquireClaim (node : NodeId) (holder : String) (expiresAt : Timestamp)
  | retireClaim (claim : ClaimId)
  | transferClaim (old : ClaimId) (holder : String) (expiresAt : Timestamp)
  deriving DecidableEq, Repr

inductive Reject where
  | tooLarge
  | expiryOutOfRange
  | idsExhausted
  | clockRewind
  | clockTooFar
  | kindWasRetired
  | kindExists
  | kindUnknown
  | kindAlreadyRetired
  | kindInactive
  | nodeUnknown
  | nodeRetired
  | edgeUnknown
  | edgeRetired
  | endpointUnknown
  | endpointRetired
  | claimNodeUnknown
  | claimNodeRetired
  | expiryNotFuture
  | nodeHeld
  | claimUnknown
  | claimAlreadyRetired
  | transferNodeRetired
  | claimExpired
  deriving DecidableEq, Repr

structure Event where
  id : EventId
  time : Timestamp
  deriving DecidableEq, Repr

inductive KindAction where
  | add
  | retire
  deriving DecidableEq, Repr

structure KindRow (L : Type) where
  eventId : EventId
  kind : L
  action : KindAction
  deriving DecidableEq, Repr

inductive NodeEntry (L : Type) where
  | labeled (kind : L) (value : Option String)
  | retired
  deriving DecidableEq, Repr

inductive EdgeEntry (L : Type) where
  | linked (kind : L)
  | retired
  deriving DecidableEq, Repr

inductive ClaimStatus where
  | leased
  | retired
  deriving DecidableEq, Repr

structure NodeRow (L : Type) where
  eventId : EventId
  node : NodeId
  entry : NodeEntry L
  deriving DecidableEq, Repr

structure EdgeRow (L : Type) where
  eventId : EventId
  edge : EdgeId
  src : NodeId
  dst : NodeId
  entry : EdgeEntry L
  deriving DecidableEq, Repr

structure ClaimRow where
  eventId : EventId
  claim : ClaimId
  node : NodeId
  holder : String
  status : ClaimStatus
  expiresAt : Timestamp
  deriving DecidableEq, Repr

structure Graph (L : Type) where
  nodes : List (NodeRow L)
  edges : List (EdgeRow L)
  claims : List ClaimRow
  deriving DecidableEq, Repr

structure State (L : Type) where
  events : List Event
  kinds : List (KindRow L)
  graph : Graph L
  deriving DecidableEq, Repr

def genesis {L : Type} (t0 : Timestamp) : State L :=
  { events := [⟨1, t0⟩], kinds := [], graph := ⟨[], [], []⟩ }

def State.lastId {L : Type} (s : State L) : EventId :=
  match s.events with
  | e :: _ => e.id
  | [] => 0

def State.lastTime {L : Type} (s : State L) : Timestamp :=
  match s.events with
  | e :: _ => e.time
  | [] => 0

def NodeEntry.isRetired {L : Type} : NodeEntry L → Bool
  | .retired => true
  | .labeled _ _ => false

def EdgeEntry.isRetired {L : Type} : EdgeEntry L → Bool
  | .retired => true
  | .linked _ => false

def kindKnown {L : Type} [DecidableEq L] (kinds : List (KindRow L)) (k : L) : Bool :=
  kinds.any fun r => r.kind == k

def kindRetired {L : Type} [DecidableEq L] (kinds : List (KindRow L)) (k : L) : Bool :=
  kinds.any fun r => r.kind == k && r.action == .retire

def Graph.nodeKnown {L : Type} (g : Graph L) (n : NodeId) : Bool :=
  g.nodes.any fun r => r.node == n

def Graph.nodeRetired {L : Type} (g : Graph L) (n : NodeId) : Bool :=
  g.nodes.any fun r => r.node == n && r.entry.isRetired

def Graph.edgeKnown {L : Type} (g : Graph L) (e : EdgeId) : Bool :=
  g.edges.any fun r => r.edge == e

def Graph.edgeRetired {L : Type} (g : Graph L) (e : EdgeId) : Bool :=
  g.edges.any fun r => r.edge == e && r.entry.isRetired

def Graph.edgeEndpoints {L : Type} (g : Graph L) (e : EdgeId) : Option (NodeId × NodeId) :=
  (g.edges.find? fun r => r.edge == e).map fun r => (r.src, r.dst)

def Graph.storedEndpointRetired {L : Type} (g : Graph L) (e : EdgeId) : Bool :=
  match g.edgeEndpoints e with
  | none => false
  | some (a, b) => g.nodeRetired a || g.nodeRetired b

def Graph.claimKnown {L : Type} (g : Graph L) (c : ClaimId) : Bool :=
  g.claims.any fun r => r.claim == c

def Graph.claimRetired {L : Type} (g : Graph L) (c : ClaimId) : Bool :=
  g.claims.any fun r => r.claim == c && r.status == .retired

def Graph.leaseOf {L : Type} (g : Graph L) (c : ClaimId) : Option ClaimRow :=
  g.claims.find? fun r => r.claim == c && r.status == .leased

def Graph.nodeHeld {L : Type} (g : Graph L) (n : NodeId) (ts : Timestamp) : Bool :=
  g.claims.any fun r =>
    r.node == n && r.status == .leased && !g.claimRetired r.claim && decide (ts < r.expiresAt)

def frameLimit : Nat := 16777216
def frameCountBytes : Nat := 4
def recordHeaderBytes : Nat := 20
def genesisPayloadBytes : Nat := 1
def maxPayload : Nat :=
  frameLimit - frameCountBytes - (recordHeaderBytes + genesisPayloadBytes) - recordHeaderBytes
def maxEventId : Nat := 2 ^ 63 - 1
def minTime : Timestamp := -9223372036854775808
def maxTime : Timestamp := 9223372036854775807
def maxClock : Timestamp := 4611686018427387904

def expiryFits {L : Type} : Op L → Bool
  | .acquireClaim _ _ x => decide (minTime ≤ x ∧ x ≤ maxTime)
  | .transferClaim _ _ x => decide (minTime ≤ x ∧ x ≤ maxTime)
  | _ => true

def textSize (s : String) : Nat := 4 + s.utf8ByteSize

def valueSize : Option String → Nat
  | none => 1
  | some s => 1 + textSize s

def opSize : Op KindName → Nat
  | .addKind k => 1 + textSize k
  | .retireKind k => 1 + textSize k
  | .createNode k v => 1 + textSize k + valueSize v
  | .labelNode _ k v => 1 + 8 + textSize k + valueSize v
  | .retireNode _ => 1 + 8
  | .createEdge _ _ k => 1 + 8 + 8 + textSize k
  | .labelEdge _ k => 1 + 8 + textSize k
  | .retireEdge _ => 1 + 8
  | .acquireClaim _ h _ => 1 + 8 + textSize h + 8
  | .retireClaim _ => 1 + 8
  | .transferClaim _ h _ => 1 + 8 + textSize h + 8

abbrev Rules := List (Reject × Bool)

def firstBroken : Rules → Option Reject
  | [] => none
  | (r, broken) :: rest => if broken then some r else firstBroken rest

def limitRules (s : State KindName) (ts : Timestamp) (op : Op KindName) : Rules :=
  [(.tooLarge, decide (maxPayload < opSize op)),
   (.expiryOutOfRange, !expiryFits op),
   (.idsExhausted, decide (maxEventId ≤ s.lastId.toNat)),
   (.clockRewind, decide (ts < s.lastTime)),
   (.clockTooFar, decide (maxClock < ts))]

def kindRules {L : Type} [DecidableEq L] (kinds : List (KindRow L)) : Op L → Rules
  | .addKind k => [(.kindWasRetired, kindRetired kinds k), (.kindExists, kindKnown kinds k)]
  | .retireKind k =>
    [(.kindUnknown, !kindKnown kinds k), (.kindAlreadyRetired, kindRetired kinds k)]
  | .createNode k _ => [(.kindInactive, !kindKnown kinds k || kindRetired kinds k)]
  | .labelNode _ k _ => [(.kindInactive, !kindKnown kinds k || kindRetired kinds k)]
  | .createEdge _ _ k => [(.kindInactive, !kindKnown kinds k || kindRetired kinds k)]
  | .labelEdge _ k => [(.kindInactive, !kindKnown kinds k || kindRetired kinds k)]
  | _ => []

def endpointRules {L : Type} (g : Graph L) (a b : NodeId) : Rules :=
  [(.endpointUnknown, !g.nodeKnown a || !g.nodeKnown b),
   (.endpointRetired, g.nodeRetired a || g.nodeRetired b)]

def graphRules {L : Type} (g : Graph L) (ts : Timestamp) : Op L → Rules
  | .addKind _ => []
  | .retireKind _ => []
  | .createNode _ _ => []
  | .labelNode n _ _ => [(.nodeUnknown, !g.nodeKnown n), (.nodeRetired, g.nodeRetired n)]
  | .retireNode n => [(.nodeUnknown, !g.nodeKnown n), (.nodeRetired, g.nodeRetired n)]
  | .createEdge a b _ => endpointRules g a b
  | .labelEdge e _ =>
    [(.edgeUnknown, !g.edgeKnown e),
     (.edgeRetired, g.edgeRetired e),
     (.endpointRetired, g.storedEndpointRetired e)]
  | .retireEdge e => [(.edgeUnknown, !g.edgeKnown e), (.edgeRetired, g.edgeRetired e)]
  | .acquireClaim n _ x =>
    [(.claimNodeUnknown, !g.nodeKnown n),
     (.claimNodeRetired, g.nodeRetired n),
     (.expiryNotFuture, decide (x ≤ ts)),
     (.nodeHeld, g.nodeHeld n ts)]
  | .retireClaim c =>
    match g.leaseOf c with
    | none => [(.claimUnknown, true)]
    | some _ => [(.claimAlreadyRetired, g.claimRetired c)]
  | .transferClaim o _ x =>
    match g.leaseOf o with
    | none => [(.claimUnknown, true)]
    | some old =>
      [(.claimAlreadyRetired, g.claimRetired o),
       (.transferNodeRetired, g.nodeRetired old.node),
       (.claimExpired, decide (old.expiresAt ≤ ts)),
       (.expiryNotFuture, decide (x ≤ ts))]

def rules (s : State KindName) (ts : Timestamp) (op : Op KindName) : Rules :=
  limitRules s ts op ++ kindRules s.kinds op ++ graphRules s.graph ts op

def check (s : State KindName) (ts : Timestamp) (op : Op KindName) : Option Reject :=
  firstBroken (rules s ts op)

def applyKinds {L : Type} (id : EventId) (kinds : List (KindRow L)) : Op L → List (KindRow L)
  | .addKind k => ⟨id, k, .add⟩ :: kinds
  | .retireKind k => ⟨id, k, .retire⟩ :: kinds
  | _ => kinds

def retiredRow (id : EventId) (old : ClaimRow) : ClaimRow :=
  { old with eventId := id, status := .retired }

def applyGraph {L : Type} (id : EventId) (g : Graph L) : Op L → Graph L
  | .addKind _ => g
  | .retireKind _ => g
  | .createNode k v => { g with nodes := ⟨id, id, .labeled k v⟩ :: g.nodes }
  | .labelNode n k v => { g with nodes := ⟨id, n, .labeled k v⟩ :: g.nodes }
  | .retireNode n => { g with nodes := ⟨id, n, .retired⟩ :: g.nodes }
  | .createEdge a b k => { g with edges := ⟨id, id, a, b, .linked k⟩ :: g.edges }
  | .labelEdge e k =>
    match g.edgeEndpoints e with
    | none => g
    | some (a, b) => { g with edges := ⟨id, e, a, b, .linked k⟩ :: g.edges }
  | .retireEdge e =>
    match g.edgeEndpoints e with
    | none => g
    | some (a, b) => { g with edges := ⟨id, e, a, b, .retired⟩ :: g.edges }
  | .acquireClaim n h x => { g with claims := ⟨id, id, n, h, .leased, x⟩ :: g.claims }
  | .retireClaim c =>
    match g.leaseOf c with
    | none => g
    | some old => { g with claims := retiredRow id old :: g.claims }
  | .transferClaim o h x =>
    match g.leaseOf o with
    | none => g
    | some old =>
      { g with
        claims := ⟨id, id, old.node, h, .leased, x⟩ :: retiredRow id old :: g.claims }

def apply {L : Type} (s : State L) (ts : Timestamp) (op : Op L) : State L :=
  let id := s.lastId + 1
  { events := ⟨id, ts⟩ :: s.events
    kinds := applyKinds id s.kinds op
    graph := applyGraph id s.graph op }

def step (s : State KindName) (ts : Timestamp) (op : Op KindName) :
    Except Reject (State KindName) :=
  match check s ts op with
  | some r => .error r
  | none => .ok (apply s ts op)

inductive Reachable : State KindName → Prop where
  | genesis (t0 : Timestamp) : Reachable (genesis t0)
  | step (s s' : State KindName) (ts : Timestamp) (op : Op KindName)
      (before : Reachable s) (accepted : step s ts op = .ok s') : Reachable s'

def KindIs {L : Type} (kinds : List (KindRow L)) (k : L) (a : KindAction) : Prop :=
  ∃ r ∈ kinds, r.kind = k ∧ r.action = a

def KindListed {L : Type} (kinds : List (KindRow L)) (k : L) : Prop :=
  ∃ r ∈ kinds, r.kind = k

def KindActive {L : Type} (kinds : List (KindRow L)) (k : L) : Prop :=
  KindListed kinds k ∧ ¬ KindIs kinds k .retire

def NodeListed {L : Type} (g : Graph L) (n : NodeId) : Prop :=
  ∃ r ∈ g.nodes, r.node = n

def NodeGone {L : Type} (g : Graph L) (n : NodeId) : Prop :=
  ∃ r ∈ g.nodes, r.node = n ∧ r.entry = .retired

def NodeLive {L : Type} (g : Graph L) (n : NodeId) : Prop :=
  NodeListed g n ∧ ¬ NodeGone g n

def EdgeListed {L : Type} (g : Graph L) (e : EdgeId) : Prop :=
  ∃ r ∈ g.edges, r.edge = e

def EdgeGone {L : Type} (g : Graph L) (e : EdgeId) : Prop :=
  ∃ r ∈ g.edges, r.edge = e ∧ r.entry = .retired

def ClaimListed {L : Type} (g : Graph L) (c : ClaimId) : Prop :=
  ∃ r ∈ g.claims, r.claim = c

def ClaimGone {L : Type} (g : Graph L) (c : ClaimId) : Prop :=
  ∃ r ∈ g.claims, r.claim = c ∧ r.status = .retired

def LiveLease {L : Type} (g : Graph L) (ts : Timestamp) (r : ClaimRow) : Prop :=
  r ∈ g.claims ∧ r.status = .leased ∧ ¬ ClaimGone g r.claim ∧ ts < r.expiresAt

inductive ValidRule (s : State KindName) (ts : Timestamp) : Op KindName → Prop where
  | addKind (k) (fresh : ¬ KindListed s.kinds k) : ValidRule s ts (.addKind k)
  | retireKind (k) (active : KindActive s.kinds k) : ValidRule s ts (.retireKind k)
  | createNode (k v) (active : KindActive s.kinds k) : ValidRule s ts (.createNode k v)
  | labelNode (n k v) (active : KindActive s.kinds k) (live : NodeLive s.graph n) :
      ValidRule s ts (.labelNode n k v)
  | retireNode (n) (live : NodeLive s.graph n) : ValidRule s ts (.retireNode n)
  | createEdge (a b k) (active : KindActive s.kinds k) (src : NodeLive s.graph a)
      (dst : NodeLive s.graph b) : ValidRule s ts (.createEdge a b k)
  | labelEdge (e k a b) (active : KindActive s.kinds k)
      (ends : s.graph.edgeEndpoints e = some (a, b)) (open_ : ¬ EdgeGone s.graph e)
      (src : ¬ NodeGone s.graph a) (dst : ¬ NodeGone s.graph b) :
      ValidRule s ts (.labelEdge e k)
  | retireEdge (e) (listed : EdgeListed s.graph e) (open_ : ¬ EdgeGone s.graph e) :
      ValidRule s ts (.retireEdge e)
  | acquireClaim (n h x) (live : NodeLive s.graph n) (future : ts < x)
      (free : ∀ r, LiveLease s.graph ts r → r.node ≠ n) :
      ValidRule s ts (.acquireClaim n h x)
  | retireClaim (c old) (lease : s.graph.leaseOf c = some old) (open_ : ¬ ClaimGone s.graph c) :
      ValidRule s ts (.retireClaim c)
  | transferClaim (o h x old) (lease : s.graph.leaseOf o = some old)
      (open_ : ¬ ClaimGone s.graph o) (node : ¬ NodeGone s.graph old.node)
      (current : ts < old.expiresAt) (future : ts < x) :
      ValidRule s ts (.transferClaim o h x)

structure Valid (s : State KindName) (ts : Timestamp) (op : Op KindName) : Prop where
  fits : opSize op ≤ maxPayload
  expiry : expiryFits op = true
  idFree : s.lastId.toNat < maxEventId
  clock : s.lastTime ≤ ts
  ceiling : ts ≤ maxClock
  rule : ValidRule s ts op

theorem maxPayload_value : maxPayload = 16777171 := by decide

theorem firstBroken_none (rs : Rules) :
    firstBroken rs = none ↔ ∀ p ∈ rs, p.2 = false := by
  induction rs with
  | nil => simp [firstBroken]
  | cons p rest ih =>
    rcases p with ⟨r, b⟩
    cases b <;> simp [firstBroken, ih]

theorem firstBroken_some (rs : Rules) (r : Reject) :
    firstBroken rs = some r ↔
      ∃ before after, rs = before ++ (r, true) :: after ∧ ∀ p ∈ before, p.2 = false := by
  induction rs with
  | nil => simp [firstBroken]
  | cons p rest ih =>
    rcases p with ⟨q, b⟩
    cases b with
    | true =>
      constructor
      · intro h
        simp [firstBroken] at h
        exact ⟨[], rest, by simp [h], by simp⟩
      · rintro ⟨before, after, h, hb⟩
        cases before with
        | nil => simp at h; simp [firstBroken, h.1]
        | cons x xs =>
          simp at h
          have := hb x (by simp)
          rw [← h.1] at this
          cases this
    | false =>
      simp only [firstBroken, Bool.false_eq_true, ite_false, ih]
      constructor
      · rintro ⟨before, after, h, hb⟩
        refine ⟨(q, false) :: before, after, by simp [h], ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · exact hb p hp
      · rintro ⟨before, after, h, hb⟩
        cases before with
        | nil => simp at h
        | cons x xs =>
          simp at h
          exact ⟨xs, after, h.2, fun p hp => hb p (by simp [hp])⟩

theorem step_error_iff (s : State KindName) (ts : Timestamp) (op : Op KindName) (r : Reject) :
    step s ts op = .error r ↔
      ∃ before after, rules s ts op = before ++ (r, true) :: after ∧
        ∀ p ∈ before, p.2 = false := by
  rw [← firstBroken_some]
  unfold step check
  cases firstBroken (rules s ts op) <;> simp

theorem isRetired_node {L : Type} (e : NodeEntry L) : e.isRetired = true ↔ e = .retired := by
  cases e <;> simp [NodeEntry.isRetired]
theorem isRetired_edge {L : Type} (e : EdgeEntry L) : e.isRetired = true ↔ e = .retired := by
  cases e <;> simp [EdgeEntry.isRetired]

theorem kindKnown_iff {L : Type} [DecidableEq L] (ks : List (KindRow L)) (k : L) :
    kindKnown ks k = true ↔ KindListed ks k := by
  simp [kindKnown, KindListed]
theorem kindRetired_iff {L : Type} [DecidableEq L] (ks : List (KindRow L)) (k : L) :
    kindRetired ks k = true ↔ KindIs ks k .retire := by
  simp [kindRetired, KindIs]
theorem nodeKnown_iff {L : Type} (g : Graph L) (n : NodeId) :
    g.nodeKnown n = true ↔ NodeListed g n := by
  simp [Graph.nodeKnown, NodeListed]
theorem nodeRetired_iff {L : Type} (g : Graph L) (n : NodeId) :
    g.nodeRetired n = true ↔ NodeGone g n := by
  simp [Graph.nodeRetired, NodeGone, isRetired_node]
theorem edgeKnown_iff {L : Type} (g : Graph L) (e : EdgeId) :
    g.edgeKnown e = true ↔ EdgeListed g e := by
  simp [Graph.edgeKnown, EdgeListed]
theorem edgeRetired_iff {L : Type} (g : Graph L) (e : EdgeId) :
    g.edgeRetired e = true ↔ EdgeGone g e := by
  simp [Graph.edgeRetired, EdgeGone, isRetired_edge]
theorem claimKnown_iff {L : Type} (g : Graph L) (c : ClaimId) :
    g.claimKnown c = true ↔ ClaimListed g c := by
  simp [Graph.claimKnown, ClaimListed]
theorem claimRetired_iff {L : Type} (g : Graph L) (c : ClaimId) :
    g.claimRetired c = true ↔ ClaimGone g c := by
  simp [Graph.claimRetired, ClaimGone]
theorem nodeHeld_iff {L : Type} (g : Graph L) (n : NodeId) (ts : Timestamp) :
    g.nodeHeld n ts = false ↔ ∀ r, LiveLease g ts r → r.node ≠ n := by
  rw [← Bool.not_eq_true]
  simp only [Graph.nodeHeld, LiveLease, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', decide_eq_true_eq, ← Bool.not_eq_true, claimRetired_iff]
  constructor
  · intro h r hr hn
    exact h ⟨r, hr.1, ⟨⟨hn, hr.2.1⟩, hr.2.2.1⟩, hr.2.2.2⟩
  · rintro h ⟨r, hm, ⟨⟨hn, hs⟩, hg⟩, ht⟩
    exact h r ⟨hm, hs, hg, ht⟩ hn

theorem not_iff_false {b : Bool} {p : Prop} (h : b = true ↔ p) : b = false ↔ ¬ p := by
  rw [← h]; cases b <;> simp

theorem listed_of_kindIs {L : Type} {ks : List (KindRow L)} {k : L} {a : KindAction}
    (h : KindIs ks k a) : KindListed ks k := by
  obtain ⟨r, hr, hk, _⟩ := h
  exact ⟨r, hr, hk⟩

theorem edgeEndpoints_some {L : Type} {g : Graph L} {e : EdgeId} {a b : NodeId}
    (h : g.edgeEndpoints e = some (a, b)) : ∃ r ∈ g.edges, r.edge = e ∧ r.src = a ∧ r.dst = b := by
  simp only [Graph.edgeEndpoints, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨r, h1, h2⟩ := h
  exact ⟨r, List.mem_of_find?_eq_some h1, by simpa using List.find?_some h1, h2⟩

theorem edgeEndpoints_of_listed {L : Type} {g : Graph L} {e : EdgeId} (h : EdgeListed g e) :
    ∃ a b, g.edgeEndpoints e = some (a, b) := by
  obtain ⟨r, hr, he⟩ := h
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome (p := fun r : EdgeRow L => r.edge == e).mpr ⟨r, hr, by simp [he]⟩)
  exact ⟨q.src, q.dst, by simp [Graph.edgeEndpoints, hq]⟩

theorem check_none_iff_valid (s : State KindName) (ts : Timestamp) (op : Op KindName) :
    check s ts op = none ↔ Valid s ts op := by
  have split : check s ts op = none ↔
      (opSize op ≤ maxPayload ∧ expiryFits op = true ∧ s.lastId.toNat < maxEventId ∧
        s.lastTime ≤ ts ∧ ts ≤ maxClock) ∧
      ((∀ p ∈ kindRules s.kinds op, p.2 = false) ∧ ∀ p ∈ graphRules s.graph ts op, p.2 = false) := by
    unfold check rules
    rw [firstBroken_none]
    simp only [List.mem_append, limitRules, or_imp, forall_and]
    simp [and_assoc]
  have rule : ((∀ p ∈ kindRules s.kinds op, p.2 = false) ∧
      ∀ p ∈ graphRules s.graph ts op, p.2 = false) ↔ ValidRule s ts op := by
    cases op with
    | addKind k =>
      simp only [kindRules, graphRules, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, not_iff_false (kindRetired_iff _ _), not_iff_false (kindKnown_iff _ _)]
      constructor
      · rintro ⟨⟨_, h⟩, _⟩; exact .addKind _ h
      · rintro ⟨⟩; rename_i h
        exact ⟨⟨fun hh => h (listed_of_kindIs hh), h⟩, by simp⟩
    | retireKind k =>
      simp only [kindRules, graphRules, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Bool.not_eq_false', not_iff_false (kindRetired_iff _ _), kindKnown_iff]
      constructor
      · rintro ⟨h, _⟩; exact .retireKind _ h
      · rintro ⟨⟩; rename_i h; exact ⟨h, by simp⟩
    | createNode k v =>
      simp only [kindRules, graphRules, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, Bool.or_eq_false_iff, Bool.not_eq_false', not_iff_false (kindRetired_iff _ _),
        kindKnown_iff]
      constructor
      · rintro ⟨h, _⟩; exact .createNode _ _ h
      · intro h; cases h with
        | createNode _ _ h => exact ⟨h, by simp⟩
    | labelNode n k v =>
      simp only [kindRules, graphRules, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Bool.or_eq_false_iff, Bool.not_eq_false', not_iff_false (kindRetired_iff _ _),
        kindKnown_iff, not_iff_false (nodeRetired_iff _ _), nodeKnown_iff]
      constructor
      · rintro ⟨h, h2⟩; exact .labelNode _ _ _ h h2
      · intro h; cases h with
        | labelNode _ _ _ h h2 => exact ⟨h, h2⟩
    | retireNode n =>
      simp only [kindRules, graphRules, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Bool.not_eq_false', not_iff_false (nodeRetired_iff _ _), nodeKnown_iff]
      constructor
      · rintro ⟨_, h⟩; exact .retireNode _ h
      · intro h; cases h with
        | retireNode _ h => exact ⟨by simp, h⟩
    | createEdge a b k =>
      simp only [kindRules, graphRules, endpointRules, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Bool.or_eq_false_iff, Bool.not_eq_false',
        not_iff_false (kindRetired_iff _ _), kindKnown_iff, not_iff_false (nodeRetired_iff _ _),
        nodeKnown_iff]
      constructor
      · rintro ⟨h, ⟨h2, h3⟩, ⟨h4, h5⟩⟩
        exact .createEdge _ _ _ h ⟨h2, h4⟩ ⟨h3, h5⟩
      · intro h; cases h with
        | createEdge _ _ _ h h2 h3 => exact ⟨h, ⟨h2.1, h3.1⟩, ⟨h2.2, h3.2⟩⟩
    | labelEdge e k =>
      simp only [kindRules, graphRules, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Bool.or_eq_false_iff, Bool.not_eq_false',
        not_iff_false (kindRetired_iff _ _), kindKnown_iff, not_iff_false (edgeRetired_iff _ _),
        edgeKnown_iff]
      constructor
      · rintro ⟨h, h1, h2, h3⟩
        obtain ⟨a, b, ends⟩ := edgeEndpoints_of_listed h1
        simp only [Graph.storedEndpointRetired, ends, Bool.or_eq_false_iff,
          not_iff_false (nodeRetired_iff _ _)] at h3
        exact .labelEdge _ _ a b h ends h2 h3.1 h3.2
      · intro h; cases h with
        | labelEdge _ _ a b h ends h2 h3 h4 =>
          obtain ⟨r, hr, he, _⟩ := edgeEndpoints_some ends
          refine ⟨h, ⟨r, hr, he⟩, h2, ?_⟩
          simp only [Graph.storedEndpointRetired, ends, Bool.or_eq_false_iff,
            not_iff_false (nodeRetired_iff _ _)]
          exact ⟨h3, h4⟩
    | retireEdge e =>
      simp only [kindRules, graphRules, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Bool.not_eq_false', not_iff_false (edgeRetired_iff _ _), edgeKnown_iff]
      constructor
      · rintro ⟨_, h1, h2⟩; exact .retireEdge _ h1 h2
      · intro h; cases h with
        | retireEdge _ h1 h2 => exact ⟨by simp, h1, h2⟩
    | acquireClaim n h x =>
      simp only [kindRules, graphRules, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Bool.not_eq_false', not_iff_false (nodeRetired_iff _ _),
        nodeKnown_iff, nodeHeld_iff, decide_eq_false_iff_not, Int.not_le]
      constructor
      · rintro ⟨_, h1, h2, h3, h4⟩; exact .acquireClaim _ _ _ ⟨h1, h2⟩ h3 h4
      · intro h; cases h with
        | acquireClaim _ _ _ h1 h3 h4 => exact ⟨by simp, h1.1, h1.2, h3, h4⟩
    | retireClaim c =>
      cases hl : s.graph.leaseOf c with
      | none =>
        simp only [kindRules, graphRules, hl]
        constructor
        · rintro ⟨_, h⟩; simp at h
        · intro h; cases h; simp_all
      | some old =>
        simp only [kindRules, graphRules, hl, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq, not_iff_false (claimRetired_iff _ _)]
        constructor
        · rintro ⟨_, h⟩; exact .retireClaim _ _ hl h
        · intro h; cases h; exact ⟨by simp, by assumption⟩
    | transferClaim o h x =>
      cases hl : s.graph.leaseOf o with
      | none =>
        simp only [kindRules, graphRules, hl]
        constructor
        · rintro ⟨_, h⟩; simp at h
        · intro h; cases h; simp_all
      | some old =>
        simp only [kindRules, graphRules, hl, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, not_iff_false (claimRetired_iff _ _),
          not_iff_false (nodeRetired_iff _ _), decide_eq_false_iff_not, Int.not_le]
        constructor
        · rintro ⟨_, h1, h2, h3, h4⟩; exact .transferClaim _ _ _ _ hl h1 h2 h3 h4
        · intro h; cases h with
          | transferClaim _ _ _ old' hl' h1 h2 h3 h4 =>
            rw [hl] at hl'; cases hl'; exact ⟨by simp, h1, h2, h3, h4⟩
  rw [split, rule]
  exact ⟨fun ⟨⟨a, b, c, d, e⟩, f⟩ => ⟨a, b, c, d, e, f⟩,
    fun ⟨a, b, c, d, e, f⟩ => ⟨⟨a, b, c, d, e⟩, f⟩⟩

theorem step_ok_iff (s s' : State KindName) (ts : Timestamp) (op : Op KindName) :
    step s ts op = .ok s' ↔ Valid s ts op ∧ s' = apply s ts op := by
  rw [← check_none_iff_valid]
  unfold step
  cases check s ts op <;> simp [eq_comm]

theorem step_succeeds_iff_valid (s : State KindName) (ts : Timestamp) (op : Op KindName) :
    (∃ s', step s ts op = .ok s') ↔ Valid s ts op := by
  simp [step_ok_iff]

def EventsDense (es : List Event) : Prop :=
  es.map (fun e => e.id.toNat) = (List.range' 1 es.length).reverse

def TimesOrdered (es : List Event) : Prop :=
  es.Pairwise fun newer older => older.time ≤ newer.time

structure Inv {L : Type} (s : State L) : Prop where
  started : s.events ≠ []
  dense : EventsDense s.events
  ordered : TimesOrdered s.events
  bounded : s.lastId.toNat ≤ maxEventId
  kindIds : ∀ r ∈ s.kinds, 1 < r.eventId.toNat ∧ r.eventId.toNat ≤ s.lastId.toNat
  nodeIds : ∀ r ∈ s.graph.nodes, 1 < r.eventId.toNat ∧ r.eventId.toNat ≤ s.lastId.toNat
  edgeIds : ∀ r ∈ s.graph.edges, 1 < r.eventId.toNat ∧ r.eventId.toNat ≤ s.lastId.toNat
  claimIds : ∀ r ∈ s.graph.claims, 1 < r.eventId.toNat ∧ r.eventId.toNat ≤ s.lastId.toNat
  kindLife : s.kinds.Pairwise fun newer older =>
    newer.kind = older.kind → newer.action = .retire ∧ older.action = .add
  kindBorn : ∀ r ∈ s.kinds, KindIs s.kinds r.kind .add
  nodeKinds : ∀ r ∈ s.graph.nodes, ∀ k v, r.entry = .labeled k v → KindListed s.kinds k
  edgeKinds : ∀ r ∈ s.graph.edges, ∀ k, r.entry = .linked k → KindListed s.kinds k
  nodeLife : s.graph.nodes.Pairwise fun newer older =>
    newer.node = older.node → older.entry ≠ .retired
  nodeBorn : ∀ r ∈ s.graph.nodes, ∃ b ∈ s.graph.nodes,
    b.node = r.node ∧ b.entry ≠ .retired ∧ b.eventId = b.node
  edgeLife : s.graph.edges.Pairwise fun newer older =>
    newer.edge = older.edge →
      older.entry ≠ .retired ∧ newer.src = older.src ∧ newer.dst = older.dst
  edgeBorn : ∀ r ∈ s.graph.edges, ∃ b ∈ s.graph.edges,
    b.edge = r.edge ∧ b.entry ≠ .retired ∧ b.eventId = b.edge
  edgeEnds : ∀ r ∈ s.graph.edges, NodeListed s.graph r.src ∧ NodeListed s.graph r.dst
  claimLife : s.graph.claims.Pairwise fun newer older =>
    newer.claim = older.claim →
      older.status = .leased ∧ newer = retiredRow newer.eventId older
  claimBorn : ∀ r ∈ s.graph.claims, ∃ b ∈ s.graph.claims, b.claim = r.claim ∧ b.status = .leased
  claimNamed : ∀ r ∈ s.graph.claims, r.status = .leased → r.claim = r.eventId
  claimNodes : ∀ r ∈ s.graph.claims, NodeListed s.graph r.node
  oneLease : s.graph.claims.Pairwise fun newer older =>
    newer.status = .leased → older.status = .leased → newer.node = older.node →
      ClaimGone s.graph older.claim ∨ older.expiresAt ≤ s.lastTime

theorem genesis_inv {L : Type} (t0 : Timestamp) : Inv (genesis t0 : State L) := by
  constructor <;> simp [genesis, EventsDense, TimesOrdered, State.lastId, maxEventId]

theorem dense_cons (es : List Event) (id : EventId) (ts : Timestamp) (h : EventsDense es)
    (hid : id.toNat = es.length + 1) : EventsDense (⟨id, ts⟩ :: es) := by
  unfold EventsDense at *
  simp only [List.map_cons, h, List.length_cons, hid]
  rw [List.range'_concat]
  simp [Nat.add_comm]

theorem lastId_length {L : Type} (s : State L) (h : EventsDense s.events) :
    s.lastId.toNat = s.events.length := by
  unfold EventsDense at h
  unfold State.lastId
  cases he : s.events with
  | nil => rfl
  | cons e rest =>
    rw [he] at h
    simp only [List.map_cons, List.length_cons] at h
    rw [List.range'_concat] at h
    simp at h
    simp [h.1, Nat.add_comm]

theorem time_le_last {L : Type} (s : State L) (h : TimesOrdered s.events) :
    ∀ e ∈ s.events, e.time ≤ s.lastTime := by
  intro e he
  unfold State.lastTime
  cases hs : s.events with
  | nil => simp [hs] at he
  | cons x xs =>
    simp only [hs, TimesOrdered, List.pairwise_cons] at h
    rcases List.mem_cons.mp (hs ▸ he) with rfl | hm
    · exact Int.le_refl _
    · exact h.1 e hm

theorem pairwise_split {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) : a = b ∨ R a b ∨ R b a := by
  induction h with
  | nil => simp at ha
  | cons hx _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact .inl rfl
    · exact .inr (.inl (hx b hb'))
    · exact .inr (.inr (hx a ha'))
    · exact ih ha' hb'

theorem leaseOf_some {L : Type} {g : Graph L} {c : ClaimId} {old : ClaimRow}
    (h : g.leaseOf c = some old) : old ∈ g.claims ∧ old.claim = c ∧ old.status = .leased := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp at h2
  exact ⟨h1, h2.1, h2.2⟩

theorem mem_after_retire {L : Type} {g : Graph L} {c : ClaimId}
    (h : ¬ ClaimGone g c) {r : ClaimRow} (hr : r ∈ g.claims) (hc : r.claim = c) :
    r.status = .leased := by
  cases hs : r.status with
  | leased => rfl
  | retired => exact absurd ⟨r, hr, hc, hs⟩ h

theorem claimGone_mono {L : Type} {g : Graph L} {c : ClaimId} {rows : List ClaimRow}
    (h : ClaimGone g c) : ClaimGone { g with claims := rows ++ g.claims } c := by
  obtain ⟨r, hr, h2⟩ := h
  exact ⟨r, by simp [hr], h2⟩

theorem ids_mono {n m : Nat} {α : Type} {f : α → Nat} {l : List α} (hnm : n ≤ m)
    (h : ∀ r ∈ l, 1 < f r ∧ f r ≤ n) : ∀ r ∈ l, 1 < f r ∧ f r ≤ m :=
  fun r hr => ⟨(h r hr).1, Nat.le_trans (h r hr).2 hnm⟩

theorem lastId_pos {L : Type} (s : State L) (h : Inv s) : 1 ≤ s.lastId.toNat := by
  rw [lastId_length s h.dense]
  exact Nat.succ_le_of_lt (List.length_pos_iff.mpr h.started)

theorem nextId_toNat {L : Type} (s : State L) (room : s.lastId.toNat < maxEventId) :
    (s.lastId + 1).toNat = s.lastId.toNat + 1 := by
  have top : maxEventId + 1 < 2 ^ 64 := by decide
  rw [UInt64.toNat_add]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ room) top)

theorem node_id_bound {L : Type} (s : State L) (h : Inv s) :
    ∀ r ∈ s.graph.nodes, 1 < r.node.toNat ∧ r.node.toNat ≤ s.lastId.toNat := by
  intro r hr
  obtain ⟨b, hb, hn, _, he⟩ := h.nodeBorn r hr
  rw [← hn, ← he]
  exact h.nodeIds b hb

theorem edge_id_bound {L : Type} (s : State L) (h : Inv s) :
    ∀ r ∈ s.graph.edges, 1 < r.edge.toNat ∧ r.edge.toNat ≤ s.lastId.toNat := by
  intro r hr
  obtain ⟨b, hb, hn, _, he⟩ := h.edgeBorn r hr
  rw [← hn, ← he]
  exact h.edgeIds b hb

theorem claim_id_bound {L : Type} (s : State L) (h : Inv s) :
    ∀ r ∈ s.graph.claims, 1 < r.claim.toNat ∧ r.claim.toNat ≤ s.lastId.toNat := by
  intro r hr
  obtain ⟨b, hb, hc, hs⟩ := h.claimBorn r hr
  rw [← hc, h.claimNamed b hb hs]
  exact h.claimIds b hb

theorem next_id_fresh {L : Type} (s : State L) (h : Inv s) (room : s.lastId.toNat < maxEventId) :
    ¬ NodeListed s.graph (s.lastId + 1) ∧ ¬ EdgeListed s.graph (s.lastId + 1) ∧
      ¬ ClaimListed s.graph (s.lastId + 1) := by
  have hn := nextId_toNat s room
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨r, hr, hc⟩
  · have := (node_id_bound s h r hr).2
    rw [hc, hn] at this
    omega
  · have := (edge_id_bound s h r hr).2
    rw [hc, hn] at this
    omega
  · have := (claim_id_bound s h r hr).2
    rw [hc, hn] at this
    omega

theorem unassigned_id_unknown {L : Type} (s : State L) (h : Inv s) (id : UInt64)
    (outside : id.toNat ≤ 1 ∨ s.lastId.toNat < id.toNat) :
    s.graph.nodeKnown id = false ∧ s.graph.edgeKnown id = false ∧
      s.graph.leaseOf id = none := by
  refine ⟨(not_iff_false (nodeKnown_iff _ _)).mpr ?_, (not_iff_false (edgeKnown_iff _ _)).mpr ?_, ?_⟩
  · rintro ⟨r, hr, rfl⟩
    have := node_id_bound s h r hr
    omega
  · rintro ⟨r, hr, rfl⟩
    have := edge_id_bound s h r hr
    omega
  · cases hl : s.graph.leaseOf id with
    | none => rfl
    | some old =>
      obtain ⟨hr, rfl, _⟩ := leaseOf_some hl
      have := claim_id_bound s h old hr
      omega

theorem apply_inv (s : State KindName) (ts : Timestamp) (op : Op KindName)
    (h : Inv s) (hv : Valid s ts op) : Inv (apply s ts op) := by
  have hpos := lastId_pos s h
  have hlen := lastId_length s h.dense
  have next := nextId_toNat s hv.idFree
  have started : (apply s ts op).events ≠ [] := by simp [apply]
  have dense : EventsDense (apply s ts op).events := by
    simp only [apply]; exact dense_cons _ _ _ h.dense (by rw [next, hlen])
  have ordered : TimesOrdered (apply s ts op).events := by
    simp only [apply, TimesOrdered, List.pairwise_cons]
    exact ⟨fun e he => Int.le_trans (time_le_last s h.ordered e he) hv.clock, h.ordered⟩
  have lid : (apply s ts op).lastId = s.lastId + 1 := rfl
  have ltm : (apply s ts op).lastTime = ts := rfl
  have bounded : (apply s ts op).lastId.toNat ≤ maxEventId := by
    rw [lid, next]; exact hv.idFree
  have grow : s.lastId.toNat ≤ (s.lastId + 1).toNat := by rw [next]; exact Nat.le_succ _
  have kI := ids_mono (f := fun r : KindRow KindName => r.eventId.toNat) grow h.kindIds
  have nI := ids_mono (f := fun r : NodeRow KindName => r.eventId.toNat) grow h.nodeIds
  have eI := ids_mono (f := fun r : EdgeRow KindName => r.eventId.toNat) grow h.edgeIds
  have cI := ids_mono (f := fun r : ClaimRow => r.eventId.toNat) grow h.claimIds
  have new : 1 < (s.lastId + 1).toNat ∧ (s.lastId + 1).toNat ≤ (s.lastId + 1).toNat :=
    ⟨by rw [next]; exact Nat.lt_succ_of_le hpos, Nat.le_refl _⟩
  obtain ⟨freshNode, freshEdge, fresh⟩ := next_id_fresh s h hv.idFree
  have older : s.graph.claims.Pairwise fun newer older =>
      newer.status = .leased → older.status = .leased → newer.node = older.node →
        ClaimGone s.graph older.claim ∨ older.expiresAt ≤ ts :=
    h.oneLease.imp fun hh a b c => (hh a b c).imp id fun x => Int.le_trans x hv.clock
  cases hv.rule with
  | addKind k unused =>
    refine ⟨started, dense, ordered, bounded, ?_, nI, eI, cI, ?_, ?_, ?_, ?_, h.nodeLife, h.nodeBorn,
      h.edgeLife, h.edgeBorn, h.edgeEnds, h.claimLife, h.claimBorn, h.claimNamed, h.claimNodes, older⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact new
      · exact kI r hr
    · refine List.pairwise_cons.mpr ⟨?_, h.kindLife⟩
      intro r hr hk
      exact absurd ⟨r, hr, hk.symm⟩ unused
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨_, List.mem_cons_self .., rfl, rfl⟩
      · obtain ⟨b, hb, h2⟩ := h.kindBorn r hr
        exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩
    · intro r hr k v he
      obtain ⟨b, hb, h2⟩ := h.nodeKinds r hr k v he
      exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩
    · intro r hr k he
      obtain ⟨b, hb, h2⟩ := h.edgeKinds r hr k he
      exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩
  | retireKind k active =>
    refine ⟨started, dense, ordered, bounded, ?_, nI, eI, cI, ?_, ?_, ?_, ?_, h.nodeLife, h.nodeBorn,
      h.edgeLife, h.edgeBorn, h.edgeEnds, h.claimLife, h.claimBorn, h.claimNamed, h.claimNodes, older⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact new
      · exact kI r hr
    · refine List.pairwise_cons.mpr ⟨?_, h.kindLife⟩
      intro r hr hk
      refine ⟨rfl, ?_⟩
      cases ha : r.action with
      | add => rfl
      | retire => exact absurd ⟨r, hr, hk.symm, ha⟩ active.2
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · obtain ⟨r, hr, hk⟩ := active.1
        obtain ⟨b, hb, h2, h3⟩ := h.kindBorn r hr
        exact ⟨b, List.mem_cons_of_mem _ hb, h2.trans hk, h3⟩
      · obtain ⟨b, hb, h2⟩ := h.kindBorn r hr
        exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩
    · intro r hr k v he
      obtain ⟨b, hb, h2⟩ := h.nodeKinds r hr k v he
      exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩
    · intro r hr k he
      obtain ⟨b, hb, h2⟩ := h.edgeKinds r hr k he
      exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩
  | createNode k v active =>
    have up : ∀ m, NodeListed s.graph m → NodeListed (apply s ts (.createNode k v)).graph m :=
      fun m ⟨r, hr, hm⟩ => ⟨r, List.mem_cons_of_mem _ hr, hm⟩
    refine ⟨started, dense, ordered, bounded, kI, ?_, eI, cI, h.kindLife, h.kindBorn, ?_, h.edgeKinds, ?_, ?_,
      h.edgeLife, h.edgeBorn, fun r hr => ⟨up _ (h.edgeEnds r hr).1, up _ (h.edgeEnds r hr).2⟩,
      h.claimLife, h.claimBorn, h.claimNamed, fun r hr => up _ (h.claimNodes r hr), older⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact new
      · exact nI r hr
    · intro r hr k' v' he
      rcases List.mem_cons.mp hr with rfl | hr
      · cases he; exact active.1
      · exact h.nodeKinds r hr k' v' he
    · refine List.pairwise_cons.mpr ⟨?_, h.nodeLife⟩
      intro r hr hn he
      exact freshNode ⟨r, hr, hn.symm⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨_, List.mem_cons_self .., rfl, by simp, rfl⟩
      · obtain ⟨b, hb, h2⟩ := h.nodeBorn r hr
        exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩
  | labelNode n k v active live =>
    have up : ∀ m, NodeListed s.graph m → NodeListed (apply s ts (.labelNode n k v)).graph m :=
      fun m ⟨r, hr, hm⟩ => ⟨r, List.mem_cons_of_mem _ hr, hm⟩
    refine ⟨started, dense, ordered, bounded, kI, ?_, eI, cI, h.kindLife, h.kindBorn, ?_, h.edgeKinds, ?_, ?_,
      h.edgeLife, h.edgeBorn, fun r hr => ⟨up _ (h.edgeEnds r hr).1, up _ (h.edgeEnds r hr).2⟩,
      h.claimLife, h.claimBorn, h.claimNamed, fun r hr => up _ (h.claimNodes r hr), older⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact new
      · exact nI r hr
    · intro r hr k' v' he
      rcases List.mem_cons.mp hr with rfl | hr
      · cases he; exact active.1
      · exact h.nodeKinds r hr k' v' he
    · refine List.pairwise_cons.mpr ⟨?_, h.nodeLife⟩
      intro r hr hn he
      exact live.2 ⟨r, hr, hn.symm, he⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · obtain ⟨r, hr, hn⟩ := live.1
        obtain ⟨b, hb, h2, h3⟩ := h.nodeBorn r hr
        exact ⟨b, List.mem_cons_of_mem _ hb, h2.trans hn, h3⟩
      · obtain ⟨b, hb, h2⟩ := h.nodeBorn r hr
        exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩
  | retireNode n live =>
    have up : ∀ m, NodeListed s.graph m → NodeListed (apply s ts (.retireNode n)).graph m :=
      fun m ⟨r, hr, hm⟩ => ⟨r, List.mem_cons_of_mem _ hr, hm⟩
    refine ⟨started, dense, ordered, bounded, kI, ?_, eI, cI, h.kindLife, h.kindBorn, ?_, h.edgeKinds, ?_, ?_,
      h.edgeLife, h.edgeBorn, fun r hr => ⟨up _ (h.edgeEnds r hr).1, up _ (h.edgeEnds r hr).2⟩,
      h.claimLife, h.claimBorn, h.claimNamed, fun r hr => up _ (h.claimNodes r hr), older⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact new
      · exact nI r hr
    · intro r hr k' v' he
      rcases List.mem_cons.mp hr with rfl | hr
      · cases he
      · exact h.nodeKinds r hr k' v' he
    · refine List.pairwise_cons.mpr ⟨?_, h.nodeLife⟩
      intro r hr hn he
      exact live.2 ⟨r, hr, hn.symm, he⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · obtain ⟨r, hr, hn⟩ := live.1
        obtain ⟨b, hb, h2, h3⟩ := h.nodeBorn r hr
        exact ⟨b, List.mem_cons_of_mem _ hb, h2.trans hn, h3⟩
      · obtain ⟨b, hb, h2⟩ := h.nodeBorn r hr
        exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩
  | createEdge a b k active src dst =>
    refine ⟨started, dense, ordered, bounded, kI, nI, ?_, cI, h.kindLife, h.kindBorn, h.nodeKinds, ?_,
      h.nodeLife, h.nodeBorn, ?_, ?_, ?_, h.claimLife, h.claimBorn, h.claimNamed, h.claimNodes, older⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact new
      · exact eI r hr
    · intro r hr k' he
      rcases List.mem_cons.mp hr with rfl | hr
      · cases he; exact active.1
      · exact h.edgeKinds r hr k' he
    · refine List.pairwise_cons.mpr ⟨?_, h.edgeLife⟩
      intro r hr hn
      exact absurd ⟨r, hr, hn.symm⟩ freshEdge
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨_, List.mem_cons_self .., rfl, by simp, rfl⟩
      · obtain ⟨b, hb, h2⟩ := h.edgeBorn r hr
        exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨src.1, dst.1⟩
      · exact h.edgeEnds r hr
  | labelEdge e k a b active ends open_ src dst =>
    obtain ⟨p, hp, he, ha, hb'⟩ := edgeEndpoints_some ends
    have shape' : (apply s ts (.labelEdge e k)).graph =
        { s.graph with edges := ⟨s.lastId + 1, e, a, b, .linked k⟩ :: s.graph.edges } := by
      show applyGraph (s.lastId + 1) s.graph (.labelEdge e k) = _
      simp [applyGraph, ends]
    refine ⟨started, dense, ordered, bounded, kI, ?_, ?_, ?_, h.kindLife, h.kindBorn, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [shape']
    · exact nI
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact new
      · exact eI r hr
    · exact cI
    · exact h.nodeKinds
    · intro r hr k' he
      rcases List.mem_cons.mp hr with rfl | hr
      · cases he; exact active.1
      · exact h.edgeKinds r hr k' he
    · exact h.nodeLife
    · exact h.nodeBorn
    · refine List.pairwise_cons.mpr ⟨?_, h.edgeLife⟩
      intro r hr hn
      have hn : e = r.edge := hn
      refine ⟨fun hx => open_ ⟨r, hr, hn.symm, hx⟩, ?_⟩
      show a = r.src ∧ b = r.dst
      rw [← ha, ← hb']
      rcases pairwise_split h.edgeLife hp hr with q | q | q
      · subst q; exact ⟨rfl, rfl⟩
      · exact (q (he.trans hn)).2
      · exact ⟨(q (he.trans hn).symm).2.1.symm, (q (he.trans hn).symm).2.2.symm⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · obtain ⟨b, hb, h2, h3⟩ := h.edgeBorn p hp
        exact ⟨b, List.mem_cons_of_mem _ hb, h2.trans he, h3⟩
      · obtain ⟨b, hb, h2⟩ := h.edgeBorn r hr
        exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · have := h.edgeEnds p hp
        rw [ha, hb'] at this
        exact this
      · exact h.edgeEnds r hr
    · exact h.claimLife
    · exact h.claimBorn
    · exact h.claimNamed
    · exact h.claimNodes
    · exact older
  | retireEdge e listed open_ =>
    obtain ⟨a, b, ends⟩ := edgeEndpoints_of_listed listed
    obtain ⟨p, hp, he, ha, hb'⟩ := edgeEndpoints_some ends
    have shape' : (apply s ts (.retireEdge e)).graph =
        { s.graph with edges := ⟨s.lastId + 1, e, a, b, .retired⟩ :: s.graph.edges } := by
      show applyGraph (s.lastId + 1) s.graph (.retireEdge e) = _
      simp [applyGraph, ends]
    refine ⟨started, dense, ordered, bounded, kI, ?_, ?_, ?_, h.kindLife, h.kindBorn, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [shape']
    · exact nI
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact new
      · exact eI r hr
    · exact cI
    · exact h.nodeKinds
    · intro r hr k' he
      rcases List.mem_cons.mp hr with rfl | hr
      · cases he
      · exact h.edgeKinds r hr k' he
    · exact h.nodeLife
    · exact h.nodeBorn
    · refine List.pairwise_cons.mpr ⟨?_, h.edgeLife⟩
      intro r hr hn
      have hn : e = r.edge := hn
      refine ⟨fun hx => open_ ⟨r, hr, hn.symm, hx⟩, ?_⟩
      show a = r.src ∧ b = r.dst
      rw [← ha, ← hb']
      rcases pairwise_split h.edgeLife hp hr with q | q | q
      · subst q; exact ⟨rfl, rfl⟩
      · exact (q (he.trans hn)).2
      · exact ⟨(q (he.trans hn).symm).2.1.symm, (q (he.trans hn).symm).2.2.symm⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · obtain ⟨b, hb, h2, h3⟩ := h.edgeBorn p hp
        exact ⟨b, List.mem_cons_of_mem _ hb, h2.trans he, h3⟩
      · obtain ⟨b, hb, h2⟩ := h.edgeBorn r hr
        exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · have := h.edgeEnds p hp
        rw [ha, hb'] at this
        exact this
      · exact h.edgeEnds r hr
    · exact h.claimLife
    · exact h.claimBorn
    · exact h.claimNamed
    · exact h.claimNodes
    · exact older
  | acquireClaim n h' x live future free =>
    refine ⟨started, dense, ordered, bounded, kI, nI, eI, ?_, h.kindLife, h.kindBorn, h.nodeKinds, h.edgeKinds,
      h.nodeLife, h.nodeBorn, h.edgeLife, h.edgeBorn, h.edgeEnds, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact new
      · exact cI r hr
    · refine List.pairwise_cons.mpr ⟨?_, h.claimLife⟩
      intro r hr hn
      exact absurd ⟨r, hr, hn.symm⟩ fresh
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨_, List.mem_cons_self .., rfl, rfl⟩
      · obtain ⟨b, hb, h2⟩ := h.claimBorn r hr
        exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩
    · intro r hr hs
      rcases List.mem_cons.mp hr with rfl | hr
      · exact rfl
      · exact h.claimNamed r hr hs
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact live.1
      · exact h.claimNodes r hr
    · refine List.pairwise_cons.mpr ⟨?_, ?_⟩
      · intro r hr _ hs hn
        by_cases hg : ClaimGone s.graph r.claim
        · exact .inl (claimGone_mono (rows := [_]) hg)
        · refine .inr (Int.not_lt.mp fun hlt => ?_)
          exact free r ⟨hr, hs, hg, hlt⟩ hn.symm
      · exact older.imp fun hh p q r => (hh p q r).imp (claimGone_mono (rows := [_])) id
  | retireClaim c old lease open_ =>
    obtain ⟨hm, hc, hs⟩ := leaseOf_some lease
    have shape : applyGraph (s.lastId + 1) s.graph (.retireClaim c) =
        { s.graph with claims := [retiredRow (s.lastId + 1) old] ++ s.graph.claims } := by
      simp [applyGraph, lease]
    have shape' : (apply s ts (.retireClaim c)).graph =
        { s.graph with claims := [retiredRow (s.lastId + 1) old] ++ s.graph.claims } := shape
    refine ⟨started, dense, ordered, bounded, kI, ?_, ?_, ?_, h.kindLife, h.kindBorn, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [shape']
    · exact nI
    · exact eI
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact new
      · exact cI r hr
    · exact h.nodeKinds
    · exact h.edgeKinds
    · exact h.nodeLife
    · exact h.nodeBorn
    · exact h.edgeLife
    · exact h.edgeBorn
    · exact h.edgeEnds
    · refine List.pairwise_cons.mpr ⟨?_, h.claimLife⟩
      intro r hr hn
      have hn : old.claim = r.claim := hn
      have hr' := mem_after_retire open_ hr (hn.symm.trans hc)
      refine ⟨hr', ?_⟩
      rcases pairwise_split h.claimLife hm hr with rfl | h1 | h1
      · rfl
      · have := (h1 hn).2; rw [this] at hs; simp [retiredRow] at hs
      · have := (h1 hn.symm).2; rw [this] at hr'; simp [retiredRow] at hr'
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨old, List.mem_cons_of_mem _ hm, rfl, hs⟩
      · obtain ⟨b, hb, h2⟩ := h.claimBorn r hr
        exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩
    · intro r hr hs'
      rcases List.mem_cons.mp hr with rfl | hr
      · simp [retiredRow] at hs'
      · exact h.claimNamed r hr hs'
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact h.claimNodes old hm
      · exact h.claimNodes r hr
    · refine List.pairwise_cons.mpr ⟨?_, ?_⟩
      · intro r hr hs' _ _; simp [retiredRow] at hs'
      · exact older.imp fun hh p q r => (hh p q r).imp (claimGone_mono (rows := [_])) id
  | transferClaim o h' x old lease open_ node current future =>
    obtain ⟨hm, hc, hs⟩ := leaseOf_some lease
    have shape' : (apply s ts (.transferClaim o h' x)).graph =
        { s.graph with claims := [⟨s.lastId + 1, s.lastId + 1, old.node, h', .leased, x⟩,
            retiredRow (s.lastId + 1) old] ++ s.graph.claims } := by
      show applyGraph (s.lastId + 1) s.graph (.transferClaim o h' x) = _
      simp [applyGraph, lease]
    refine ⟨started, dense, ordered, bounded, kI, ?_, ?_, ?_, h.kindLife, h.kindBorn, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [shape']
    · exact nI
    · exact eI
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact new
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact new
        · exact cI r hr
    · exact h.nodeKinds
    · exact h.edgeKinds
    · exact h.nodeLife
    · exact h.nodeBorn
    · exact h.edgeLife
    · exact h.edgeBorn
    · exact h.edgeEnds
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, h.claimLife⟩⟩
      · intro r hr hn
        exfalso
        rcases List.mem_cons.mp hr with rfl | hr
        · exact fresh ⟨old, hm, hn.symm⟩
        · exact fresh ⟨r, hr, hn.symm⟩
      · intro r hr hn
        have hn : old.claim = r.claim := hn
        have hr' := mem_after_retire open_ hr (hn.symm.trans hc)
        refine ⟨hr', ?_⟩
        rcases pairwise_split h.claimLife hm hr with rfl | h1 | h1
        · rfl
        · have := (h1 hn).2; rw [this] at hs; simp [retiredRow] at hs
        · have := (h1 hn.symm).2; rw [this] at hr'; simp [retiredRow] at hr'
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨_, List.mem_cons_self .., rfl, rfl⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨old, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm), rfl, hs⟩
        · obtain ⟨b, hb, h2⟩ := h.claimBorn r hr
          exact ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb), h2⟩
    · intro r hr hs'
      rcases List.mem_cons.mp hr with rfl | hr
      · exact rfl
      · rcases List.mem_cons.mp hr with rfl | hr
        · simp [retiredRow] at hs'
        · exact h.claimNamed r hr hs'
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact h.claimNodes old hm
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact h.claimNodes old hm
        · exact h.claimNodes r hr
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, ?_⟩⟩
      · intro r hr _ hs2 hn
        rcases List.mem_cons.mp hr with rfl | hr
        · simp [retiredRow] at hs2
        · have hn : old.node = r.node := hn
          have gone : r = old → ClaimGone { s.graph with
              claims := [⟨s.lastId + 1, s.lastId + 1, old.node, h', .leased, x⟩,
                retiredRow (s.lastId + 1) old] ++ s.graph.claims } r.claim := by
            intro e; subst e
            exact ⟨retiredRow (s.lastId + 1) r, by simp, rfl, rfl⟩
          rcases pairwise_split older hm hr with e | h1 | h1
          · exact .inl (gone e.symm)
          · exact (h1 hs hs2 hn).imp (claimGone_mono (rows := [_, _])) id
          · rcases h1 hs2 hs hn.symm with h2 | h2
            · exact absurd (hc ▸ h2) open_
            · exact absurd h2 (Int.not_le.mpr current)
      · intro r hr hs' _ _; simp [retiredRow] at hs'
      · exact older.imp fun hh p q r => (hh p q r).imp (claimGone_mono (rows := [_, _])) id

theorem step_inv (s s' : State KindName) (ts : Timestamp) (op : Op KindName)
    (h : Inv s) (hs : step s ts op = .ok s') : Inv s' := by
  obtain ⟨hv, rfl⟩ := (step_ok_iff s s' ts op).mp hs
  exact apply_inv s ts op h hv

theorem reachable_inv (s : State KindName) (h : Reachable s) : Inv s := by
  induction h with
  | genesis t0 => exact genesis_inv t0
  | step s s' ts op _ hs ih => exact step_inv s s' ts op ih hs

def activeKinds (s : State KindName) : List KindName :=
  ((s.kinds.filter fun r => r.action == .add && !kindRetired s.kinds r.kind).map (·.kind)).reverse

def kindListing (s : State KindName) : List KindName := activeKinds s

def vocabVersion (s : State KindName) : Nat := s.kinds.length

theorem activeKinds_iff (s : State KindName) (h : Inv s) (k : KindName) :
    k ∈ activeKinds s ↔ KindActive s.kinds k := by
  have gone := not_iff_false (kindRetired_iff s.kinds k)
  simp only [activeKinds, List.mem_reverse, List.mem_map, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true', KindActive]
  constructor
  · rintro ⟨r, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨⟨r, h1, rfl⟩, (not_iff_false (kindRetired_iff _ _)).mp h3⟩
  · rintro ⟨⟨r, h1, rfl⟩, h3⟩
    obtain ⟨b, hb, hk, ha⟩ := h.kindBorn r h1
    exact ⟨b, ⟨hb, ha, by rw [hk]; exact gone.mpr h3⟩, hk⟩

theorem any_fresh_kind_accepted (s : State KindName) (ts : Timestamp) (k : KindName)
    (fits : opSize (.addKind k) ≤ maxPayload) (idFree : s.lastId.toNat < maxEventId)
    (clock : s.lastTime ≤ ts) (ceiling : ts ≤ maxClock) (fresh : ¬ KindListed s.kinds k) :
    step s ts (.addKind k) = .ok (apply s ts (.addKind k)) :=
  (step_ok_iff _ _ _ _).mpr ⟨⟨fits, rfl, idFree, clock, ceiling, .addKind k fresh⟩, rfl⟩

end RevisedAlgebra
