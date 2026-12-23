import FlygraphCore
import R2Facts
set_option linter.unusedSimpArgs false

namespace RevisedAlgebra

open GraphStoreSpec (StoreError WriteOp GraphState kRetired kLease)

def coreId (id : UInt64) : String := toString id.toNat

def PlainName (k : KindName) : Prop := GraphStoreSpec.isReserved k = false

def PlainOp : Op KindName → Prop
  | .addKind k => PlainName k
  | .retireKind k => PlainName k
  | .createNode k _ => PlainName k
  | .labelNode _ k _ => PlainName k
  | .createEdge _ _ k => PlainName k
  | .labelEdge _ k => PlainName k
  | _ => True

def PlainState (s : State KindName) : Prop := ∀ r ∈ s.kinds, PlainName r.kind

def erase (s : State KindName) : Op KindName → WriteOp
  | .addKind k => .addKind k
  | .retireKind k => .retireKind k
  | .createNode k v => .recordNode (coreId (s.lastId + 1)) k v
  | .labelNode n k v => .recordNode (coreId n) k v
  | .retireNode n => .recordNode (coreId n) kRetired none
  | .createEdge a b k => .recordEdge (coreId (s.lastId + 1)) (coreId a) (coreId b) k
  | .labelEdge e k =>
    match s.graph.edgeEndpoints e with
    | some (a, b) => .recordEdge (coreId e) (coreId a) (coreId b) k
    | none => .recordEdge (coreId e) "" "" k
  | .retireEdge e =>
    match s.graph.edgeEndpoints e with
    | some (a, b) => .recordEdge (coreId e) (coreId a) (coreId b) kRetired
    | none => .recordEdge (coreId e) "" "" kRetired
  | .acquireClaim n h x => .acquireClaim (coreId n) h x (coreId (s.lastId + 1))
  | .retireClaim c => .retireClaim (coreId c)
  | .transferClaim o h x => .transferClaim (coreId o) h x (coreId (s.lastId + 1))

def coreAction : KindAction → GraphStoreSpec.VocabAction
  | .add => .add
  | .retire => .retire

def coreKinds : List (KindRow KindName) → List GraphStoreSpec.VocabRow
  | [] =>
    [⟨1, kLease, .add, 1⟩, ⟨1, kRetired, .add, 1⟩]
  | r :: rest => ⟨r.eventId.toNat, r.kind, coreAction r.action, rest.length + 2⟩ :: coreKinds rest

def coreNode (r : NodeRow KindName) : GraphStoreSpec.NodeRow :=
  match r.entry with
  | .labeled k v => ⟨r.eventId.toNat, coreId r.node, k, v⟩
  | .retired => ⟨r.eventId.toNat, coreId r.node, kRetired, none⟩

def coreEdge (r : EdgeRow KindName) : GraphStoreSpec.EdgeRow :=
  match r.entry with
  | .linked k => ⟨r.eventId.toNat, coreId r.edge, coreId r.src, coreId r.dst, k⟩
  | .retired => ⟨r.eventId.toNat, coreId r.edge, coreId r.src, coreId r.dst, kRetired⟩

def coreClaim (r : ClaimRow) : GraphStoreSpec.ClaimRow :=
  ⟨r.eventId.toNat, coreId r.claim, coreId r.node, r.holder,
    match r.status with | .leased => kLease | .retired => kRetired, r.expiresAt⟩

def core (s : State KindName) : GraphState :=
  { events := s.events.map fun e => ⟨e.id.toNat, e.time⟩
    vocab := coreKinds s.kinds
    nodes := s.graph.nodes.map coreNode
    edges := s.graph.edges.map coreEdge
    claims := s.graph.claims.map coreClaim }

def coreError (op : Op KindName) : Reject → Option StoreError
  | .tooLarge => none
  | .idsExhausted => none
  | .clockRewind => none
  | .kindWasRetired => some (.invariantViolation "INVARIANT: cannot re-add retired kind")
  | .kindExists => some (.invariantViolation "INVARIANT: kind already exists")
  | .kindUnknown => some (.notFound "NOT_FOUND: unknown kind")
  | .kindAlreadyRetired => some (.invariantViolation "INVARIANT: kind already retired")
  | .kindInactive => some (.invariantViolation "INVARIANT: kind unknown or retired")
  | .nodeUnknown =>
    match op with
    | .retireNode _ => some (.notFound "NOT_FOUND: cannot retire unknown node")
    | _ => none
  | .nodeRetired => some (.invariantViolation "INVARIANT: node is permanently retired")
  | .edgeUnknown =>
    match op with
    | .retireEdge _ => some (.notFound "NOT_FOUND: cannot retire unknown edge")
    | _ => none
  | .edgeRetired => some (.invariantViolation "INVARIANT: edge is permanently retired")
  | .endpointUnknown => some (.notFound "NOT_FOUND: edge endpoint node does not exist")
  | .endpointRetired => some (.invariantViolation "INVARIANT: edge endpoint node is retired")
  | .claimNodeUnknown => some (.notFound "NOT_FOUND: claim target node does not exist")
  | .claimNodeRetired => some (.invariantViolation "INVARIANT: cannot claim retired node")
  | .expiryNotFuture =>
    match op with
    | .transferClaim .. =>
      some (.invariantViolation "INVARIANT: new_expires_at must be > recorded_at")
    | _ => some (.invariantViolation "INVARIANT: expires_at must be > recorded_at")
  | .nodeHeld => some (.claimConflict "CONFLICT: node already holds an active lease")
  | .claimUnknown => some (.notFound "NOT_FOUND: unknown claim_id")
  | .claimAlreadyRetired => some (.invariantViolation "INVARIANT: claim already retired")
  | .transferNodeRetired => some (.invariantViolation "INVARIANT: target node is retired")
  | .claimExpired => some (.claimConflict "CONFLICT: old claim expired at recorded_at")

def coreResult (s : State KindName) (op : Op KindName) :
    Except Reject (State KindName) → Except (Option StoreError) (Nat × GraphState)
  | .ok s' => .ok ((s.lastId + 1).toNat, core s')
  | .error r => .error (coreError op r)

def liftCore : Except StoreError (Nat × GraphState) → Except (Option StoreError) (Nat × GraphState)
  | .ok p => .ok p
  | .error e => .error (some e)

theorem user_ne {k : KindName} (h : PlainName k) :
    (k == kLease) = false ∧ (k == kRetired) = false := by
  obtain ⟨_, h1, h2⟩ := GraphStoreSpec.not_reserved_not_seed k h
  simp [h1, h2]

theorem any_same {α : Type} {l : List α} {p q : α → Bool} (h : ∀ r ∈ l, p r = q r) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons]
    rw [h x (by simp), ih fun r hr => h r (by simp [hr])]

theorem coreId_injective {a b : UInt64} (h : coreId a = coreId b) : a = b := by
  have h' : String.ofList (Nat.toDigits 10 a.toNat) = String.ofList (Nat.toDigits 10 b.toNat) := h
  have h2 := String.ofList_injective h'
  have h3 := congrArg (fun l => Nat.ofDigitChars 10 l 0) h2
  simp only [Nat.ofDigitChars_toDigits (by decide : 1 < 10) (by decide : 10 ≤ 10)] at h3
  exact UInt64.toNat_inj.mp h3
theorem coreId_eq (a b : UInt64) : (coreId a == coreId b) = (a == b) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  exact ⟨coreId_injective, congrArg coreId⟩
theorem coreId_is_toString (id : UInt64) : coreId id = toString id := rfl

theorem c_lastId (s : State KindName) : (core s).lastEventId = s.lastId.toNat := by
  unfold GraphState.lastEventId State.lastId core
  cases s.events <;> rfl
theorem c_lastTime (s : State KindName) : (core s).lastRecordedAt = s.lastTime := by
  unfold GraphState.lastRecordedAt State.lastTime core
  cases s.events <;> rfl
theorem c_next (s : State KindName) (ts : Timestamp) (room : s.lastId.toNat < maxEventId)
    (h : s.lastTime ≤ ts) :
    GraphStoreSpec.nextEvent (core s) ts = ⟨(s.lastId + 1).toNat, ts⟩ := by
  simp [GraphStoreSpec.nextEvent, c_lastId, c_lastTime, GraphStoreSpec.maxTs, h, nextId_toNat s room]
theorem c_version (s : State KindName) : (core s).vocabVersion = s.kinds.length + 1 := by
  unfold GraphState.vocabVersion core
  cases s.kinds <;> rfl

theorem c_kindKnown (s : State KindName) {k : KindName} (plain : PlainName k) :
    (core s).kindExists k = kindKnown s.kinds k := by
  show ((coreKinds s.kinds).any fun v => v.kind == k) = _
  have h := user_ne plain
  induction s.kinds with
  | nil =>
    have a : (kLease == k) = false := by rw [Bool.beq_comm]; exact h.1
    have b : (kRetired == k) = false := by rw [Bool.beq_comm]; exact h.2
    simp only [coreKinds, List.any_cons, List.any_nil, a, b, kindKnown, Bool.or_false]
  | cons r rest ih => simp only [coreKinds, List.any_cons, ih, kindKnown]
theorem c_kindRetired (s : State KindName) (k : KindName) :
    (core s).kindRetired k = kindRetired s.kinds k := by
  show ((coreKinds s.kinds).any fun v => v.kind == k && v.action == .retire) = _
  induction s.kinds with
  | nil => simp [coreKinds, kindRetired]
  | cons r rest ih =>
    have : (coreAction r.action == .retire) = (r.action == .retire) := by cases r.action <;> rfl
    simp only [coreKinds, List.any_cons, ih, kindRetired, this]
theorem c_seedActive (s : State KindName) (plain : PlainState s) :
    (core s).kindActive kRetired = true := by
  have a : (core s).kindExists kRetired = true := by
    show ((coreKinds s.kinds).any fun v => v.kind == kRetired) = true
    induction s.kinds with
    | nil => rfl
    | cons r rest ih => simp only [coreKinds, List.any_cons, ih, Bool.or_true]
  have b : (core s).kindRetired kRetired = false := by
    rw [c_kindRetired]
    refine (not_iff_false (kindRetired_iff _ _)).mpr ?_
    rintro ⟨r, hr, hk, _⟩
    have := (user_ne (plain r hr)).2
    rw [hk] at this
    simp at this
  simp [GraphState.kindActive, a, b]

theorem coreNode_id (r : NodeRow KindName) : (coreNode r).nodeId = coreId r.node := by
  unfold coreNode; split <;> rfl
theorem coreNode_retired (s : State KindName) (h : Inv s) (plain : PlainState s) :
    ∀ r ∈ s.graph.nodes, ((coreNode r).kind == kRetired) = r.entry.isRetired := by
  intro r hr
  unfold coreNode
  split
  · rename_i k v he
    obtain ⟨q, hq, hk⟩ := h.nodeKinds r hr k v he
    rw [he]; exact (user_ne (hk ▸ plain q hq)).2
  · rename_i he; rw [he]; rfl
theorem coreEdge_id (r : EdgeRow KindName) :
    (coreEdge r).edgeId = coreId r.edge ∧ (coreEdge r).srcNodeId = coreId r.src ∧
      (coreEdge r).dstNodeId = coreId r.dst := by
  unfold coreEdge; split <;> exact ⟨rfl, rfl, rfl⟩
theorem coreEdge_retired (s : State KindName) (h : Inv s) (plain : PlainState s) :
    ∀ r ∈ s.graph.edges, ((coreEdge r).kind == kRetired) = r.entry.isRetired := by
  intro r hr
  unfold coreEdge
  split
  · rename_i k he
    obtain ⟨q, hq, hk⟩ := h.edgeKinds r hr k he
    rw [he]; exact (user_ne (hk ▸ plain q hq)).2
  · rename_i he; rw [he]; rfl
theorem coreClaim_marks (r : ClaimRow) :
    ((coreClaim r).kind == kRetired) = (r.status == .retired) ∧
      ((coreClaim r).kind == kLease) = (r.status == .leased) := by
  unfold coreClaim; cases r.status <;> exact ⟨rfl, rfl⟩

theorem c_nodeKnown (s : State KindName) (n : NodeId) :
    (core s).nodeExists (coreId n) = s.graph.nodeKnown n := by
  simp only [GraphState.nodeExists, core, List.any_map, Function.comp_def, coreNode_id, coreId_eq,
    Graph.nodeKnown]
theorem c_nodeRetired (s : State KindName) (h : Inv s) (plain : PlainState s) (n : NodeId) :
    (core s).nodeRetired (coreId n) = s.graph.nodeRetired n := by
  simp only [GraphState.nodeRetired, core, List.any_map, Function.comp_def, coreNode_id, coreId_eq,
    Graph.nodeRetired]
  exact any_same fun r hr => by rw [coreNode_retired s h plain r hr]
theorem c_edgeKnown (s : State KindName) (e : EdgeId) :
    (core s).edgeExists (coreId e) = s.graph.edgeKnown e := by
  simp only [GraphState.edgeExists, core, List.any_map, Function.comp_def, coreEdge_id, coreId_eq,
    Graph.edgeKnown]
theorem c_edgeRetired (s : State KindName) (h : Inv s) (plain : PlainState s) (e : EdgeId) :
    (core s).edgeRetired (coreId e) = s.graph.edgeRetired e := by
  simp only [GraphState.edgeRetired, core, List.any_map, Function.comp_def, coreEdge_id, coreId_eq,
    Graph.edgeRetired]
  exact any_same fun r hr => by rw [coreEdge_retired s h plain r hr]
theorem c_endpoints (s : State KindName) (e : EdgeId) :
    (core s).edgeEndpoints (coreId e) =
      (s.graph.edgeEndpoints e).map fun p => (coreId p.1, coreId p.2) := by
  simp only [GraphState.edgeEndpoints, core, List.find?_map, Function.comp_def, coreEdge_id,
    coreId_eq, Graph.edgeEndpoints, Option.map_map]
theorem c_stored_endpoints_match (s : State KindName) {e : EdgeId} {a b : NodeId}
    (ends : s.graph.edgeEndpoints e = some (a, b)) :
    (core s).edgeEndpointsMismatch (coreId e) (coreId a) (coreId b) = false := by
  simp [GraphState.edgeEndpointsMismatch, c_endpoints, ends]
theorem c_unlisted_edge_free (s : State KindName) {e : EdgeId} (unlisted : ¬ EdgeListed s.graph e)
    (a b : String) : (core s).edgeEndpointsMismatch (coreId e) a b = false := by
  cases ends : s.graph.edgeEndpoints e with
  | none => simp [GraphState.edgeEndpointsMismatch, c_endpoints, ends]
  | some p =>
    obtain ⟨r, hr, he, _⟩ := edgeEndpoints_some ends
    exact absurd ⟨r, hr, he⟩ unlisted
theorem c_claimKnown (s : State KindName) (c : ClaimId) :
    (core s).claimExists (coreId c) = s.graph.claimKnown c := by
  simp only [GraphState.claimExists, core, List.any_map, Function.comp_def, coreClaim,
    Graph.claimKnown, coreId_eq]
theorem c_claimRetired (s : State KindName) (c : ClaimId) :
    (core s).claimRetired (coreId c) = s.graph.claimRetired c := by
  have id : ∀ r, (coreClaim r).claimId = coreId r.claim := fun _ => rfl
  simp only [GraphState.claimRetired, core, List.any_map, Function.comp_def, coreClaim_marks,
    Graph.claimRetired, id, coreId_eq]
theorem c_lease (s : State KindName) (c : ClaimId) :
    (core s).claimLease (coreId c) = (s.graph.leaseOf c).map coreClaim := by
  have id : ∀ r, (coreClaim r).claimId = coreId r.claim := fun _ => rfl
  simp only [GraphState.claimLease, core, List.find?_map, Function.comp_def, coreClaim_marks,
    Graph.leaseOf, id, coreId_eq]
theorem c_held (s : State KindName) (inv : Inv s) (plain : PlainState s) (n : NodeId) (ts : Timestamp) (h : s.lastTime ≤ ts)
    (live : s.graph.nodeRetired n = false) :
    (core s).nodeHasActiveClaim (coreId n) ts = s.graph.nodeHeld n ts := by
  have clock : GraphStoreSpec.maxTs (core s).lastRecordedAt ts = ts := by
    simp [c_lastTime, GraphStoreSpec.maxTs, h]
  simp only [GraphState.nodeHasActiveClaim, GraphState.activeClaims, List.any_filter, clock,
    Graph.nodeHeld]
  show ((s.graph.claims.map coreClaim).any _) = _
  rw [List.any_map]
  congr 1
  funext r
  have e1 : (coreClaim r).nodeId = coreId r.node := rfl
  have e2 : (coreClaim r).claimId = coreId r.claim := rfl
  have e3 : (coreClaim r).expiresAt = r.expiresAt := rfl
  simp only [Function.comp_def, coreClaim_marks, c_claimRetired, c_nodeRetired s inv plain, e1, e2, e3,
    coreId_eq]
  by_cases hn : r.node = n
  · subst hn; simp [live]
  · have hb := beq_false_of_ne hn
    simp only [hb, Bool.false_and, Bool.and_false]

theorem leaseOf_claim (s : State KindName) (c : ClaimId) (old : ClaimRow)
    (h : s.graph.leaseOf c = some old) : c = old.claim := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.symm

theorem firstBroken_cons (r : Reject) (b : Bool) (rs : Rules) :
    firstBroken ((r, b) :: rs) = if b then some r else firstBroken rs := by
  cases b <;> rfl

theorem genesis_matches_core (t0 : Timestamp) :
    core (genesis t0) = GraphStoreSpec.GraphState.init t0 := rfl

def SameAsCore (s : State KindName) : Op KindName → Prop
  | .labelNode n k _ => NodeListed s.graph n ∨ ¬ KindActive s.kinds k
  | .labelEdge e k => EdgeListed s.graph e ∨ ¬ KindActive s.kinds k
  | .retireEdge e =>
    EdgeGone s.graph e ∨
      ∃ a b, s.graph.edgeEndpoints e = some (a, b) ∧ NodeLive s.graph a ∧ NodeLive s.graph b
  | _ => True

theorem inactive_rule (s : State KindName) {k : KindName} (h : ¬ KindActive s.kinds k) :
    (!kindKnown s.kinds k || kindRetired s.kinds k) = true := by
  cases hk : kindKnown s.kinds k with
  | false => rfl
  | true =>
    cases hr : kindRetired s.kinds k with
    | true => rfl
    | false =>
      exact absurd ⟨(kindKnown_iff _ _).mp hk, (not_iff_false (kindRetired_iff _ _)).mp hr⟩ h

theorem active_rule (s : State KindName) {k : KindName} (h : KindActive s.kinds k) :
    kindKnown s.kinds k = true ∧ kindRetired s.kinds k = false :=
  ⟨(kindKnown_iff _ _).mpr h.1, (not_iff_false (kindRetired_iff _ _)).mpr h.2⟩

theorem step_matches_core (s : State KindName) (h : Inv s) (plain : PlainState s) (ts : Timestamp)
    (op : Op KindName) (names : PlainOp op)
    (size : opSize op ≤ maxPayload) (idFree : s.lastId.toNat < maxEventId) (clock : s.lastTime ≤ ts)
    (same : SameAsCore s op) :
    coreResult s op (step s ts op) = liftCore (GraphStoreSpec.step (core s) ts (erase s op)) := by
  have lim : ∀ rs, firstBroken (limitRules s ts op ++ rs) = firstBroken rs := by
    intro rs
    simp [limitRules, firstBroken, Nat.not_lt.mpr size, Nat.not_le.mpr idFree, Int.not_lt.mpr clock]
  have hne : (kRetired == kLease) = false := by decide
  have seed := c_seedActive s plain
  have active : ∀ {k : KindName}, PlainName k → (core s).kindActive k =
      (kindKnown s.kinds k && !kindRetired s.kinds k) := by
    intro k hk; simp only [GraphState.kindActive, c_kindKnown s hk, c_kindRetired]
  have seedK : ∀ {k : KindName}, PlainName k → GraphStoreSpec.isSeedKind k = false :=
    fun {k} hk => (GraphStoreSpec.not_reserved_not_seed k hk).1
  have nx := c_next s ts idFree clock
  have nodeGone := c_nodeRetired s h plain
  have edgeGone := c_edgeRetired s h plain
  obtain ⟨freshNode, freshEdge, unused⟩ := next_id_fresh s h idFree
  have hk : s.graph.claimKnown (s.lastId + 1) = false :=
    (not_iff_false (claimKnown_iff _ _)).mpr unused
  unfold step check rules
  rw [List.append_assoc, lim]
  cases op with
  | addKind k =>
    have res : GraphStoreSpec.isReserved k = false := names
    simp only [kindRules, graphRules, List.append_nil, firstBroken_cons, GraphStoreSpec.step, erase,
      res, c_kindKnown s names, c_kindRetired, nx, c_version]
    cases kindRetired s.kinds k <;> cases kindKnown s.kinds k <;> rfl
  | retireKind k =>
    simp only [kindRules, graphRules, List.append_nil, firstBroken_cons, GraphStoreSpec.step, erase,
      seedK names, c_kindKnown s names, c_kindRetired, nx, c_version]
    cases kindRetired s.kinds k <;> cases kindKnown s.kinds k <;> rfl
  | createNode k v =>
    have hg : s.graph.nodeRetired (s.lastId + 1) = false :=
      (not_iff_false (nodeRetired_iff _ _)).mpr fun ⟨r, hr, hn, _⟩ => freshNode ⟨r, hr, hn⟩
    simp only [kindRules, graphRules, List.cons_append, List.nil_append, firstBroken_cons,
      GraphStoreSpec.step, erase, active names, user_ne names, nodeGone, hg, nx]
    cases kindRetired s.kinds k <;> cases kindKnown s.kinds k <;> rfl
  | labelNode n k v =>
    simp only [kindRules, graphRules, List.cons_append, List.nil_append, firstBroken_cons,
      GraphStoreSpec.step, erase, active names, user_ne names, nodeGone, nx]
    rcases same with listed | inactive
    · simp only [(nodeKnown_iff _ _).mpr listed]
      cases kindRetired s.kinds k <;> cases kindKnown s.kinds k <;>
        cases s.graph.nodeRetired n <;> rfl
    · have bad := inactive_rule s inactive
      cases hr : kindRetired s.kinds k <;> cases hk : kindKnown s.kinds k <;>
        first
          | rfl
          | (rw [hr, hk] at bad; cases bad)
  | retireNode n =>
    simp only [kindRules, graphRules, List.cons_append, List.nil_append, firstBroken_cons,
      GraphStoreSpec.step, erase, seed, hne, nodeGone, c_nodeKnown, nx]
    have := nodeKnown_of_retired s.graph n
    cases hr : s.graph.nodeRetired n <;> cases hk : s.graph.nodeKnown n <;>
      first
        | rfl
        | (rw [this hr] at hk; cases hk)
  | createEdge a b k =>
    have hg : s.graph.edgeRetired (s.lastId + 1) = false :=
      (not_iff_false (edgeRetired_iff _ _)).mpr fun ⟨r, hr, hn, _⟩ => freshEdge ⟨r, hr, hn⟩
    simp only [kindRules, graphRules, endpointRules, List.cons_append, List.nil_append,
      firstBroken_cons, GraphStoreSpec.step, erase, active names, user_ne names, nodeGone,
      c_nodeKnown, edgeGone, hg, c_unlisted_edge_free s freshEdge, nx]
    cases kindRetired s.kinds k <;> cases kindKnown s.kinds k <;>
      cases s.graph.nodeKnown a <;> cases s.graph.nodeKnown b <;>
      cases s.graph.nodeRetired a <;> cases s.graph.nodeRetired b <;> rfl
  | labelEdge e k =>
    by_cases act : KindActive s.kinds k
    · have listed := same.resolve_right fun f => f act
      obtain ⟨a, b, ends⟩ := edgeEndpoints_of_listed listed
      obtain ⟨p, hp, _, ha, hb⟩ := edgeEndpoints_some ends
      have known := h.edgeEnds p hp
      rw [ha, hb] at known
      simp only [kindRules, graphRules, List.cons_append, List.nil_append, firstBroken_cons,
        GraphStoreSpec.step, erase, ends, active names, user_ne names, nodeGone, c_nodeKnown,
        edgeGone, c_stored_endpoints_match s ends, (edgeKnown_iff _ _).mpr listed,
        (nodeKnown_iff _ _).mpr known.1, (nodeKnown_iff _ _).mpr known.2, (active_rule s act).1,
        (active_rule s act).2, Graph.storedEndpointRetired, nx]
      cases s.graph.edgeRetired e <;> cases s.graph.nodeRetired a <;>
        cases s.graph.nodeRetired b <;>
        first
          | rfl
          | (simp only [apply, applyKinds, applyGraph, ends]; rfl)
    · have bad := inactive_rule s act
      have off : (kindKnown s.kinds k && !kindRetired s.kinds k) = false := by
        cases hr : kindRetired s.kinds k <;> cases hk : kindKnown s.kinds k <;>
          first
            | rfl
            | (rw [hr, hk] at bad; cases bad)
      simp only [kindRules, graphRules, List.cons_append, List.nil_append, firstBroken_cons, bad,
        erase]
      cases s.graph.edgeEndpoints e <;>
        simp only [GraphStoreSpec.step, active names, off] <;> rfl
  | retireEdge e =>
    obtain ⟨a, b, ends⟩ : ∃ a b, s.graph.edgeEndpoints e = some (a, b) := by
      rcases same with ⟨r, hr, he, _⟩ | ⟨a, b, ends, _⟩
      · exact edgeEndpoints_of_listed ⟨r, hr, he⟩
      · exact ⟨a, b, ends⟩
    have hd : s.graph.edgeKnown e = true := by
      obtain ⟨r, hr, he, _⟩ := edgeEndpoints_some ends
      exact (edgeKnown_iff _ _).mpr ⟨r, hr, he⟩
    simp only [kindRules, graphRules, List.nil_append, firstBroken_cons, GraphStoreSpec.step, erase,
      ends, seed, hne, nodeGone, c_nodeKnown, edgeGone, c_edgeKnown,
      c_stored_endpoints_match s ends, hd, nx]
    cases hg : s.graph.edgeRetired e with
    | true => rfl
    | false =>
      rcases same with gone | ⟨a', b', ends', la, lb⟩
      · rw [(edgeRetired_iff _ _).mpr gone] at hg; cases hg
      · rw [ends] at ends'
        simp only [Option.some.injEq, Prod.mk.injEq] at ends'
        obtain ⟨rfl, rfl⟩ := ends'
        have k1 := (nodeKnown_iff _ _).mpr la.1
        have k2 := (nodeKnown_iff _ _).mpr lb.1
        have r1 := (not_iff_false (nodeRetired_iff _ _)).mpr la.2
        have r2 := (not_iff_false (nodeRetired_iff _ _)).mpr lb.2
        simp only [k1, k2, r1, r2, apply, applyKinds, applyGraph, ends]
        rfl
  | acquireClaim n h' x =>
    simp only [kindRules, graphRules, List.nil_append, firstBroken_cons, GraphStoreSpec.step, erase,
      nodeGone, c_nodeKnown, c_claimKnown, hk, nx]
    cases hn : s.graph.nodeRetired n
    · simp only [c_held s h plain n ts clock hn]
      by_cases hx : x ≤ ts <;> simp only [hx, decide_true, decide_false] <;>
        cases s.graph.nodeKnown n <;>
        cases s.graph.nodeHeld n ts <;> rfl
    · cases s.graph.nodeKnown n <;> rfl
  | retireClaim c =>
    simp only [kindRules, graphRules, List.nil_append, GraphStoreSpec.step, erase, c_lease,
      c_claimRetired, nx]
    cases hl : s.graph.leaseOf c with
    | none => rfl
    | some old =>
      simp only [firstBroken_cons, Option.map_some]
      cases s.graph.claimRetired c
      · have e := leaseOf_claim s c old hl
        subst e
        simp only [apply, applyGraph, hl]; rfl
      · rfl
  | transferClaim o h' x =>
    simp only [kindRules, graphRules, List.nil_append, GraphStoreSpec.step, erase, c_lease,
      c_claimRetired, nx]
    cases hl : s.graph.leaseOf o with
    | none => rfl
    | some old =>
      have e1 : (coreClaim old).nodeId = coreId old.node := rfl
      have e2 : (coreClaim old).expiresAt = old.expiresAt := rfl
      have hc : (s.lastId + 1 == o) = false := by
        refine beq_false_of_ne fun e => unused ?_
        have := leaseOf_some hl
        exact ⟨old, this.1, this.2.1.trans e.symm⟩
      simp only [firstBroken_cons, Option.map_some, nodeGone, c_claimKnown, coreId_eq, hk,
        hc, e1, e2]
      by_cases hx : x ≤ ts <;> by_cases ho : old.expiresAt ≤ ts <;>
        simp only [hx, ho, decide_true, decide_false] <;>
        cases s.graph.claimRetired o <;> cases s.graph.nodeRetired old.node <;>
        first
          | rfl
          | (have e := leaseOf_claim s o old hl
             subst e
             simp only [apply, applyGraph, hl]; rfl)

theorem retire_edge_exception (s : State KindName) (h : Inv s) (plain : PlainState s)
    (ts : Timestamp) (e : EdgeId) (a b : NodeId) (size : opSize (.retireEdge e) ≤ maxPayload) (idFree : s.lastId.toNat < maxEventId)
    (clock : s.lastTime ≤ ts) (open_ : ¬ EdgeGone s.graph e)
    (ends : s.graph.edgeEndpoints e = some (a, b))
    (gone : NodeGone s.graph a ∨ NodeGone s.graph b) :
    step s ts (.retireEdge e) = .ok (apply s ts (.retireEdge e)) ∧
      GraphStoreSpec.step (core s) ts (.recordEdge (coreId e) (coreId a) (coreId b) kRetired) =
        .error (.invariantViolation "INVARIANT: edge endpoint node is retired") := by
  obtain ⟨p, hp, he, ha, hb⟩ := edgeEndpoints_some ends
  have known := h.edgeEnds p hp
  rw [ha, hb] at known
  constructor
  · exact (step_ok_iff _ _ _ _).mpr ⟨⟨size, idFree, clock, .retireEdge _ ⟨p, hp, he⟩ open_⟩, rfl⟩
  · have hne : (kRetired == kLease) = false := by decide
    have k1 := (nodeKnown_iff _ _).mpr known.1
    have k2 := (nodeKnown_iff _ _).mpr known.2
    have hg := (not_iff_false (edgeRetired_iff _ _)).mpr open_
    have hr : (s.graph.nodeRetired a || s.graph.nodeRetired b) = true := by
      rw [Bool.or_eq_true, nodeRetired_iff, nodeRetired_iff]; exact gone
    simp only [GraphStoreSpec.step, c_seedActive s plain, hne, c_edgeRetired s h plain, c_nodeKnown, c_nodeRetired s h plain,
      k1, k2, hg, hr]
    rfl

theorem retire_unknown_edge_matches_core (s : State KindName) (h : Inv s) (plain : PlainState s)
    (ts : Timestamp) (e : EdgeId) (a b : NodeId) (size : opSize (.retireEdge e) ≤ maxPayload)
    (idFree : s.lastId.toNat < maxEventId) (clock : s.lastTime ≤ ts) (unknown : ¬ EdgeListed s.graph e)
    (src : NodeLive s.graph a) (dst : NodeLive s.graph b) :
    step s ts (.retireEdge e) = .error .edgeUnknown ∧
      GraphStoreSpec.step (core s) ts (.recordEdge (coreId e) (coreId a) (coreId b) kRetired) =
        .error (.notFound "NOT_FOUND: cannot retire unknown edge") := by
  have hk := (not_iff_false (edgeKnown_iff _ _)).mpr unknown
  have hg : s.graph.edgeRetired e = false :=
    (not_iff_false (edgeRetired_iff _ _)).mpr fun ⟨r, hr, he, _⟩ => unknown ⟨r, hr, he⟩
  constructor
  · unfold step check rules
    simp only [limitRules, kindRules, graphRules, List.cons_append, List.nil_append, firstBroken_cons,
      Nat.not_lt.mpr size, Nat.not_le.mpr idFree, Int.not_lt.mpr clock, decide_false, hk]
    rfl
  · have hne : (kRetired == kLease) = false := by decide
    have k1 := (nodeKnown_iff _ _).mpr src.1
    have k2 := (nodeKnown_iff _ _).mpr dst.1
    have r1 := (not_iff_false (nodeRetired_iff _ _)).mpr src.2
    have r2 := (not_iff_false (nodeRetired_iff _ _)).mpr dst.2
    simp only [GraphStoreSpec.step, c_seedActive s plain, hne, c_edgeRetired s h plain,
      c_nodeKnown, c_nodeRetired s h plain, c_edgeKnown, c_unlisted_edge_free s unknown, k1, k2,
      r1, r2, hg, hk]
    rfl

theorem label_unknown_node_difference (s : State KindName) (h : Inv s) (plain : PlainState s)
    (ts : Timestamp) (n : NodeId) (k : KindName) (v : Option String)
    (size : opSize (.labelNode n k v) ≤ maxPayload) (idFree : s.lastId.toNat < maxEventId)
    (clock : s.lastTime ≤ ts) (names : PlainName k) (active : KindActive s.kinds k)
    (unknown : ¬ NodeListed s.graph n) :
    step s ts (.labelNode n k v) = .error .nodeUnknown ∧
      ∃ s', GraphStoreSpec.step (core s) ts (.recordNode (coreId n) k v) =
        .ok ((s.lastId + 1).toNat, s') := by
  have hk := (not_iff_false (nodeKnown_iff _ _)).mpr unknown
  have hg : s.graph.nodeRetired n = false :=
    (not_iff_false (nodeRetired_iff _ _)).mpr fun ⟨r, hr, hn, _⟩ => unknown ⟨r, hr, hn⟩
  have act := active_rule s active
  constructor
  · unfold step check rules
    simp only [limitRules, kindRules, graphRules, List.cons_append, List.nil_append,
      firstBroken_cons, Nat.not_lt.mpr size, Nat.not_le.mpr idFree, Int.not_lt.mpr clock,
      decide_false, act.1, act.2, hk]
    rfl
  · simp only [GraphStoreSpec.step, GraphState.kindActive, c_kindKnown s names, c_kindRetired,
      act.1, act.2, user_ne names, c_nodeRetired s h plain, hg, c_next s ts idFree clock]
    exact ⟨_, rfl⟩

theorem label_unknown_edge_difference (s : State KindName) (h : Inv s) (plain : PlainState s)
    (ts : Timestamp) (e : EdgeId) (k : KindName) (a b : NodeId)
    (size : opSize (.labelEdge e k) ≤ maxPayload) (idFree : s.lastId.toNat < maxEventId)
    (clock : s.lastTime ≤ ts) (names : PlainName k) (active : KindActive s.kinds k)
    (unknown : ¬ EdgeListed s.graph e) (src : NodeLive s.graph a) (dst : NodeLive s.graph b) :
    step s ts (.labelEdge e k) = .error .edgeUnknown ∧
      ∃ s', GraphStoreSpec.step (core s) ts (.recordEdge (coreId e) (coreId a) (coreId b) k) =
        .ok ((s.lastId + 1).toNat, s') := by
  have hk := (not_iff_false (edgeKnown_iff _ _)).mpr unknown
  have hg : s.graph.edgeRetired e = false :=
    (not_iff_false (edgeRetired_iff _ _)).mpr fun ⟨r, hr, he, _⟩ => unknown ⟨r, hr, he⟩
  have act := active_rule s active
  constructor
  · unfold step check rules
    simp only [limitRules, kindRules, graphRules, List.cons_append, List.nil_append,
      firstBroken_cons, Nat.not_lt.mpr size, Nat.not_le.mpr idFree, Int.not_lt.mpr clock,
      decide_false, act.1, act.2, hk]
    rfl
  · have k1 := (nodeKnown_iff _ _).mpr src.1
    have k2 := (nodeKnown_iff _ _).mpr dst.1
    have r1 := (not_iff_false (nodeRetired_iff _ _)).mpr src.2
    have r2 := (not_iff_false (nodeRetired_iff _ _)).mpr dst.2
    simp only [GraphStoreSpec.step, GraphState.kindActive, c_kindKnown s names, c_kindRetired,
      act.1, act.2, user_ne names, c_edgeRetired s h plain, hg, c_nodeKnown,
      c_nodeRetired s h plain, k1, k2, r1, r2, c_unlisted_edge_free s unknown,
      c_next s ts idFree clock]
    exact ⟨_, rfl⟩

theorem reserved_kind_difference (s : State KindName) (ts : Timestamp) (k : KindName)
    (size : opSize (.addKind k) ≤ maxPayload) (idFree : s.lastId.toNat < maxEventId)
    (clock : s.lastTime ≤ ts) (reserved : GraphStoreSpec.isReserved k = true)
    (fresh : ¬ KindListed s.kinds k) :
    step s ts (.addKind k) = .ok (apply s ts (.addKind k)) ∧
      GraphStoreSpec.step (core s) ts (.addKind k) =
        .error (.invariantViolation "INVARIANT: kind name is reserved") := by
  refine ⟨any_fresh_kind_accepted s ts k size idFree clock fresh, ?_⟩
  simp only [GraphStoreSpec.step, reserved, ite_true]

theorem differences_complete (s : State KindName) (h : Inv s) (op : Op KindName) :
    SameAsCore s op ∨
      (∃ n k v, op = .labelNode n k v ∧ KindActive s.kinds k ∧ ¬ NodeListed s.graph n) ∨
      (∃ e k, op = .labelEdge e k ∧ KindActive s.kinds k ∧ ¬ EdgeListed s.graph e) ∨
      (∃ e, op = .retireEdge e ∧ ¬ EdgeListed s.graph e) ∨
      (∃ e a b, op = .retireEdge e ∧ ¬ EdgeGone s.graph e ∧
        s.graph.edgeEndpoints e = some (a, b) ∧ (NodeGone s.graph a ∨ NodeGone s.graph b)) := by
  cases op with
  | labelNode n k v =>
    by_cases listed : NodeListed s.graph n
    · exact .inl (.inl listed)
    · by_cases active : KindActive s.kinds k
      · exact .inr (.inl ⟨n, k, v, rfl, active, listed⟩)
      · exact .inl (.inr active)
  | labelEdge e k =>
    by_cases listed : EdgeListed s.graph e
    · exact .inl (.inl listed)
    · by_cases active : KindActive s.kinds k
      · exact .inr (.inr (.inl ⟨e, k, rfl, active, listed⟩))
      · exact .inl (.inr active)
  | retireEdge e =>
    by_cases listed : EdgeListed s.graph e
    · by_cases gone : EdgeGone s.graph e
      · exact .inl (.inl gone)
      · obtain ⟨a, b, ends⟩ := edgeEndpoints_of_listed listed
        obtain ⟨p, hp, _, ha, hb⟩ := edgeEndpoints_some ends
        have known := h.edgeEnds p hp
        rw [ha, hb] at known
        by_cases ga : NodeGone s.graph a
        · exact .inr (.inr (.inr (.inr ⟨e, a, b, rfl, gone, ends, .inl ga⟩)))
        · by_cases gb : NodeGone s.graph b
          · exact .inr (.inr (.inr (.inr ⟨e, a, b, rfl, gone, ends, .inr gb⟩)))
          · exact .inl (.inr ⟨a, b, ends, ⟨known.1, ga⟩, ⟨known.2, gb⟩⟩)
    · exact .inr (.inr (.inr (.inl ⟨e, rfl, listed⟩)))
  | _ => exact .inl trivial

theorem genesis_plain (t0 : Timestamp) : PlainState (genesis t0) := by
  intro r hr
  cases hr

theorem step_plain (s s' : State KindName) (plain : PlainState s) (ts : Timestamp)
    (op : Op KindName) (names : PlainOp op) (hs : step s ts op = .ok s') : PlainState s' := by
  obtain ⟨_, rfl⟩ := (step_ok_iff _ _ _ _).mp hs
  cases op with
  | addKind k =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact names
    · exact plain r hr
  | retireKind k =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact names
    · exact plain r hr
  | _ => exact plain

inductive ReachableInCore : State KindName → Prop where
  | genesis (t0 : Timestamp) : ReachableInCore (genesis t0)
  | step (s s' : State KindName) (ts : Timestamp) (op : Op KindName)
      (before : ReachableInCore s) (names : PlainOp op) (same : SameAsCore s op)
      (accepted : step s ts op = .ok s') : ReachableInCore s'

theorem reachableInCore_reachable (s : State KindName) (h : ReachableInCore s) :
    Reachable s ∧ PlainState s := by
  induction h with
  | genesis t0 => exact ⟨.genesis t0, genesis_plain t0⟩
  | step s s' ts op _ names _ accepted ih =>
    exact ⟨.step s s' ts op ih.1 accepted, step_plain s s' ih.2 ts op names accepted⟩

theorem reachable_core (s : State KindName) (h : ReachableInCore s) :
    GraphStoreSpec.Reachable (core s) := by
  induction h with
  | genesis t0 => exact .init t0
  | step s s' ts op before names same accepted ih =>
    have hv := ((step_ok_iff _ _ _ _).mp accepted).1
    have reach := reachableInCore_reachable s before
    have := step_matches_core s (reachable_inv s reach.1) reach.2 ts op names hv.fits hv.idFree
      hv.clock same
    rw [accepted] at this
    cases hc : GraphStoreSpec.step (core s) ts (erase s op) with
    | error e => rw [hc] at this; cases this
    | ok p =>
      rw [hc] at this
      simp only [coreResult, liftCore, Except.ok.injEq] at this
      subst this
      exact .step _ _ ts _ _ ih hc

end RevisedAlgebra
