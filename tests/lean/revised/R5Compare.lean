import FlygraphCore
import R2Facts
set_option linter.unusedSimpArgs false

namespace RevisedAlgebra

open GraphStoreSpec (StoreError WriteOp GraphState kRetired kLease)

def erase : Op UserKind → WriteOp
  | .addKind k => .addKind k.name
  | .retireKind k => .retireKind k.name
  | .labelNode n k v => .recordNode n k.name v
  | .retireNode n => .recordNode n kRetired none
  | .linkEdge e a b k => .recordEdge e a b k.name
  | .retireEdge e a b => .recordEdge e a b kRetired
  | .acquireClaim n h x c => .acquireClaim n h x c
  | .retireClaim c => .retireClaim c
  | .transferClaim o h x c => .transferClaim o h x c

def coreAction : KindAction → GraphStoreSpec.VocabAction
  | .add => .add
  | .retire => .retire

def coreKinds : List (KindRow UserKind) → List GraphStoreSpec.VocabRow
  | [] =>
    [⟨1, kLease, .add, 1⟩, ⟨1, kRetired, .add, 1⟩]
  | r :: rest => ⟨r.eventId, r.kind.name, coreAction r.action, rest.length + 2⟩ :: coreKinds rest

def coreNode (r : NodeRow UserKind) : GraphStoreSpec.NodeRow :=
  match r.entry with
  | .labeled k v => ⟨r.eventId, r.node, k.name, v⟩
  | .retired => ⟨r.eventId, r.node, kRetired, none⟩

def coreEdge (r : EdgeRow UserKind) : GraphStoreSpec.EdgeRow :=
  match r.entry with
  | .linked k => ⟨r.eventId, r.edge, r.src, r.dst, k.name⟩
  | .retired => ⟨r.eventId, r.edge, r.src, r.dst, kRetired⟩

def coreClaim (r : ClaimRow) : GraphStoreSpec.ClaimRow :=
  ⟨r.eventId, r.claim, r.node, r.holder,
    match r.status with | .leased => kLease | .retired => kRetired, r.expiresAt⟩

def core (s : State UserKind) : GraphState :=
  { events := s.events.map fun e => ⟨e.id, e.time⟩
    vocab := coreKinds s.kinds
    nodes := s.graph.nodes.map coreNode
    edges := s.graph.edges.map coreEdge
    claims := s.graph.claims.map coreClaim }

def coreError (op : Op UserKind) : Reject → Option StoreError
  | .tooLarge => none
  | .idsExhausted => none
  | .clockRewind => none
  | .kindWasRetired => some (.invariantViolation "INVARIANT: cannot re-add retired kind")
  | .kindExists => some (.invariantViolation "INVARIANT: kind already exists")
  | .kindUnknown => some (.notFound "NOT_FOUND: unknown kind")
  | .kindAlreadyRetired => some (.invariantViolation "INVARIANT: kind already retired")
  | .kindInactive => some (.invariantViolation "INVARIANT: kind unknown or retired")
  | .nodeRetired => some (.invariantViolation "INVARIANT: node is permanently retired")
  | .retireUnknownNode => some (.notFound "NOT_FOUND: cannot retire unknown node")
  | .edgeRetired => some (.invariantViolation "INVARIANT: edge is permanently retired")
  | .endpointUnknown => some (.notFound "NOT_FOUND: edge endpoint node does not exist")
  | .endpointRetired => some (.invariantViolation "INVARIANT: edge endpoint node is retired")
  | .endpointsChanged => some (.invariantViolation "INVARIANT: edge endpoints are immutable")
  | .retireUnknownEdge => some (.notFound "NOT_FOUND: cannot retire unknown edge")
  | .claimNodeUnknown => some (.notFound "NOT_FOUND: claim target node does not exist")
  | .claimNodeRetired => some (.invariantViolation "INVARIANT: cannot claim retired node")
  | .claimIdUsed =>
    match op with
    | .transferClaim .. => some (.invariantViolation "INVARIANT: new_claim_id must be fresh")
    | _ => some (.invariantViolation "INVARIANT: claim_id must be fresh")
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

def coreResult (s : State UserKind) (op : Op UserKind) :
    Except Reject (State UserKind) → Except (Option StoreError) (Nat × GraphState)
  | .ok s' => .ok (s.lastId + 1, core s')
  | .error r => .error (coreError op r)

def liftCore : Except StoreError (Nat × GraphState) → Except (Option StoreError) (Nat × GraphState)
  | .ok p => .ok p
  | .error e => .error (some e)

theorem reserved_same (k : String) : GraphStoreSpec.isReserved k = isReserved k := rfl

theorem user_ne (k : UserKind) : (k.name == kLease) = false ∧ (k.name == kRetired) = false := by
  obtain ⟨_, h1, h2⟩ := GraphStoreSpec.not_reserved_not_seed k.name k.ok
  simp [h1, h2]

theorem name_eq (a b : UserKind) : (a.name == b.name) = (a == b) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  constructor
  · intro h; cases a; cases b; simp only at h; subst h; rfl
  · intro h; rw [h]

theorem c_lastId (s : State UserKind) : (core s).lastEventId = s.lastId := by
  unfold GraphState.lastEventId State.lastId core
  cases s.events <;> rfl
theorem c_lastTime (s : State UserKind) : (core s).lastRecordedAt = s.lastTime := by
  unfold GraphState.lastRecordedAt State.lastTime core
  cases s.events <;> rfl
theorem c_next (s : State UserKind) (ts : Timestamp) (h : s.lastTime ≤ ts) :
    GraphStoreSpec.nextEvent (core s) ts = ⟨s.lastId + 1, ts⟩ := by
  simp [GraphStoreSpec.nextEvent, c_lastId, c_lastTime, GraphStoreSpec.maxTs, h]
theorem c_version (s : State UserKind) : (core s).vocabVersion = s.kinds.length + 1 := by
  unfold GraphState.vocabVersion core
  cases s.kinds <;> rfl

theorem c_kindKnown (s : State UserKind) (k : UserKind) :
    (core s).kindExists k.name = kindKnown s.kinds k := by
  show ((coreKinds s.kinds).any fun v => v.kind == k.name) = _
  have h := user_ne k
  induction s.kinds with
  | nil =>
    have a : (kLease == k.name) = false := by rw [Bool.beq_comm]; exact h.1
    have b : (kRetired == k.name) = false := by rw [Bool.beq_comm]; exact h.2
    simp only [coreKinds, List.any_cons, List.any_nil, a, b, kindKnown, Bool.or_false]
  | cons r rest ih => simp only [coreKinds, List.any_cons, ih, kindKnown, name_eq]
theorem c_kindRetired (s : State UserKind) (k : UserKind) :
    (core s).kindRetired k.name = kindRetired s.kinds k := by
  show ((coreKinds s.kinds).any fun v => v.kind == k.name && v.action == .retire) = _
  induction s.kinds with
  | nil => simp [coreKinds, kindRetired]
  | cons r rest ih =>
    have : (coreAction r.action == .retire) = (r.action == .retire) := by cases r.action <;> rfl
    simp only [coreKinds, List.any_cons, ih, kindRetired, name_eq, this]
theorem c_seedActive (s : State UserKind) : (core s).kindActive kRetired = true := by
  have a : (core s).kindExists kRetired = true := by
    show ((coreKinds s.kinds).any fun v => v.kind == kRetired) = true
    induction s.kinds with
    | nil => rfl
    | cons r rest ih => simp only [coreKinds, List.any_cons, ih, Bool.or_true]
  have b : (core s).kindRetired kRetired = false := by
    show ((coreKinds s.kinds).any fun v => v.kind == kRetired && v.action == .retire) = false
    induction s.kinds with
    | nil => rfl
    | cons r rest ih =>
      simp only [coreKinds, List.any_cons, ih, (user_ne r.kind).2, Bool.false_and, Bool.or_false]
  simp [GraphState.kindActive, a, b]

theorem coreNode_id (r : NodeRow UserKind) : (coreNode r).nodeId = r.node := by
  unfold coreNode; split <;> rfl
theorem coreNode_retired (r : NodeRow UserKind) :
    ((coreNode r).kind == kRetired) = r.entry.isRetired := by
  unfold coreNode
  split
  · rename_i k v h; rw [h]; exact (user_ne k).2
  · rename_i h; rw [h]; rfl
theorem coreEdge_id (r : EdgeRow UserKind) :
    (coreEdge r).edgeId = r.edge ∧ (coreEdge r).srcNodeId = r.src ∧ (coreEdge r).dstNodeId = r.dst := by
  unfold coreEdge; split <;> exact ⟨rfl, rfl, rfl⟩
theorem coreEdge_retired (r : EdgeRow UserKind) :
    ((coreEdge r).kind == kRetired) = r.entry.isRetired := by
  unfold coreEdge
  split
  · rename_i k h; rw [h]; exact (user_ne k).2
  · rename_i h; rw [h]; rfl
theorem coreClaim_marks (r : ClaimRow) :
    ((coreClaim r).kind == kRetired) = (r.status == .retired) ∧
      ((coreClaim r).kind == kLease) = (r.status == .leased) := by
  unfold coreClaim; cases r.status <;> exact ⟨rfl, rfl⟩

theorem c_nodeKnown (s : State UserKind) (n : NodeId) :
    (core s).nodeExists n = s.graph.nodeKnown n := by
  simp only [GraphState.nodeExists, core, List.any_map, Function.comp_def, coreNode_id,
    Graph.nodeKnown]
theorem c_nodeRetired (s : State UserKind) (n : NodeId) :
    (core s).nodeRetired n = s.graph.nodeRetired n := by
  simp only [GraphState.nodeRetired, core, List.any_map, Function.comp_def, coreNode_id,
    coreNode_retired, Graph.nodeRetired]
theorem c_edgeKnown (s : State UserKind) (e : EdgeId) :
    (core s).edgeExists e = s.graph.edgeKnown e := by
  simp only [GraphState.edgeExists, core, List.any_map, Function.comp_def, coreEdge_id,
    Graph.edgeKnown]
theorem c_edgeRetired (s : State UserKind) (e : EdgeId) :
    (core s).edgeRetired e = s.graph.edgeRetired e := by
  simp only [GraphState.edgeRetired, core, List.any_map, Function.comp_def, coreEdge_id,
    coreEdge_retired, Graph.edgeRetired]
theorem c_differ (s : State UserKind) (h : Inv s) (e : EdgeId) (a b : NodeId) :
    (core s).edgeEndpointsMismatch e a b = s.graph.endpointsDiffer e a b := by
  rw [← edgeFact_differ s h]
  simp only [GraphState.edgeEndpointsMismatch, GraphState.edgeEndpoints, core, List.find?_map,
    Function.comp_def, coreEdge_id, facts]
  cases s.graph.edges.find? (fun r => r.edge == e) with
  | none => rfl
  | some r => simp [coreEdge_id]
theorem c_claimKnown (s : State UserKind) (c : ClaimId) :
    (core s).claimExists c = s.graph.claimKnown c := by
  simp only [GraphState.claimExists, core, List.any_map, Function.comp_def, coreClaim,
    Graph.claimKnown]
theorem c_claimRetired (s : State UserKind) (c : ClaimId) :
    (core s).claimRetired c = s.graph.claimRetired c := by
  simp only [GraphState.claimRetired, core, List.any_map, Function.comp_def, coreClaim_marks,
    Graph.claimRetired]
  rfl
theorem c_lease (s : State UserKind) (c : ClaimId) :
    (core s).claimLease c = (s.graph.leaseOf c).map coreClaim := by
  simp only [GraphState.claimLease, core, List.find?_map, Function.comp_def, coreClaim_marks,
    Graph.leaseOf]
  rfl
theorem c_held (s : State UserKind) (n : NodeId) (ts : Timestamp) (h : s.lastTime ≤ ts)
    (live : s.graph.nodeRetired n = false) :
    (core s).nodeHasActiveClaim n ts = s.graph.nodeHeld n ts := by
  have clock : GraphStoreSpec.maxTs (core s).lastRecordedAt ts = ts := by
    simp [c_lastTime, GraphStoreSpec.maxTs, h]
  simp only [GraphState.nodeHasActiveClaim, GraphState.activeClaims, List.any_filter, clock,
    Graph.nodeHeld]
  show ((s.graph.claims.map coreClaim).any _) = _
  rw [List.any_map]
  congr 1
  funext r
  have e1 : (coreClaim r).nodeId = r.node := rfl
  have e2 : (coreClaim r).claimId = r.claim := rfl
  have e3 : (coreClaim r).expiresAt = r.expiresAt := rfl
  simp only [Function.comp_def, coreClaim_marks, c_claimRetired, c_nodeRetired, e1, e2, e3]
  by_cases hn : r.node = n
  · subst hn; simp [live]
  · have hb := beq_false_of_ne hn
    simp only [hb, Bool.false_and, Bool.and_false]

theorem leaseOf_claim (s : State UserKind) (c : ClaimId) (old : ClaimRow)
    (h : s.graph.leaseOf c = some old) : c = old.claim := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.symm

theorem firstBroken_cons (r : Reject) (b : Bool) (rs : Rules) :
    firstBroken ((r, b) :: rs) = if b then some r else firstBroken rs := by
  cases b <;> rfl

theorem genesis_matches_core (t0 : Timestamp) :
    core (genesis t0) = GraphStoreSpec.GraphState.init t0 := rfl

theorem step_matches_core (s : State UserKind) (h : Inv s) (ts : Timestamp) (op : Op UserKind)
    (size : opSize op ≤ maxPayload) (idFree : s.lastId < maxEventId) (clock : s.lastTime ≤ ts) :
    coreResult s op (step s ts op) = liftCore (GraphStoreSpec.step (core s) ts (erase op)) := by
  have lim : ∀ rs, firstBroken (limitRules s ts op ++ rs) = firstBroken rs := by
    intro rs
    simp [limitRules, firstBroken, Nat.not_lt.mpr size, Nat.not_le.mpr idFree, Int.not_lt.mpr clock]
  have hne : (kRetired == kLease) = false := by decide
  have seed := c_seedActive s
  have active : ∀ k : UserKind, (core s).kindActive k.name =
      (kindKnown s.kinds k && !kindRetired s.kinds k) := by
    intro k; simp only [GraphState.kindActive, c_kindKnown, c_kindRetired]
  have seedK : ∀ k : UserKind, GraphStoreSpec.isSeedKind k.name = false :=
    fun k => (GraphStoreSpec.not_reserved_not_seed k.name k.ok).1
  have nx := c_next s ts clock
  unfold step check rules
  rw [List.append_assoc, lim]
  cases op with
  | addKind k =>
    simp only [kindRules, graphRules, List.append_nil, firstBroken_cons, GraphStoreSpec.step, erase,
      reserved_same, k.ok, c_kindKnown, c_kindRetired, nx, c_version]
    cases kindRetired s.kinds k <;> cases kindKnown s.kinds k <;> rfl
  | retireKind k =>
    simp only [kindRules, graphRules, List.append_nil, firstBroken_cons, GraphStoreSpec.step, erase,
      seedK, c_kindKnown, c_kindRetired, nx, c_version]
    cases kindRetired s.kinds k <;> cases kindKnown s.kinds k <;> rfl
  | labelNode n k v =>
    simp only [kindRules, graphRules, List.cons_append, List.nil_append, firstBroken_cons,
      GraphStoreSpec.step, erase, active, user_ne, c_nodeRetired, nx]
    cases kindRetired s.kinds k <;> cases kindKnown s.kinds k <;>
      cases s.graph.nodeRetired n <;> rfl
  | retireNode n =>
    simp only [kindRules, graphRules, List.cons_append, List.nil_append, firstBroken_cons,
      GraphStoreSpec.step, erase, seed, hne, c_nodeRetired, c_nodeKnown, nx]
    cases s.graph.nodeRetired n <;> cases s.graph.nodeKnown n <;> rfl
  | linkEdge e a b k =>
    simp only [kindRules, graphRules, endpointRules, List.cons_append, List.nil_append,
      firstBroken_cons, GraphStoreSpec.step, erase, active, user_ne, c_nodeRetired, c_nodeKnown,
      c_edgeRetired, c_differ s h, nx]
    cases kindRetired s.kinds k <;> cases kindKnown s.kinds k <;>
      cases s.graph.edgeRetired e <;> cases s.graph.nodeKnown a <;> cases s.graph.nodeKnown b <;>
      cases s.graph.nodeRetired a <;> cases s.graph.nodeRetired b <;>
      cases s.graph.endpointsDiffer e a b <;> rfl
  | retireEdge e a b =>
    simp only [kindRules, graphRules, endpointRules, List.cons_append, List.nil_append,
      firstBroken_cons, GraphStoreSpec.step, erase, seed, hne, c_nodeRetired, c_nodeKnown,
      c_edgeRetired, c_edgeKnown, c_differ s h, nx]
    cases s.graph.edgeRetired e <;> cases s.graph.nodeKnown a <;> cases s.graph.nodeKnown b <;>
      cases s.graph.nodeRetired a <;> cases s.graph.nodeRetired b <;>
      cases s.graph.endpointsDiffer e a b <;> cases s.graph.edgeKnown e <;> rfl
  | acquireClaim n h' x c =>
    simp only [kindRules, graphRules, List.nil_append, firstBroken_cons, GraphStoreSpec.step, erase,
      c_nodeRetired, c_nodeKnown, c_claimKnown, nx]
    cases hn : s.graph.nodeRetired n
    · simp only [c_held s n ts clock hn]
      by_cases hx : x ≤ ts <;> simp only [hx, decide_true, decide_false] <;>
        cases s.graph.nodeKnown n <;> cases s.graph.claimKnown c <;>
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
  | transferClaim o h' x c =>
    simp only [kindRules, graphRules, List.nil_append, GraphStoreSpec.step, erase, c_lease,
      c_claimRetired, nx]
    cases hl : s.graph.leaseOf o with
    | none => rfl
    | some old =>
      have e1 : (coreClaim old).nodeId = old.node := rfl
      have e2 : (coreClaim old).expiresAt = old.expiresAt := rfl
      have fresh : (c == o) = true → s.graph.claimKnown c = true := by
        intro hc
        have hc := eq_of_beq hc
        subst hc
        exact (by rw [← claimKnown_lease s h c, hl]; rfl)
      simp only [firstBroken_cons, Option.map_some, c_nodeRetired, c_claimKnown, e1, e2]
      by_cases hx : x ≤ ts <;> by_cases ho : old.expiresAt ≤ ts <;>
        simp only [hx, ho, decide_true, decide_false] <;>
        cases s.graph.claimRetired o <;> cases s.graph.nodeRetired old.node <;>
        cases hk : s.graph.claimKnown c <;> cases hc : (c == o) <;>
        first
          | rfl
          | (have e := leaseOf_claim s o old hl
             subst e
             simp only [apply, applyGraph, hl]; rfl)
          | (have e := fresh (by assumption); rw [hk] at e; cases e)

theorem reachable_core (s : State UserKind) (h : Reachable s) :
    GraphStoreSpec.Reachable (core s) := by
  induction h with
  | genesis t0 => exact .init t0
  | step s s' ts op before accepted ih =>
    have hv := ((step_ok_iff _ _ _ _).mp accepted).1
    have := step_matches_core s (reachable_inv s before) ts op hv.fits hv.idFree hv.clock
    rw [accepted] at this
    cases hc : GraphStoreSpec.step (core s) ts (erase op) with
    | error e => rw [hc] at this; cases this
    | ok p =>
      rw [hc] at this
      simp only [coreResult, liftCore, Except.ok.injEq] at this
      subst this
      exact .step _ _ ts _ _ ih hc

end RevisedAlgebra
