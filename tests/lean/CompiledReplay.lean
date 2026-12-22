import GraphBridge

set_option maxRecDepth 100000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

namespace CompiledReplay

open GraphStoreSpec
open GraphBridge
open EventLogSpec

structure TimedWrite where
  timestamp : Timestamp
  op : WriteOp
  deriving DecidableEq, Repr

structure Rejection where
  index : Nat
  error : StoreError
  deriving DecidableEq, Repr

inductive LogSkip where
  | undecodable
  | rejected (error : StoreError)
  deriving DecidableEq, Repr

structure LogRejection where
  index : Nat
  reason : LogSkip
  deriving DecidableEq, Repr

def skipStep (s : GraphState) (now : Timestamp) (op : WriteOp) :
    GraphState × Option StoreError :=
  match step s now op with
  | .ok (_, s') => (s', none)
  | .error err => (s, some err)

def pushRejection (i : Nat) (err : Option StoreError) (rs : List Rejection) : List Rejection :=
  match err with
  | none => rs
  | some e => { index := i, error := e } :: rs

def replaySkippingFrom (i : Nat) : List TimedWrite → GraphState → GraphState × List Rejection
  | [], s => (s, [])
  | e :: rest, s =>
    let (s', err) := skipStep s e.timestamp e.op
    let (s'', rs) := replaySkippingFrom (i + 1) rest s'
    (s'', pushRejection i err rs)

def replaySkipping (es : List TimedWrite) (s : GraphState) : GraphState × List Rejection :=
  replaySkippingFrom 0 es s

def specializedAcquire (s : GraphState) (now : Timestamp)
    (nid : NodeId) (holder : String) (exp : Timestamp) (cid : ClaimId) :
    Except StoreError GraphState :=
  let ev := nextEvent s now
  if !s.nodeExists nid then
    .error (.notFound "NOT_FOUND: claim target node does not exist")
  else if s.nodeRetired nid then
    .error (.invariantViolation "INVARIANT: cannot claim retired node")
  else if s.claimExists cid then
    .error (.invariantViolation "INVARIANT: claim_id must be fresh")
  else if exp ≤ ev.recordedAt then
    .error (.invariantViolation "INVARIANT: expires_at must be > recorded_at")
  else if s.nodeHasActiveClaim nid ev.recordedAt then
    .error (.claimConflict "CONFLICT: node already holds an active lease")
  else
    let row : ClaimRow :=
      { eventId := ev.eventId, claimId := cid, nodeId := nid,
        holder := holder, kind := kLease, expiresAt := exp }
    .ok { s with events := ev :: s.events, claims := row :: s.claims }

def specializedRecord (s : GraphState) (now : Timestamp)
    (nid : NodeId) (k : Kind) (val : Option String) : Except StoreError GraphState :=
  let ev := nextEvent s now
  if !s.kindActive k then
    .error (.invariantViolation "INVARIANT: kind unknown or retired")
  else if k == kLease then
    .error (.invariantViolation "INVARIANT: flygraph:lease cannot label a node or an edge")
  else if s.nodeRetired nid then
    .error (.invariantViolation "INVARIANT: node is permanently retired")
  else if k == kRetired && !s.nodeExists nid then
    .error (.notFound "NOT_FOUND: cannot retire unknown node")
  else if k == kRetired && val.isSome then
    .error (.invariantViolation "INVARIANT: node retirement value must be None")
  else
    let row : NodeRow := { eventId := ev.eventId, nodeId := nid, kind := k, value := val }
    .ok { s with events := ev :: s.events, nodes := row :: s.nodes }

def specializedRetire (s : GraphState) (now : Timestamp) (cid : ClaimId) :
    Except StoreError GraphState :=
  let ev := nextEvent s now
  match s.claimLease cid with
  | none =>
    .error (.notFound "NOT_FOUND: unknown claim_id")
  | some old =>
    if s.claimRetired cid then
      .error (.invariantViolation "INVARIANT: claim already retired")
    else
      let row : ClaimRow :=
        { eventId := ev.eventId, claimId := cid, nodeId := old.nodeId,
          holder := old.holder, kind := kRetired, expiresAt := old.expiresAt }
      .ok { s with events := ev :: s.events, claims := row :: s.claims }

def skipExcept (s : GraphState) : Except StoreError GraphState → GraphState × Option StoreError
  | .ok s' => (s', none)
  | .error err => (s, some err)

def compiledWindowA (s : GraphState) (t1 t2 t3 : Timestamp)
    (n h : String) (x : Timestamp) (c k : String) (v : Option String) :
    GraphState × List Rejection :=
  let (s1, e1) := skipExcept s (specializedAcquire s t1 n h x c)
  let (s2, e2) := skipExcept s1 (specializedRecord s1 t2 n k v)
  let (s3, e3) := skipExcept s2 (specializedRetire s2 t3 c)
  (s3, pushRejection 0 e1 (pushRejection 1 e2 (pushRejection 2 e3 [])))

def recordAfterAcquire (s : GraphState) (now : Timestamp)
    (nid : NodeId) (k : Kind) (val : Option String) : Except StoreError GraphState :=
  let ev := nextEvent s now
  if !s.kindActive k then
    .error (.invariantViolation "INVARIANT: kind unknown or retired")
  else if k == kLease then
    .error (.invariantViolation "INVARIANT: flygraph:lease cannot label a node or an edge")
  else if k == kRetired && val.isSome then
    .error (.invariantViolation "INVARIANT: node retirement value must be None")
  else
    let row : NodeRow := { eventId := ev.eventId, nodeId := nid, kind := k, value := val }
    .ok { s with events := ev :: s.events, nodes := row :: s.nodes }

def retireAfterAcquire (s : GraphState) (now : Timestamp) (cid : ClaimId)
    (nid : NodeId) (holder : String) (exp : Timestamp) : GraphState :=
  let ev := nextEvent s now
  let row : ClaimRow :=
    { eventId := ev.eventId, claimId := cid, nodeId := nid,
      holder := holder, kind := kRetired, expiresAt := exp }
  { s with events := ev :: s.events, claims := row :: s.claims }

def compiledWindowB (s : GraphState) (t1 t2 t3 : Timestamp)
    (n h : String) (x : Timestamp) (c k : String) (v : Option String) :
    GraphState × List Rejection :=
  match specializedAcquire s t1 n h x c with
  | .error err =>
    let (s2, e2) := skipExcept s (specializedRecord s t2 n k v)
    let (s3, e3) := skipExcept s2 (specializedRetire s2 t3 c)
    (s3, pushRejection 0 (some err) (pushRejection 1 e2 (pushRejection 2 e3 [])))
  | .ok s1 =>
    match recordAfterAcquire s1 t2 n k v with
    | .error err =>
      (retireAfterAcquire s1 t3 c n h x, [{ index := 1, error := err }])
    | .ok s2 =>
      (retireAfterAcquire s2 t3 c n h x, [])

def windowOps (t1 t2 t3 : Timestamp) (n h : String) (x : Timestamp) (c k : String)
    (v : Option String) : List TimedWrite :=
  [ { timestamp := t1, op := .acquireClaim n h x c }
  , { timestamp := t2, op := .recordNode n k v }
  , { timestamp := t3, op := .retireClaim c } ]

def isWindow (e1 e2 e3 : TimedWrite) : Bool :=
  match e1.op, e2.op, e3.op with
  | .acquireClaim n _ _ c, .recordNode n2 _ _, .retireClaim c2 =>
    n == n2 && c == c2
  | _, _, _ => false

def shiftRejections (d : Nat) (rs : List Rejection) : List Rejection :=
  rs.map fun r => { r with index := r.index + d }

def compiledWindowBOf (s : GraphState) (e1 e2 e3 : TimedWrite) :
    GraphState × List Rejection :=
  match e1.op, e2.op, e3.op with
  | .acquireClaim n h x c, .recordNode _ k v, .retireClaim _ =>
    compiledWindowB s e1.timestamp e2.timestamp e3.timestamp n h x c k v
  | _, _, _ =>
    replaySkipping [e1, e2, e3] s

def mixedReplayFrom (i : Nat) (s : GraphState) (es : List TimedWrite) : GraphState × List Rejection :=
  match es with
  | [] => (s, [])
  | e1 :: e2 :: e3 :: rest' =>
    if isWindow e1 e2 e3 then
      let (s', rs) := compiledWindowBOf s e1 e2 e3
      let (s'', rs') := mixedReplayFrom (i + 3) s' rest'
      (s'', shiftRejections i rs ++ rs')
    else
      let (s', err) := skipStep s e1.timestamp e1.op
      let (s'', rs) := mixedReplayFrom (i + 1) s' (e2 :: e3 :: rest')
      (s'', pushRejection i err rs)
  | e1 :: rest =>
    let (s', err) := skipStep s e1.timestamp e1.op
    let (s'', rs) := mixedReplayFrom (i + 1) s' rest
    (s'', pushRejection i err rs)
termination_by es.length

def mixedReplay (es : List TimedWrite) (s : GraphState) : GraphState × List Rejection :=
  mixedReplayFrom 0 s es

def timedWriteOf (e : Event) : Option TimedWrite :=
  match decodeGraphOp e.payload with
  | none => none
  | some op => some { timestamp := e.timestamp.toInt, op }

def skipLog (s : GraphState) (e : Event) : GraphState × Option LogSkip :=
  match decodeGraphOp e.payload with
  | none => (s, some .undecodable)
  | some op =>
    match step s e.timestamp.toInt op with
    | .ok (_, s') => (s', none)
    | .error err => (s, some (.rejected err))

def pushLogRejection (i : Nat) (err : Option LogSkip) (rs : List LogRejection) : List LogRejection :=
  match err with
  | none => rs
  | some r => { index := i, reason := r } :: rs

def replaySkippingLogFrom (i : Nat) : List Event → GraphState → GraphState × List LogRejection
  | [], s => (s, [])
  | e :: rest, s =>
    let (s', err) := skipLog s e
    let (s'', rs) := replaySkippingLogFrom (i + 1) rest s'
    (s'', pushLogRejection i err rs)

def replaySkippingLog (es : List Event) (s : GraphState) : GraphState × List LogRejection :=
  replaySkippingLogFrom 0 es s

def isPayloadWindow (e1 e2 e3 : Event) : Bool :=
  match timedWriteOf e1, timedWriteOf e2, timedWriteOf e3 with
  | some t1, some t2, some t3 => isWindow t1 t2 t3
  | _, _, _ => false

def mixedReplayLogFrom (i : Nat) (s : GraphState) (es : List Event) : GraphState × List LogRejection :=
  match es with
  | [] => (s, [])
  | e1 :: e2 :: e3 :: rest' =>
    if isPayloadWindow e1 e2 e3 then
      match timedWriteOf e1, timedWriteOf e2, timedWriteOf e3 with
      | some t1, some t2, some t3 =>
        let (s', rs) := compiledWindowBOf s t1 t2 t3
        let (s'', rs') := mixedReplayLogFrom (i + 3) s' rest'
        (s'', rs.map (fun r => { index := r.index + i, reason := .rejected r.error }) ++ rs')
      | _, _, _ =>
        let (s', err) := skipLog s e1
        let (s'', rs) := mixedReplayLogFrom (i + 1) s' (e2 :: e3 :: rest')
        (s'', pushLogRejection i err rs)
    else
      let (s', err) := skipLog s e1
      let (s'', rs) := mixedReplayLogFrom (i + 1) s' (e2 :: e3 :: rest')
      (s'', pushLogRejection i err rs)
  | e1 :: rest =>
    let (s', err) := skipLog s e1
    let (s'', rs) := mixedReplayLogFrom (i + 1) s' rest
    (s'', pushLogRejection i err rs)
termination_by es.length

def mixedReplayLog (es : List Event) (s : GraphState) : GraphState × List LogRejection :=
  mixedReplayLogFrom 0 s es

theorem specializedAcquire_eq_step (s : GraphState) (now : Timestamp)
    (nid : NodeId) (holder : String) (exp : Timestamp) (cid : ClaimId) :
    specializedAcquire s now nid holder exp cid =
      match step s now (.acquireClaim nid holder exp cid) with
      | .ok (_, s') => .ok s'
      | .error err => .error err := by
  unfold specializedAcquire step
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem specializedRecord_eq_step (s : GraphState) (now : Timestamp)
    (nid : NodeId) (k : Kind) (val : Option String) :
    specializedRecord s now nid k val =
      match step s now (.recordNode nid k val) with
      | .ok (_, s') => .ok s'
      | .error err => .error err := by
  unfold specializedRecord step
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem specializedRetire_eq_step (s : GraphState) (now : Timestamp) (cid : ClaimId) :
    specializedRetire s now cid =
      match step s now (.retireClaim cid) with
      | .ok (_, s') => .ok s'
      | .error err => .error err := by
  unfold specializedRetire step
  cases h : s.claimLease cid with
  | none =>
    simp [h]
  | some old =>
    cases hr : s.claimRetired cid with
    | false =>
      simp [h, hr]
    | true =>
      simp [h, hr]

theorem skipExcept_specializedAcquire (s : GraphState) (now : Timestamp)
    (nid : NodeId) (holder : String) (exp : Timestamp) (cid : ClaimId) :
    skipExcept s (specializedAcquire s now nid holder exp cid) =
      skipStep s now (.acquireClaim nid holder exp cid) := by
  simp [skipExcept, skipStep, specializedAcquire_eq_step]
  cases step s now (.acquireClaim nid holder exp cid) <;> rfl

theorem skipExcept_specializedRecord (s : GraphState) (now : Timestamp)
    (nid : NodeId) (k : Kind) (val : Option String) :
    skipExcept s (specializedRecord s now nid k val) =
      skipStep s now (.recordNode nid k val) := by
  simp [skipExcept, skipStep, specializedRecord_eq_step]
  cases step s now (.recordNode nid k val) <;> rfl

theorem skipExcept_specializedRetire (s : GraphState) (now : Timestamp) (cid : ClaimId) :
    skipExcept s (specializedRetire s now cid) =
      skipStep s now (.retireClaim cid) := by
  simp [skipExcept, skipStep, specializedRetire_eq_step]
  cases step s now (.retireClaim cid) <;> rfl

theorem replaySkippingFrom_three (i : Nat) (s : GraphState) (e1 e2 e3 : TimedWrite) :
    replaySkippingFrom i [e1, e2, e3] s =
      let (s1, err1) := skipStep s e1.timestamp e1.op
      let (s2, err2) := skipStep s1 e2.timestamp e2.op
      let (s3, err3) := skipStep s2 e3.timestamp e3.op
      (s3, pushRejection i err1 (pushRejection (i + 1) err2 (pushRejection (i + 2) err3 []))) := by
  simp [replaySkippingFrom]

theorem compiled_window_a_eq_replaySkipping (s : GraphState) (t1 t2 t3 : Timestamp)
    (n h : String) (x : Timestamp) (c k : String) (v : Option String) :
    compiledWindowA s t1 t2 t3 n h x c k v =
      replaySkipping (windowOps t1 t2 t3 n h x c k v) s := by
  simp [compiledWindowA, replaySkipping, windowOps, replaySkippingFrom_three,
    skipExcept_specializedAcquire, skipExcept_specializedRecord, skipExcept_specializedRetire]

theorem claimRetired_of_not_exists (s : GraphState) (cid : ClaimId)
    (h : s.claimExists cid = false) : s.claimRetired cid = false := by
  simp only [GraphState.claimExists, GraphState.claimRetired, List.any_eq_false, Bool.and_eq_true,
    beq_iff_eq] at *
  intro c hc ⟨hid, _⟩
  exact h c hc hid

theorem acquire_ok_state (s s' : GraphState) (now : Timestamp) (nid : NodeId)
    (holder : String) (exp : Timestamp) (cid : ClaimId) (eid : EventId)
    (h : step s now (.acquireClaim nid holder exp cid) = .ok (eid, s')) :
    s.nodeExists nid = true ∧
      s.nodeRetired nid = false ∧
        s.claimExists cid = false ∧
          eid = s.lastEventId + 1 ∧
            s' = { s with
              events := nextEvent s now :: s.events
              claims :=
                { eventId := eid, claimId := cid, nodeId := nid, holder := holder,
                  kind := kLease, expiresAt := exp } :: s.claims } := by
  unfold step at h
  dsimp only at h
  split at h
  · contradiction
  next hex =>
    split at h
    · contradiction
    next hret =>
      split at h
      · contradiction
      next hfresh =>
        split at h
        · contradiction
        split at h
        · contradiction
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨?_, ?_, ?_, rfl, rfl⟩
        · simpa using hex
        · simpa using hret
        · simpa using hfresh

theorem acquire_ok_nodes_unchanged (s s' : GraphState) (now : Timestamp) (nid : NodeId)
    (holder : String) (exp : Timestamp) (cid : ClaimId) (eid : EventId)
    (h : step s now (.acquireClaim nid holder exp cid) = .ok (eid, s')) :
    s'.nodes = s.nodes := by
  have hs := (acquire_ok_state s s' now nid holder exp cid eid h).2.2.2.2
  simp [hs]

theorem record_node_retired_settled_after_acquire (s s1 : GraphState) (now : Timestamp)
    (nid : NodeId) (holder : String) (exp : Timestamp) (cid : ClaimId) (eid : EventId)
    (h : step s now (.acquireClaim nid holder exp cid) = .ok (eid, s1)) :
    s1.nodeRetired nid = false := by
  have hret := (acquire_ok_state s s1 now nid holder exp cid eid h).2.1
  have hn := acquire_ok_nodes_unchanged s s1 now nid holder exp cid eid h
  simpa [GraphState.nodeRetired, hn] using hret

theorem record_unknown_node_settled_after_acquire (s s1 : GraphState) (now : Timestamp)
    (nid : NodeId) (holder : String) (exp : Timestamp) (cid : ClaimId) (eid : EventId)
    (h : step s now (.acquireClaim nid holder exp cid) = .ok (eid, s1)) :
    s1.nodeExists nid = true := by
  have hex := (acquire_ok_state s s1 now nid holder exp cid eid h).1
  have hn := acquire_ok_nodes_unchanged s s1 now nid holder exp cid eid h
  simpa [GraphState.nodeExists, hn] using hex

theorem acquire_ok_claimLease (s s1 : GraphState) (now : Timestamp) (nid : NodeId)
    (holder : String) (exp : Timestamp) (cid : ClaimId) (eid : EventId)
    (h : step s now (.acquireClaim nid holder exp cid) = .ok (eid, s1)) :
    s1.claimLease cid =
      some { eventId := eid, claimId := cid, nodeId := nid, holder := holder,
             kind := kLease, expiresAt := exp } := by
  have hs := (acquire_ok_state s s1 now nid holder exp cid eid h).2.2.2.2
  simp [hs, GraphState.claimLease, kLease]

theorem acquire_ok_claim_not_retired (s s1 : GraphState) (now : Timestamp) (nid : NodeId)
    (holder : String) (exp : Timestamp) (cid : ClaimId) (eid : EventId)
    (h : step s now (.acquireClaim nid holder exp cid) = .ok (eid, s1)) :
    s1.claimRetired cid = false := by
  have hf := (acquire_ok_state s s1 now nid holder exp cid eid h).2.2.1
  have hs := (acquire_ok_state s s1 now nid holder exp cid eid h).2.2.2.2
  have hold : s.claimRetired cid = false := claimRetired_of_not_exists s cid hf
  rw [hs]
  simp only [GraphState.claimRetired, List.any_cons, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
  refine ⟨?_, hold⟩
  simp [kLease, kRetired]

theorem skip_record_claims (s : GraphState) (now : Timestamp) (nid : NodeId)
    (k : Kind) (val : Option String) :
    (skipStep s now (.recordNode nid k val)).1.claims = s.claims := by
  unfold skipStep
  cases hs : step s now (.recordNode nid k val) with
  | error err =>
    simp
  | ok p =>
    rcases p with ⟨eid, s'⟩
    simp
    exact (recordNode_untouched s s' now nid k val eid hs).2.2

theorem claims_eq_claimLease (s s' : GraphState) (hc : s'.claims = s.claims) (cid : ClaimId) :
    s'.claimLease cid = s.claimLease cid := by
  simp [GraphState.claimLease, hc]

theorem claims_eq_claimRetired (s s' : GraphState) (hc : s'.claims = s.claims) (cid : ClaimId) :
    s'.claimRetired cid = s.claimRetired cid := by
  simp [GraphState.claimRetired, hc]

theorem retire_unknown_claim_settled_after_acquire (s s1 s2 : GraphState) (t1 t2 : Timestamp)
    (nid : NodeId) (holder : String) (exp : Timestamp) (cid : ClaimId) (k : Kind)
    (val : Option String) (eid : EventId)
    (h : step s t1 (.acquireClaim nid holder exp cid) = .ok (eid, s1))
    (hs2 : s2 = (skipStep s1 t2 (.recordNode nid k val)).1) :
    ∃ old, s2.claimLease cid = some old := by
  have hlease := acquire_ok_claimLease s s1 t1 nid holder exp cid eid h
  have hc : s2.claims = s1.claims := by
    subst hs2
    exact skip_record_claims s1 t2 nid k val
  refine ⟨{ eventId := eid, claimId := cid, nodeId := nid, holder := holder,
            kind := kLease, expiresAt := exp }, ?_⟩
  rw [claims_eq_claimLease s1 s2 hc, hlease]

theorem retire_live_after_acquire (s s1 s2 : GraphState)
    (t1 t2 : Timestamp) (nid : NodeId) (holder : String) (exp : Timestamp) (cid : ClaimId)
    (k : Kind) (val : Option String) (eid : EventId)
    (h : step s t1 (.acquireClaim nid holder exp cid) = .ok (eid, s1))
    (hs2 : s2 = (skipStep s1 t2 (.recordNode nid k val)).1) :
    s2.claimRetired cid = false := by
  have hret := acquire_ok_claim_not_retired s s1 t1 nid holder exp cid eid h
  have hc : s2.claims = s1.claims := by
    subst hs2
    exact skip_record_claims s1 t2 nid k val
  rw [claims_eq_claimRetired s1 s2 hc, hret]

theorem recordAfterAcquire_eq_specializedRecord (s : GraphState) (now : Timestamp)
    (nid : NodeId) (k : Kind) (val : Option String)
    (hret : s.nodeRetired nid = false) (hex : s.nodeExists nid = true) :
    recordAfterAcquire s now nid k val = specializedRecord s now nid k val := by
  unfold recordAfterAcquire specializedRecord
  simp [hret, hex]

theorem retireAfterAcquire_eq_skip (s : GraphState) (now : Timestamp) (cid : ClaimId)
    (nid : NodeId) (holder : String) (exp : Timestamp)
    (hlease : ∃ old, s.claimLease cid = some old ∧ old.nodeId = nid ∧ old.holder = holder ∧
      old.expiresAt = exp)
    (hret : s.claimRetired cid = false) :
    retireAfterAcquire s now cid nid holder exp = (skipStep s now (.retireClaim cid)).1 ∧
      (skipStep s now (.retireClaim cid)).2 = none := by
  rcases hlease with ⟨old, hold, hnid, hholder, hexp⟩
  have hok : specializedRetire s now cid =
      .ok (retireAfterAcquire s now cid nid holder exp) := by
    unfold specializedRetire retireAfterAcquire
    simp [hold, hret, hnid, hholder, hexp]
  have hstep := specializedRetire_eq_step s now cid
  rw [hok] at hstep
  cases hs : step s now (.retireClaim cid) with
  | error err =>
    simp [hs] at hstep
  | ok p =>
    rcases p with ⟨eid, s'⟩
    simp [hs] at hstep
    simp [skipStep, hs, hstep]

theorem skipExcept_recordAfterAcquire (s : GraphState) (now : Timestamp)
    (nid : NodeId) (k : Kind) (val : Option String)
    (hret : s.nodeRetired nid = false) (hex : s.nodeExists nid = true) :
    skipExcept s (recordAfterAcquire s now nid k val) =
      skipStep s now (.recordNode nid k val) := by
  rw [recordAfterAcquire_eq_specializedRecord s now nid k val hret hex]
  exact skipExcept_specializedRecord s now nid k val

theorem compiled_window_b_eq_replaySkipping (s : GraphState) (t1 t2 t3 : Timestamp)
    (n h : String) (x : Timestamp) (c k : String) (v : Option String) :
    compiledWindowB s t1 t2 t3 n h x c k v =
      replaySkipping (windowOps t1 t2 t3 n h x c k v) s := by
  have ha := compiled_window_a_eq_replaySkipping s t1 t2 t3 n h x c k v
  cases hacq : specializedAcquire s t1 n h x c with
  | error err =>
    simp [compiledWindowA, compiledWindowB, hacq] at ha ⊢
    exact ha
  | ok s1 =>
    have hstep : step s t1 (.acquireClaim n h x c) = .ok (s.lastEventId + 1, s1) := by
      have heq := specializedAcquire_eq_step s t1 n h x c
      simp [hacq] at heq
      cases hs : step s t1 (.acquireClaim n h x c) with
      | error err =>
        simp [hs] at heq
      | ok p =>
        rcases p with ⟨eid, s'⟩
        simp [hs] at heq
        have hid := (acquire_ok_state s s' t1 n h x c eid (by simp [hs])).2.2.2.1
        simp [heq, hid]
    have hret := record_node_retired_settled_after_acquire s s1 t1 n h x c _ hstep
    have hex := record_unknown_node_settled_after_acquire s s1 t1 n h x c _ hstep
    have hrec := skipExcept_recordAfterAcquire s1 t2 n k v hret hex
    cases hrb : recordAfterAcquire s1 t2 n k v with
    | error err =>
      have hskip2 : skipExcept s1 (specializedRecord s1 t2 n k v) = (s1, some err) := by
        rw [← recordAfterAcquire_eq_specializedRecord s1 t2 n k v hret hex, hrb]
        rfl
      have hs2 : s1 = (skipStep s1 t2 (.recordNode n k v)).1 := by
        have := hrec
        rw [hrb] at this
        simp [skipExcept] at this
        exact congrArg Prod.fst this
      have hlease0 := acquire_ok_claimLease s s1 t1 n h x c (s.lastEventId + 1) hstep
      have hlease :
          ∃ old, s1.claimLease c = some old ∧ old.nodeId = n ∧ old.holder = h ∧ old.expiresAt = x :=
        ⟨_, hlease0, rfl, rfl, rfl⟩
      have hnot :=
        retire_live_after_acquire s s1 s1 t1 t2 n h x c k v _ hstep hs2
      have hreti := retireAfterAcquire_eq_skip s1 t3 c n h x hlease hnot
      have hskipR : skipExcept s1 (specializedRetire s1 t3 c) =
          (retireAfterAcquire s1 t3 c n h x, none) := by
        have hs := skipExcept_specializedRetire s1 t3 c
        have hpair : skipStep s1 t3 (.retireClaim c) = (retireAfterAcquire s1 t3 c n h x, none) := by
          cases hp : skipStep s1 t3 (.retireClaim c) with
          | mk st er =>
            simp [hp] at hreti
            simp [hreti.1, hreti.2]
        simp [hs, hpair]
      have hsr : specializedRecord s1 t2 n k v = .error err := by
        rw [← recordAfterAcquire_eq_specializedRecord s1 t2 n k v hret hex, hrb]
      have hsret : specializedRetire s1 t3 c = .ok (retireAfterAcquire s1 t3 c n h x) := by
        have := hskipR
        simp [skipExcept] at this
        cases hs : specializedRetire s1 t3 c with
        | error e =>
          simp [hs] at this
        | ok s' =>
          simp [hs] at this
          simp [this]
      simp [compiledWindowB, hacq, hrb]
      simp [compiledWindowA, hacq, skipExcept, hsr, hsret, pushRejection] at ha
      exact ha
    | ok s2 =>
      have hskip2 : skipExcept s1 (specializedRecord s1 t2 n k v) = (s2, none) := by
        rw [← recordAfterAcquire_eq_specializedRecord s1 t2 n k v hret hex, hrb]
        rfl
      have hs2 : s2 = (skipStep s1 t2 (.recordNode n k v)).1 := by
        have := hrec
        rw [hrb] at this
        simp [skipExcept] at this
        exact congrArg Prod.fst this
      have hlease0 := acquire_ok_claimLease s s1 t1 n h x c (s.lastEventId + 1) hstep
      have hc : s2.claims = s1.claims := by
        have := skip_record_claims s1 t2 n k v
        simpa [hs2] using this
      have hlease :
          ∃ old, s2.claimLease c = some old ∧ old.nodeId = n ∧ old.holder = h ∧ old.expiresAt = x := by
        refine ⟨{ eventId := s.lastEventId + 1, claimId := c, nodeId := n, holder := h,
                  kind := kLease, expiresAt := x }, ?_, rfl, rfl, rfl⟩
        rw [claims_eq_claimLease s1 s2 hc, hlease0]
      have hnot :=
        retire_live_after_acquire s s1 s2 t1 t2 n h x c k v _ hstep hs2
      have hreti := retireAfterAcquire_eq_skip s2 t3 c n h x hlease hnot
      have hskipR : skipExcept s2 (specializedRetire s2 t3 c) =
          (retireAfterAcquire s2 t3 c n h x, none) := by
        have hs := skipExcept_specializedRetire s2 t3 c
        have hpair : skipStep s2 t3 (.retireClaim c) = (retireAfterAcquire s2 t3 c n h x, none) := by
          cases hp : skipStep s2 t3 (.retireClaim c) with
          | mk st er =>
            simp [hp] at hreti
            simp [hreti.1, hreti.2]
        simp [hs, hpair]
      have hsr : specializedRecord s1 t2 n k v = .ok s2 := by
        rw [← recordAfterAcquire_eq_specializedRecord s1 t2 n k v hret hex, hrb]
      have hsret : specializedRetire s2 t3 c = .ok (retireAfterAcquire s2 t3 c n h x) := by
        have := hskipR
        simp [skipExcept] at this
        cases hs : specializedRetire s2 t3 c with
        | error e =>
          simp [hs] at this
        | ok s' =>
          simp [hs] at this
          simp [this]
      simp [compiledWindowB, hacq, hrb]
      simp [compiledWindowA, hacq, skipExcept, hsr, hsret, pushRejection] at ha
      exact ha

theorem compiledWindowBOf_window (s : GraphState) (e1 e2 e3 : TimedWrite)
    (hw : isWindow e1 e2 e3 = true) :
    compiledWindowBOf s e1 e2 e3 = replaySkipping [e1, e2, e3] s := by
  rcases e1 with ⟨t1, op1⟩
  rcases e2 with ⟨t2, op2⟩
  rcases e3 with ⟨t3, op3⟩
  cases op1 with
  | acquireClaim n h x c =>
    cases op2 with
    | recordNode n2 k v =>
      cases op3 with
      | retireClaim cid2 =>
        simp [isWindow] at hw
        have hn : n = n2 := hw.1
        have hc : c = cid2 := hw.2
        subst hn
        subst hc
        simp [compiledWindowBOf, windowOps]
        exact compiled_window_b_eq_replaySkipping s t1 t2 t3 n h x c k v
      | _ =>
        simp [isWindow] at hw
    | _ =>
      simp [isWindow] at hw
  | _ =>
    simp [isWindow] at hw

theorem replaySkippingFrom_shift (i d : Nat) (es : List TimedWrite) (s : GraphState) :
    replaySkippingFrom (i + d) es s =
      ((replaySkippingFrom i es s).1,
        shiftRejections d (replaySkippingFrom i es s).2) := by
  induction es generalizing i s with
  | nil =>
    simp [replaySkippingFrom, shiftRejections]
  | cons e rest ih =>
    have ih' := ih (i + 1) ((skipStep s e.timestamp e.op).1)
    have hidx : i + d + 1 = i + 1 + d := by
      omega
    simp [replaySkippingFrom, hidx, ih']
    cases (skipStep s e.timestamp e.op).2 with
    | none =>
      simp [pushRejection, shiftRejections]
    | some r =>
      simp [pushRejection, shiftRejections]

theorem replaySkippingFrom_append (i : Nat) (xs ys : List TimedWrite) (s : GraphState) :
    replaySkippingFrom i (xs ++ ys) s =
      ((replaySkippingFrom (i + xs.length) ys (replaySkippingFrom i xs s).1).1,
        (replaySkippingFrom i xs s).2 ++
          (replaySkippingFrom (i + xs.length) ys (replaySkippingFrom i xs s).1).2) := by
  induction xs generalizing i s with
  | nil =>
    simp [replaySkippingFrom]
  | cons e rest ih =>
    have hlen : (e :: rest).length = rest.length + 1 := rfl
    simp [replaySkippingFrom, ih, hlen]
    cases (skipStep s e.timestamp e.op).2 with
    | none =>
      simp [pushRejection, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    | some r =>
      simp [pushRejection, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem mixedReplayFrom_eq_replaySkippingFrom (i : Nat) (s : GraphState) (es : List TimedWrite) :
    mixedReplayFrom i s es = replaySkippingFrom i es s := by
  match es with
  | [] =>
    simp [mixedReplayFrom, replaySkippingFrom]
  | [e1] =>
    simp [mixedReplayFrom, replaySkippingFrom]
  | [e1, e2] =>
    simp [mixedReplayFrom, replaySkippingFrom]
    try rw [mixedReplayFrom_eq_replaySkippingFrom (i + 1) ((skipStep s e1.timestamp e1.op).1) [e2]]
  | e1 :: e2 :: e3 :: rest' =>
    by_cases hw : isWindow e1 e2 e3 = true
    · have hwin := compiledWindowBOf_window s e1 e2 e3 hw
      have happ := replaySkippingFrom_append i [e1, e2, e3] rest' s
      have hshiftW := replaySkippingFrom_shift 0 i [e1, e2, e3] s
      have hshiftR :=
        replaySkippingFrom_shift 0 (i + 3) rest' (replaySkipping [e1, e2, e3] s).1
      simp [mixedReplayFrom, hw, hwin]
      rw [mixedReplayFrom_eq_replaySkippingFrom (i + 3)
        ((replaySkipping [e1, e2, e3] s).1) rest']
      simp [replaySkipping] at hshiftW hshiftR happ
      simp [happ, hshiftW, hshiftR, replaySkipping]
    · have hw' : isWindow e1 e2 e3 = false := Bool.eq_false_iff.mpr hw
      simp [mixedReplayFrom, hw']
      rw [mixedReplayFrom_eq_replaySkippingFrom (i + 1)
        ((skipStep s e1.timestamp e1.op).1) (e2 :: e3 :: rest')]
      simp [replaySkippingFrom]
termination_by es.length

theorem mixed_replay_eq_replaySkipping (es : List TimedWrite) (s : GraphState) :
    mixedReplay es s = replaySkipping es s :=
  mixedReplayFrom_eq_replaySkippingFrom 0 s es

theorem skipLog_eq_applyPayload (s : GraphState) (e : Event) :
    (skipLog s e).1 = applyPayload s e := by
  unfold skipLog applyPayload
  cases decodeGraphOp e.payload with
  | none =>
    simp
  | some op =>
    cases hs : step s e.timestamp.toInt op with
    | error err =>
      simp [hs]
    | ok p =>
      simp [hs]

theorem replaySkippingLogFrom_state (i : Nat) (es : List Event) (s : GraphState) :
    (replaySkippingLogFrom i es s).1 = es.foldl applyPayload s := by
  induction es generalizing i s with
  | nil =>
    simp [replaySkippingLogFrom]
  | cons e rest ih =>
    simp [replaySkippingLogFrom, List.foldl, ih, skipLog_eq_applyPayload]

theorem replaySkippingLog_state (es : List Event) (s : GraphState) :
    (replaySkippingLog es s).1 = es.foldl applyPayload s :=
  replaySkippingLogFrom_state 0 es s

theorem skipLog_decoded (s : GraphState) (e : Event) (t : TimedWrite)
    (h : timedWriteOf e = some t) :
    skipLog s e =
      ((skipStep s t.timestamp t.op).1,
        (skipStep s t.timestamp t.op).2.map LogSkip.rejected) := by
  unfold timedWriteOf at h
  unfold skipLog skipStep
  cases hd : decodeGraphOp e.payload with
  | none =>
    simp [hd] at h
  | some op =>
    simp [hd] at h
    cases h
    cases hs : step s e.timestamp.toInt op with
    | error err =>
      simp [hs]
    | ok p =>
      rcases p with ⟨eid, s'⟩
      simp [hs]

def logRejectionsOf (i : Nat) (rs : List Rejection) : List LogRejection :=
  rs.map fun r => { index := r.index + i, reason := .rejected r.error }

theorem replaySkippingLogFrom_shift (i d : Nat) (es : List Event) (s : GraphState) :
    (replaySkippingLogFrom (i + d) es s).1 = (replaySkippingLogFrom i es s).1 ∧
      (replaySkippingLogFrom (i + d) es s).2 =
        (replaySkippingLogFrom i es s).2.map fun r => { r with index := r.index + d } := by
  induction es generalizing i s with
  | nil =>
    simp [replaySkippingLogFrom]
  | cons e rest ih =>
    have hidx : i + d + 1 = i + 1 + d := by
      omega
    have ih' := ih (i + 1) ((skipLog s e).1)
    simp [replaySkippingLogFrom, hidx, ih']
    cases (skipLog s e).2 with
    | none =>
      simp [pushLogRejection]
    | some r =>
      simp [pushLogRejection]

theorem replaySkippingLogFrom_append (i : Nat) (xs ys : List Event) (s : GraphState) :
    replaySkippingLogFrom i (xs ++ ys) s =
      ((replaySkippingLogFrom (i + xs.length) ys (replaySkippingLogFrom i xs s).1).1,
        (replaySkippingLogFrom i xs s).2 ++
          (replaySkippingLogFrom (i + xs.length) ys (replaySkippingLogFrom i xs s).1).2) := by
  induction xs generalizing i s with
  | nil =>
    simp [replaySkippingLogFrom]
  | cons e rest ih =>
    have hlen : (e :: rest).length = rest.length + 1 := rfl
    simp [replaySkippingLogFrom, ih, hlen]
    cases (skipLog s e).2 with
    | none =>
      simp [pushLogRejection, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    | some r =>
      simp [pushLogRejection, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem replaySkippingLogFrom_decoded_three (s : GraphState) (e1 e2 e3 : Event)
    (t1 t2 t3 : TimedWrite)
    (h1 : timedWriteOf e1 = some t1) (h2 : timedWriteOf e2 = some t2)
    (h3 : timedWriteOf e3 = some t3) :
    replaySkippingLogFrom 0 [e1, e2, e3] s =
      ((replaySkipping [t1, t2, t3] s).1,
        logRejectionsOf 0 (replaySkipping [t1, t2, t3] s).2) := by
  have hs1 := skipLog_decoded s e1 t1 h1
  simp [replaySkippingLogFrom, replaySkipping, replaySkippingFrom, hs1]
  cases hp1 : skipStep s t1.timestamp t1.op with
  | mk s1 err1 =>
    have hs2 := skipLog_decoded s1 e2 t2 h2
    simp [hs2]
    cases hp2 : skipStep s1 t2.timestamp t2.op with
    | mk s2 err2 =>
      have hs3 := skipLog_decoded s2 e3 t3 h3
      simp [hs3]
      cases hp3 : skipStep s2 t3.timestamp t3.op with
      | mk s3 err3 =>
        cases err1 <;> cases err2 <;> cases err3 <;>
          simp [pushRejection, pushLogRejection, logRejectionsOf]

theorem compiledWindowBOf_log_window (s : GraphState) (e1 e2 e3 : Event)
    (t1 t2 t3 : TimedWrite)
    (h1 : timedWriteOf e1 = some t1) (h2 : timedWriteOf e2 = some t2)
    (h3 : timedWriteOf e3 = some t3) (hw : isWindow t1 t2 t3 = true) :
    compiledWindowBOf s t1 t2 t3 =
      ((replaySkippingLogFrom 0 [e1, e2, e3] s).1,
        (replaySkipping [t1, t2, t3] s).2) := by
  have hwin := compiledWindowBOf_window s t1 t2 t3 hw
  have hlog := replaySkippingLogFrom_decoded_three s e1 e2 e3 t1 t2 t3 h1 h2 h3
  simp [hwin, hlog]

theorem mixedReplayLogFrom_eq_replaySkippingLogFrom (i : Nat) (s : GraphState) (es : List Event) :
    mixedReplayLogFrom i s es = replaySkippingLogFrom i es s := by
  match es with
  | [] =>
    simp [mixedReplayLogFrom, replaySkippingLogFrom]
  | [e1] =>
    simp [mixedReplayLogFrom, replaySkippingLogFrom]
  | [e1, e2] =>
    simp [mixedReplayLogFrom, replaySkippingLogFrom]
    try rw [mixedReplayLogFrom_eq_replaySkippingLogFrom (i + 1) ((skipLog s e1).1) [e2]]
  | e1 :: e2 :: e3 :: rest' =>
    by_cases hw : isPayloadWindow e1 e2 e3 = true
    · unfold isPayloadWindow at hw
      cases h1 : timedWriteOf e1 with
      | none =>
        simp [h1] at hw
      | some t1 =>
        cases h2 : timedWriteOf e2 with
        | none =>
          simp [h1, h2] at hw
        | some t2 =>
          cases h3 : timedWriteOf e3 with
          | none =>
            simp [h1, h2, h3] at hw
          | some t3 =>
            simp [h1, h2, h3] at hw
            have hwin := compiledWindowBOf_window s t1 t2 t3 hw
            have hlog := replaySkippingLogFrom_decoded_three s e1 e2 e3 t1 t2 t3 h1 h2 h3
            have happ := replaySkippingLogFrom_append i [e1, e2, e3] rest' s
            have hshiftL := replaySkippingLogFrom_shift 0 i [e1, e2, e3] s
            have hshiftR :=
              replaySkippingLogFrom_shift 0 (i + 3) rest'
                (replaySkippingLogFrom 0 [e1, e2, e3] s).1
            simp [mixedReplayLogFrom, isPayloadWindow, h1, h2, h3, hw]
            rw [mixedReplayLogFrom_eq_replaySkippingLogFrom (i + 3)
              ((compiledWindowBOf s t1 t2 t3).1) rest']
            have hstate : (compiledWindowBOf s t1 t2 t3).1 =
                (replaySkippingLogFrom 0 [e1, e2, e3] s).1 := by
              simp [hwin, hlog]
            have hrej : logRejectionsOf i (compiledWindowBOf s t1 t2 t3).2 =
                (replaySkippingLogFrom i [e1, e2, e3] s).2 := by
              have h0 : (replaySkippingLogFrom 0 [e1, e2, e3] s).2 =
                  logRejectionsOf 0 (compiledWindowBOf s t1 t2 t3).2 := by
                simp [hwin, hlog, logRejectionsOf]
              have hs := hshiftL.2
              rw [h0] at hs
              simp [logRejectionsOf, List.map_map] at hs ⊢
              exact hs.symm
            have hlist : [e1, e2, e3] ++ rest' = e1 :: e2 :: e3 :: rest' := rfl
            have hlen3 : ([e1, e2, e3] : List Event).length = 3 := rfl
            rw [← hlist, happ, hlen3]
            simp [hstate]
            rw [← hrej]
            simp [logRejectionsOf]
            have hst : (replaySkippingLogFrom i [e1, e2, e3] s).1 =
                (replaySkippingLogFrom 0 [e1, e2, e3] s).1 := by
              simpa using hshiftL.1
            rw [hst]
            exact ⟨rfl, rfl⟩
    · have hw' : isPayloadWindow e1 e2 e3 = false := Bool.eq_false_iff.mpr hw
      simp [mixedReplayLogFrom, hw']
      rw [mixedReplayLogFrom_eq_replaySkippingLogFrom (i + 1)
        ((skipLog s e1).1) (e2 :: e3 :: rest')]
      simp [replaySkippingLogFrom]
termination_by es.length

theorem mixed_replay_log_eq_replaySkippingLog (es : List Event) (s : GraphState) :
    mixedReplayLog es s = replaySkippingLog es s :=
  mixedReplayLogFrom_eq_replaySkippingLogFrom 0 s es

theorem mixed_replay_log_state_eq_foldl_applyPayload (es : List Event) (s : GraphState) :
    (mixedReplayLog es s).1 = es.foldl applyPayload s := by
  have h := mixed_replay_log_eq_replaySkippingLog es s
  simp [h, replaySkippingLog_state]

theorem undecodable_payload_skipped (s : GraphState) (e : Event) (rest : List Event)
    (h : decodeGraphOp e.payload = none) :
    (replaySkippingLog (e :: rest) s).1 = (replaySkippingLog rest s).1 := by
  have hshift := replaySkippingLogFrom_shift 0 1 rest s
  simp [replaySkippingLog, replaySkippingLogFrom, skipLog, h]
  exact hshift.1

theorem windowA_eq_B (s : GraphState) (t1 t2 t3 : Timestamp) (n h : String) (x : Timestamp)
    (c k : String) (v : Option String) :
    compiledWindowA s t1 t2 t3 n h x c k v = compiledWindowB s t1 t2 t3 n h x c k v := by
  rw [compiled_window_a_eq_replaySkipping, compiled_window_b_eq_replaySkipping]

theorem retire_row_carried (s s1 s2 : GraphState) (t1 t2 t3 : Timestamp) (n h : String)
    (x : Timestamp) (c k : String) (v : Option String)
    (h1 : specializedAcquire s t1 n h x c = .ok s1)
    (h2 : s2.claims = s1.claims) :
    retireAfterAcquire s2 t3 c n h x =
      { s2 with
        events := nextEvent s2 t3 :: s2.events
        claims :=
          { eventId := (nextEvent s2 t3).eventId, claimId := c, nodeId := n, holder := h,
            kind := kRetired, expiresAt := x } :: s2.claims } := by
  have _ := (s, s1, t1, t2, k, v)
  have _ := h1
  have _ := h2
  rfl

def catchUp : GraphState × Nat → List Event → GraphState × Nat
  | p, [] => p
  | (s, q), e :: es =>
    if e.seq.toNat > q then catchUp (applyPayload s e, e.seq.toNat) es else catchUp (s, q) es

def Inc : Nat → List Event → Prop
  | _, [] => True
  | q, e :: es => q < e.seq.toNat ∧ Inc e.seq.toNat es

def SeqsIncrease : List Event → Prop
  | [] => True
  | e :: es => (∀ e' ∈ es, e.seq.toNat < e'.seq.toNat) ∧ SeqsIncrease es

def eventsAfter (q : Nat) : List Event → List Event
  | [] => []
  | e :: es => if q < e.seq.toNat then e :: eventsAfter q es else eventsAfter q es

def lastApplied (q : Nat) : List Event → Nat
  | [] => q
  | e :: es => if q < e.seq.toNat then lastApplied e.seq.toNat es else lastApplied q es

theorem catchUp_mixed_inc (es : List Event) (s : GraphState) (q : Nat) (h : Inc q es) :
    (catchUp (s, q) es).1 = (mixedReplayLog es s).1 := by
  rw [mixed_replay_log_state_eq_foldl_applyPayload]
  induction es generalizing s q with
  | nil =>
    rfl
  | cons e es ih =>
    simp [catchUp, h.1, ih _ _ h.2]

theorem Inc_weaken (q r : Nat) (es : List Event) (hqr : q < r) (h : Inc r es) : Inc q es := by
  cases es with
  | nil =>
    trivial
  | cons e es =>
    exact ⟨Nat.lt_trans hqr h.1, h.2⟩

theorem eventsAfter_all_above (q : Nat) (es : List Event) (h : Inc q es) :
    eventsAfter q es = es := by
  induction es generalizing q with
  | nil =>
    rfl
  | cons e es ih =>
    have htail : eventsAfter q es = es := ih q (Inc_weaken q e.seq.toNat es h.1 h.2)
    simp [eventsAfter, h.1, htail]

theorem SeqsIncrease_tail (e : Event) (es : List Event) (h : SeqsIncrease (e :: es)) :
    SeqsIncrease es :=
  h.2

theorem SeqsIncrease_later (e : Event) (es : List Event) (h : SeqsIncrease (e :: es))
    (e' : Event) (he : e' ∈ es) : e.seq.toNat < e'.seq.toNat :=
  h.1 e' he

theorem eventsAfter_cons_le (q : Nat) (e : Event) (es : List Event)
    (hle : e.seq.toNat ≤ q) :
    eventsAfter q (e :: es) = eventsAfter q es := by
  simp [eventsAfter, Nat.not_lt.mpr hle]

theorem SeqsIncrease_inc (e : Event) (es : List Event) (h : SeqsIncrease (e :: es)) :
    Inc e.seq.toNat es := by
  induction es generalizing e with
  | nil =>
    trivial
  | cons e2 rest ih =>
    refine ⟨h.1 e2 (by simp), ?_⟩
    apply ih e2
    refine ⟨?_, h.2.2⟩
    intro e' he
    exact h.2.1 e' he

theorem eventsAfter_cons_gt (q : Nat) (e : Event) (es : List Event)
    (hgt : q < e.seq.toNat) (hinc : SeqsIncrease (e :: es)) :
    eventsAfter q (e :: es) = e :: es := by
  have htail := SeqsIncrease_inc e es hinc
  have hkeep := eventsAfter_all_above q es (Inc_weaken q e.seq.toNat es hgt htail)
  simp [eventsAfter, hgt, hkeep]

theorem catchUp_seq (es : List Event) (s : GraphState) (q : Nat) :
    (catchUp (s, q) es).2 = lastApplied q es := by
  induction es generalizing s q with
  | nil =>
    rfl
  | cons e es ih =>
    by_cases hgt : q < e.seq.toNat
    · simp [catchUp, lastApplied, hgt, ih]
    · simp [catchUp, lastApplied, hgt, ih]

theorem catchUp_state_foldl (es : List Event) (s : GraphState) (q : Nat)
    (hinc : SeqsIncrease es) :
    (catchUp (s, q) es).1 = (eventsAfter q es).foldl applyPayload s := by
  induction es generalizing s q with
  | nil =>
    rfl
  | cons e es ih =>
    by_cases hgt : q < e.seq.toNat
    · have hkeep := eventsAfter_cons_gt q e es hgt hinc
      have htail : SeqsIncrease es := hinc.2
      have hrest := eventsAfter_all_above e.seq.toNat es (SeqsIncrease_inc e es hinc)
      simp [catchUp, hgt, hkeep, ih _ _ htail, hrest]
    · have hle : e.seq.toNat ≤ q := Nat.le_of_not_gt hgt
      have hdrop := eventsAfter_cons_le q e es hle
      simp [catchUp, hgt, hdrop, ih _ _ hinc.2]

theorem catchUp_mixed (es : List Event) (s : GraphState) (q : Nat)
    (hinc : SeqsIncrease es) :
    (catchUp (s, q) es).1 = (mixedReplayLog (eventsAfter q es) s).1 ∧
      (catchUp (s, q) es).2 = lastApplied q es := by
  refine ⟨?_, catchUp_seq es s q⟩
  rw [mixed_replay_log_state_eq_foldl_applyPayload]
  exact catchUp_state_foldl es s q hinc

theorem le_lastApplied (q : Nat) (es : List Event) : q ≤ lastApplied q es := by
  induction es generalizing q with
  | nil =>
    exact Nat.le_refl q
  | cons e es ih =>
    by_cases hgt : q < e.seq.toNat
    · simp [lastApplied, hgt]
      exact Nat.le_trans (Nat.le_of_lt hgt) (ih _)
    · simp [lastApplied, hgt]
      exact ih q

theorem lastApplied_bound (q : Nat) (e : Event) (es : List Event)
    (hinc : SeqsIncrease es) (he : e ∈ es) : e.seq.toNat ≤ lastApplied q es := by
  induction es generalizing q with
  | nil =>
    cases he
  | cons e0 rest ih =>
    have he' : e = e0 ∨ e ∈ rest := by
      simpa [List.mem_cons] using he
    cases he' with
    | inl heq =>
      subst heq
      by_cases hgt : q < e.seq.toNat
      · simp [lastApplied, hgt]
        exact le_lastApplied _ _
      · simp [lastApplied, hgt]
        exact Nat.le_trans (Nat.le_of_not_gt hgt) (le_lastApplied q rest)
    | inr hin =>
      by_cases hgt : q < e0.seq.toNat
      · simp [lastApplied, hgt]
        exact ih _ hinc.2 hin
      · simp [lastApplied, hgt]
        exact ih _ hinc.2 hin

theorem catchUp_again_unchanged (es : List Event) (s : GraphState) (q : Nat)
    (hinc : SeqsIncrease es) :
    catchUp (catchUp (s, q) es) es = catchUp (s, q) es := by
  let p := catchUp (s, q) es
  have hseq := catchUp_seq es s q
  have hbound : ∀ e ∈ es, e.seq.toNat ≤ p.2 := by
    intro e he
    simpa [p, hseq] using lastApplied_bound q e es hinc he
  have hid : ∀ (es' : List Event) (s' : GraphState) (q' : Nat),
      (∀ e ∈ es', e.seq.toNat ≤ q') → catchUp (s', q') es' = (s', q') := by
    intro es'
    induction es' with
    | nil =>
      intro s' q' _
      rfl
    | cons e rest ih =>
      intro s' q' hb
      have hle : e.seq.toNat ≤ q' := hb e (by simp)
      have hnot : ¬ q' < e.seq.toNat := Nat.not_lt.mpr hle
      simp [catchUp, hnot]
      exact ih s' q' (fun e' he' => hb e' (List.mem_cons_of_mem e he'))
  exact hid es p.1 p.2 hbound

end CompiledReplay
