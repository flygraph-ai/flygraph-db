import R2Facts
import R3Codec
set_option linter.unusedSimpArgs false

namespace RevisedAlgebra

open GraphBridge (tsFits ts_roundtrip)

abbrev LogEvent := EventLogSpec.Event
abbrev Store := State KindName

inductive Reason where
  | wrongSeq
  | undecodable
  | missingGenesis
  | repeatedGenesis
  | rejected (reason : Reject)
  deriving DecidableEq, Repr

def expectedSeq : Option Store → UInt64
  | none => 1
  | some s => s.lastId + 1

def readOne (m : Option Store) (e : LogEvent) : Except Reason Store :=
  if e.seq ≠ expectedSeq m then .error .wrongSeq
  else
    match decodeRecord e.payload, m with
    | none, _ => .error .undecodable
    | some .genesis, none =>
      if e.timestamp.toInt ≤ maxClock then .ok (genesis e.timestamp.toInt)
      else .error (.rejected .clockTooFar)
    | some .genesis, some _ => .error .repeatedGenesis
    | some (.op _), none => .error .missingGenesis
    | some (.op o), some s =>
      match step s e.timestamp.toInt o with
      | .ok s' => .ok s'
      | .error r => .error (.rejected r)

structure Outcome where
  state : Option Store
  fault : Option (EventId × Reason)
  deriving DecidableEq, Repr

def replayFrom (m : Option Store) : List LogEvent → Outcome
  | [] => ⟨m, none⟩
  | e :: rest =>
    match readOne m e with
    | .error r => ⟨m, some (expectedSeq m, r)⟩
    | .ok s => replayFrom (some s) rest

def replay (log : List LogEvent) : Outcome := replayFrom none log

inductive Good : Option Store → List LogEvent → Option Store → Prop where
  | nil (m) : Good m [] m
  | genesis (e rest m) (seq : e.seq = 1) (record : decodeRecord e.payload = some .genesis)
      (ceiling : e.timestamp.toInt ≤ maxClock)
      (tail : Good (some (genesis e.timestamp.toInt)) rest m) : Good none (e :: rest) m
  | op (s e rest m o) (seq : e.seq = s.lastId + 1)
      (record : decodeRecord e.payload = some (.op o)) (valid : Valid s e.timestamp.toInt o)
      (tail : Good (some (apply s e.timestamp.toInt o)) rest m) : Good (some s) (e :: rest) m

def effectiveTime (s : Store) (now : Timestamp) : Timestamp :=
  if s.lastTime ≤ now then now else s.lastTime

def firstEvent (t0 : Timestamp) : LogEvent := ⟨1, t0.toInt64, encodeRecord .genesis⟩

def write (s : Store) (now : Timestamp) (op : Op KindName) : Except Reject (LogEvent × Store) :=
  let ts := effectiveTime s now
  match step s ts op with
  | .error r => .error r
  | .ok s' => .ok (⟨s.lastId + 1, ts.toInt64, encodeRecord (.op op)⟩, s')

inductive Written : List LogEvent → Store → Prop where
  | start (t0) (low : minTime ≤ t0) (ceiling : t0 ≤ maxClock) : Written [firstEvent t0] (genesis t0)
  | write (log s now op e s') (before : Written log s)
      (accepted : write s now op = .ok (e, s')) :
      Written (log ++ [e]) s'

theorem readOne_ok_iff (m : Option Store) (e : LogEvent) (s' : Store) :
    readOne m e = .ok s' ↔
      e.seq = expectedSeq m ∧
        ((m = none ∧ decodeRecord e.payload = some .genesis ∧ e.timestamp.toInt ≤ maxClock ∧
            s' = genesis e.timestamp.toInt) ∨
          ∃ s o, m = some s ∧ decodeRecord e.payload = some (.op o) ∧
            Valid s e.timestamp.toInt o ∧ s' = apply s e.timestamp.toInt o) := by
  unfold readOne
  by_cases hq : e.seq = expectedSeq m
  · simp only [hq, ne_eq, not_true_eq_false, ite_false, true_and]
    rcases hd : decodeRecord e.payload with _ | (_ | o) <;> cases m with
    | none =>
      first
        | simp; done
        | (by_cases hc : e.timestamp.toInt ≤ maxClock <;> simp [hc, eq_comm])
    | some s =>
      first
        | simp; done
        | (simp only [reduceCtorEq, false_and, Option.some.injEq, Record.op.injEq, false_or]
           constructor
           · intro h
             split at h
             · rename_i s1 hs
               cases h
               exact ⟨s, o, rfl, rfl, (step_ok_iff _ _ _ _).mp hs⟩
             · cases h
           · rintro ⟨s1, o1, rfl, rfl, hv, rfl⟩
             rw [(step_ok_iff s _ _ o).mpr ⟨hv, rfl⟩])
  · simp [hq]

theorem replay_succeeds_iff_good (m m' : Option Store) (log : List LogEvent) :
    replayFrom m log = ⟨m', none⟩ ↔ Good m log m' := by
  induction log generalizing m with
  | nil =>
    constructor
    · intro h; simp [replayFrom] at h; subst h; exact .nil _
    · intro h; cases h; rfl
  | cons e rest ih =>
    unfold replayFrom
    constructor
    · intro h
      cases hr : readOne m e with
      | error r => rw [hr] at h; simp at h
      | ok s =>
        rw [hr] at h
        have tail := (ih _).mp h
        obtain ⟨hq, h1 | ⟨s0, o, h1⟩⟩ := (readOne_ok_iff m e s).mp hr
        · obtain ⟨rfl, hd, hc, rfl⟩ := h1
          exact .genesis _ _ _ hq hd hc tail
        · obtain ⟨rfl, hd, hv, rfl⟩ := h1
          exact .op _ _ _ _ _ hq hd hv tail
    · intro h
      cases h with
      | genesis _ _ _ hq hd hc tail =>
        have := (readOne_ok_iff none e _).mpr ⟨hq, .inl ⟨rfl, hd, hc, rfl⟩⟩
        rw [this]; exact (ih _).mpr tail
      | op s _ _ _ o hq hd hv tail =>
        have := (readOne_ok_iff (some s) e _).mpr ⟨hq, .inr ⟨s, o, rfl, hd, hv, rfl⟩⟩
        rw [this]; exact (ih _).mpr tail

theorem replay_append (m : Option Store) (a b : List LogEvent) :
    replayFrom m (a ++ b) =
      match (replayFrom m a).fault with
      | none => replayFrom (replayFrom m a).state b
      | some _ => replayFrom m a := by
  induction a generalizing m with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, replayFrom]
    cases readOne m e with
    | error r => rfl
    | ok s => exact ih _

theorem replay_fault_iff (m m' : Option Store) (log : List LogEvent) (q : EventId) (r : Reason) :
    replayFrom m log = ⟨m', some (q, r)⟩ ↔
      ∃ before e after, log = before ++ e :: after ∧ replayFrom m before = ⟨m', none⟩ ∧
        readOne m' e = .error r ∧ q = expectedSeq m' := by
  induction log generalizing m with
  | nil => simp [replayFrom]
  | cons x rest ih =>
    constructor
    · intro h
      unfold replayFrom at h
      cases hr : readOne m x with
      | error r' =>
        rw [hr] at h
        simp at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨[], x, rest, rfl, rfl, hr, rfl⟩
      | ok s =>
        rw [hr] at h
        obtain ⟨before, e, after, rfl, hb, he, hq⟩ := (ih _).mp h
        exact ⟨x :: before, e, after, rfl, by simp only [replayFrom, hr, hb], he, hq⟩
    · rintro ⟨before, e, after, hl, hb, he, rfl⟩
      rw [hl, replay_append, hb]
      simp only [replayFrom, he]

def eventsOf : Option Store → List Event
  | none => []
  | some s => s.events

theorem good_events (m m' : Option Store) (log : List LogEvent) (h : Good m log m') :
    eventsOf m' =
      (log.map fun e => (⟨e.seq, e.timestamp.toInt⟩ : Event)).reverse ++
        eventsOf m := by
  induction h with
  | nil m => simp
  | genesis e rest m hq _ _ _ ih =>
    rw [ih]; simp [genesis, hq, eventsOf]
  | op s e rest m o hq _ _ _ ih =>
    rw [ih]; simp [apply, hq, eventsOf]

theorem good_reachable (m m' : Option Store) (log : List LogEvent) (h : Good m log m') :
    (∀ s, m = some s → Reachable s) → ∀ s, m' = some s → Reachable s := by
  induction h with
  | nil m => exact id
  | genesis e rest m _ _ _ _ ih => exact fun _ => ih fun s hs => by cases hs; exact .genesis _
  | op s e rest m o _ _ hv _ ih =>
    exact fun hm => ih fun s1 hs => by
      cases hs
      exact .step s _ _ o (hm s rfl) ((step_ok_iff _ _ _ _).mpr ⟨hv, rfl⟩)

theorem replay_ids_and_times (log : List LogEvent) (s : Store)
    (h : replay log = ⟨some s, none⟩) :
    s.events = (log.map fun e => (⟨e.seq, e.timestamp.toInt⟩ : Event)).reverse ∧
      s.events.map (fun e => e.id.toNat) = (List.range' 1 log.length).reverse ∧
      s.lastId.toNat = log.length := by
  have hg := (replay_succeeds_iff_good none (some s) log).mp h
  have he := good_events _ _ _ hg
  simp only [eventsOf, List.append_nil] at he
  have hi := reachable_inv s (good_reachable _ _ _ hg (by simp) s rfl)
  have hl : s.events.length = log.length := by rw [he]; simp
  refine ⟨he, ?_, ?_⟩
  · have := hi.dense; unfold EventsDense at this; rw [this, hl]
  · rw [lastId_length s hi.dense, hl]

theorem replay_fault_position (log : List LogEvent) (m : Option Store) (q : EventId) (r : Reason)
    (h : replay log = ⟨m, some (q, r)⟩) :
    ∃ before e after, log = before ++ e :: after ∧ replay before = ⟨m, none⟩ ∧
      readOne m e = .error r ∧ q.toNat = before.length + 1 := by
  obtain ⟨before, e, after, h1, h2, h3, h4⟩ := (replay_fault_iff none m log q r).mp h
  refine ⟨before, e, after, h1, h2, h3, ?_⟩
  cases m with
  | none =>
    have hg := (replay_succeeds_iff_good none none before).mp h2
    have := good_events _ _ _ hg
    simp [eventsOf] at this
    subst this
    rw [h4]; rfl
  | some s =>
    have hg := (replay_succeeds_iff_good none (some s) before).mp h2
    have hi := reachable_inv s (good_reachable _ _ _ hg (by simp) s rfl)
    have hl := (replay_ids_and_times before s h2).2.2
    have top : maxEventId + 1 < 2 ^ 64 := by decide
    rw [h4, expectedSeq, UInt64.toNat_add, hl]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_succ (hl ▸ hi.bounded)) top)

theorem effective_not_before (s : Store) (now : Timestamp) :
    s.lastTime ≤ effectiveTime s now := by
  unfold effectiveTime
  split
  · assumption
  · exact Int.le_refl _

theorem valid_time_fits (s : Store) (ts : Timestamp) (op : Op KindName)
    (low : minTime ≤ s.lastTime) (hv : Valid s ts op) : tsFits ts = true :=
  tsFits_of_range ts (Int.le_trans low hv.clock) (Int.le_trans hv.ceiling (by decide))

theorem write_then_read (s s' : Store) (now : Timestamp) (op : Op KindName) (e : LogEvent)
    (low : minTime ≤ s.lastTime) (h : write s now op = .ok (e, s')) :
    decodeRecord e.payload = some (.op op) ∧ readOne (some s) e = .ok s' ∧
      e.timestamp.toInt = s'.lastTime ∧ e.seq = s'.lastId := by
  unfold write at h
  simp only at h
  split at h
  · cases h
  · rename_i s1 hs
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hv, rfl⟩ := (step_ok_iff _ _ _ _).mp hs
    have hd := decode_encode (.op op) hv.fits (inRange_of_expiryFits op hv.expiry)
    have ht := ts_roundtrip _ (valid_time_fits s _ op low hv)
    refine ⟨hd, ?_, ht, rfl⟩
    rw [readOne_ok_iff]
    refine ⟨rfl, .inr ⟨s, op, rfl, hd, ?_, ?_⟩⟩
    · simp only [ht]; exact hv
    · simp only [ht]

theorem create_node_id_is_seq (s s' : Store) (now : Timestamp) (k : KindName) (v : Option String)
    (e : LogEvent) (accepted : write s now (.createNode k v) = .ok (e, s')) :
    e.seq = s.lastId + 1 ∧ s'.graph.nodes = ⟨e.seq, e.seq, .labeled k v⟩ :: s.graph.nodes := by
  unfold write at accepted
  simp only at accepted
  split at accepted
  · cases accepted
  · rename_i s1 hs
    simp only [Except.ok.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    obtain ⟨_, rfl⟩ := (step_ok_iff _ _ _ _).mp hs
    exact ⟨rfl, rfl⟩

theorem create_edge_id_is_seq (s s' : Store) (now : Timestamp) (a b : NodeId) (k : KindName)
    (e : LogEvent) (accepted : write s now (.createEdge a b k) = .ok (e, s')) :
    e.seq = s.lastId + 1 ∧ s'.graph.edges = ⟨e.seq, e.seq, a, b, .linked k⟩ :: s.graph.edges := by
  unfold write at accepted
  simp only at accepted
  split at accepted
  · cases accepted
  · rename_i s1 hs
    simp only [Except.ok.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    obtain ⟨_, rfl⟩ := (step_ok_iff _ _ _ _).mp hs
    exact ⟨rfl, rfl⟩

theorem acquire_claim_id_is_seq (s s' : Store) (now : Timestamp) (n : NodeId) (h : String) (x : Timestamp)
    (e : LogEvent) (accepted : write s now (.acquireClaim n h x) = .ok (e, s')) :
    e.seq = s.lastId + 1 ∧ s'.graph.claims = ⟨e.seq, e.seq, n, h, .leased, x⟩ :: s.graph.claims := by
  unfold write at accepted
  simp only at accepted
  split at accepted
  · cases accepted
  · rename_i s1 hs
    simp only [Except.ok.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    obtain ⟨_, rfl⟩ := (step_ok_iff _ _ _ _).mp hs
    exact ⟨rfl, rfl⟩

theorem transfer_claim_id_is_seq (s s' : Store) (now : Timestamp) (o : ClaimId) (h : String)
    (x : Timestamp) (e : LogEvent) (accepted : write s now (.transferClaim o h x) = .ok (e, s')) :
    e.seq = s.lastId + 1 ∧
      ∃ old, s.graph.leaseOf o = some old ∧
        s'.graph.claims = ⟨e.seq, e.seq, old.node, h, .leased, x⟩ ::
          retiredRow e.seq old :: s.graph.claims := by
  unfold write at accepted
  simp only at accepted
  split at accepted
  · cases accepted
  · rename_i s1 hs
    simp only [Except.ok.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    obtain ⟨hv, rfl⟩ := (step_ok_iff _ _ _ _).mp hs
    refine ⟨rfl, ?_⟩
    cases hv.rule with
    | transferClaim _ _ _ old lease =>
      refine ⟨old, lease, ?_⟩
      simp only [apply, applyGraph, lease]

theorem write_ok {s s' : Store} {now : Timestamp} {op : Op KindName} {e : LogEvent}
    (accepted : write s now op = .ok (e, s')) :
    Valid s (effectiveTime s now) op ∧ s' = apply s (effectiveTime s now) op := by
  unfold write at accepted
  simp only at accepted
  split at accepted
  · cases accepted
  · rename_i s1 hs
    simp only [Except.ok.injEq, Prod.mk.injEq] at accepted
    obtain ⟨_, rfl⟩ := accepted
    exact (step_ok_iff _ _ _ _).mp hs

theorem written_time_bounds (log : List LogEvent) (s : Store) (h : Written log s) :
    minTime ≤ s.lastTime ∧ s.lastTime ≤ maxClock := by
  induction h with
  | start t0 low ceiling => exact ⟨low, ceiling⟩
  | write log s now op e s' _ accepted ih =>
    obtain ⟨hv, rfl⟩ := write_ok accepted
    exact ⟨Int.le_trans ih.1 hv.clock, hv.ceiling⟩

theorem written_replays (log : List LogEvent) (s : Store) (h : Written log s) :
    replay log = ⟨some s, none⟩ := by
  induction h with
  | start t0 low ceiling =>
    have hd := decode_encode .genesis (by decide) trivial
    have ht := ts_roundtrip t0 (tsFits_of_range t0 low (Int.le_trans ceiling (by decide)))
    have : readOne none (firstEvent t0) = .ok (genesis t0) := by
      rw [readOne_ok_iff]
      exact ⟨rfl, .inl ⟨rfl, hd, by simp only [firstEvent, ht]; exact ceiling,
        by simp only [firstEvent, ht]⟩⟩
    simp only [replay, replayFrom, this]
  | write log s now op e s' before accepted ih =>
    have := (write_then_read s s' now op e (written_time_bounds log s before).1 accepted).2.1
    unfold replay at *
    rw [replay_append, ih]
    simp only [replayFrom, this]

theorem read_is_write (s s' : Store) (e : LogEvent) (h : readOne (some s) e = .ok s') :
    ∃ op, write s e.timestamp.toInt op = .ok (e, s') := by
  obtain ⟨hq, h1 | ⟨s0, o, h1⟩⟩ := (readOne_ok_iff _ e s').mp h
  · cases h1.1
  · obtain ⟨hs, hd, hv, rfl⟩ := h1
    cases hs
    have he := encode_decode _ _ hd
    refine ⟨o, ?_⟩
    have ht : effectiveTime s e.timestamp.toInt = e.timestamp.toInt := by
      simp [effectiveTime, hv.clock]
    simp only [write, ht, (step_ok_iff _ _ _ _).mpr ⟨hv, rfl⟩, Except.ok.injEq, Prod.mk.injEq,
      and_true, he.1]
    simp only [expectedSeq] at hq
    rw [← hq]
    simp

theorem written_extend (log rest : List LogEvent) (s s' : Store) (h : Written log s)
    (hr : replayFrom (some s) rest = ⟨some s', none⟩) : Written (log ++ rest) s' := by
  induction rest generalizing log s with
  | nil => simp [replayFrom] at hr; subst hr; simpa using h
  | cons e rest ih =>
    unfold replayFrom at hr
    cases ho : readOne (some s) e with
    | error r => rw [ho] at hr; simp at hr
    | ok s1 =>
      rw [ho] at hr
      obtain ⟨op, hw⟩ := read_is_write s s1 e ho
      have := ih (log ++ [e]) s1 (.write log s _ op e s1 h hw) hr
      simpa using this

theorem written_iff_replays (log : List LogEvent) (s : Store) :
    Written log s ↔ replay log = ⟨some s, none⟩ := by
  refine ⟨written_replays log s, fun h => ?_⟩
  cases log with
  | nil => simp [replay, replayFrom] at h
  | cons e rest =>
    unfold replay replayFrom at h
    cases ho : readOne none e with
    | error r => rw [ho] at h; simp at h
    | ok s1 =>
      rw [ho] at h
      obtain ⟨hq, h1 | ⟨s0, o, h1⟩⟩ := (readOne_ok_iff _ e s1).mp ho
      · obtain ⟨_, hd, hc, rfl⟩ := h1
        have he := encode_decode _ _ hd
        have hfe : e = firstEvent e.timestamp.toInt := by
          rcases e with ⟨sq, tm, pl⟩
          simp only [firstEvent, he.1, EventLogSpec.Event.mk.injEq, and_true]
          refine ⟨?_, by simp⟩
          exact hq
        have := written_extend [firstEvent e.timestamp.toInt] rest _ s
          (.start _ (Int64.le_toInt _) hc) h
        rw [← hfe] at this
        exact this
      · cases h1.1

theorem every_prefix_replays (before after : List LogEvent) (s : Store)
    (h : Written (before ++ after) s) (some_ : before ≠ []) :
    ∃ s', Written before s' ∧ replay before = ⟨some s', none⟩ := by
  have hr := written_replays _ _ h
  unfold replay at hr
  rw [replay_append] at hr
  cases hb : replayFrom none before with
  | mk m f =>
    rw [hb] at hr
    cases f with
    | some p => simp at hr
    | none =>
      cases m with
      | none =>
        have := good_events _ _ _ ((replay_succeeds_iff_good _ _ _).mp hb)
        simp [eventsOf] at this; exact absurd this some_
      | some s' => exact ⟨s', (written_iff_replays _ _).mpr hb, hb⟩

theorem step_room {s s' : Store} {now : Timestamp} {op : Op KindName} {e : LogEvent}
    (accepted : write s now op = .ok (e, s')) : s.lastId.toNat < maxEventId := by
  exact (write_ok accepted).1.idFree

theorem acquire_after_any_write (log : List LogEvent) (s : Store) (h : Written log s)
    (now ttl : Timestamp) (n : NodeId) (holder : String) (clock : now ≤ maxClock)
    (fits : opSize (.acquireClaim n holder (effectiveTime s now + ttl)) ≤ maxPayload)
    (idFree : s.lastId.toNat < maxEventId) (live : NodeLive s.graph n)
    (free : ∀ r, LiveLease s.graph (effectiveTime s now) r → r.node ≠ n)
    (positive : 0 < ttl) (short : ttl ≤ maxTime - maxClock) :
    ∃ e s', write s now (.acquireClaim n holder (effectiveTime s now + ttl)) = .ok (e, s') := by
  have bounds := written_time_bounds log s h
  have start := effective_not_before s now
  have top : effectiveTime s now ≤ maxClock := by
    unfold effectiveTime
    split
    · exact clock
    · exact bounds.2
  have low := Int.le_trans bounds.1 start
  have future : effectiveTime s now < effectiveTime s now + ttl :=
    Int.lt_add_of_pos_right _ positive
  have high : effectiveTime s now + ttl ≤ maxTime := by
    have := Int.add_le_add top short
    rwa [show maxClock + (maxTime - maxClock) = maxTime by decide] at this
  have hv : Valid s (effectiveTime s now) (.acquireClaim n holder (effectiveTime s now + ttl)) :=
    { fits, idFree, clock := start, ceiling := top
      expiry := decide_eq_true ⟨Int.le_trans low (Int.le_of_lt future), high⟩
      rule := .acquireClaim _ _ _ live future free }
  simp only [write, (step_ok_iff _ _ _ _).mpr ⟨hv, rfl⟩]
  exact ⟨_, _, rfl⟩

def appendExpected (log : List LogEvent) (seq : UInt64) (e : LogEvent) : Option (List LogEvent) :=
  if log.length + 1 = seq.toNat then some (log ++ [e]) else none

theorem expected_append_safe (log more log' : List LogEvent) (s s' : Store) (now : Timestamp)
    (op : Op KindName) (e : LogEvent) (before : Written log s)
    (accepted : write s now op = .ok (e, s'))
    (appended : appendExpected (log ++ more) (s.lastId + 1) e = some log') :
    Written log' s' := by
  have hl := (replay_ids_and_times log s (written_replays log s before)).2.2
  unfold appendExpected at appended
  split at appended
  · rename_i hc
    have next := nextId_toNat s (step_room accepted)
    rw [next, hl, List.length_append] at hc
    have : more = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp only [List.append_nil, Option.some.injEq] at appended
    subst appended
    exact .write log s now op e s' before accepted
  · cases appended

def readOneFacts (m : Option (Store × Facts KindName)) (e : LogEvent) :
    Except Reason (Store × Facts KindName) :=
  if e.seq ≠ expectedSeq (m.map Prod.fst) then .error .wrongSeq
  else
    match decodeRecord e.payload, m with
    | none, _ => .error .undecodable
    | some .genesis, none =>
      if e.timestamp.toInt ≤ maxClock then .ok (genesis e.timestamp.toInt, emptyFacts)
      else .error (.rejected .clockTooFar)
    | some .genesis, some _ => .error .repeatedGenesis
    | some (.op _), none => .error .missingGenesis
    | some (.op o), some (s, f) =>
      match factCheck s f e.timestamp.toInt o with
      | some r => .error (.rejected r)
      | none => .ok (apply s e.timestamp.toInt o, advance f (s.lastId + 1) o)

theorem readOneFacts_eq (m : Option Store) (e : LogEvent) (h : ∀ s, m = some s → Inv s) :
    readOneFacts (m.map fun s => (s, facts s)) e = (readOne m e).map fun s => (s, facts s) := by
  unfold readOneFacts readOne
  have hm : (m.map fun s => (s, facts s)).map Prod.fst = m := by cases m <;> rfl
  rw [hm]
  by_cases hq : e.seq = expectedSeq m
  · simp only [hq, ne_eq, not_true_eq_false, ite_false]
    rcases decodeRecord e.payload with _ | (_ | o) <;> cases m with
    | none =>
      first
        | rfl
        | (by_cases hc : e.timestamp.toInt ≤ maxClock
           · simp only [Option.map_none, hc, ite_true, Except.map, facts_genesis]
           · simp only [Option.map_none, hc, ite_false, Except.map])
    | some s =>
      first
        | rfl
        | (simp only [Option.map_some, factCheck_eq_check s (h s rfl)]
           cases hs : step s e.timestamp.toInt o with
           | error r =>
             unfold step at hs
             split at hs
             · rename_i r' hc; cases hs; try rw [hc]
               rfl
             · cases hs
           | ok s' =>
             have hf := facts_step s s' (h s rfl) _ o hs
             unfold step at hs
             split at hs
             · cases hs
             · rename_i hc
               cases hs
               try rw [hc]
               exact congrArg Except.ok (Prod.ext rfl hf.symm))
  · simp only [hq, ne_eq, not_false_eq_true, ite_true]; rfl

def replayFactsFrom (m : Option (Store × Facts KindName)) :
    List LogEvent → Option (Store × Facts KindName) × Option (EventId × Reason)
  | [] => (m, none)
  | e :: rest =>
    match readOneFacts m e with
    | .error r => (m, some (expectedSeq (m.map Prod.fst), r))
    | .ok p => replayFactsFrom (some p) rest

theorem replayFacts_eq (m : Option Store) (log : List LogEvent)
    (h : ∀ s, m = some s → Inv s) :
    replayFactsFrom (m.map fun s => (s, facts s)) log =
      ((replayFrom m log).state.map fun s => (s, facts s), (replayFrom m log).fault) := by
  induction log generalizing m with
  | nil => rfl
  | cons e rest ih =>
    have hm : (m.map fun s => (s, facts s)).map Prod.fst = m := by cases m <;> rfl
    unfold replayFactsFrom replayFrom
    rw [readOneFacts_eq m e h, hm]
    cases hr : readOne m e with
    | error r => rfl
    | ok s =>
      refine ih (some s) fun s1 hs => ?_
      cases hs
      obtain ⟨_, h1 | ⟨s0, o, h1⟩⟩ := (readOne_ok_iff m e s).mp hr
      · rw [h1.2.2.2]; exact genesis_inv _
      · obtain ⟨hs0, _, hv, hs1⟩ := h1
        exact step_inv s0 s _ o (h s0 hs0) ((step_ok_iff _ _ _ _).mpr ⟨hv, hs1⟩)

end RevisedAlgebra
