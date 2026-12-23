import R1Rules
set_option linter.unusedSimpArgs false

namespace RevisedAlgebra

def chain (s : State KindName) :
    List (Timestamp × Op KindName) → State KindName × Option (EventId × Reject)
  | [] => (s, none)
  | (ts, op) :: rest =>
    match step s ts op with
    | .error r => (s, some (s.lastId + 1, r))
    | .ok s' => chain s' rest

def windowRetire (s : State KindName) (ts : Timestamp) (n : NodeId) (h : String) (x : Timestamp)
    (c : ClaimId) : State KindName × Option (EventId × Reject) :=
  match firstBroken (limitRules s ts (.retireClaim c)) with
  | some r => (s, some (s.lastId + 1, r))
  | none =>
    ({ s with
        events := ⟨s.lastId + 1, ts⟩ :: s.events
        graph := { s.graph with
          claims := ⟨s.lastId + 1, c, n, h, .retired, x⟩ :: s.graph.claims } }, none)

def windowLabel (s : State KindName) (t2 t3 : Timestamp) (n : NodeId) (h : String) (x : Timestamp)
    (c : ClaimId) (k : KindName) (v : Option String) : State KindName × Option (EventId × Reject) :=
  match firstBroken (limitRules s t2 (.labelNode n k v) ++
      kindRules s.kinds (.labelNode n k v)) with
  | some r => (s, some (s.lastId + 1, r))
  | none => windowRetire (apply s t2 (.labelNode n k v)) t3 n h x c

def compiledWindow (s : State KindName) (t1 t2 t3 : Timestamp) (n : NodeId) (h : String)
    (x : Timestamp) (k : KindName) (v : Option String) :
    State KindName × Option (EventId × Reject) :=
  match step s t1 (.acquireClaim n h x) with
  | .error r => (s, some (s.lastId + 1, r))
  | .ok s' => windowLabel s' t2 t3 n h x (s.lastId + 1) k v

theorem firstBroken_append (a b : Rules) :
    firstBroken (a ++ b) = match firstBroken a with | some r => some r | none => firstBroken b := by
  induction a with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨r, q⟩ := p
    cases q
    · exact ih
    · rfl

theorem compiled_window_eq_chain (s : State KindName) (inv : Inv s) (t1 t2 t3 : Timestamp)
    (n : NodeId) (h : String) (x : Timestamp) (k : KindName) (v : Option String) :
    compiledWindow s t1 t2 t3 n h x k v =
      chain s [(t1, .acquireClaim n h x), (t2, .labelNode n k v),
        (t3, .retireClaim (s.lastId + 1))] := by
  unfold compiledWindow chain
  cases hs : step s t1 (.acquireClaim n h x) with
  | error r => rfl
  | ok s1 =>
    obtain ⟨hv, rfl⟩ := (step_ok_iff _ _ _ _).mp hs
    have fresh := (next_id_fresh s inv hv.idFree).2.2
    cases hv.rule with
    | acquireClaim _ _ _ live future free =>
    have hn : (apply s t1 (.acquireClaim n h x)).graph.nodeRetired n = false :=
      (not_iff_false (nodeRetired_iff _ _)).mpr live.2
    have hk : (apply s t1 (.acquireClaim n h x)).graph.nodeKnown n = true :=
      (nodeKnown_iff _ _).mpr live.1
    have hr : s.graph.claimRetired (s.lastId + 1) = false :=
      (not_iff_false (claimRetired_iff _ _)).mpr fun ⟨r, hr, hc, _⟩ => fresh ⟨r, hr, hc⟩
    unfold windowLabel chain step check rules
    dsimp only
    rw [firstBroken_append (limitRules (apply s t1 (.acquireClaim n h x)) t2 (.labelNode n k v) ++
      kindRules (apply s t1 (.acquireClaim n h x)).kinds (.labelNode n k v)) (graphRules _ _ _)]
    cases firstBroken (limitRules (apply s t1 (.acquireClaim n h x)) t2 (.labelNode n k v) ++
        kindRules (apply s t1 (.acquireClaim n h x)).kinds (.labelNode n k v)) with
    | some r => rfl
    | none =>
      simp only [graphRules, firstBroken, hk, hn, Bool.not_true]
      unfold windowRetire chain step check rules
      simp only [Bool.false_eq_true, ite_false]
      rw [List.append_assoc, firstBroken_append (limitRules _ _ _) (_ ++ _)]
      cases firstBroken (limitRules (apply (apply s t1 (.acquireClaim n h x)) t2 (.labelNode n k v))
          t3 (.retireClaim (s.lastId + 1))) with
      | some r => rfl
      | none =>
        have hl : (apply (apply s t1 (.acquireClaim n h x)) t2 (.labelNode n k v)).graph.leaseOf
            (s.lastId + 1) =
              some ⟨s.lastId + 1, s.lastId + 1, n, h, .leased, x⟩ := by
          simp [apply, applyGraph, Graph.leaseOf]
        have hg : (apply (apply s t1 (.acquireClaim n h x)) t2
            (.labelNode n k v)).graph.claimRetired (s.lastId + 1) = false := by
          rw [← hr]
          simp [apply, applyGraph, Graph.claimRetired]
        generalize apply (apply s t1 (.acquireClaim n h x)) t2 (.labelNode n k v) = m at hl hg ⊢
        generalize s.lastId + 1 = c at hl hg ⊢
        have ha : apply m t3 (.retireClaim c) =
            { m with
              events := ⟨m.lastId + 1, t3⟩ :: m.events
              graph := { m.graph with
                claims := ⟨m.lastId + 1, c, n, h, .retired, x⟩ :: m.graph.claims } } := by
          simp only [apply, applyKinds, applyGraph, hl, retiredRow]
        simp only [kindRules, graphRules, hl, hg, List.nil_append, firstBroken, chain, ha]
        rfl

end RevisedAlgebra
