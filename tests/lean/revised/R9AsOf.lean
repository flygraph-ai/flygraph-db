import R4Replay
set_option linter.unusedSimpArgs false

namespace RevisedAlgebra

private def upTo {L : Type} (s : State L) (q : EventId) : State L :=
  { events := s.events.filter fun e => decide (e.id ≤ q)
    kinds := s.kinds.filter fun r => decide (r.eventId ≤ q)
    graph :=
      { nodes := s.graph.nodes.filter fun r => decide (r.eventId ≤ q)
        edges := s.graph.edges.filter fun r => decide (r.eventId ≤ q)
        claims := s.graph.claims.filter fun r => decide (r.eventId ≤ q) } }

def asOf {L : Type} (s : State L) (q : EventId) : Option (State L) :=
  if 1 ≤ q ∧ q ≤ s.lastId then some (upTo s q) else none

private theorem asOf_some_iff (s p : Store) (q : EventId) :
    asOf s q = some p ↔ (1 ≤ q ∧ q ≤ s.lastId) ∧ p = upTo s q := by
  unfold asOf
  split
  · rename_i h
    simp [h, eq_comm]
  · rename_i h
    simp [h]

private theorem event_id_bound (s : Store) (h : Inv s) : ∀ e ∈ s.events, e.id ≤ s.lastId := by
  intro e he
  have hd := h.dense
  unfold EventsDense at hd
  have hm : e.id.toNat ∈ s.events.map (fun e => e.id.toNat) := List.mem_map_of_mem he
  rw [hd, List.mem_reverse, List.mem_range'_1] at hm
  have hl := lastId_length s h.dense
  exact UInt64.le_iff_toNat_le.mpr (by omega)

private theorem upTo_last (s : Store) (h : Inv s) : upTo s s.lastId = s := by
  have le {id : EventId} (b : id.toNat ≤ s.lastId.toNat) : id ≤ s.lastId :=
    UInt64.le_iff_toNat_le.mpr b
  have he : s.events.filter (fun e => decide (e.id ≤ s.lastId)) = s.events :=
    List.filter_eq_self.mpr fun e m => decide_eq_true (event_id_bound s h e m)
  have hk : s.kinds.filter (fun r => decide (r.eventId ≤ s.lastId)) = s.kinds :=
    List.filter_eq_self.mpr fun r m => decide_eq_true (le (h.kindIds r m).2)
  have hn : s.graph.nodes.filter (fun r => decide (r.eventId ≤ s.lastId)) = s.graph.nodes :=
    List.filter_eq_self.mpr fun r m => decide_eq_true (le (h.nodeIds r m).2)
  have hg : s.graph.edges.filter (fun r => decide (r.eventId ≤ s.lastId)) = s.graph.edges :=
    List.filter_eq_self.mpr fun r m => decide_eq_true (le (h.edgeIds r m).2)
  have hc : s.graph.claims.filter (fun r => decide (r.eventId ≤ s.lastId)) = s.graph.claims :=
    List.filter_eq_self.mpr fun r m => decide_eq_true (le (h.claimIds r m).2)
  simp only [upTo, he, hk, hn, hg, hc]

theorem as_of_last (s : Store) (h : Inv s) : asOf s s.lastId = some s :=
  (asOf_some_iff _ _ _).mpr
    ⟨⟨UInt64.le_iff_toNat_le.mpr (lastId_pos s h), UInt64.le_refl _⟩, (upTo_last s h).symm⟩

private theorem filter_new_rows {α : Type} (f : α → EventId) (new old : List α) (id q : EventId)
    (fresh : ∀ r ∈ new, f r = id) (before : ¬ id ≤ q) :
    (new ++ old).filter (fun r => decide (f r ≤ q)) = old.filter fun r => decide (f r ≤ q) := by
  rw [List.filter_append, List.filter_eq_nil_iff.mpr, List.nil_append]
  intro r hr
  simpa [fresh r hr] using before

private theorem step_keeps_past (s s' : Store) (ts : Timestamp) (op : Op KindName)
    (hs : step s ts op = .ok s') (q : EventId) (past : q ≤ s.lastId) : upTo s' q = upTo s q := by
  have next := nextId_toNat s ((step_ok_iff _ _ _ _).mp hs).1.idFree
  have before : ¬ s.lastId + 1 ≤ q := by
    rw [UInt64.le_iff_toNat_le, next]
    have := UInt64.le_iff_toNat_le.mp past
    omega
  obtain ⟨ks, ns, es, cs, he, hk, hn, hg, hc, fk, fn, fg, fc, _⟩ := step_appends s s' ts op hs
  have ev := filter_new_rows Event.id [⟨s.lastId + 1, ts⟩] s.events _ q (by simp) before
  simp only [upTo, he, hk, hn, hg, hc, filter_new_rows KindRow.eventId _ _ _ q fk before,
    filter_new_rows NodeRow.eventId _ _ _ q fn before,
    filter_new_rows EdgeRow.eventId _ _ _ q fg before,
    filter_new_rows ClaimRow.eventId _ _ _ q fc before]
  simp only [List.singleton_append] at ev
  rw [ev]

theorem as_of_stable (s s' p : Store) (ts : Timestamp) (op : Op KindName)
    (hs : step s ts op = .ok s') (q : EventId) (h : asOf s q = some p) : asOf s' q = some p := by
  obtain ⟨⟨low, past⟩, rfl⟩ := (asOf_some_iff _ _ _).mp h
  obtain ⟨hv, rfl⟩ := (step_ok_iff _ _ _ _).mp hs
  have next := nextId_toNat s hv.idFree
  refine (asOf_some_iff _ _ _).mpr ⟨⟨low, ?_⟩, (step_keeps_past s _ ts op hs q past).symm⟩
  show q ≤ s.lastId + 1
  rw [UInt64.le_iff_toNat_le, next]
  exact Nat.le_succ_of_le (UInt64.le_iff_toNat_le.mp past)

theorem as_of_is_prefix_replay (log : List LogEvent) (s p : Store) (q : EventId)
    (h : Written log s) (read : asOf s q = some p) :
    replay (log.take q.toNat) = ⟨some p, none⟩ := by
  induction h with
  | start t0 low ceiling =>
    have hi : Inv (genesis t0 : Store) := genesis_inv t0
    obtain ⟨⟨h1, h2⟩, rfl⟩ := (asOf_some_iff _ _ _).mp read
    have hq : q = (genesis t0 : Store).lastId := UInt64.le_antisymm h2 h1
    rw [hq, upTo_last _ hi]
    exact written_replays _ _ (.start t0 low ceiling)
  | write log s now op e s' before accepted ih =>
    have full : Written (log ++ [e]) s' := .write log s now op e s' before accepted
    obtain ⟨hv, hs⟩ := write_ok accepted
    have hl := (replay_ids_and_times log s (written_replays log s before)).2.2
    have hr := written_replays _ _ full
    have hl' := (replay_ids_and_times _ s' hr).2.2
    obtain ⟨⟨h1, h2⟩, hp⟩ := (asOf_some_iff _ _ _).mp read
    by_cases past : q ≤ s.lastId
    · have keep := step_keeps_past s s' _ op ((step_ok_iff _ _ _ _).mpr ⟨hv, hs⟩) q past
      have len : q.toNat ≤ log.length := hl ▸ UInt64.le_iff_toNat_le.mp past
      rw [List.take_append_of_le_length len]
      exact ih ((asOf_some_iff _ _ _).mpr ⟨⟨h1, past⟩, by rw [hp, keep]⟩)
    · have a := UInt64.le_iff_toNat_le.mp h2
      have b : ¬ q.toNat ≤ s.lastId.toNat := fun x => past (UInt64.le_iff_toNat_le.mpr x)
      have c : (log ++ [e]).length = log.length + 1 := by simp
      have hq : q = s'.lastId := UInt64.toNat_inj.mp (by omega)
      have hi := reachable_inv s'
        (good_reachable _ _ _ ((replay_succeeds_iff_good _ _ _).mp hr) (by simp) s' rfl)
      rw [List.take_of_length_le (by omega), hp, hq, upTo_last s' hi]
      exact hr

theorem as_of_written (log : List LogEvent) (s p : Store) (q : EventId) (h : Written log s)
    (read : asOf s q = some p) : Written (log.take q.toNat) p :=
  (written_iff_replays _ _).mpr (as_of_is_prefix_replay log s p q h read)

theorem as_of_defined_iff (s : Store) (q : EventId) :
    (∃ p, asOf s q = some p) ↔ 1 ≤ q ∧ q ≤ s.lastId := by
  simp [asOf_some_iff]

end RevisedAlgebra
