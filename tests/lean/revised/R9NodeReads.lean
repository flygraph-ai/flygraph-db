import R4Replay
set_option linter.unusedSimpArgs false

namespace RevisedAlgebra

def edgesFrom (s : Store) (n : NodeId) : List (EdgeId × NodeId) :=
  ((s.graph.edges.filter fun r =>
    r.eventId == r.edge && r.src == n && !s.graph.edgeRetired r.edge).map fun r =>
      (r.edge, r.dst)).reverse

def holderOf (s : Store) (now : Timestamp) (n : NodeId) : Option ClaimRow :=
  s.graph.claims.find? fun r =>
    r.node == n && r.status == .leased && !s.graph.claimRetired r.claim &&
      decide (effectiveTime s now < r.expiresAt)

theorem mem_edges_from (s : Store) (h : Inv s) (n d : NodeId) (e : EdgeId) :
    (e, d) ∈ edgesFrom s n ↔
      s.graph.edgeEndpoints e = some (n, d) ∧ ¬ EdgeGone s.graph e := by
  simp only [edgesFrom, List.mem_reverse, List.mem_map, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true', not_iff_false (edgeRetired_iff _ _), Prod.mk.injEq]
  constructor
  · rintro ⟨r, ⟨hr, ⟨_, rfl⟩, live⟩, rfl, rfl⟩
    obtain ⟨a, b, ends⟩ := edgeEndpoints_of_listed (g := s.graph) ⟨r, hr, rfl⟩
    obtain ⟨q, hq, he, rfl, rfl⟩ := edgeEndpoints_some ends
    obtain ⟨hs, hd⟩ := edge_endpoints_fixed s h r q hr hq he.symm
    exact ⟨by rw [ends, hs, hd], live⟩
  · rintro ⟨ends, live⟩
    obtain ⟨r, hr, rfl, rfl, rfl⟩ := edgeEndpoints_some ends
    obtain ⟨b, hb, he, _, hid⟩ := h.edgeBorn r hr
    obtain ⟨hs, hd⟩ := edge_endpoints_fixed s h b r hb hr he
    exact ⟨b, ⟨hb, ⟨hid, hs⟩, by rw [he]; exact live⟩, he, hd⟩

private theorem edge_rows_newest_first (s : Store) (h : Reachable s) :
    s.graph.edges.Pairwise fun newer older => older.eventId < newer.eventId := by
  induction h with
  | genesis t0 => exact .nil
  | step s s' ts op before accepted ih =>
    have inv := reachable_inv s before
    obtain ⟨hv, rfl⟩ := (step_ok_iff _ _ _ _).mp accepted
    have next := nextId_toNat s hv.idFree
    have newer : ∀ r ∈ s.graph.edges, r.eventId < s.lastId + 1 := by
      intro r hr
      rw [UInt64.lt_iff_toNat_lt, next]
      have := (inv.edgeIds r hr).2
      omega
    cases hv.rule with
    | createEdge _ _ _ _ _ _ => exact List.pairwise_cons.mpr ⟨newer, ih⟩
    | labelEdge _ _ _ _ _ ends _ _ _ =>
      simp only [apply, applyGraph, ends]
      exact List.pairwise_cons.mpr ⟨newer, ih⟩
    | retireEdge _ listed _ =>
      obtain ⟨_, _, ends⟩ := edgeEndpoints_of_listed listed
      simp only [apply, applyGraph, ends]
      exact List.pairwise_cons.mpr ⟨newer, ih⟩
    | retireClaim _ _ lease _ => simp only [apply, applyGraph, lease]; exact ih
    | transferClaim _ _ _ _ lease _ _ _ _ => simp only [apply, applyGraph, lease]; exact ih
    | _ => exact ih

theorem edges_from_ascending (s : Store) (h : Reachable s) (n : NodeId) :
    (edgesFrom s n).Pairwise fun a b => a.1 < b.1 := by
  unfold edgesFrom
  rw [List.pairwise_reverse, List.pairwise_map, List.pairwise_filter]
  refine (edge_rows_newest_first s h).imp fun lt ha hb => ?_
  simp only [Bool.and_eq_true, beq_iff_eq] at ha hb
  rw [← ha.1.1, ← hb.1.1]
  exact lt

private theorem time_not_before_last (s : Store) (now : Timestamp) :
    s.lastTime ≤ effectiveTime s now := by
  unfold effectiveTime
  split
  · assumption
  · exact Int.le_refl _

theorem holder_iff (s : Store) (h : Inv s) (now : Timestamp) (n : NodeId) (r : ClaimRow) :
    holderOf s now n = some r ↔
      LiveLease s.graph (effectiveTime s now) r ∧ r.node = n := by
  have found : ∀ q, holderOf s now n = some q →
      LiveLease s.graph (effectiveTime s now) q ∧ q.node = n := by
    intro q hq
    have hm := List.mem_of_find?_eq_some hq
    have hp := List.find?_some hq
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      not_iff_false (claimRetired_iff _ _), decide_eq_true_eq] at hp
    exact ⟨⟨hm, hp.1.1.2, hp.1.2, hp.2⟩, hp.1.1.1⟩
  refine ⟨found r, ?_⟩
  rintro ⟨live, hn⟩
  cases hq : holderOf s now n with
  | none =>
    have := List.find?_eq_none.mp hq r live.1
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      not_iff_false (claimRetired_iff _ _), decide_eq_true_eq] at this
    exact absurd ⟨⟨⟨hn, live.2.1⟩, live.2.2.1⟩, live.2.2.2⟩ this
  | some q =>
    obtain ⟨other, hm⟩ := found q hq
    rw [one_live_lease_per_node s h _ (time_not_before_last s now) q r other live
      (hm.trans hn.symm)]

theorem no_holder_iff_free (s : Store) (h : Inv s) (now : Timestamp) (n : NodeId) :
    holderOf s now n = none ↔ s.graph.nodeHeld n (effectiveTime s now) = false := by
  rw [nodeHeld_iff]
  constructor
  · intro hn r live hr
    rw [(holder_iff s h now n r).mpr ⟨live, hr⟩] at hn
    cases hn
  · intro free
    cases hq : holderOf s now n with
    | none => rfl
    | some r =>
      obtain ⟨live, hr⟩ := (holder_iff s h now n r).mp hq
      exact absurd hr (free r live)

theorem held_node_not_acquirable (s : Store) (h : Inv s) (now : Timestamp) (n : NodeId)
    (r : ClaimRow) (held : holderOf s now n = some r) (holder : String) (x : Timestamp)
    (e : LogEvent) (s' : Store) : write s now (.acquireClaim n holder x) ≠ .ok (e, s') := by
  intro accepted
  obtain ⟨live, hn⟩ := (holder_iff s h now n r).mp held
  unfold write at accepted
  simp only at accepted
  split at accepted
  · cases accepted
  · rename_i s1 hs
    cases ((step_ok_iff _ _ _ _).mp hs).1.rule with
    | acquireClaim _ _ _ _ _ free => exact free r live hn

end RevisedAlgebra
