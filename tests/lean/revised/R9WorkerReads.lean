import R9Records
set_option linter.unusedSimpArgs false

namespace RevisedAlgebra

inductive ClaimState where
  | unknown
  | live (lease : ClaimRow)
  | expired (lease : ClaimRow)
  | released (lease : ClaimRow)
  | transferred (lease : ClaimRow) (next : ClaimId)
  deriving DecidableEq, Repr

private def liveKind (s : Store) (k : KindName) (n : NodeId) : Bool :=
  (readNode s n).any fun r => r.kind == k && !r.retired

def available (s : Store) (now : Timestamp) (k : KindName) : List NodeId :=
  ((s.graph.nodes.filter fun r =>
    r.eventId == r.node && liveKind s k r.node && (holderOf s now r.node).isNone).map
      NodeRow.node).reverse

def claimsOf (s : Store) (now : Timestamp) (holder : String) : List ClaimRow :=
  (s.graph.claims.filter fun r =>
    r.holder == holder && r.status == .leased && !s.graph.claimRetired r.claim &&
      decide (effectiveTime s now < r.expiresAt)).reverse

def readClaim (s : Store) (now : Timestamp) (c : ClaimId) : ClaimState :=
  match s.graph.leaseOf c with
  | none => .unknown
  | some lease =>
    match s.graph.claims.find? fun r => r.claim == c && r.status == .retired with
    | some r =>
      if s.graph.claimKnown r.eventId then .transferred lease r.eventId else .released lease
    | none => if effectiveTime s now < lease.expiresAt then .live lease else .expired lease

private theorem liveKind_iff (s : Store) (k : KindName) (n : NodeId) :
    liveKind s k n = true ↔ ∃ r, readNode s n = some r ∧ r.kind = k ∧ r.retired = false := by
  unfold liveKind
  cases readNode s n <;> simp

theorem mem_available (s : Store) (h : Inv s) (now : Timestamp) (k : KindName) (n : NodeId) :
    n ∈ available s now k ↔
      (∃ r, readNode s n = some r ∧ r.kind = k ∧ r.retired = false) ∧
        holderOf s now n = none := by
  simp only [available, List.mem_reverse, List.mem_map, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq, liveKind_iff, Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨r, ⟨_, ⟨_, live⟩, free⟩, rfl⟩
    exact ⟨live, free⟩
  · rintro ⟨live, free⟩
    have ⟨q, read, _⟩ := live
    have listed : NodeListed s.graph n := Classical.byContradiction fun no => by
      rw [(read_node_unknown_iff s h n).mpr no] at read
      cases read
    obtain ⟨r, hr, rfl⟩ := listed
    obtain ⟨b, hb, hn, _, hid⟩ := h.nodeBorn r hr
    exact ⟨b, ⟨hb, ⟨hid, by rw [hn]; exact live⟩, by rw [hn]; exact free⟩, hn⟩

theorem available_can_be_acquired (s : Store) (h : Inv s) (now : Timestamp) (k : KindName)
    (n : NodeId) (listed : n ∈ available s now k) (holder : String) (x : Timestamp)
    (future : effectiveTime s now < x) :
    ValidRule s (effectiveTime s now) (.acquireClaim n holder x) := by
  obtain ⟨⟨r, read, _, live⟩, free⟩ := (mem_available s h now k n).mp listed
  have known : NodeListed s.graph n := Classical.byContradiction fun no => by
    rw [(read_node_unknown_iff s h n).mpr no] at read
    cases read
  have open_ : ¬ NodeGone s.graph n := fun gone => by
    rw [(read_node_retired_iff s n r read).2.mpr gone] at live
    cases live
  exact .acquireClaim n holder x ⟨known, open_⟩ future
    ((nodeHeld_iff _ _ _).mp ((no_holder_iff_free s h now n).mp free))

private theorem other_rows_newest_first (s : Store) (h : Reachable s) :
    (s.graph.nodes.Pairwise fun newer older => older.eventId < newer.eventId) ∧
      s.graph.claims.Pairwise fun newer older =>
        newer.status = .leased → older.status = .leased → older.eventId < newer.eventId := by
  induction h with
  | genesis t0 => exact ⟨.nil, .nil⟩
  | step s s' ts op before accepted ih =>
    have inv := reachable_inv s before
    obtain ⟨hv, rfl⟩ := (step_ok_iff _ _ _ _).mp accepted
    have next := nextId_toNat s hv.idFree
    have newer : ∀ id : EventId, id.toNat ≤ s.lastId.toNat → id < s.lastId + 1 := by
      intro id hid
      rw [UInt64.lt_iff_toNat_lt, next]
      omega
    have ns := fun r hr => newer _ (inv.nodeIds r hr).2
    have cs := fun r hr => newer _ (inv.claimIds r hr).2
    cases hv.rule with
    | createNode _ _ _ => exact ⟨List.pairwise_cons.mpr ⟨ns, ih.1⟩, ih.2⟩
    | labelNode _ _ _ _ _ => exact ⟨List.pairwise_cons.mpr ⟨ns, ih.1⟩, ih.2⟩
    | retireNode _ _ => exact ⟨List.pairwise_cons.mpr ⟨ns, ih.1⟩, ih.2⟩
    | labelEdge _ _ _ _ _ ends _ _ _ => simp only [apply, applyGraph, ends]; exact ih
    | retireEdge _ listed _ =>
      obtain ⟨_, _, ends⟩ := edgeEndpoints_of_listed listed
      simp only [apply, applyGraph, ends]
      exact ih
    | acquireClaim _ _ _ _ _ _ =>
      exact ⟨ih.1, List.pairwise_cons.mpr ⟨fun r hr _ _ => cs r hr, ih.2⟩⟩
    | retireClaim _ _ lease _ =>
      simp only [apply, applyGraph, lease]
      exact ⟨ih.1, List.pairwise_cons.mpr ⟨fun r hr _ _ => cs r hr, ih.2⟩⟩
    | transferClaim _ _ _ _ lease _ _ _ _ =>
      simp only [apply, applyGraph, lease]
      refine ⟨ih.1, List.pairwise_cons.mpr ⟨fun r hr _ leased => ?_,
        List.pairwise_cons.mpr ⟨fun r hr _ _ => cs r hr, ih.2⟩⟩⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · simp [retiredRow] at leased
      · exact cs r hr
    | _ => exact ih

theorem available_ascending (s : Store) (h : Reachable s) (now : Timestamp) (k : KindName) :
    (available s now k).Pairwise (· < ·) := by
  unfold available
  rw [List.pairwise_reverse, List.pairwise_map, List.pairwise_filter]
  refine (other_rows_newest_first s h).1.imp fun lt ha hb => ?_
  simp only [Bool.and_eq_true, beq_iff_eq] at ha hb
  rw [← ha.1.1, ← hb.1.1]
  exact lt

theorem mem_claims_of (s : Store) (now : Timestamp) (holder : String) (r : ClaimRow) :
    r ∈ claimsOf s now holder ↔
      LiveLease s.graph (effectiveTime s now) r ∧ r.holder = holder := by
  simp only [claimsOf, List.mem_reverse, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', not_iff_false (claimRetired_iff _ _), decide_eq_true_eq, LiveLease]
  constructor
  · rintro ⟨a, ⟨⟨b, c⟩, d⟩, e⟩; exact ⟨⟨a, c, d, e⟩, b⟩
  · rintro ⟨⟨a, c, d, e⟩, b⟩; exact ⟨a, ⟨⟨b, c⟩, d⟩, e⟩

theorem claims_of_ascending (s : Store) (h : Reachable s) (now : Timestamp) (holder : String) :
    (claimsOf s now holder).Pairwise fun a b => a.claim < b.claim := by
  unfold claimsOf
  rw [List.pairwise_reverse]
  refine List.Pairwise.imp_of_mem ?_ ((other_rows_newest_first s h).2.filter _)
  intro a b ha hb lt
  simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at ha hb
  have inv := reachable_inv s h
  rw [inv.claimNamed a ha.1 ha.2.1.1.2, inv.claimNamed b hb.1 hb.2.1.1.2]
  exact lt ha.2.1.1.2 hb.2.1.1.2

private theorem retired_row_none_iff (g : Graph KindName) (c : ClaimId) :
    (g.claims.find? fun r => r.claim == c && r.status == .retired) = none ↔ ¬ ClaimGone g c := by
  simp only [List.find?_eq_none, Bool.and_eq_true, beq_iff_eq, ClaimGone, not_exists, not_and]

theorem claim_unknown_iff (s : Store) (h : Inv s) (now : Timestamp) (c : ClaimId) :
    readClaim s now c = .unknown ↔ ¬ ClaimListed s.graph c := by
  have known := claimKnown_lease s h c
  rw [← claimKnown_iff, ← known]
  unfold readClaim
  cases s.graph.leaseOf c with
  | none => simp
  | some lease => repeat' split
                  all_goals simp_all

private theorem lease_of_iff (s : Store) (h : Inv s) (c : ClaimId) (r : ClaimRow) :
    s.graph.leaseOf c = some r ↔ r ∈ s.graph.claims ∧ r.claim = c ∧ r.status = .leased := by
  refine ⟨leaseOf_some, ?_⟩
  rintro ⟨hr, hc, leased⟩
  have known := claimKnown_lease s h c
  rw [(claimKnown_iff _ _).mpr ⟨r, hr, hc⟩] at known
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp known
  obtain ⟨hm, hqc, hql⟩ := leaseOf_some hq
  rw [hq, lease_row_unique s h q r hm hr (hqc.trans hc.symm) hql leased]

theorem claim_live_iff (s : Store) (h : Inv s) (now : Timestamp) (c : ClaimId) (r : ClaimRow) :
    readClaim s now c = .live r ↔ LiveLease s.graph (effectiveTime s now) r ∧ r.claim = c := by
  constructor
  · intro read
    unfold readClaim at read
    split at read
    · cases read
    · rename_i lease hl
      split at read
      · split at read <;> cases read
      · rename_i open_
        split at read
        · rename_i time
          cases read
          obtain ⟨hm, hc, leased⟩ := leaseOf_some hl
          exact ⟨⟨hm, leased, by rw [hc]; exact (retired_row_none_iff _ _).mp open_, time⟩, hc⟩
        · cases read
  · rintro ⟨⟨hm, leased, open_, time⟩, hc⟩
    rw [hc] at open_
    simp only [readClaim, (lease_of_iff s h c r).mpr ⟨hm, hc, leased⟩,
      (retired_row_none_iff _ _).mpr open_, time, ite_true]

theorem claim_expired_iff (s : Store) (h : Inv s) (now : Timestamp) (c : ClaimId) (r : ClaimRow) :
    readClaim s now c = .expired r ↔
      r ∈ s.graph.claims ∧ r.claim = c ∧ r.status = .leased ∧ ¬ ClaimGone s.graph c ∧
        r.expiresAt ≤ effectiveTime s now := by
  constructor
  · intro read
    unfold readClaim at read
    split at read
    · cases read
    · rename_i lease hl
      split at read
      · split at read <;> cases read
      · rename_i open_
        split at read
        · cases read
        · rename_i time
          cases read
          obtain ⟨hm, hc, leased⟩ := leaseOf_some hl
          exact ⟨hm, hc, leased, (retired_row_none_iff _ _).mp open_, Int.not_lt.mp time⟩
  · rintro ⟨hm, hc, leased, open_, time⟩
    simp only [readClaim, (lease_of_iff s h c r).mpr ⟨hm, hc, leased⟩,
      (retired_row_none_iff _ _).mpr open_, Int.not_lt.mpr time, ite_false]

theorem live_claim_holds_node (s : Store) (h : Inv s) (now : Timestamp) (c : ClaimId)
    (r : ClaimRow) (live : readClaim s now c = .live r) : holderOf s now r.node = some r :=
  (holder_iff s h now r.node r).mpr ⟨((claim_live_iff s h now c r).mp live).1, rfl⟩

theorem claim_after_release (s s' : Store) (h : Inv s) (ts : Timestamp) (c : ClaimId)
    (hs : step s ts (.retireClaim c) = .ok s') :
    ∃ lease, s.graph.leaseOf c = some lease ∧ ∀ now, readClaim s' now c = .released lease := by
  obtain ⟨hv, rfl⟩ := (step_ok_iff _ _ _ _).mp hs
  have fresh := (next_id_fresh s h hv.idFree).2.2
  cases hv.rule with
  | retireClaim _ lease hl open_ =>
    refine ⟨lease, hl, fun now => ?_⟩
    obtain ⟨hm, hc, _⟩ := leaseOf_some hl
    have other : c ≠ s.lastId + 1 := fun e => fresh ⟨lease, hm, hc.trans e⟩
    have unknown : s.graph.claimKnown (s.lastId + 1) = false :=
      (not_iff_false (claimKnown_iff _ _)).mpr fresh
    have graph : (apply s ts (.retireClaim c)).graph.claims =
        retiredRow (s.lastId + 1) lease :: s.graph.claims := by
      simp only [apply, applyGraph, hl]
    have lease' : (apply s ts (.retireClaim c)).graph.leaseOf c = some lease := by
      rw [← hl]
      simp [Graph.leaseOf, graph, retiredRow]
    have known' : (apply s ts (.retireClaim c)).graph.claimKnown (s.lastId + 1) = false := by
      rw [← unknown]
      simp [Graph.claimKnown, graph, retiredRow, hc, other]
    simp only [readClaim, lease']
    rw [graph]
    simp only [List.find?_cons, retiredRow, hc, beq_self_eq_true, Bool.and_self]
    simp [known']

theorem claim_after_transfer (s s' : Store) (h : Inv s) (ts : Timestamp) (c : ClaimId)
    (holder : String) (x : Timestamp) (hs : step s ts (.transferClaim c holder x) = .ok s') :
    ∃ lease, s.graph.leaseOf c = some lease ∧
      ∀ now, readClaim s' now c = .transferred lease (s.lastId + 1) := by
  obtain ⟨hv, rfl⟩ := (step_ok_iff _ _ _ _).mp hs
  have fresh := (next_id_fresh s h hv.idFree).2.2
  cases hv.rule with
  | transferClaim _ _ _ lease hl _ _ _ _ =>
    refine ⟨lease, hl, fun now => ?_⟩
    obtain ⟨hm, hc, _⟩ := leaseOf_some hl
    have other : ¬ s.lastId + 1 = c := fun e => fresh ⟨lease, hm, hc.trans e.symm⟩
    have graph : (apply s ts (.transferClaim c holder x)).graph.claims =
        ⟨s.lastId + 1, s.lastId + 1, lease.node, holder, .leased, x⟩ ::
          retiredRow (s.lastId + 1) lease :: s.graph.claims := by
      simp only [apply, applyGraph, hl]
    have lease' : (apply s ts (.transferClaim c holder x)).graph.leaseOf c = some lease := by
      rw [← hl]
      simp [Graph.leaseOf, graph, retiredRow, other]
    have known' : (apply s ts (.transferClaim c holder x)).graph.claimKnown (s.lastId + 1) =
        true := by
      simp [Graph.claimKnown, graph]
    simp only [readClaim, lease']
    rw [graph]
    simp only [List.find?_cons, retiredRow, hc, beq_self_eq_true, Bool.and_self,
      beq_false_of_ne other, Bool.false_and]
    simp [known']

private theorem find_same_claim {a b : List ClaimRow} {c : ClaimId}
    (same : a.filter (·.claim == c) = b.filter (·.claim == c)) (p : ClaimRow → Bool) :
    a.find? (fun r => r.claim == c && p r) = b.find? fun r => r.claim == c && p r := by
  have split : ∀ l : List ClaimRow,
      l.find? (fun r => r.claim == c && p r) = (l.filter (·.claim == c)).find? p := by
    intro l
    induction l with
    | nil => rfl
    | cons r rest ih =>
      cases hc : r.claim == c <;> cases hp : p r <;>
        simp only [List.find?_cons, List.filter_cons, hc, hp, ih, Bool.and_true, Bool.and_false,
          Bool.false_and, ite_true, Bool.false_eq_true, ite_false]
  rw [split, split, same]

theorem closed_claim_final (s s' : Store) (h : Inv s) (ts : Timestamp) (op : Op KindName)
    (hs : step s ts op = .ok s') (c : ClaimId) (closed : ClaimGone s.graph c)
    (now later : Timestamp) : readClaim s' later c = readClaim s now c := by
  have same := retired_claim_frozen s s' h ts op hs c closed
  have lease : s'.graph.leaseOf c = s.graph.leaseOf c :=
    find_same_claim same fun r => r.status == .leased
  have gone := find_same_claim same fun r => r.status == .retired
  unfold readClaim
  rw [lease, gone]
  split
  · rfl
  · cases found : s.graph.claims.find? (fun r => r.claim == c && r.status == .retired) with
    | none => exact absurd closed ((retired_row_none_iff _ _).mp found)
    | some r =>
      have hr := List.mem_of_find?_eq_some found
      have known : s'.graph.claimKnown r.eventId = s.graph.claimKnown r.eventId := by
        cases old : s.graph.claimKnown r.eventId with
        | true =>
          obtain ⟨_, _, _, cs, _, _, _, _, hc, _⟩ := step_appends s s' ts op hs
          obtain ⟨q, hq, he⟩ := (claimKnown_iff _ _).mp old
          exact (claimKnown_iff _ _).mpr ⟨q, by rw [hc]; exact List.mem_append_right _ hq, he⟩
        | false =>
          have unlisted := (not_iff_false (claimKnown_iff _ _)).mp old
          have hv := ((step_ok_iff _ _ _ _).mp hs).1
          have next := nextId_toNat s hv.idFree
          have notNext : r.eventId ≠ s.lastId + 1 := fun e => by
            have := (h.claimIds r hr).2
            rw [e, next] at this
            omega
          have untouched : r.eventId ∉ op.claimTargets (s.lastId + 1) := by
            cases hv.rule with
            | acquireClaim _ _ _ _ _ _ => simpa [Op.claimTargets] using notNext
            | retireClaim _ q hl _ =>
              obtain ⟨hm, hc, _⟩ := leaseOf_some hl
              simp only [Op.claimTargets, List.mem_singleton]
              exact fun e => unlisted ⟨q, hm, hc.trans e.symm⟩
            | transferClaim _ _ _ q hl _ _ _ _ =>
              obtain ⟨hm, hc, _⟩ := leaseOf_some hl
              simp only [Op.claimTargets, List.mem_cons, List.not_mem_nil, or_false, not_or]
              exact ⟨fun e => unlisted ⟨q, hm, hc.trans e.symm⟩, notNext⟩
            | _ => simp [Op.claimTargets]
          have rows := (step_changes_only_target s s' ts op hs).2.2.2 r.eventId untouched
          refine (not_iff_false (claimKnown_iff _ _)).mpr ?_
          rintro ⟨q, hq, he⟩
          have : q ∈ s'.graph.claims.filter (·.claim == r.eventId) :=
            List.mem_filter.mpr ⟨hq, by simp [he]⟩
          rw [rows] at this
          exact unlisted ⟨q, (List.mem_filter.mp this).1, he⟩
      simp only [known]

end RevisedAlgebra
