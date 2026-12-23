import R1Rules
set_option linter.unusedSimpArgs false

namespace RevisedAlgebra

def Op.kindTarget {L : Type} : Op L → Option L
  | .addKind k => some k
  | .retireKind k => some k
  | _ => none

def Op.nodeTarget {L : Type} (id : EventId) : Op L → Option NodeId
  | .createNode _ _ => some id
  | .labelNode n _ _ => some n
  | .retireNode n => some n
  | _ => none

def Op.edgeTarget {L : Type} (id : EventId) : Op L → Option EdgeId
  | .createEdge _ _ _ => some id
  | .labelEdge e _ => some e
  | .retireEdge e => some e
  | _ => none

def Op.claimTargets {L : Type} (id : EventId) : Op L → List ClaimId
  | .acquireClaim _ _ _ => [id]
  | .retireClaim c => [c]
  | .transferClaim o _ _ => [o, id]
  | _ => []

def Op.rowCount {L : Type} : Op L → Nat
  | .transferClaim _ _ _ => 2
  | _ => 1

theorem retired_kind_frozen (s s' : State KindName) (ts : Timestamp) (op : Op KindName)
    (hs : step s ts op = .ok s') (k : KindName) (gone : KindIs s.kinds k .retire) :
    s'.kinds.filter (·.kind == k) = s.kinds.filter (·.kind == k) := by
  obtain ⟨hv, rfl⟩ := (step_ok_iff s s' ts op).mp hs
  cases hv.rule with
  | addKind j fresh =>
    have : j ≠ k := by rintro rfl; exact fresh (listed_of_kindIs gone)
    simp [apply, applyKinds, this]
  | retireKind j active =>
    have : j ≠ k := by rintro rfl; exact active.2 gone
    simp [apply, applyKinds, this]
  | _ => rfl

theorem retired_node_frozen (s s' : State KindName) (inv : Inv s) (ts : Timestamp)
    (op : Op KindName) (hs : step s ts op = .ok s') (n : NodeId) (gone : NodeGone s.graph n) :
    s'.graph.nodes.filter (·.node == n) = s.graph.nodes.filter (·.node == n) := by
  obtain ⟨hv, rfl⟩ := (step_ok_iff s s' ts op).mp hs
  cases hv.rule with
  | createNode k v active =>
    have : s.lastId + 1 ≠ n := by
      rintro rfl
      obtain ⟨r, hr, hn, _⟩ := gone
      exact (next_id_fresh s inv hv.idFree).1 ⟨r, hr, hn⟩
    simp [apply, applyGraph, this]
  | labelNode m k v active live =>
    have : m ≠ n := by rintro rfl; exact live.2 gone
    simp [apply, applyGraph, this]
  | labelEdge e k a b active ends => simp [apply, applyGraph, ends]
  | retireNode m live =>
    have : m ≠ n := by rintro rfl; exact live.2 gone
    simp [apply, applyGraph, this]
  | retireEdge e listed open_ =>
    obtain ⟨a, b, ends⟩ := edgeEndpoints_of_listed listed
    simp [apply, applyGraph, ends]
  | retireClaim c old lease => simp [apply, applyGraph, lease]
  | transferClaim o h x old lease => simp [apply, applyGraph, lease]
  | _ => rfl

theorem retired_edge_frozen (s s' : State KindName) (inv : Inv s) (ts : Timestamp)
    (op : Op KindName) (hs : step s ts op = .ok s') (e : EdgeId) (gone : EdgeGone s.graph e) :
    s'.graph.edges.filter (·.edge == e) = s.graph.edges.filter (·.edge == e) := by
  obtain ⟨hv, rfl⟩ := (step_ok_iff s s' ts op).mp hs
  cases hv.rule with
  | createEdge a b k active =>
    have : s.lastId + 1 ≠ e := by
      rintro rfl
      obtain ⟨r, hr, hn, _⟩ := gone
      exact (next_id_fresh s inv hv.idFree).2.1 ⟨r, hr, hn⟩
    simp [apply, applyGraph, this]
  | labelEdge m k a b active ends open_ =>
    have : m ≠ e := by rintro rfl; exact open_ gone
    simp [apply, applyGraph, ends, this]
  | retireEdge m listed open_ =>
    have : m ≠ e := by rintro rfl; exact open_ gone
    obtain ⟨a, b, ends⟩ := edgeEndpoints_of_listed listed
    simp [apply, applyGraph, ends, this]
  | retireClaim c old lease => simp [apply, applyGraph, lease]
  | transferClaim o h x old lease => simp [apply, applyGraph, lease]
  | _ => rfl

theorem retired_claim_frozen (s s' : State KindName) (inv : Inv s) (ts : Timestamp)
    (op : Op KindName) (hs : step s ts op = .ok s') (c : ClaimId) (gone : ClaimGone s.graph c) :
    s'.graph.claims.filter (·.claim == c) = s.graph.claims.filter (·.claim == c) := by
  obtain ⟨hv, rfl⟩ := (step_ok_iff s s' ts op).mp hs
  have listed : ClaimListed s.graph c := by
    obtain ⟨r, hr, hc, _⟩ := gone
    exact ⟨r, hr, hc⟩
  have fresh := (next_id_fresh s inv hv.idFree).2.2
  cases hv.rule with
  | labelEdge e k a b active ends => simp [apply, applyGraph, ends]
  | retireEdge e known open_ =>
    obtain ⟨a, b, ends⟩ := edgeEndpoints_of_listed known
    simp [apply, applyGraph, ends]
  | acquireClaim n h x live =>
    have : s.lastId + 1 ≠ c := by rintro rfl; exact fresh listed
    simp [apply, applyGraph, this]
  | retireClaim m old lease open_ =>
    have : m ≠ c := by rintro rfl; exact open_ gone
    have h2 := (leaseOf_some lease).2.1
    simp [apply, applyGraph, lease, retiredRow, h2, this]
  | transferClaim o h x old lease open_ node current =>
    have a : o ≠ c := by rintro rfl; exact open_ gone
    have b : s.lastId + 1 ≠ c := by rintro rfl; exact fresh listed
    have h2 := (leaseOf_some lease).2.1
    simp [apply, applyGraph, lease, retiredRow, h2, a, b]
  | _ => rfl

theorem one_live_lease_per_node (s : State KindName) (h : Inv s) (ts : Timestamp)
    (now : s.lastTime ≤ ts) (r₁ r₂ : ClaimRow) (h₁ : LiveLease s.graph ts r₁)
    (h₂ : LiveLease s.graph ts r₂) (same : r₁.node = r₂.node) : r₁ = r₂ := by
  rcases pairwise_split h.oneLease h₁.1 h₂.1 with e | hr | hr
  · exact e
  · rcases hr h₁.2.1 h₂.2.1 same with g | g
    · exact absurd g h₂.2.2.1
    · exact absurd h₂.2.2.2 (Int.not_lt.mpr (Int.le_trans g now))
  · rcases hr h₂.2.1 h₁.2.1 same.symm with g | g
    · exact absurd g h₁.2.2.1
    · exact absurd h₁.2.2.2 (Int.not_lt.mpr (Int.le_trans g now))

theorem edge_endpoints_fixed (s : State KindName) (h : Inv s) (r₁ r₂ : EdgeRow KindName)
    (h₁ : r₁ ∈ s.graph.edges) (h₂ : r₂ ∈ s.graph.edges) (same : r₁.edge = r₂.edge) :
    r₁.src = r₂.src ∧ r₁.dst = r₂.dst := by
  rcases pairwise_split h.edgeLife h₁ h₂ with e | hr | hr
  · subst e; exact ⟨rfl, rfl⟩
  · exact (hr same).2
  · exact ⟨(hr same.symm).2.1.symm, (hr same.symm).2.2.symm⟩

theorem lease_row_unique (s : State KindName) (h : Inv s) (r₁ r₂ : ClaimRow)
    (h₁ : r₁ ∈ s.graph.claims) (h₂ : r₂ ∈ s.graph.claims) (same : r₁.claim = r₂.claim)
    (l₁ : r₁.status = .leased) (l₂ : r₂.status = .leased) : r₁ = r₂ := by
  rcases pairwise_split h.claimLife h₁ h₂ with e | hr | hr
  · exact e
  · have := (hr same).2; rw [this] at l₁; simp [retiredRow] at l₁
  · have := (hr same.symm).2; rw [this] at l₂; simp [retiredRow] at l₂

theorem lease_id_is_event_id (s : State KindName) (h : Inv s) (r : ClaimRow)
    (hr : r ∈ s.graph.claims) (lease : r.status = .leased) : r.claim = r.eventId :=
  h.claimNamed r hr lease

theorem node_id_is_event_id (s : State KindName) (h : Inv s) (n : NodeId)
    (listed : NodeListed s.graph n) :
    ∃ r ∈ s.graph.nodes, r.node = n ∧ r.eventId = n ∧ r.entry ≠ .retired := by
  obtain ⟨r, hr, rfl⟩ := listed
  obtain ⟨b, hb, hn, live, he⟩ := h.nodeBorn r hr
  exact ⟨b, hb, hn, he.trans hn, live⟩

theorem edge_id_is_event_id (s : State KindName) (h : Inv s) (e : EdgeId)
    (listed : EdgeListed s.graph e) :
    ∃ r ∈ s.graph.edges, r.edge = e ∧ r.eventId = e ∧ r.entry ≠ .retired := by
  obtain ⟨r, hr, rfl⟩ := listed
  obtain ⟨b, hb, hn, live, he⟩ := h.edgeBorn r hr
  exact ⟨b, hb, hn, he.trans hn, live⟩

theorem claim_id_is_event_id (s : State KindName) (h : Inv s) (c : ClaimId)
    (listed : ClaimListed s.graph c) :
    ∃ r ∈ s.graph.claims, r.claim = c ∧ r.eventId = c ∧ r.status = .leased := by
  obtain ⟨r, hr, rfl⟩ := listed
  obtain ⟨b, hb, hc, live⟩ := h.claimBorn r hr
  exact ⟨b, hb, hc, (h.claimNamed b hb live).symm.trans hc, live⟩

theorem step_appends (s s' : State KindName) (ts : Timestamp) (op : Op KindName)
    (hs : step s ts op = .ok s') :
    ∃ ks ns es cs,
      s'.events = ⟨s.lastId + 1, ts⟩ :: s.events ∧
      s'.kinds = ks ++ s.kinds ∧ s'.graph.nodes = ns ++ s.graph.nodes ∧
      s'.graph.edges = es ++ s.graph.edges ∧ s'.graph.claims = cs ++ s.graph.claims ∧
      (∀ r ∈ ks, r.eventId = s.lastId + 1) ∧ (∀ r ∈ ns, r.eventId = s.lastId + 1) ∧
      (∀ r ∈ es, r.eventId = s.lastId + 1) ∧ (∀ r ∈ cs, r.eventId = s.lastId + 1) ∧
      ks.length + ns.length + es.length + cs.length = op.rowCount := by
  obtain ⟨hv, rfl⟩ := (step_ok_iff s s' ts op).mp hs
  cases hv.rule with
  | addKind k _ => exact ⟨[_], [], [], [], rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp, by simp, rfl⟩
  | retireKind k _ => exact ⟨[_], [], [], [], rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp, by simp, rfl⟩
  | createNode k v _ => exact ⟨[], [_], [], [], rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp, by simp, rfl⟩
  | labelNode n k v _ _ => exact ⟨[], [_], [], [], rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp, by simp, rfl⟩
  | retireNode n _ => exact ⟨[], [_], [], [], rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp, by simp, rfl⟩
  | createEdge a b k _ _ _ => exact ⟨[], [], [_], [], rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp, by simp, rfl⟩
  | labelEdge e k a b _ ends _ _ _ =>
    exact ⟨[], [], [⟨s.lastId + 1, e, a, b, .linked k⟩], [], rfl, rfl,
      by simp [apply, applyGraph, ends], by simp [apply, applyGraph, ends],
      by simp [apply, applyGraph, ends], by simp, by simp, by simp, by simp, rfl⟩
  | retireEdge e listed _ =>
    obtain ⟨a, b, ends⟩ := edgeEndpoints_of_listed listed
    exact ⟨[], [], [⟨s.lastId + 1, e, a, b, .retired⟩], [], rfl, rfl,
      by simp [apply, applyGraph, ends], by simp [apply, applyGraph, ends],
      by simp [apply, applyGraph, ends], by simp, by simp, by simp, by simp, rfl⟩
  | acquireClaim n h x _ _ _ => exact ⟨[], [], [], [_], rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp, by simp, rfl⟩
  | retireClaim c old lease _ =>
    exact ⟨[], [], [], [retiredRow (s.lastId + 1) old], rfl, rfl, by simp [apply, applyGraph, lease],
      by simp [apply, applyGraph, lease], by simp [apply, applyGraph, lease],
      by simp, by simp, by simp, by simp [retiredRow], rfl⟩
  | transferClaim o h x old lease _ _ _ _ =>
    exact ⟨[], [], [], [⟨s.lastId + 1, s.lastId + 1, old.node, h, .leased, x⟩,
      retiredRow (s.lastId + 1) old], rfl, rfl, by simp [apply, applyGraph, lease],
      by simp [apply, applyGraph, lease], by simp [apply, applyGraph, lease],
      by simp, by simp, by simp, by simp [retiredRow], rfl⟩

structure TablesApart (s : State KindName) : Prop where
  nodeEdge : ∀ a ∈ s.graph.nodes, ∀ b ∈ s.graph.edges, a.eventId ≠ b.eventId
  nodeClaim : ∀ a ∈ s.graph.nodes, ∀ b ∈ s.graph.claims, a.eventId ≠ b.eventId
  edgeClaim : ∀ a ∈ s.graph.edges, ∀ b ∈ s.graph.claims, a.eventId ≠ b.eventId

theorem step_one_table (s s' : State KindName) (ts : Timestamp) (op : Op KindName)
    (hs : step s ts op = .ok s') :
    (s'.graph.edges = s.graph.edges ∧ s'.graph.claims = s.graph.claims) ∨
      (s'.graph.nodes = s.graph.nodes ∧ s'.graph.claims = s.graph.claims) ∨
      (s'.graph.nodes = s.graph.nodes ∧ s'.graph.edges = s.graph.edges) := by
  obtain ⟨hv, rfl⟩ := (step_ok_iff s s' ts op).mp hs
  cases hv.rule with
  | createNode _ _ _ => exact .inl ⟨rfl, rfl⟩
  | labelNode _ _ _ _ _ => exact .inl ⟨rfl, rfl⟩
  | retireNode _ _ => exact .inl ⟨rfl, rfl⟩
  | createEdge _ _ _ _ _ _ => exact .inr (.inl ⟨rfl, rfl⟩)
  | labelEdge _ _ _ _ _ ends _ _ _ => exact .inr (.inl (by simp [apply, applyGraph, ends]))
  | retireEdge _ listed _ =>
    obtain ⟨_, _, ends⟩ := edgeEndpoints_of_listed listed
    exact .inr (.inl (by simp [apply, applyGraph, ends]))
  | acquireClaim _ _ _ _ _ _ => exact .inr (.inr ⟨rfl, rfl⟩)
  | retireClaim _ _ lease _ => exact .inr (.inr (by simp [apply, applyGraph, lease]))
  | transferClaim _ _ _ _ lease _ _ _ _ => exact .inr (.inr (by simp [apply, applyGraph, lease]))
  | addKind _ _ => exact .inl ⟨rfl, rfl⟩
  | retireKind _ _ => exact .inl ⟨rfl, rfl⟩

theorem step_apart (s s' : State KindName) (inv : Inv s) (apart : TablesApart s) (ts : Timestamp)
    (op : Op KindName) (hs : step s ts op = .ok s') : TablesApart s' := by
  have room := ((step_ok_iff s s' ts op).mp hs).1.idFree
  have next := nextId_toNat s room
  have old : ∀ id : EventId, id.toNat ≤ s.lastId.toNat → s.lastId + 1 ≠ id := by
    rintro id low rfl
    omega
  have nI := fun r hr => old _ (inv.nodeIds r hr).2
  have eI := fun r hr => old _ (inv.edgeIds r hr).2
  have cI := fun r hr => old _ (inv.claimIds r hr).2
  obtain ⟨_, ns, es, cs, _, _, hn, he, hc, _, hns, hes, hcs, _⟩ := step_appends s s' ts op hs
  have nN : ∀ r ∈ s'.graph.nodes, r.eventId = s.lastId + 1 ∨ r ∈ s.graph.nodes := by
    rw [hn]; exact fun r hr => (List.mem_append.mp hr).imp (hns r) id
  have eN : ∀ r ∈ s'.graph.edges, r.eventId = s.lastId + 1 ∨ r ∈ s.graph.edges := by
    rw [he]; exact fun r hr => (List.mem_append.mp hr).imp (hes r) id
  have cN : ∀ r ∈ s'.graph.claims, r.eventId = s.lastId + 1 ∨ r ∈ s.graph.claims := by
    rw [hc]; exact fun r hr => (List.mem_append.mp hr).imp (hcs r) id
  rcases step_one_table s s' ts op hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨?_, ?_, fun a ha b hb => apart.edgeClaim a (h1 ▸ ha) b (h2 ▸ hb)⟩
    · intro a ha b hb
      rw [h1] at hb
      rcases nN a ha with e | ha
      · rw [e]; exact eI b hb
      · exact apart.nodeEdge a ha b hb
    · intro a ha b hb
      rw [h2] at hb
      rcases nN a ha with e | ha
      · rw [e]; exact cI b hb
      · exact apart.nodeClaim a ha b hb
  · refine ⟨?_, fun a ha b hb => apart.nodeClaim a (h1 ▸ ha) b (h2 ▸ hb), ?_⟩
    · intro a ha b hb
      rw [h1] at ha
      rcases eN b hb with e | hb
      · rw [e]; exact (nI a ha).symm
      · exact apart.nodeEdge a ha b hb
    · intro a ha b hb
      rw [h2] at hb
      rcases eN a ha with e | ha
      · rw [e]; exact cI b hb
      · exact apart.edgeClaim a ha b hb
  · refine ⟨fun a ha b hb => apart.nodeEdge a (h1 ▸ ha) b (h2 ▸ hb), ?_, ?_⟩
    · intro a ha b hb
      rw [h1] at ha
      rcases cN b hb with e | hb
      · rw [e]; exact (nI a ha).symm
      · exact apart.nodeClaim a ha b hb
    · intro a ha b hb
      rw [h2] at ha
      rcases cN b hb with e | hb
      · rw [e]; exact (eI a ha).symm
      · exact apart.edgeClaim a ha b hb

theorem reachable_apart (s : State KindName) (h : Reachable s) : TablesApart s := by
  induction h with
  | genesis t0 => constructor <;> simp [genesis]
  | step s s' ts op before accepted ih =>
    exact step_apart s s' (reachable_inv s before) ih ts op accepted

theorem id_names_one_entity (s : State KindName) (h : Reachable s) (id : UInt64) :
    ¬ (NodeListed s.graph id ∧ EdgeListed s.graph id) ∧
      ¬ (NodeListed s.graph id ∧ ClaimListed s.graph id) ∧
      ¬ (EdgeListed s.graph id ∧ ClaimListed s.graph id) := by
  have inv := reachable_inv s h
  have apart := reachable_apart s h
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨x, y⟩
  · obtain ⟨a, ha, _, ea, _⟩ := node_id_is_event_id s inv id x
    obtain ⟨b, hb, _, eb, _⟩ := edge_id_is_event_id s inv id y
    exact apart.nodeEdge a ha b hb (ea.trans eb.symm)
  · obtain ⟨a, ha, _, ea, _⟩ := node_id_is_event_id s inv id x
    obtain ⟨b, hb, _, eb, _⟩ := claim_id_is_event_id s inv id y
    exact apart.nodeClaim a ha b hb (ea.trans eb.symm)
  · obtain ⟨a, ha, _, ea, _⟩ := edge_id_is_event_id s inv id x
    obtain ⟨b, hb, _, eb, _⟩ := claim_id_is_event_id s inv id y
    exact apart.edgeClaim a ha b hb (ea.trans eb.symm)

theorem step_changes_only_target (s s' : State KindName) (ts : Timestamp) (op : Op KindName)
    (hs : step s ts op = .ok s') :
    (∀ k, op.kindTarget ≠ some k →
      s'.kinds.filter (·.kind == k) = s.kinds.filter (·.kind == k)) ∧
    (∀ n, op.nodeTarget (s.lastId + 1) ≠ some n →
      s'.graph.nodes.filter (·.node == n) = s.graph.nodes.filter (·.node == n)) ∧
    (∀ e, op.edgeTarget (s.lastId + 1) ≠ some e →
      s'.graph.edges.filter (·.edge == e) = s.graph.edges.filter (·.edge == e)) ∧
    (∀ c, c ∉ op.claimTargets (s.lastId + 1) →
      s'.graph.claims.filter (·.claim == c) = s.graph.claims.filter (·.claim == c)) := by
  obtain ⟨hv, rfl⟩ := (step_ok_iff s s' ts op).mp hs
  cases hv.rule with
  | labelEdge e k a b _ ends _ _ _ =>
    refine ⟨fun _ _ => rfl, fun _ _ => by simp [apply, applyGraph, ends], fun d hd => ?_,
      fun _ _ => by simp [apply, applyGraph, ends]⟩
    have : ¬ e = d := fun h => hd (congrArg some h)
    simp [apply, applyGraph, ends, this]
  | retireEdge e listed _ =>
    obtain ⟨a, b, ends⟩ := edgeEndpoints_of_listed listed
    refine ⟨fun _ _ => rfl, fun _ _ => by simp [apply, applyGraph, ends], fun d hd => ?_,
      fun _ _ => by simp [apply, applyGraph, ends]⟩
    have : ¬ e = d := fun h => hd (congrArg some h)
    simp [apply, applyGraph, ends, this]
  | retireClaim c old lease _ =>
    have h2 := (leaseOf_some lease).2.1
    refine ⟨fun _ _ => rfl, fun _ _ => by simp [apply, applyGraph, lease],
      fun _ _ => by simp [apply, applyGraph, lease], fun d hd => ?_⟩
    have : c ≠ d := by rintro rfl; simp [Op.claimTargets] at hd
    simp [apply, applyGraph, lease, retiredRow, h2, this]
  | transferClaim o h x old lease _ _ _ _ =>
    have h2 := (leaseOf_some lease).2.1
    refine ⟨fun _ _ => rfl, fun _ _ => by simp [apply, applyGraph, lease],
      fun _ _ => by simp [apply, applyGraph, lease], fun d hd => ?_⟩
    simp only [Op.claimTargets, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    have a := Ne.symm hd.1
    have b := Ne.symm hd.2
    simp [apply, applyGraph, lease, retiredRow, h2, a, b]
  | acquireClaim n h x _ _ _ =>
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun d hd => ?_⟩
    have : s.lastId + 1 ≠ d := by rintro rfl; simp [Op.claimTargets] at hd
    simp [apply, applyGraph, this]
  | _ =>
    refine ⟨fun _ h => ?_, fun _ h => ?_, fun _ h => ?_, fun _ _ => rfl⟩ <;>
      first
        | rfl
        | (simp only [Op.kindTarget, Op.nodeTarget, Op.edgeTarget, ne_eq, Option.some.injEq] at h
           simp [apply, applyGraph, applyKinds, h])

def Op.map {L M : Type} (f : L → M) : Op L → Op M
  | .addKind k => .addKind (f k)
  | .retireKind k => .retireKind (f k)
  | .createNode k v => .createNode (f k) v
  | .labelNode n k v => .labelNode n (f k) v
  | .retireNode n => .retireNode n
  | .createEdge a b k => .createEdge a b (f k)
  | .labelEdge e k => .labelEdge e (f k)
  | .retireEdge e => .retireEdge e
  | .acquireClaim n h x => .acquireClaim n h x
  | .retireClaim c => .retireClaim c
  | .transferClaim o h x => .transferClaim o h x

def NodeEntry.map {L M : Type} (f : L → M) : NodeEntry L → NodeEntry M
  | .labeled k v => .labeled (f k) v
  | .retired => .retired

def EdgeEntry.map {L M : Type} (f : L → M) : EdgeEntry L → EdgeEntry M
  | .linked k => .linked (f k)
  | .retired => .retired

def Graph.map {L M : Type} (f : L → M) (g : Graph L) : Graph M :=
  { nodes := g.nodes.map fun r => ⟨r.eventId, r.node, r.entry.map f⟩
    edges := g.edges.map fun r => ⟨r.eventId, r.edge, r.src, r.dst, r.entry.map f⟩
    claims := g.claims }

theorem entry_retired_map {L M : Type} (f : L → M) (e : NodeEntry L) :
    (e.map f).isRetired = e.isRetired := by cases e <;> rfl
theorem edge_entry_retired_map {L M : Type} (f : L → M) (e : EdgeEntry L) :
    (e.map f).isRetired = e.isRetired := by cases e <;> rfl

theorem edgeEndpoints_map {L M : Type} (f : L → M) (g : Graph L) (e : EdgeId) :
    (g.map f).edgeEndpoints e = g.edgeEndpoints e := by
  simp only [Graph.edgeEndpoints, Graph.map, List.find?_map, Function.comp_def, Option.map_map]

theorem graphRules_ignore_labels {L M : Type} (f : L → M) (g : Graph L) (ts : Timestamp)
    (op : Op L) : graphRules (g.map f) ts (op.map f) = graphRules g ts op := by
  have lease : ∀ c, (g.map f).leaseOf c = g.leaseOf c := fun _ => rfl
  have gone : ∀ c, (g.map f).claimRetired c = g.claimRetired c := fun _ => rfl
  have held : ∀ n, (g.map f).nodeHeld n ts = g.nodeHeld n ts := fun _ => rfl
  have nk : ∀ n, (g.map f).nodeKnown n = g.nodeKnown n := fun n => by
    simp [Graph.nodeKnown, Graph.map, List.any_map, Function.comp_def]
  have nr : ∀ n, (g.map f).nodeRetired n = g.nodeRetired n := fun n => by
    simp [Graph.nodeRetired, Graph.map, List.any_map, Function.comp_def, entry_retired_map]
  have ek : ∀ n, (g.map f).edgeKnown n = g.edgeKnown n := fun n => by
    simp [Graph.edgeKnown, Graph.map, List.any_map, Function.comp_def]
  have er : ∀ n, (g.map f).edgeRetired n = g.edgeRetired n := fun n => by
    simp [Graph.edgeRetired, Graph.map, List.any_map, Function.comp_def, edge_entry_retired_map]
  have es : ∀ e, (g.map f).storedEndpointRetired e = g.storedEndpointRetired e := fun e => by
    simp only [Graph.storedEndpointRetired, edgeEndpoints_map, nr]
  cases op <;> simp only [Op.map, graphRules, endpointRules, lease, gone, held, nk, nr, ek, er, es]

theorem applyGraph_ignores_labels {L M : Type} (f : L → M) (g : Graph L) (id : EventId)
    (op : Op L) : applyGraph id (g.map f) (op.map f) = (applyGraph id g op).map f := by
  have lease : ∀ c, (g.map f).leaseOf c = g.leaseOf c := fun _ => rfl
  cases op with
  | labelEdge e k => simp only [Op.map, applyGraph, edgeEndpoints_map]; split <;> rfl
  | retireEdge e => simp only [Op.map, applyGraph, edgeEndpoints_map]; split <;> rfl
  | retireClaim c => simp only [Op.map, applyGraph, lease]; split <;> rfl
  | transferClaim o h x => simp only [Op.map, applyGraph, lease]; split <;> rfl
  | _ => rfl

inductive Life where
  | live
  | retired
  deriving DecidableEq, Repr

structure EdgeFact where
  src : NodeId
  dst : NodeId
  life : Life
  deriving DecidableEq, Repr

structure ClaimFact where
  lease : ClaimRow
  life : Life
  deriving DecidableEq, Repr

structure Facts (L : Type) where
  kind : L → Option Life
  node : NodeId → Option Life
  edge : EdgeId → Option EdgeFact
  claim : ClaimId → Option ClaimFact
  latest : NodeId → Option ClaimId

def lifeOf (retired : Bool) : Life := if retired then .retired else .live

def facts {L : Type} [DecidableEq L] (s : State L) : Facts L :=
  { kind := fun k => if kindKnown s.kinds k then some (lifeOf (kindRetired s.kinds k)) else none
    node := fun n => if s.graph.nodeKnown n then some (lifeOf (s.graph.nodeRetired n)) else none
    edge := fun e => (s.graph.edges.find? fun r => r.edge == e).map fun r =>
      ⟨r.src, r.dst, lifeOf (s.graph.edgeRetired e)⟩
    claim := fun c => (s.graph.leaseOf c).map fun r => ⟨r, lifeOf (s.graph.claimRetired c)⟩
    latest := fun n =>
      (s.graph.claims.find? fun r => r.node == n && r.status == .leased).map ClaimRow.claim }

def setAt {K V : Type} [DecidableEq K] (m : K → Option V) (k : K) (v : V) : K → Option V :=
  fun j => if j = k then some v else m j

def emptyFacts {L : Type} : Facts L :=
  ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

def advance {L : Type} [DecidableEq L] (f : Facts L) (id : EventId) : Op L → Facts L
  | .addKind k => { f with kind := setAt f.kind k .live }
  | .retireKind k => { f with kind := setAt f.kind k .retired }
  | .createNode _ _ => { f with node := setAt f.node id .live }
  | .labelNode n _ _ => { f with node := setAt f.node n .live }
  | .retireNode n => { f with node := setAt f.node n .retired }
  | .createEdge a b _ => { f with edge := setAt f.edge id ⟨a, b, .live⟩ }
  | .labelEdge e _ =>
    match f.edge e with
    | none => f
    | some old => { f with edge := setAt f.edge e ⟨old.src, old.dst, .live⟩ }
  | .retireEdge e =>
    match f.edge e with
    | none => f
    | some old => { f with edge := setAt f.edge e ⟨old.src, old.dst, .retired⟩ }
  | .acquireClaim n h x =>
    { f with
      claim := setAt f.claim id ⟨⟨id, id, n, h, .leased, x⟩, .live⟩
      latest := setAt f.latest n id }
  | .retireClaim c =>
    match f.claim c with
    | none => f
    | some old => { f with claim := setAt f.claim c ⟨old.lease, .retired⟩ }
  | .transferClaim o h x =>
    match f.claim o with
    | none => f
    | some old =>
      { f with
        claim := setAt (setAt f.claim o ⟨old.lease, .retired⟩) id
          ⟨⟨id, id, old.lease.node, h, .leased, x⟩, .live⟩
        latest := setAt f.latest old.lease.node id }

def heldFact {L : Type} (f : Facts L) (n : NodeId) (ts : Timestamp) : Bool :=
  match f.latest n with
  | none => false
  | some c =>
    match f.claim c with
    | none => false
    | some r => r.life == .live && decide (ts < r.lease.expiresAt)

def factKindRules {L : Type} (f : Facts L) : Op L → Rules
  | .addKind k => [(.kindWasRetired, f.kind k == some .retired), (.kindExists, (f.kind k).isSome)]
  | .retireKind k =>
    [(.kindUnknown, (f.kind k).isNone), (.kindAlreadyRetired, f.kind k == some .retired)]
  | .createNode k _ => [(.kindInactive, f.kind k != some .live)]
  | .labelNode _ k _ => [(.kindInactive, f.kind k != some .live)]
  | .createEdge _ _ k => [(.kindInactive, f.kind k != some .live)]
  | .labelEdge _ k => [(.kindInactive, f.kind k != some .live)]
  | _ => []

def edgeRetiredFact {L : Type} (f : Facts L) (e : EdgeId) : Bool :=
  match f.edge e with | some r => r.life == .retired | none => false

def storedEndpointFact {L : Type} (f : Facts L) (e : EdgeId) : Bool :=
  match f.edge e with
  | none => false
  | some r => f.node r.src == some .retired || f.node r.dst == some .retired

def factEndpointRules {L : Type} (f : Facts L) (a b : NodeId) : Rules :=
  [(.endpointUnknown, (f.node a).isNone || (f.node b).isNone),
   (.endpointRetired, f.node a == some .retired || f.node b == some .retired)]

def factGraphRules {L : Type} (f : Facts L) (ts : Timestamp) : Op L → Rules
  | .addKind _ => []
  | .retireKind _ => []
  | .createNode _ _ => []
  | .labelNode n _ _ =>
    [(.nodeUnknown, (f.node n).isNone), (.nodeRetired, f.node n == some .retired)]
  | .retireNode n =>
    [(.nodeUnknown, (f.node n).isNone), (.nodeRetired, f.node n == some .retired)]
  | .createEdge a b _ => factEndpointRules f a b
  | .labelEdge e _ =>
    [(.edgeUnknown, (f.edge e).isNone),
     (.edgeRetired, edgeRetiredFact f e),
     (.endpointRetired, storedEndpointFact f e)]
  | .retireEdge e => [(.edgeUnknown, (f.edge e).isNone), (.edgeRetired, edgeRetiredFact f e)]
  | .acquireClaim n _ x =>
    [(.claimNodeUnknown, (f.node n).isNone),
     (.claimNodeRetired, f.node n == some .retired),
     (.expiryNotFuture, decide (x ≤ ts)),
     (.nodeHeld, heldFact f n ts)]
  | .retireClaim c =>
    match f.claim c with
    | none => [(.claimUnknown, true)]
    | some old => [(.claimAlreadyRetired, old.life == .retired)]
  | .transferClaim o _ x =>
    match f.claim o with
    | none => [(.claimUnknown, true)]
    | some old =>
      [(.claimAlreadyRetired, old.life == .retired),
       (.transferNodeRetired, f.node old.lease.node == some .retired),
       (.claimExpired, decide (old.lease.expiresAt ≤ ts)),
       (.expiryNotFuture, decide (x ≤ ts))]

def factCheck (s : State KindName) (f : Facts KindName) (ts : Timestamp) (op : Op KindName) :
    Option Reject :=
  firstBroken (limitRules s ts op ++ factKindRules f op ++ factGraphRules f ts op)

theorem nodeKnown_of_retired {L : Type} (g : Graph L) (n : NodeId) (h : g.nodeRetired n = true) :
    g.nodeKnown n = true := by
  obtain ⟨r, hr, hn, _⟩ := (nodeRetired_iff g n).mp h
  exact (nodeKnown_iff g n).mpr ⟨r, hr, hn⟩

theorem kindKnown_of_retired {L : Type} [DecidableEq L] (ks : List (KindRow L)) (k : L)
    (h : kindRetired ks k = true) : kindKnown ks k = true :=
  (kindKnown_iff ks k).mpr (listed_of_kindIs ((kindRetired_iff ks k).mp h))

theorem factKindRules_eq (s : State KindName) (op : Op KindName) :
    factKindRules (facts s) op = kindRules s.kinds op := by
  have key : ∀ k, ((facts s).kind k == some .retired) = kindRetired s.kinds k ∧
      ((facts s).kind k).isSome = kindKnown s.kinds k ∧
      ((facts s).kind k).isNone = !kindKnown s.kinds k ∧
      ((facts s).kind k != some .live) = (!kindKnown s.kinds k || kindRetired s.kinds k) := by
    intro k
    have := kindKnown_of_retired s.kinds k
    cases h1 : kindKnown s.kinds k <;> cases h2 : kindRetired s.kinds k <;>
      simp_all [facts, lifeOf]
  cases op <;> simp only [factKindRules, kindRules, key]

theorem heldFact_eq (s : State KindName) (h : Inv s) (n : NodeId) (ts : Timestamp)
    (now : s.lastTime ≤ ts) : heldFact (facts s) n ts = s.graph.nodeHeld n ts := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro hh
    unfold heldFact at hh
    cases hl : s.graph.claims.find? (fun r => r.node == n && r.status == .leased) with
    | none => simp [facts, hl] at hh
    | some r =>
      have hr := List.mem_of_find?_eq_some hl
      have hp := List.find?_some hl
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      cases hc : s.graph.leaseOf r.claim with
      | none => simp [facts, hl, hc] at hh
      | some q =>
        have hq := leaseOf_some hc
        have : r = q := lease_row_unique s h r q hr hq.1 hq.2.1.symm hp.2 hq.2.2
        subst this
        simp only [facts, hl, hc, Option.map_some, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at hh
        simp only [Graph.nodeHeld, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
          Bool.not_eq_true', decide_eq_true_eq]
        refine ⟨r, hr, ⟨⟨hp.1, hp.2⟩, ?_⟩, hh.2⟩
        cases hx : s.graph.claimRetired r.claim with
        | false => rfl
        | true => simp [hx, lifeOf] at hh
  · intro hh
    simp only [Graph.nodeHeld, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true', decide_eq_true_eq] at hh
    obtain ⟨q, hq, ⟨⟨hn, hs⟩, hg⟩, ht⟩ := hh
    cases hl : s.graph.claims.find? (fun r => r.node == n && r.status == .leased) with
    | none =>
      have := List.find?_eq_none.mp hl q hq
      simp [hn, hs] at this
    | some r =>
      have hr := List.mem_of_find?_eq_some hl
      have hp := List.find?_some hl
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      have eqn : r = q := by
        obtain ⟨_, as, bs, hsplit, hbefore⟩ := List.find?_eq_some_iff_append.mp hl
        rw [hsplit] at hq
        rcases List.mem_append.mp hq with ha | hb
        · have := hbefore q ha
          simp [hn, hs] at this
        · rcases List.mem_cons.mp hb with e | hb
          · exact e.symm
          · have pw := h.oneLease
            rw [hsplit] at pw
            have := (List.pairwise_cons.mp (List.pairwise_append.mp pw).2.1).1 q hb hp.2 hs
              (hp.1.trans hn.symm)
            rcases this with g | g
            · exact absurd ((claimRetired_iff _ _).mpr g) (by simp [hg])
            · exact absurd ht (Int.not_lt.mpr (Int.le_trans g now))
      subst eqn
      have hc : s.graph.leaseOf r.claim = some r := by
        cases hc : s.graph.leaseOf r.claim with
        | none =>
          have := List.find?_eq_none.mp hc r hr
          simp [hs] at this
        | some q =>
          have hq := leaseOf_some hc
          rw [lease_row_unique s h r q hr hq.1 hq.2.1.symm hs hq.2.2]
      simp [heldFact, facts, hl, hc, hg, lifeOf, ht]

theorem claimKnown_lease (s : State KindName) (h : Inv s) (c : ClaimId) :
    (s.graph.leaseOf c).isSome = s.graph.claimKnown c := by
  rw [Bool.eq_iff_iff, claimKnown_iff]
  constructor
  · intro hs
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
    have := leaseOf_some hr
    exact ⟨r, this.1, this.2.1⟩
  · rintro ⟨r, hr, hc⟩
    obtain ⟨b, hb, h1, h2⟩ := h.claimBorn r hr
    exact List.find?_isSome.mpr ⟨b, hb, by simp [h1, hc, h2]⟩

theorem edgeFact_endpoints (s : State KindName) (e : EdgeId) :
    ((facts s).edge e).map (fun r => (r.src, r.dst)) = s.graph.edgeEndpoints e := by
  simp only [facts, Graph.edgeEndpoints, Option.map_map, Function.comp_def]

theorem edgeFact_life (s : State KindName) (e : EdgeId) :
    edgeRetiredFact (facts s) e = s.graph.edgeRetired e ∧ ((facts s).edge e).isNone = !s.graph.edgeKnown e := by
  cases hf : s.graph.edges.find? (fun r => r.edge == e) with
  | none =>
    have := List.find?_eq_none.mp hf
    have hk : s.graph.edgeKnown e = false := by
      simp only [Graph.edgeKnown, List.any_eq_false]; exact this
    have hg : s.graph.edgeRetired e = false := by
      simp only [Graph.edgeRetired, List.any_eq_false]
      intro r hr; simp [this r hr]
    simp [edgeRetiredFact, facts, hf, hk, hg]
  | some r =>
    have hr := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    have hk : s.graph.edgeKnown e = true := List.any_eq_true.mpr ⟨r, hr, he⟩
    cases hg : s.graph.edgeRetired e <;> simp [edgeRetiredFact, facts, hf, hk, hg, lifeOf]

theorem factGraphRules_eq (s : State KindName) (h : Inv s) (ts : Timestamp) (now : s.lastTime ≤ ts)
    (op : Op KindName) : factGraphRules (facts s) ts op = graphRules s.graph ts op := by
  have node : ∀ n, ((facts s).node n == some .retired) = s.graph.nodeRetired n ∧
      ((facts s).node n).isNone = !s.graph.nodeKnown n := by
    intro n
    have := nodeKnown_of_retired s.graph n
    cases h1 : s.graph.nodeKnown n <;> cases h2 : s.graph.nodeRetired n <;>
      simp_all [facts, lifeOf]
  have life : ∀ b, (lifeOf b == Life.retired) = b := by intro b; cases b <;> rfl
  have stored : ∀ e, storedEndpointFact (facts s) e = s.graph.storedEndpointRetired e := by
    intro e
    simp only [storedEndpointFact, Graph.storedEndpointRetired, ← edgeFact_endpoints]
    cases (facts s).edge e with
    | none => rfl
    | some r => simp only [Option.map_some, node]
  cases op with
  | retireClaim c =>
    cases hl : s.graph.leaseOf c <;> simp [factGraphRules, graphRules, facts, hl, life]
  | transferClaim o h' x =>
    cases hl : s.graph.leaseOf o with
    | none => simp [factGraphRules, graphRules, facts, hl]
    | some old =>
      have : (facts s).claim o = some ⟨old, lifeOf (s.graph.claimRetired o)⟩ := by simp [facts, hl]
      simp only [factGraphRules, graphRules, this, hl, life, node]
  | _ =>
    simp only [factGraphRules, graphRules, factEndpointRules, endpointRules, node,
      stored, (edgeFact_life s _).1, (edgeFact_life s _).2, heldFact_eq s h _ ts now]

theorem factCheck_eq_check (s : State KindName) (h : Inv s) (ts : Timestamp) (op : Op KindName) :
    factCheck s (facts s) ts op = check s ts op := by
  by_cases now : s.lastTime ≤ ts
  · simp only [factCheck, check, rules, factKindRules_eq, factGraphRules_eq s h ts now]
  · have hc : decide (ts < s.lastTime) = true := by simpa using now
    simp only [factCheck, check, rules, limitRules, hc, List.cons_append, firstBroken]
    repeat' split
    all_goals simp_all

theorem facts_genesis (t0 : Timestamp) : facts (genesis t0 : State KindName) = emptyFacts := by
  simp [facts, genesis, emptyFacts, kindKnown, Graph.nodeKnown, Graph.leaseOf]

theorem facts_step (s s' : State KindName) (inv : Inv s) (ts : Timestamp) (op : Op KindName)
    (hs : step s ts op = .ok s') : facts s' = advance (facts s) (s.lastId + 1) op := by
  obtain ⟨hv, rfl⟩ := (step_ok_iff s s' ts op).mp hs
  obtain ⟨freshNode, freshEdge, fresh⟩ := next_id_fresh s inv hv.idFree
  cases hv.rule with
  | addKind k unused =>
    have hk : kindKnown s.kinds k = false := (not_iff_false (kindKnown_iff _ _)).mpr unused
    have hr : kindRetired s.kinds k = false :=
      (not_iff_false (kindRetired_iff _ _)).mpr fun g => unused (listed_of_kindIs g)
    simp only [facts, advance, Facts.mk.injEq, and_true]
    refine ⟨?_, rfl, rfl, rfl, rfl⟩
    funext j
    by_cases hj : j = k
    · subst hj
      have hr' : (s.kinds.any fun r => r.kind == j && r.action == .retire) = false := hr
      simp [apply, applyKinds, setAt, kindKnown, kindRetired, lifeOf, hr']
    · have hj' : ¬ k = j := (fun e => hj e.symm); have hb := beq_false_of_ne hj'
      simp [apply, applyKinds, setAt, kindKnown, kindRetired, hj, hj', hb]
  | retireKind k active =>
    simp only [facts, advance, Facts.mk.injEq, and_true]
    refine ⟨?_, rfl, rfl, rfl, rfl⟩
    funext j
    by_cases hj : j = k
    · subst hj
      simp [apply, applyKinds, setAt, kindKnown, kindRetired, lifeOf]
    · have hj' : ¬ k = j := (fun e => hj e.symm); have hb := beq_false_of_ne hj'
      simp [apply, applyKinds, setAt, kindKnown, kindRetired, hj, hj', hb]
  | createNode k v active =>
    generalize hid : s.lastId + 1 = n at freshNode
    have hr : (s.graph.nodes.any fun r => r.node == n && r.entry.isRetired) = false :=
      (not_iff_false (nodeRetired_iff _ _)).mpr fun ⟨r, hr, hn, _⟩ => freshNode ⟨r, hr, hn⟩
    simp only [facts, advance, hid, Facts.mk.injEq, and_true]
    refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    funext j
    by_cases hj : j = n
    · subst hj
      simp [apply, applyGraph, hid, setAt, Graph.nodeKnown, Graph.nodeRetired, lifeOf, hr,
        show (NodeEntry.labeled k v).isRetired = false from rfl]
    · have hj' : ¬ n = j := (fun e => hj e.symm); have hb := beq_false_of_ne hj'
      simp [apply, applyGraph, hid, setAt, Graph.nodeKnown, Graph.nodeRetired, hj, hj', hb]
  | labelNode n k v active live =>
    have hr : (s.graph.nodes.any fun r => r.node == n && r.entry.isRetired) = false :=
      (not_iff_false (nodeRetired_iff _ _)).mpr live.2
    simp only [facts, advance, Facts.mk.injEq, and_true]
    refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    funext j
    by_cases hj : j = n
    · subst hj
      simp [apply, applyGraph, setAt, Graph.nodeKnown, Graph.nodeRetired, lifeOf, hr,
        show (NodeEntry.labeled k v).isRetired = false from rfl]
    · have hj' : ¬ n = j := (fun e => hj e.symm); have hb := beq_false_of_ne hj'
      simp [apply, applyGraph, setAt, Graph.nodeKnown, Graph.nodeRetired, hj, hj', hb]
  | retireNode n live =>
    simp only [facts, advance, Facts.mk.injEq, and_true]
    refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    funext j
    by_cases hj : j = n
    · subst hj
      simp [apply, applyGraph, setAt, Graph.nodeKnown, Graph.nodeRetired, lifeOf,
        NodeEntry.isRetired]
    · have hj' : ¬ n = j := (fun e => hj e.symm); have hb := beq_false_of_ne hj'
      simp [apply, applyGraph, setAt, Graph.nodeKnown, Graph.nodeRetired, hj, hj', hb]
  | createEdge a b k active src dst =>
    generalize hid : s.lastId + 1 = e at freshEdge
    have hr : (s.graph.edges.any fun r => r.edge == e && r.entry.isRetired) = false :=
      (not_iff_false (edgeRetired_iff _ _)).mpr fun ⟨r, hr, hn, _⟩ => freshEdge ⟨r, hr, hn⟩
    simp only [facts, advance, hid, Facts.mk.injEq, and_true]
    refine ⟨rfl, rfl, ?_, rfl, rfl⟩
    funext j
    by_cases hj : j = e
    · subst hj
      simp [apply, applyGraph, hid, setAt, Graph.edgeRetired, lifeOf, hr,
        show (EdgeEntry.linked k).isRetired = false from rfl]
    · have hj' : ¬ e = j := (fun e => hj e.symm); have hb := beq_false_of_ne hj'
      simp [apply, applyGraph, hid, setAt, Graph.edgeRetired, hj, hj', hb]
  | labelEdge e k a b active ends open_ src dst =>
    have hr : (s.graph.edges.any fun r => r.edge == e && r.entry.isRetired) = false :=
      (not_iff_false (edgeRetired_iff _ _)).mpr open_
    have shape' : (apply s ts (.labelEdge e k)).graph =
        { s.graph with edges := ⟨s.lastId + 1, e, a, b, .linked k⟩ :: s.graph.edges } := by
      show applyGraph (s.lastId + 1) s.graph (.labelEdge e k) = _
      simp [applyGraph, ends]
    have hf : (facts s).edge e = some ⟨a, b, lifeOf (s.graph.edgeRetired e)⟩ := by
      simp only [Graph.edgeEndpoints, Option.map_eq_some_iff, Prod.mk.injEq] at ends
      obtain ⟨r, h1, rfl, rfl⟩ := ends
      simp [facts, h1]
    simp only [advance, hf]
    simp only [facts, shape', Facts.mk.injEq]
    refine ⟨rfl, rfl, ?_, rfl, trivial⟩
    funext j
    by_cases hj : j = e
    · subst hj
      simp [setAt, Graph.edgeRetired, lifeOf, hr,
        show (EdgeEntry.linked k).isRetired = false from rfl]
    · have hj' : ¬ e = j := (fun e => hj e.symm); have hb := beq_false_of_ne hj'
      simp [setAt, Graph.edgeRetired, hj, hj', hb]
  | retireEdge e listed open_ =>
    obtain ⟨a, b, ends⟩ := edgeEndpoints_of_listed listed
    have shape' : (apply s ts (.retireEdge e)).graph =
        { s.graph with edges := ⟨s.lastId + 1, e, a, b, .retired⟩ :: s.graph.edges } := by
      show applyGraph (s.lastId + 1) s.graph (.retireEdge e) = _
      simp [applyGraph, ends]
    have hf : (facts s).edge e = some ⟨a, b, lifeOf (s.graph.edgeRetired e)⟩ := by
      simp only [Graph.edgeEndpoints, Option.map_eq_some_iff, Prod.mk.injEq] at ends
      obtain ⟨r, h1, rfl, rfl⟩ := ends
      simp [facts, h1]
    simp only [advance, hf]
    simp only [facts, shape', Facts.mk.injEq]
    refine ⟨rfl, rfl, ?_, rfl, trivial⟩
    funext j
    by_cases hj : j = e
    · subst hj
      simp [setAt, Graph.edgeRetired, lifeOf, EdgeEntry.isRetired]
    · have hj' : ¬ e = j := (fun e => hj e.symm); have hb := beq_false_of_ne hj'
      simp [setAt, Graph.edgeRetired, hj, hj', hb]
  | acquireClaim n h' x live future free =>
    generalize hcid : s.lastId + 1 = c at fresh
    have hr : (s.graph.claims.any fun r => r.claim == c && r.status == .retired) = false :=
      (not_iff_false (claimRetired_iff _ _)).mpr fun ⟨r, hr, hc, _⟩ => fresh ⟨r, hr, hc⟩
    simp only [facts, advance, hcid, Facts.mk.injEq]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · funext j
      by_cases hj : j = c
      · subst hj
        simp [apply, applyGraph, hcid, setAt, Graph.leaseOf, Graph.claimRetired, lifeOf, hr]
      · have hj' : ¬ c = j := (fun e => hj e.symm); have hb := beq_false_of_ne hj'
        simp [apply, applyGraph, hcid, setAt, Graph.leaseOf, Graph.claimRetired, hj, hj', hb]
    · funext j
      by_cases hj : j = n
      · subst hj
        simp [apply, applyGraph, hcid, setAt]
      · have hj' : ¬ n = j := (fun e => hj e.symm); have hb := beq_false_of_ne hj'
        simp [apply, applyGraph, hcid, setAt, hj, hj', hb]
  | retireClaim c old lease open_ =>
    have hc := (leaseOf_some lease).2.1
    have hf : (facts s).claim c = some ⟨old, lifeOf (s.graph.claimRetired c)⟩ := by
      simp [facts, lease]
    have shape' : (apply s ts (.retireClaim c)).graph =
        { s.graph with claims := retiredRow (s.lastId + 1) old :: s.graph.claims } := by
      show applyGraph (s.lastId + 1) s.graph (.retireClaim c) = _
      simp [applyGraph, lease]
    simp only [advance, hf]
    simp only [facts, shape', Facts.mk.injEq]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · funext j
      by_cases hj : j = c
      · subst hj
        have : s.graph.claims.find? (fun r => r.claim == j && r.status == .leased) = some old := lease
        simp [setAt, Graph.leaseOf, Graph.claimRetired, lifeOf, retiredRow, hc, this]
      · have hj' : ¬ c = j := (fun e => hj e.symm); have hb := beq_false_of_ne hj'
        simp [setAt, Graph.leaseOf, Graph.claimRetired, retiredRow, hc, hj, hj', hb]
    · funext j
      simp [retiredRow]
  | transferClaim o h' x old lease open_ node current future =>
    generalize hcid : s.lastId + 1 = c at fresh
    obtain ⟨hm, hc, hst⟩ := leaseOf_some lease
    have hf : (facts s).claim o = some ⟨old, lifeOf (s.graph.claimRetired o)⟩ := by
      simp [facts, lease]
    have hne : ¬ o = c := fun e => fresh ⟨old, hm, hc.trans e⟩
    have hr : (s.graph.claims.any fun r => r.claim == c && r.status == .retired) = false :=
      (not_iff_false (claimRetired_iff _ _)).mpr fun ⟨r, hr, hc, _⟩ => fresh ⟨r, hr, hc⟩
    have shape' : (apply s ts (.transferClaim o h' x)).graph =
        { s.graph with claims :=
            [⟨s.lastId + 1, c, old.node, h', .leased, x⟩, retiredRow (s.lastId + 1) old] ++
              s.graph.claims } := by
      show applyGraph (s.lastId + 1) s.graph (.transferClaim o h' x) = _
      simp [applyGraph, lease, hcid]
    simp only [advance, hf, hcid]
    simp only [facts, shape', Facts.mk.injEq]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · funext j
      by_cases hj : j = c
      · subst hj
        simp [setAt, Graph.leaseOf, Graph.claimRetired, lifeOf, retiredRow, hc, hr, hne, hcid]
      · have hj' : ¬ c = j := (fun e => hj e.symm); have hb := beq_false_of_ne hj'
        by_cases hjo : j = o
        · subst hjo
          have : s.graph.claims.find? (fun r => r.claim == j && r.status == .leased) = some old := lease
          simp [setAt, Graph.leaseOf, Graph.claimRetired, lifeOf, retiredRow, hc, hj, hj', hb, this]
        · have hjo' : ¬ o = j := (fun e => hjo e.symm); have hbo := beq_false_of_ne hjo'
          simp [setAt, Graph.leaseOf, Graph.claimRetired, retiredRow, hc, hj, hj', hjo, hjo', hb, hbo]
    · funext j
      by_cases hj : j = old.node
      · subst hj
        simp [setAt]
      · have hj' : ¬ old.node = j := (fun e => hj e.symm); have hb := beq_false_of_ne hj'
        simp [setAt, retiredRow, hj, hj', hb]

end RevisedAlgebra
