import R2Facts
set_option linter.unusedSimpArgs false

namespace RevisedAlgebra

def nodeKind {L : Type} (g : Graph L) (n : NodeId) : Option L :=
  match (g.nodes.find? fun r => r.node == n).map NodeRow.entry with
  | some (.labeled k _) => some k
  | _ => none

def edgeKind {L : Type} (g : Graph L) (e : EdgeId) : Option L :=
  match (g.edges.find? fun r => r.edge == e).map EdgeRow.entry with
  | some (.linked k) => some k
  | _ => none

def nodeOfKind {L : Type} [DecidableEq L] (s : State L) (k : L) : List NodeId :=
  ((s.graph.nodes.filter fun r =>
    r.eventId == r.node && nodeKind s.graph r.node == some k).map NodeRow.node).reverse

def edgeOfKind {L : Type} [DecidableEq L] (s : State L) (k : L) : List EdgeId :=
  ((s.graph.edges.filter fun r =>
    r.eventId == r.edge && edgeKind s.graph r.edge == some k).map EdgeRow.edge).reverse

private theorem nodeKind_cons {L : Type} (r : NodeRow L) (rows : List (NodeRow L))
    (es : List (EdgeRow L)) (cs : List ClaimRow) (n : NodeId) :
    nodeKind ⟨r :: rows, es, cs⟩ n =
      if r.node = n then (match r.entry with | .labeled k _ => some k | .retired => none)
      else nodeKind ⟨rows, es, cs⟩ n := by
  unfold nodeKind
  by_cases h : r.node = n
  · cases he : r.entry <;> simp [List.find?_cons, h, he]
  · simp [List.find?_cons, h, beq_false_of_ne h]

private theorem edgeKind_cons {L : Type} (r : EdgeRow L) (rows : List (EdgeRow L))
    (ns : List (NodeRow L)) (cs : List ClaimRow) (e : EdgeId) :
    edgeKind ⟨ns, r :: rows, cs⟩ e =
      if r.edge = e then (match r.entry with | .linked k => some k | .retired => none)
      else edgeKind ⟨ns, rows, cs⟩ e := by
  unfold edgeKind
  by_cases h : r.edge = e
  · cases he : r.entry <;> simp [List.find?_cons, h, he]
  · simp [List.find?_cons, h, beq_false_of_ne h]

theorem node_has_kind_iff_live (s : State KindName) (h : Inv s) (n : NodeId) :
    (∃ k, nodeKind s.graph n = some k) ↔ NodeLive s.graph n := by
  have life := h.nodeLife
  rcases s with ⟨_, _, rows, es, cs⟩
  simp only at life ⊢
  clear h
  induction rows with
  | nil => simp [nodeKind, NodeLive, NodeListed]
  | cons r rest ih =>
    obtain ⟨first, later⟩ := List.pairwise_cons.mp life
    have ih := ih later
    rw [nodeKind_cons]
    by_cases hn : r.node = n
    · subst hn
      cases he : r.entry with
      | retired => simp [NodeLive, NodeListed, NodeGone, he]
      | labeled k v =>
        simp only [ite_true, Option.some.injEq, exists_eq', true_iff]
        refine ⟨⟨r, List.mem_cons_self, rfl⟩, ?_⟩
        rintro ⟨q, hq, hn, hr⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [he] at hr; cases hr
        · exact first q hq hn.symm hr
    · simp only [hn, ite_false, ih]
      simp [NodeLive, NodeListed, NodeGone, hn]

theorem edge_has_kind_iff_live (s : State KindName) (h : Inv s) (e : EdgeId) :
    (∃ k, edgeKind s.graph e = some k) ↔ EdgeListed s.graph e ∧ ¬ EdgeGone s.graph e := by
  have life := h.edgeLife
  rcases s with ⟨_, _, ns, rows, cs⟩
  simp only at life ⊢
  clear h
  induction rows with
  | nil => simp [edgeKind, EdgeListed]
  | cons r rest ih =>
    obtain ⟨first, later⟩ := List.pairwise_cons.mp life
    have ih := ih later
    rw [edgeKind_cons]
    by_cases hn : r.edge = e
    · subst hn
      cases he : r.entry with
      | retired => simp [EdgeListed, EdgeGone, he]
      | linked k =>
        simp only [ite_true, Option.some.injEq, exists_eq', true_iff]
        refine ⟨⟨r, List.mem_cons_self, rfl⟩, ?_⟩
        rintro ⟨q, hq, hn, hr⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [he] at hr; cases hr
        · exact (first q hq hn.symm).1 hr
    · simp only [hn, ite_false, ih]
      simp [EdgeListed, EdgeGone, hn]

theorem mem_node_of_kind (s : State KindName) (h : Inv s) (k : KindName) (n : NodeId) :
    n ∈ nodeOfKind s k ↔ nodeKind s.graph n = some k := by
  simp only [nodeOfKind, List.mem_reverse, List.mem_map, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq]
  constructor
  · rintro ⟨r, ⟨_, _, hk⟩, rfl⟩
    exact hk
  · intro hk
    obtain ⟨⟨r, hr, rfl⟩, _⟩ := (node_has_kind_iff_live s h n).mp ⟨k, hk⟩
    obtain ⟨b, hb, hn, _, hid⟩ := h.nodeBorn r hr
    exact ⟨b, ⟨hb, hid, by rw [hn]; exact hk⟩, hn⟩

theorem mem_edge_of_kind (s : State KindName) (h : Inv s) (k : KindName) (e : EdgeId) :
    e ∈ edgeOfKind s k ↔ edgeKind s.graph e = some k := by
  simp only [edgeOfKind, List.mem_reverse, List.mem_map, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq]
  constructor
  · rintro ⟨r, ⟨_, _, hk⟩, rfl⟩
    exact hk
  · intro hk
    obtain ⟨⟨r, hr, rfl⟩, _⟩ := (edge_has_kind_iff_live s h e).mp ⟨k, hk⟩
    obtain ⟨b, hb, hn, _, hid⟩ := h.edgeBorn r hr
    exact ⟨b, ⟨hb, hid, by rw [hn]; exact hk⟩, hn⟩

theorem node_kind_after_step (s s' : State KindName) (ts : Timestamp) (op : Op KindName)
    (hs : step s ts op = .ok s') (n : NodeId) :
    nodeKind s'.graph n =
      match op with
      | .createNode k _ => if s.lastId + 1 = n then some k else nodeKind s.graph n
      | .labelNode m k _ => if m = n then some k else nodeKind s.graph n
      | .retireNode m => if m = n then none else nodeKind s.graph n
      | _ => nodeKind s.graph n := by
  obtain ⟨_, rfl⟩ := (step_ok_iff _ _ _ _).mp hs
  cases op <;> simp only [apply, applyGraph, nodeKind_cons] <;> (try split) <;> rfl

theorem edge_kind_after_step (s s' : State KindName) (ts : Timestamp) (op : Op KindName)
    (hs : step s ts op = .ok s') (e : EdgeId) :
    edgeKind s'.graph e =
      match op with
      | .createEdge _ _ k => if s.lastId + 1 = e then some k else edgeKind s.graph e
      | .labelEdge m k => if m = e then some k else edgeKind s.graph e
      | .retireEdge m => if m = e then none else edgeKind s.graph e
      | _ => edgeKind s.graph e := by
  obtain ⟨hv, rfl⟩ := (step_ok_iff _ _ _ _).mp hs
  cases hv.rule with
  | labelEdge m k a b _ ends => simp only [apply, applyGraph, ends, edgeKind_cons]
  | retireEdge m listed _ =>
    obtain ⟨a, b, ends⟩ := edgeEndpoints_of_listed listed
    simp only [apply, applyGraph, ends, edgeKind_cons]
  | createEdge a b k _ _ _ => simp only [apply, applyGraph, edgeKind_cons]
  | retireClaim c old lease _ => simp only [apply, applyGraph, lease]; rfl
  | transferClaim o h x old lease _ _ _ _ => simp only [apply, applyGraph, lease]; rfl
  | _ => rfl

private theorem rows_newest_first (s : State KindName) (h : Reachable s) :
    (s.graph.nodes.Pairwise fun newer older => older.eventId < newer.eventId) ∧
      s.graph.edges.Pairwise fun newer older => older.eventId < newer.eventId := by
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
    have es := fun r hr => newer _ (inv.edgeIds r hr).2
    cases hv.rule with
    | createNode _ _ _ => exact ⟨List.pairwise_cons.mpr ⟨ns, ih.1⟩, ih.2⟩
    | labelNode _ _ _ _ _ => exact ⟨List.pairwise_cons.mpr ⟨ns, ih.1⟩, ih.2⟩
    | retireNode _ _ => exact ⟨List.pairwise_cons.mpr ⟨ns, ih.1⟩, ih.2⟩
    | createEdge _ _ _ _ _ _ => exact ⟨ih.1, List.pairwise_cons.mpr ⟨es, ih.2⟩⟩
    | labelEdge _ _ _ _ _ ends _ _ _ =>
      simp only [apply, applyGraph, ends]
      exact ⟨ih.1, List.pairwise_cons.mpr ⟨es, ih.2⟩⟩
    | retireEdge _ listed _ =>
      obtain ⟨_, _, ends⟩ := edgeEndpoints_of_listed listed
      simp only [apply, applyGraph, ends]
      exact ⟨ih.1, List.pairwise_cons.mpr ⟨es, ih.2⟩⟩
    | retireClaim _ _ lease _ => simp only [apply, applyGraph, lease]; exact ih
    | transferClaim _ _ _ _ lease _ _ _ _ => simp only [apply, applyGraph, lease]; exact ih
    | _ => exact ih

theorem node_of_kind_ascending (s : State KindName) (h : Reachable s) (k : KindName) :
    (nodeOfKind s k).Pairwise (· < ·) := by
  unfold nodeOfKind
  rw [List.pairwise_reverse, List.pairwise_map, List.pairwise_filter]
  refine (rows_newest_first s h).1.imp fun lt ha hb => ?_
  simp only [Bool.and_eq_true, beq_iff_eq] at ha hb
  rw [← ha.1, ← hb.1]
  exact lt

theorem edge_of_kind_ascending (s : State KindName) (h : Reachable s) (k : KindName) :
    (edgeOfKind s k).Pairwise (· < ·) := by
  unfold edgeOfKind
  rw [List.pairwise_reverse, List.pairwise_map, List.pairwise_filter]
  refine (rows_newest_first s h).2.imp fun lt ha hb => ?_
  simp only [Bool.and_eq_true, beq_iff_eq] at ha hb
  rw [← ha.1, ← hb.1]
  exact lt

end RevisedAlgebra
