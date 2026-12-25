import R9NodeReads
set_option linter.unusedSimpArgs false

namespace RevisedAlgebra

structure NodeRecord where
  node : NodeId
  kind : KindName
  value : Option String
  retired : Bool
  deriving DecidableEq, Repr

structure EdgeRecord where
  edge : EdgeId
  src : NodeId
  dst : NodeId
  kind : KindName
  retired : Bool
  deriving DecidableEq, Repr

private def nodeLabel (n : NodeId) (r : NodeRow KindName) : Option (KindName × Option String) :=
  match r.entry with
  | .labeled k v => if r.node = n then some (k, v) else none
  | .retired => none

private def edgeLabel (e : EdgeId) (r : EdgeRow KindName) : Option (NodeId × NodeId × KindName) :=
  match r.entry with
  | .linked k => if r.edge = e then some (r.src, r.dst, k) else none
  | .retired => none

def readNode (s : Store) (n : NodeId) : Option NodeRecord :=
  (s.graph.nodes.findSome? (nodeLabel n)).map fun p => ⟨n, p.1, p.2, s.graph.nodeRetired n⟩

def readEdge (s : Store) (e : EdgeId) : Option EdgeRecord :=
  (s.graph.edges.findSome? (edgeLabel e)).map fun p =>
    ⟨e, p.1, p.2.1, p.2.2, s.graph.edgeRetired e⟩

def edgesTo (s : Store) (n : NodeId) : List (EdgeId × NodeId) :=
  ((s.graph.edges.filter fun r =>
    r.eventId == r.edge && r.dst == n && !s.graph.edgeRetired r.edge).map fun r =>
      (r.edge, r.src)).reverse

private def edgeHasKind (s : Store) (k : KindName) (e : EdgeId) : Bool :=
  (readEdge s e).any fun r => r.kind == k

def edgesFromOfKind (s : Store) (n : NodeId) (k : KindName) : List (EdgeId × NodeId) :=
  (edgesFrom s n).filter fun p => edgeHasKind s k p.1

def edgesToOfKind (s : Store) (n : NodeId) (k : KindName) : List (EdgeId × NodeId) :=
  (edgesTo s n).filter fun p => edgeHasKind s k p.1

theorem read_node_unknown_iff (s : Store) (h : Inv s) (n : NodeId) :
    readNode s n = none ↔ ¬ NodeListed s.graph n := by
  simp only [readNode, Option.map_eq_none_iff, List.findSome?_eq_none_iff]
  constructor
  · rintro none ⟨r, hr, rfl⟩
    obtain ⟨b, hb, hn, live, _⟩ := h.nodeBorn r hr
    have := none b hb
    cases he : b.entry with
    | retired => exact live he
    | labeled k v => simp [nodeLabel, he, hn] at this
  · intro unlisted r hr
    have : r.node ≠ n := fun hn => unlisted ⟨r, hr, hn⟩
    unfold nodeLabel
    split <;> simp [this]

theorem read_edge_unknown_iff (s : Store) (h : Inv s) (e : EdgeId) :
    readEdge s e = none ↔ ¬ EdgeListed s.graph e := by
  simp only [readEdge, Option.map_eq_none_iff, List.findSome?_eq_none_iff]
  constructor
  · rintro none ⟨r, hr, rfl⟩
    obtain ⟨b, hb, hn, live, _⟩ := h.edgeBorn r hr
    have := none b hb
    cases he : b.entry with
    | retired => exact live he
    | linked k => simp [edgeLabel, he, hn] at this
  · intro unlisted r hr
    have : r.edge ≠ e := fun hn => unlisted ⟨r, hr, hn⟩
    unfold edgeLabel
    split <;> simp [this]

theorem read_node_retired_iff (s : Store) (n : NodeId) (r : NodeRecord)
    (read : readNode s n = some r) : r.node = n ∧ (r.retired = true ↔ NodeGone s.graph n) := by
  simp only [readNode, Option.map_eq_some_iff] at read
  obtain ⟨p, _, rfl⟩ := read
  exact ⟨rfl, nodeRetired_iff _ _⟩

theorem read_edge_retired_iff (s : Store) (e : EdgeId) (r : EdgeRecord)
    (read : readEdge s e = some r) : r.edge = e ∧ (r.retired = true ↔ EdgeGone s.graph e) := by
  simp only [readEdge, Option.map_eq_some_iff] at read
  obtain ⟨p, _, rfl⟩ := read
  exact ⟨rfl, edgeRetired_iff _ _⟩

theorem read_edge_endpoints (s : Store) (h : Inv s) (e : EdgeId) (r : EdgeRecord)
    (read : readEdge s e = some r) : s.graph.edgeEndpoints e = some (r.src, r.dst) := by
  simp only [readEdge, Option.map_eq_some_iff] at read
  obtain ⟨p, found, rfl⟩ := read
  obtain ⟨q, hq, label⟩ := List.exists_of_findSome?_eq_some found
  unfold edgeLabel at label
  split at label
  · split at label
    · rename_i he
      cases label
      obtain ⟨a, b, ends⟩ := edgeEndpoints_of_listed (g := s.graph) ⟨q, hq, he⟩
      obtain ⟨t, ht, hte, rfl, rfl⟩ := edgeEndpoints_some ends
      obtain ⟨hs, hd⟩ := edge_endpoints_fixed s h q t hq ht (he.trans hte.symm)
      rw [ends, hs, hd]
    · cases label
  · cases label

private theorem node_retired_cons (g : Graph KindName) (r : NodeRow KindName) (n : NodeId) :
    Graph.nodeRetired { g with nodes := r :: g.nodes } n =
      ((r.node == n && r.entry.isRetired) || g.nodeRetired n) := by
  simp [Graph.nodeRetired]

private theorem edge_retired_cons (g : Graph KindName) (r : EdgeRow KindName) (e : EdgeId) :
    Graph.edgeRetired { g with edges := r :: g.edges } e =
      ((r.edge == e && r.entry.isRetired) || g.edgeRetired e) := by
  simp [Graph.edgeRetired]

theorem read_node_after_step (s s' : Store) (h : Inv s) (ts : Timestamp) (op : Op KindName)
    (hs : step s ts op = .ok s') (n : NodeId) :
    readNode s' n =
      match op with
      | .createNode k v => if s.lastId + 1 = n then some ⟨n, k, v, false⟩ else readNode s n
      | .labelNode m k v => if m = n then some ⟨n, k, v, false⟩ else readNode s n
      | .retireNode m =>
        if m = n then (readNode s n).map fun r => { r with retired := true } else readNode s n
      | _ => readNode s n := by
  obtain ⟨hv, rfl⟩ := (step_ok_iff _ _ _ _).mp hs
  cases hv.rule with
  | createNode k v _ =>
    have fresh := (next_id_fresh s h hv.idFree).1
    by_cases hn : s.lastId + 1 = n
    · have : s.graph.nodeRetired n = false :=
        (not_iff_false (nodeRetired_iff _ _)).mpr fun ⟨r, hr, he, _⟩ => fresh ⟨r, hr, he.trans hn.symm⟩
      simp only [readNode, apply, applyGraph, node_retired_cons, List.findSome?_cons]
      simp [nodeLabel, hn, NodeEntry.isRetired, this]
    · simp only [readNode, apply, applyGraph, node_retired_cons, List.findSome?_cons]
      simp [nodeLabel, hn, beq_false_of_ne hn, NodeEntry.isRetired]
  | labelNode m k v _ live =>
    by_cases hn : m = n
    · have : s.graph.nodeRetired n = false :=
        (not_iff_false (nodeRetired_iff _ _)).mpr (hn ▸ live.2)
      simp only [readNode, apply, applyGraph, node_retired_cons, List.findSome?_cons]
      simp [nodeLabel, hn, NodeEntry.isRetired, this]
    · simp only [readNode, apply, applyGraph, node_retired_cons, List.findSome?_cons]
      simp [nodeLabel, hn, beq_false_of_ne hn, NodeEntry.isRetired]
  | retireNode m _ =>
    simp only [readNode, apply, applyGraph, node_retired_cons, List.findSome?_cons]
    by_cases hn : m = n
    · simp [nodeLabel, hn, NodeEntry.isRetired, Function.comp_def]
    · simp [nodeLabel, hn, beq_false_of_ne hn, NodeEntry.isRetired]
  | labelEdge _ _ _ _ _ ends _ _ _ => simp [readNode, apply, applyGraph, ends, Graph.nodeRetired]
  | retireEdge _ listed _ =>
    obtain ⟨_, _, ends⟩ := edgeEndpoints_of_listed listed
    simp [readNode, apply, applyGraph, ends, Graph.nodeRetired]
  | retireClaim _ _ lease _ => simp [readNode, apply, applyGraph, lease, Graph.nodeRetired]
  | transferClaim _ _ _ _ lease _ _ _ _ =>
    simp [readNode, apply, applyGraph, lease, Graph.nodeRetired]
  | _ => rfl

theorem read_edge_after_step (s s' : Store) (h : Inv s) (ts : Timestamp) (op : Op KindName)
    (hs : step s ts op = .ok s') (e : EdgeId) :
    readEdge s' e =
      match op with
      | .createEdge a b k => if s.lastId + 1 = e then some ⟨e, a, b, k, false⟩ else readEdge s e
      | .labelEdge m k =>
        if m = e then (readEdge s e).map fun r => { r with kind := k } else readEdge s e
      | .retireEdge m =>
        if m = e then (readEdge s e).map fun r => { r with retired := true } else readEdge s e
      | _ => readEdge s e := by
  obtain ⟨hv, rfl⟩ := (step_ok_iff _ _ _ _).mp hs
  cases hv.rule with
  | createEdge a b k _ _ _ =>
    have fresh := (next_id_fresh s h hv.idFree).2.1
    by_cases hn : s.lastId + 1 = e
    · have : s.graph.edgeRetired e = false :=
        (not_iff_false (edgeRetired_iff _ _)).mpr fun ⟨r, hr, he, _⟩ => fresh ⟨r, hr, he.trans hn.symm⟩
      simp only [readEdge, apply, applyGraph, edge_retired_cons, List.findSome?_cons]
      simp [edgeLabel, hn, EdgeEntry.isRetired, this]
    · simp only [readEdge, apply, applyGraph, edge_retired_cons, List.findSome?_cons]
      simp [edgeLabel, hn, beq_false_of_ne hn, EdgeEntry.isRetired]
  | labelEdge m k a b _ ends open_ _ _ =>
    by_cases hn : m = e
    · subst hn
      have live : s.graph.edgeRetired m = false := (not_iff_false (edgeRetired_iff _ _)).mpr open_
      obtain ⟨q, hq, he, _⟩ := edgeEndpoints_some ends
      cases old : readEdge s m with
      | none => exact absurd ⟨q, hq, he⟩ ((read_edge_unknown_iff s h m).mp old)
      | some r =>
        have same := read_edge_endpoints s h m r old
        rw [ends] at same
        simp only [Option.some.injEq, Prod.mk.injEq] at same
        have named := read_edge_retired_iff s m r old
        have alive : r.retired = false := by
          cases hr : r.retired with
          | false => rfl
          | true => exact absurd (named.2.mp hr) open_
        obtain ⟨re, rs, rd, rk, rr⟩ := r
        simp only at same named alive
        obtain ⟨rfl, rfl⟩ := same
        obtain ⟨rfl, _⟩ := named
        subst alive
        simp only [readEdge, apply, applyGraph, ends, edge_retired_cons, List.findSome?_cons]
        simp [edgeLabel, EdgeEntry.isRetired, live]
    · simp only [readEdge, apply, applyGraph, ends, edge_retired_cons, List.findSome?_cons]
      simp [edgeLabel, hn, beq_false_of_ne hn, EdgeEntry.isRetired]
  | retireEdge m listed _ =>
    obtain ⟨_, _, ends⟩ := edgeEndpoints_of_listed listed
    by_cases hn : m = e
    · subst hn
      simp only [readEdge, apply, applyGraph, ends, edge_retired_cons, List.findSome?_cons]
      simp [edgeLabel, EdgeEntry.isRetired, Function.comp_def]
    · simp only [readEdge, apply, applyGraph, ends, edge_retired_cons, List.findSome?_cons]
      simp [edgeLabel, hn, beq_false_of_ne hn, EdgeEntry.isRetired]
  | retireClaim _ _ lease _ => simp [readEdge, apply, applyGraph, lease, Graph.edgeRetired]
  | transferClaim _ _ _ _ lease _ _ _ _ =>
    simp [readEdge, apply, applyGraph, lease, Graph.edgeRetired]
  | _ => rfl

theorem mem_edges_to (s : Store) (h : Inv s) (n a : NodeId) (e : EdgeId) :
    (e, a) ∈ edgesTo s n ↔ s.graph.edgeEndpoints e = some (a, n) ∧ ¬ EdgeGone s.graph e := by
  simp only [edgesTo, List.mem_reverse, List.mem_map, List.mem_filter, Bool.and_eq_true,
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
    exact ⟨b, ⟨hb, ⟨hid, hd⟩, by rw [he]; exact live⟩, he, hs⟩

theorem edges_to_iff_from (s : Store) (h : Inv s) (a b : NodeId) (e : EdgeId) :
    (e, a) ∈ edgesTo s b ↔ (e, b) ∈ edgesFrom s a := by
  rw [mem_edges_to s h, mem_edges_from s h]

theorem edges_to_ascending (s : Store) (h : Reachable s) (n : NodeId) :
    (edgesTo s n).Pairwise fun a b => a.1 < b.1 := by
  unfold edgesTo
  rw [List.pairwise_reverse, List.pairwise_map, List.pairwise_filter]
  refine (edge_rows_newest_first s h).imp fun lt ha hb => ?_
  simp only [Bool.and_eq_true, beq_iff_eq] at ha hb
  rw [← ha.1.1, ← hb.1.1]
  exact lt

private theorem edgeHasKind_iff (s : Store) (k : KindName) (e : EdgeId) :
    edgeHasKind s k e = true ↔ ∃ r, readEdge s e = some r ∧ r.kind = k := by
  unfold edgeHasKind
  cases readEdge s e <;> simp

theorem mem_edges_from_of_kind (s : Store) (n : NodeId) (k : KindName) (p : EdgeId × NodeId) :
    p ∈ edgesFromOfKind s n k ↔
      p ∈ edgesFrom s n ∧ ∃ r, readEdge s p.1 = some r ∧ r.kind = k := by
  rw [edgesFromOfKind, List.mem_filter, edgeHasKind_iff]

theorem mem_edges_to_of_kind (s : Store) (n : NodeId) (k : KindName) (p : EdgeId × NodeId) :
    p ∈ edgesToOfKind s n k ↔
      p ∈ edgesTo s n ∧ ∃ r, readEdge s p.1 = some r ∧ r.kind = k := by
  rw [edgesToOfKind, List.mem_filter, edgeHasKind_iff]

theorem edges_of_kind_ascending (s : Store) (h : Reachable s) (n : NodeId) (k : KindName) :
    ((edgesFromOfKind s n k).Pairwise fun a b => a.1 < b.1) ∧
      (edgesToOfKind s n k).Pairwise fun a b => a.1 < b.1 :=
  ⟨(edges_from_ascending s h n).filter _, (edges_to_ascending s h n).filter _⟩

end RevisedAlgebra
