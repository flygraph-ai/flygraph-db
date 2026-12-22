import R1Rules
set_option linter.unusedSimpArgs false

namespace RevisedAlgebra

def Op.kindTarget {L : Type} : Op L → Option L
  | .addKind k => some k
  | .retireKind k => some k
  | _ => none

def Op.nodeTarget {L : Type} : Op L → Option NodeId
  | .labelNode n _ _ => some n
  | .retireNode n => some n
  | _ => none

def Op.edgeTarget {L : Type} : Op L → Option EdgeId
  | .linkEdge e _ _ _ => some e
  | .retireEdge e _ _ => some e
  | _ => none

def Op.claimTargets {L : Type} : Op L → List ClaimId
  | .acquireClaim _ _ _ c => [c]
  | .retireClaim c => [c]
  | .transferClaim o _ _ c => [o, c]
  | _ => []

def Op.rowCount {L : Type} : Op L → Nat
  | .transferClaim _ _ _ _ => 2
  | _ => 1

theorem retired_kind_frozen (s s' : State UserKind) (ts : Timestamp) (op : Op UserKind)
    (hs : step s ts op = .ok s') (k : UserKind) (gone : KindIs s.kinds k .retire) :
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

theorem retired_node_frozen (s s' : State UserKind) (ts : Timestamp) (op : Op UserKind)
    (hs : step s ts op = .ok s') (n : NodeId) (gone : NodeGone s.graph n) :
    s'.graph.nodes.filter (·.node == n) = s.graph.nodes.filter (·.node == n) := by
  obtain ⟨hv, rfl⟩ := (step_ok_iff s s' ts op).mp hs
  cases hv.rule with
  | labelNode m k v active open_ =>
    have : m ≠ n := by rintro rfl; exact open_ gone
    simp [apply, applyGraph, this]
  | retireNode m live =>
    have : m ≠ n := by rintro rfl; exact live.2 gone
    simp [apply, applyGraph, this]
  | retireClaim c old lease => simp [apply, applyGraph, lease]
  | transferClaim o h x c old lease => simp [apply, applyGraph, lease]
  | _ => rfl

theorem retired_edge_frozen (s s' : State UserKind) (ts : Timestamp) (op : Op UserKind)
    (hs : step s ts op = .ok s') (e : EdgeId) (gone : EdgeGone s.graph e) :
    s'.graph.edges.filter (·.edge == e) = s.graph.edges.filter (·.edge == e) := by
  obtain ⟨hv, rfl⟩ := (step_ok_iff s s' ts op).mp hs
  cases hv.rule with
  | linkEdge m a b k active open_ =>
    have : m ≠ e := by rintro rfl; exact open_ gone
    simp [apply, applyGraph, this]
  | retireEdge m a b listed open_ =>
    have : m ≠ e := by rintro rfl; exact open_ gone
    simp [apply, applyGraph, this]
  | retireClaim c old lease => simp [apply, applyGraph, lease]
  | transferClaim o h x c old lease => simp [apply, applyGraph, lease]
  | _ => rfl

theorem retired_claim_frozen (s s' : State UserKind) (ts : Timestamp) (op : Op UserKind)
    (hs : step s ts op = .ok s') (c : ClaimId) (gone : ClaimGone s.graph c) :
    s'.graph.claims.filter (·.claim == c) = s.graph.claims.filter (·.claim == c) := by
  obtain ⟨hv, rfl⟩ := (step_ok_iff s s' ts op).mp hs
  have listed : ClaimListed s.graph c := by
    obtain ⟨r, hr, hc, _⟩ := gone
    exact ⟨r, hr, hc⟩
  cases hv.rule with
  | acquireClaim n h x m live fresh =>
    have : m ≠ c := by rintro rfl; exact fresh listed
    simp [apply, applyGraph, this]
  | retireClaim m old lease open_ =>
    have : m ≠ c := by rintro rfl; exact open_ gone
    have h2 := (leaseOf_some lease).2.1
    simp [apply, applyGraph, lease, retiredRow, h2, this]
  | transferClaim o h x m old lease open_ node current fresh =>
    have a : o ≠ c := by rintro rfl; exact open_ gone
    have b : m ≠ c := by rintro rfl; exact fresh listed
    have h2 := (leaseOf_some lease).2.1
    simp [apply, applyGraph, lease, retiredRow, h2, a, b]
  | _ => rfl

theorem one_live_lease_per_node (s : State UserKind) (h : Inv s) (ts : Timestamp)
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

theorem edge_endpoints_fixed (s : State UserKind) (h : Inv s) (r₁ r₂ : EdgeRow UserKind)
    (h₁ : r₁ ∈ s.graph.edges) (h₂ : r₂ ∈ s.graph.edges) (same : r₁.edge = r₂.edge) :
    r₁.src = r₂.src ∧ r₁.dst = r₂.dst := by
  rcases pairwise_split h.edgeLife h₁ h₂ with e | hr | hr
  · subst e; exact ⟨rfl, rfl⟩
  · exact (hr same).2
  · exact ⟨(hr same.symm).2.1.symm, (hr same.symm).2.2.symm⟩

theorem lease_row_unique (s : State UserKind) (h : Inv s) (r₁ r₂ : ClaimRow)
    (h₁ : r₁ ∈ s.graph.claims) (h₂ : r₂ ∈ s.graph.claims) (same : r₁.claim = r₂.claim)
    (l₁ : r₁.status = .leased) (l₂ : r₂.status = .leased) : r₁ = r₂ := by
  rcases pairwise_split h.claimLife h₁ h₂ with e | hr | hr
  · exact e
  · have := (hr same).2; rw [this] at l₁; simp [retiredRow] at l₁
  · have := (hr same.symm).2; rw [this] at l₂; simp [retiredRow] at l₂

theorem step_appends (s s' : State UserKind) (ts : Timestamp) (op : Op UserKind)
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
  | labelNode n k v _ _ => exact ⟨[], [_], [], [], rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp, by simp, rfl⟩
  | retireNode n _ => exact ⟨[], [_], [], [], rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp, by simp, rfl⟩
  | linkEdge e a b k _ _ _ _ _ => exact ⟨[], [], [_], [], rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp, by simp, rfl⟩
  | retireEdge e a b _ _ _ _ _ => exact ⟨[], [], [_], [], rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp, by simp, rfl⟩
  | acquireClaim n h x c _ _ _ _ => exact ⟨[], [], [], [_], rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp, by simp, rfl⟩
  | retireClaim c old lease _ =>
    exact ⟨[], [], [], [retiredRow (s.lastId + 1) old], rfl, rfl, by simp [apply, applyGraph, lease],
      by simp [apply, applyGraph, lease], by simp [apply, applyGraph, lease],
      by simp, by simp, by simp, by simp [retiredRow], rfl⟩
  | transferClaim o h x c old lease _ _ _ _ _ =>
    exact ⟨[], [], [], [⟨s.lastId + 1, c, old.node, h, .leased, x⟩, retiredRow (s.lastId + 1) old],
      rfl, rfl, by simp [apply, applyGraph, lease],
      by simp [apply, applyGraph, lease], by simp [apply, applyGraph, lease],
      by simp, by simp, by simp, by simp [retiredRow], rfl⟩

theorem step_changes_only_target (s s' : State UserKind) (ts : Timestamp) (op : Op UserKind)
    (hs : step s ts op = .ok s') :
    (∀ k, op.kindTarget ≠ some k →
      s'.kinds.filter (·.kind == k) = s.kinds.filter (·.kind == k)) ∧
    (∀ n, op.nodeTarget ≠ some n →
      s'.graph.nodes.filter (·.node == n) = s.graph.nodes.filter (·.node == n)) ∧
    (∀ e, op.edgeTarget ≠ some e →
      s'.graph.edges.filter (·.edge == e) = s.graph.edges.filter (·.edge == e)) ∧
    (∀ c, c ∉ op.claimTargets →
      s'.graph.claims.filter (·.claim == c) = s.graph.claims.filter (·.claim == c)) := by
  obtain ⟨hv, rfl⟩ := (step_ok_iff s s' ts op).mp hs
  cases hv.rule with
  | retireClaim c old lease _ =>
    have h2 := (leaseOf_some lease).2.1
    refine ⟨fun _ _ => rfl, fun _ _ => by simp [apply, applyGraph, lease],
      fun _ _ => by simp [apply, applyGraph, lease], fun d hd => ?_⟩
    have : c ≠ d := by rintro rfl; simp [Op.claimTargets] at hd
    simp [apply, applyGraph, lease, retiredRow, h2, this]
  | transferClaim o h x c old lease _ _ _ _ _ =>
    have h2 := (leaseOf_some lease).2.1
    refine ⟨fun _ _ => rfl, fun _ _ => by simp [apply, applyGraph, lease],
      fun _ _ => by simp [apply, applyGraph, lease], fun d hd => ?_⟩
    simp only [Op.claimTargets, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    have a := Ne.symm hd.1
    have b := Ne.symm hd.2
    simp [apply, applyGraph, lease, retiredRow, h2, a, b]
  | acquireClaim n h x c _ _ _ _ =>
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun d hd => ?_⟩
    have : c ≠ d := by rintro rfl; simp [Op.claimTargets] at hd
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
  | .labelNode n k v => .labelNode n (f k) v
  | .retireNode n => .retireNode n
  | .linkEdge e a b k => .linkEdge e a b (f k)
  | .retireEdge e a b => .retireEdge e a b
  | .acquireClaim n h x c => .acquireClaim n h x c
  | .retireClaim c => .retireClaim c
  | .transferClaim o h x c => .transferClaim o h x c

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

theorem graphRules_ignore_labels {L M : Type} (f : L → M) (g : Graph L) (ts : Timestamp)
    (op : Op L) : graphRules (g.map f) ts (op.map f) = graphRules g ts op := by
  have lease : ∀ c, (g.map f).leaseOf c = g.leaseOf c := fun _ => rfl
  have gone : ∀ c, (g.map f).claimRetired c = g.claimRetired c := fun _ => rfl
  have held : ∀ n, (g.map f).nodeHeld n ts = g.nodeHeld n ts := fun _ => rfl
  have known : ∀ c, (g.map f).claimKnown c = g.claimKnown c := fun _ => rfl
  have nk : ∀ n, (g.map f).nodeKnown n = g.nodeKnown n := fun n => by
    simp [Graph.nodeKnown, Graph.map, List.any_map, Function.comp_def]
  have nr : ∀ n, (g.map f).nodeRetired n = g.nodeRetired n := fun n => by
    simp [Graph.nodeRetired, Graph.map, List.any_map, Function.comp_def, entry_retired_map]
  have ek : ∀ n, (g.map f).edgeKnown n = g.edgeKnown n := fun n => by
    simp [Graph.edgeKnown, Graph.map, List.any_map, Function.comp_def]
  have er : ∀ n, (g.map f).edgeRetired n = g.edgeRetired n := fun n => by
    simp [Graph.edgeRetired, Graph.map, List.any_map, Function.comp_def, edge_entry_retired_map]
  have ed : ∀ e a b, (g.map f).endpointsDiffer e a b = g.endpointsDiffer e a b := fun e a b => by
    simp [Graph.endpointsDiffer, Graph.map, List.any_map, Function.comp_def]
  cases op <;> simp only [Op.map, graphRules, endpointRules, lease, gone, held, known, nk, nr, ek, er, ed]

theorem applyGraph_ignores_labels {L M : Type} (f : L → M) (g : Graph L) (id : EventId)
    (op : Op L) : applyGraph id (g.map f) (op.map f) = (applyGraph id g op).map f := by
  have lease : ∀ c, (g.map f).leaseOf c = g.leaseOf c := fun _ => rfl
  cases op with
  | retireClaim c => simp only [Op.map, applyGraph, lease]; split <;> rfl
  | transferClaim o h x c => simp only [Op.map, applyGraph, lease]; split <;> rfl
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
  | .labelNode n _ _ => { f with node := setAt f.node n .live }
  | .retireNode n => { f with node := setAt f.node n .retired }
  | .linkEdge e a b _ => { f with edge := setAt f.edge e ⟨a, b, .live⟩ }
  | .retireEdge e a b => { f with edge := setAt f.edge e ⟨a, b, .retired⟩ }
  | .acquireClaim n h x c =>
    { f with
      claim := setAt f.claim c ⟨⟨id, c, n, h, .leased, x⟩, .live⟩
      latest := setAt f.latest n c }
  | .retireClaim c =>
    match f.claim c with
    | none => f
    | some old => { f with claim := setAt f.claim c ⟨old.lease, .retired⟩ }
  | .transferClaim o h x c =>
    match f.claim o with
    | none => f
    | some old =>
      { f with
        claim := setAt (setAt f.claim o ⟨old.lease, .retired⟩) c
          ⟨⟨id, c, old.lease.node, h, .leased, x⟩, .live⟩
        latest := setAt f.latest old.lease.node c }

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
  | .labelNode _ k _ => [(.kindInactive, f.kind k != some .live)]
  | .linkEdge _ _ _ k => [(.kindInactive, f.kind k != some .live)]
  | _ => []

def factEndpointRules {L : Type} (f : Facts L) (e : EdgeId) (a b : NodeId) : Rules :=
  [(.edgeRetired, match f.edge e with | some r => r.life == .retired | none => false),
   (.endpointUnknown, (f.node a).isNone || (f.node b).isNone),
   (.endpointRetired, f.node a == some .retired || f.node b == some .retired),
   (.endpointsChanged, match f.edge e with | some r => r.src != a || r.dst != b | none => false)]

def factGraphRules {L : Type} (f : Facts L) (ts : Timestamp) : Op L → Rules
  | .addKind _ => []
  | .retireKind _ => []
  | .labelNode n _ _ => [(.nodeRetired, f.node n == some .retired)]
  | .retireNode n =>
    [(.nodeRetired, f.node n == some .retired), (.retireUnknownNode, (f.node n).isNone)]
  | .linkEdge e a b _ => factEndpointRules f e a b
  | .retireEdge e a b => factEndpointRules f e a b ++ [(.retireUnknownEdge, (f.edge e).isNone)]
  | .acquireClaim n _ x c =>
    [(.claimNodeUnknown, (f.node n).isNone),
     (.claimNodeRetired, f.node n == some .retired),
     (.claimIdUsed, (f.claim c).isSome),
     (.expiryNotFuture, decide (x ≤ ts)),
     (.nodeHeld, heldFact f n ts)]
  | .retireClaim c =>
    match f.claim c with
    | none => [(.claimUnknown, true)]
    | some old => [(.claimAlreadyRetired, old.life == .retired)]
  | .transferClaim o _ x c =>
    match f.claim o with
    | none => [(.claimUnknown, true)]
    | some old =>
      [(.claimAlreadyRetired, old.life == .retired),
       (.transferNodeRetired, f.node old.lease.node == some .retired),
       (.claimExpired, decide (old.lease.expiresAt ≤ ts)),
       (.claimIdUsed, (f.claim c).isSome),
       (.expiryNotFuture, decide (x ≤ ts))]

def factCheck (s : State UserKind) (f : Facts UserKind) (ts : Timestamp) (op : Op UserKind) :
    Option Reject :=
  firstBroken (limitRules s ts op ++ factKindRules f op ++ factGraphRules f ts op)

theorem nodeKnown_of_retired {L : Type} (g : Graph L) (n : NodeId) (h : g.nodeRetired n = true) :
    g.nodeKnown n = true := by
  obtain ⟨r, hr, hn, _⟩ := (nodeRetired_iff g n).mp h
  exact (nodeKnown_iff g n).mpr ⟨r, hr, hn⟩

theorem kindKnown_of_retired {L : Type} [DecidableEq L] (ks : List (KindRow L)) (k : L)
    (h : kindRetired ks k = true) : kindKnown ks k = true :=
  (kindKnown_iff ks k).mpr (listed_of_kindIs ((kindRetired_iff ks k).mp h))

theorem factKindRules_eq (s : State UserKind) (op : Op UserKind) :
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

theorem heldFact_eq (s : State UserKind) (h : Inv s) (n : NodeId) (ts : Timestamp)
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

theorem claimKnown_lease (s : State UserKind) (h : Inv s) (c : ClaimId) :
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

theorem edgeFact_differ (s : State UserKind) (h : Inv s) (e : EdgeId) (a b : NodeId) :
    (match (facts s).edge e with | some r => r.src != a || r.dst != b | none => false) =
      s.graph.endpointsDiffer e a b := by
  cases hf : s.graph.edges.find? (fun r => r.edge == e) with
  | none =>
    have := List.find?_eq_none.mp hf
    simp only [facts, hf, Option.map_none]
    symm
    simp only [Graph.endpointsDiffer, List.any_eq_false]
    intro r hr
    simp [this r hr]
  | some r =>
    have hr := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    simp only [beq_iff_eq] at he
    simp only [facts, hf, Option.map_some]
    rw [Bool.eq_iff_iff]
    simp only [Graph.endpointsDiffer, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro hh; exact ⟨r, hr, he, hh⟩
    · rintro ⟨q, hq, hqe, hh⟩
      have := edge_endpoints_fixed s h r q hr hq (he.trans hqe.symm)
      rw [this.1, this.2]; exact hh

theorem edgeFact_life (s : State UserKind) (e : EdgeId) :
    (match (facts s).edge e with | some r => r.life == .retired | none => false) =
      s.graph.edgeRetired e ∧ ((facts s).edge e).isNone = !s.graph.edgeKnown e := by
  cases hf : s.graph.edges.find? (fun r => r.edge == e) with
  | none =>
    have := List.find?_eq_none.mp hf
    have hk : s.graph.edgeKnown e = false := by
      simp only [Graph.edgeKnown, List.any_eq_false]; exact this
    have hg : s.graph.edgeRetired e = false := by
      simp only [Graph.edgeRetired, List.any_eq_false]
      intro r hr; simp [this r hr]
    simp [facts, hf, hk, hg]
  | some r =>
    have hr := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    have hk : s.graph.edgeKnown e = true := List.any_eq_true.mpr ⟨r, hr, he⟩
    cases hg : s.graph.edgeRetired e <;> simp [facts, hf, hk, hg, lifeOf]

theorem factGraphRules_eq (s : State UserKind) (h : Inv s) (ts : Timestamp) (now : s.lastTime ≤ ts)
    (op : Op UserKind) : factGraphRules (facts s) ts op = graphRules s.graph ts op := by
  have node : ∀ n, ((facts s).node n == some .retired) = s.graph.nodeRetired n ∧
      ((facts s).node n).isNone = !s.graph.nodeKnown n := by
    intro n
    have := nodeKnown_of_retired s.graph n
    cases h1 : s.graph.nodeKnown n <;> cases h2 : s.graph.nodeRetired n <;>
      simp_all [facts, lifeOf]
  have claim : ∀ c, ((facts s).claim c).isSome = s.graph.claimKnown c := by
    intro c; rw [← claimKnown_lease s h c]; simp [facts]
  have life : ∀ b, (lifeOf b == Life.retired) = b := by intro b; cases b <;> rfl
  cases op with
  | retireClaim c =>
    cases hl : s.graph.leaseOf c <;> simp [factGraphRules, graphRules, facts, hl, life]
  | transferClaim o h' x c =>
    cases hl : s.graph.leaseOf o with
    | none => simp [factGraphRules, graphRules, facts, hl]
    | some old =>
      have : (facts s).claim o = some ⟨old, lifeOf (s.graph.claimRetired o)⟩ := by simp [facts, hl]
      simp only [factGraphRules, graphRules, this, hl, life, node, claim]
  | _ =>
    simp only [factGraphRules, graphRules, factEndpointRules, endpointRules, node, claim,
      edgeFact_differ s h, (edgeFact_life s _).1, (edgeFact_life s _).2, heldFact_eq s h _ ts now]

theorem factCheck_eq_check (s : State UserKind) (h : Inv s) (ts : Timestamp) (op : Op UserKind) :
    factCheck s (facts s) ts op = check s ts op := by
  by_cases now : s.lastTime ≤ ts
  · simp only [factCheck, check, rules, factKindRules_eq, factGraphRules_eq s h ts now]
  · have hc : decide (ts < s.lastTime) = true := by simpa using now
    simp only [factCheck, check, rules, limitRules, hc, List.cons_append, firstBroken]
    repeat' split
    all_goals simp_all

theorem facts_genesis (t0 : Timestamp) : facts (genesis t0 : State UserKind) = emptyFacts := by
  simp [facts, genesis, emptyFacts, kindKnown, Graph.nodeKnown, Graph.leaseOf]

theorem facts_step (s s' : State UserKind) (ts : Timestamp) (op : Op UserKind)
    (hs : step s ts op = .ok s') : facts s' = advance (facts s) (s.lastId + 1) op := by
  obtain ⟨hv, rfl⟩ := (step_ok_iff s s' ts op).mp hs
  cases hv.rule with
  | addKind k fresh =>
    have hk : kindKnown s.kinds k = false := (not_iff_false (kindKnown_iff _ _)).mpr fresh
    have hr : kindRetired s.kinds k = false :=
      (not_iff_false (kindRetired_iff _ _)).mpr fun g => fresh (listed_of_kindIs g)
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
  | labelNode n k v active open_ =>
    have hr : (s.graph.nodes.any fun r => r.node == n && r.entry.isRetired) = false :=
      (not_iff_false (nodeRetired_iff _ _)).mpr open_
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
  | linkEdge e a b k active open_ src dst joins =>
    have hr : (s.graph.edges.any fun r => r.edge == e && r.entry.isRetired) = false :=
      (not_iff_false (edgeRetired_iff _ _)).mpr open_
    simp only [facts, advance, Facts.mk.injEq, and_true]
    refine ⟨rfl, rfl, ?_, rfl, rfl⟩
    funext j
    by_cases hj : j = e
    · subst hj
      simp [apply, applyGraph, setAt, Graph.edgeRetired, lifeOf, hr,
        show (EdgeEntry.linked k).isRetired = false from rfl]
    · have hj' : ¬ e = j := (fun e => hj e.symm); have hb := beq_false_of_ne hj'
      simp [apply, applyGraph, setAt, Graph.edgeRetired, hj, hj', hb]
  | retireEdge e a b listed open_ src dst joins =>
    simp only [facts, advance, Facts.mk.injEq, and_true]
    refine ⟨rfl, rfl, ?_, rfl, rfl⟩
    funext j
    by_cases hj : j = e
    · subst hj
      simp [apply, applyGraph, setAt, Graph.edgeRetired, lifeOf, EdgeEntry.isRetired]
    · have hj' : ¬ e = j := (fun e => hj e.symm); have hb := beq_false_of_ne hj'
      simp [apply, applyGraph, setAt, Graph.edgeRetired, hj, hj', hb]
  | acquireClaim n h' x c live fresh future free =>
    have hr : (s.graph.claims.any fun r => r.claim == c && r.status == .retired) = false :=
      (not_iff_false (claimRetired_iff _ _)).mpr fun ⟨r, hr, hc, _⟩ => fresh ⟨r, hr, hc⟩
    simp only [facts, advance, Facts.mk.injEq]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · funext j
      by_cases hj : j = c
      · subst hj
        simp [apply, applyGraph, setAt, Graph.leaseOf, Graph.claimRetired, lifeOf, hr]
      · have hj' : ¬ c = j := (fun e => hj e.symm); have hb := beq_false_of_ne hj'
        simp [apply, applyGraph, setAt, Graph.leaseOf, Graph.claimRetired, hj, hj', hb]
    · funext j
      by_cases hj : j = n
      · subst hj
        simp [apply, applyGraph, setAt]
      · have hj' : ¬ n = j := (fun e => hj e.symm); have hb := beq_false_of_ne hj'
        simp [apply, applyGraph, setAt, hj, hj', hb]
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
  | transferClaim o h' x c old lease open_ node current fresh future =>
    obtain ⟨hm, hc, hst⟩ := leaseOf_some lease
    have hf : (facts s).claim o = some ⟨old, lifeOf (s.graph.claimRetired o)⟩ := by
      simp [facts, lease]
    have hne : ¬ o = c := fun e => fresh ⟨old, hm, hc.trans e⟩
    have hr : (s.graph.claims.any fun r => r.claim == c && r.status == .retired) = false :=
      (not_iff_false (claimRetired_iff _ _)).mpr fun ⟨r, hr, hc, _⟩ => fresh ⟨r, hr, hc⟩
    have shape' : (apply s ts (.transferClaim o h' x c)).graph =
        { s.graph with claims := 
            [⟨s.lastId + 1, c, old.node, h', .leased, x⟩, retiredRow (s.lastId + 1) old] ++
              s.graph.claims } := by
      show applyGraph (s.lastId + 1) s.graph (.transferClaim o h' x c) = _
      simp [applyGraph, lease]
    simp only [advance, hf]
    simp only [facts, shape', Facts.mk.injEq]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · funext j
      by_cases hj : j = c
      · subst hj
        simp [setAt, Graph.leaseOf, Graph.claimRetired, lifeOf, retiredRow, hc, hr, hne]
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
