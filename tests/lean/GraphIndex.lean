import GraphBridge

set_option maxRecDepth 100000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace GraphIndexSpec

open GraphStoreSpec

variable {K V : Type}

def mapLookup [BEq K] : List (K × V) → K → Option V
  | [], _ => none
  | (k', v) :: rest, k => if k' == k then some v else mapLookup rest k

def mapInsert [BEq K] : List (K × V) → K → V → List (K × V)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v =>
    if k' == k then (k, v) :: rest else (k', v') :: mapInsert rest k v

def mapRemove [BEq K] : List (K × V) → K → List (K × V)
  | [], _ => []
  | (k', v') :: rest, k =>
    if k' == k then mapRemove rest k else (k', v') :: mapRemove rest k

def mapKeys (m : List (K × V)) : List K :=
  m.map (·.1)

def mapVals (m : List (K × V)) : List V :=
  m.map (·.2)

def setInsert [BEq K] (s : List K) (k : K) : List K :=
  if s.contains k then s else k :: s

def listGet? {α : Type} (xs : List α) (i : Nat) : Option α :=
  xs[i]?

def listSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, a => a :: xs
  | x :: xs, n + 1, a => x :: listSet xs n a

def zipLive (rows : List Nat) (live : List Bool) : List (Nat × Bool) :=
  rows.zip live

def liveRowsOf (rows : List Nat) (live : List Bool) : List Nat :=
  (zipLive rows live).filterMap fun p => if p.2 then some p.1 else none

def liveRevOf (rows : List Nat) (live : List Bool) : List Nat :=
  (liveRowsOf rows live).reverse

structure LiveSlots (K : Type) where
  rows : List Nat
  live : List Bool
  pos : List (K × Nat)
  deriving DecidableEq, Repr

def LiveSlots.empty : LiveSlots K :=
  { rows := [], live := [], pos := [] }

def LiveSlots.pushRaw (s : LiveSlots K) (row : Nat) : LiveSlots K :=
  { s with rows := s.rows ++ [row] }

def LiveSlots.reverseRows (s : LiveSlots K) : LiveSlots K :=
  { s with rows := s.rows.reverse }

def buildPos [BEq K] (keyOf : Nat → Option K) : List Nat → Nat → List (K × Nat) → List (K × Nat)
  | [], _, acc => acc
  | r :: rs, i, acc =>
    let acc' :=
      match keyOf r with
      | some key => mapInsert acc key i
      | none => acc
    buildPos keyOf rs (i + 1) acc'

def LiveSlots.reindex [BEq K] (s : LiveSlots K) (keyOf : Nat → Option K) : LiveSlots K :=
  { rows := s.rows
    live := List.replicate s.rows.length true
    pos := buildPos keyOf s.rows 0 [] }

def LiveSlots.compact [BEq K] (s : LiveSlots K) (keyOf : Nat → Option K) : LiveSlots K :=
  if s.rows.length ≤ 2 * s.pos.length + 8 then
    s
  else
    let kept := liveRowsOf s.rows s.live
    LiveSlots.reindex { rows := kept, live := List.replicate kept.length true, pos := [] } keyOf

def LiveSlots.tombstone [BEq K] (s : LiveSlots K) (key : K) : LiveSlots K :=
  match mapLookup s.pos key with
  | none => s
  | some i =>
    { rows := s.rows
      live := listSet s.live i false
      pos := mapRemove s.pos key }

def LiveSlots.insert [BEq K] (s : LiveSlots K) (key : K) (row : Nat) : LiveSlots K :=
  let i := s.rows.length
  { rows := s.rows ++ [row]
    live := s.live ++ [true]
    pos := mapInsert s.pos key i }

def LiveSlots.offset [BEq K] (s : LiveSlots K) (key : K) : Option Nat :=
  match mapLookup s.pos key with
  | none => none
  | some i => listGet? s.rows i

def LiveSlots.liveRev (s : LiveSlots K) : List Nat :=
  liveRevOf s.rows s.live

def LiveSlots.liveRows (s : LiveSlots K) : List Nat :=
  liveRowsOf s.rows s.live

def posKeysUnique (s : LiveSlots K) : Prop :=
  (mapKeys s.pos).Nodup

def posValsUnique (s : LiveSlots K) : Prop :=
  (mapVals s.pos).Nodup

def slotLive (s : LiveSlots K) (i : Nat) : Bool :=
  (listGet? s.live i).getD false

structure LiveSlotsWF [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K) : Prop where
  lenEq : s.rows.length = s.live.length
  keysNodup : posKeysUnique s
  valsNodup : posValsUnique s
  posSound :
    ∀ k i, mapLookup s.pos k = some i →
      i < s.rows.length ∧ slotLive s i = true ∧ keyOf ((listGet? s.rows i).getD 0) = some k
  liveMapped :
    ∀ i, i < s.rows.length → slotLive s i = true →
      ∃ k, mapLookup s.pos k = some i ∧ keyOf ((listGet? s.rows i).getD 0) = some k

def offsetsBelow (s : LiveSlots K) (n : Nat) : Prop :=
  ∀ r ∈ s.rows, r < n

theorem beq_false_of_ne [BEq K] [LawfulBEq K] {a b : K} (h : a ≠ b) : (a == b) = false := by
  cases hbeq : a == b
  · rfl
  · exact (h (beq_iff_eq.mp hbeq)).elim

theorem beq_true_of_eq [BEq K] [LawfulBEq K] {a b : K} (h : a = b) : (a == b) = true :=
  beq_iff_eq.mpr h

theorem mapLookup_nil [BEq K] (k : K) : mapLookup ([] : List (K × V)) k = none :=
  rfl

theorem mapLookup_cons_eq [BEq K] [LawfulBEq K] (k : K) (v : V) (rest : List (K × V)) :
    mapLookup ((k, v) :: rest) k = some v := by
  simp [mapLookup]

theorem mapLookup_cons_ne [BEq K] [LawfulBEq K] (k k' : K) (v : V) (rest : List (K × V))
    (h : k' ≠ k) : mapLookup ((k', v) :: rest) k = mapLookup rest k := by
  simp [mapLookup, beq_false_of_ne h]

theorem mapLookup_insert_eq [BEq K] [LawfulBEq K] (m : List (K × V)) (k : K) (v : V) :
    mapLookup (mapInsert m k v) k = some v := by
  induction m with
  | nil =>
    simp [mapInsert, mapLookup]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    by_cases h : k' = k
    · subst h
      simp [mapInsert, mapLookup]
    · simp [mapInsert, mapLookup, beq_false_of_ne h, ih]

theorem mapLookup_insert_ne [BEq K] [LawfulBEq K] (m : List (K × V)) (k k' : K) (v : V)
    (h : k' ≠ k) : mapLookup (mapInsert m k v) k' = mapLookup m k' := by
  induction m with
  | nil =>
    simp [mapInsert, mapLookup, beq_false_of_ne (Ne.symm h)]
  | cons p rest ih =>
    rcases p with ⟨k0, v0⟩
    by_cases hk : k0 = k
    · subst hk
      simp [mapInsert, mapLookup, beq_false_of_ne (Ne.symm h)]
    · by_cases hk' : k0 = k'
      · subst hk'
        simp [mapInsert, mapLookup, beq_false_of_ne hk]
      · simp [mapInsert, mapLookup, beq_false_of_ne hk, beq_false_of_ne hk', ih]

theorem lookup_none_of_not_mem_keys [BEq K] [LawfulBEq K] (m : List (K × V)) (k : K)
    (h : k ∉ mapKeys m) : mapLookup m k = none := by
  induction m with
  | nil =>
    simp [mapLookup]
  | cons p rest ih =>
    rcases p with ⟨k', v⟩
    have h' : k ≠ k' ∧ k ∉ mapKeys rest := by
      simpa [mapKeys] using h
    have hk : k' ≠ k := Ne.symm h'.1
    simp [mapLookup, beq_false_of_ne hk]
    exact ih h'.2

theorem lookup_none_not_mem_keys [BEq K] [LawfulBEq K] (m : List (K × V)) (k : K)
    (h : mapLookup m k = none) : k ∉ mapKeys m := by
  induction m with
  | nil =>
    simp [mapKeys]
  | cons p rest ih =>
    rcases p with ⟨k', v⟩
    by_cases hk : k' = k
    · subst hk
      simp [mapLookup] at h
    · simp [mapLookup, beq_false_of_ne hk] at h
      simpa [mapKeys] using And.intro (Ne.symm hk) (ih h)

theorem mapLookup_remove_eq [BEq K] [LawfulBEq K] (m : List (K × V)) (k : K)
    (hnd : (mapKeys m).Nodup) : mapLookup (mapRemove m k) k = none := by
  induction m with
  | nil =>
    simp [mapRemove, mapLookup]
  | cons p rest ih =>
    rcases p with ⟨k', v⟩
    have hnd' : (k' :: mapKeys rest).Nodup := by
      simpa [mapKeys] using hnd
    have hrest : (mapKeys rest).Nodup := (List.nodup_cons.mp hnd').2
    have hnin : k' ∉ mapKeys rest := (List.nodup_cons.mp hnd').1
    by_cases h : k' = k
    · subst h
      simp [mapRemove]
      exact ih hrest
    · simp [mapRemove, mapLookup, beq_false_of_ne h]
      exact ih hrest

theorem mapLookup_remove_ne [BEq K] [LawfulBEq K] (m : List (K × V)) (k k' : K)
    (h : k' ≠ k) : mapLookup (mapRemove m k) k' = mapLookup m k' := by
  induction m with
  | nil =>
    simp [mapRemove, mapLookup]
  | cons p rest ih =>
    rcases p with ⟨k0, v0⟩
    by_cases hk : k0 = k
    · subst hk
      simp [mapRemove, mapLookup, beq_false_of_ne (Ne.symm h), ih]
    · by_cases hk' : k0 = k'
      · subst hk'
        simp [mapRemove, mapLookup, beq_false_of_ne hk]
      · simp [mapRemove, mapLookup, beq_false_of_ne hk, beq_false_of_ne hk', ih]

theorem mapKeys_insert_fresh [BEq K] [LawfulBEq K] (m : List (K × V)) (k : K) (v : V)
    (h : mapLookup m k = none) :
    mapKeys (mapInsert m k v) = mapKeys m ++ [k] := by
  induction m with
  | nil =>
    simp [mapInsert, mapKeys]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    by_cases hk : k' = k
    · subst hk
      simp [mapLookup] at h
    · simp [mapLookup, beq_false_of_ne hk] at h
      simpa [mapInsert, mapKeys, beq_false_of_ne hk] using ih h

theorem mapKeys_remove [BEq K] [LawfulBEq K] (m : List (K × V)) (k : K)
    (hnd : (mapKeys m).Nodup) :
    mapKeys (mapRemove m k) = (mapKeys m).filter fun x => !(x == k) := by
  induction m with
  | nil =>
    simp [mapRemove, mapKeys]
  | cons p rest ih =>
    rcases p with ⟨k', v⟩
    have hnd' : (k' :: mapKeys rest).Nodup := by
      simpa [mapKeys] using hnd
    have hrest : (mapKeys rest).Nodup := (List.nodup_cons.mp hnd').2
    by_cases h : k' = k
    · subst h
      simp [mapRemove, mapKeys]
      have hnin : k' ∉ mapKeys rest := (List.nodup_cons.mp hnd').1
      have hfilter : (mapKeys rest).filter (fun x => !(x == k')) = mapKeys rest := by
        apply List.filter_eq_self.mpr
        intro x hx
        have hxk : x ≠ k' := by
          intro heq
          exact hnin (heq ▸ hx)
        simp [beq_false_of_ne hxk]
      have hrem : mapKeys (mapRemove rest k') = mapKeys rest := by
        have := ih hrest
        simpa [hfilter] using this
      have : mapKeys (mapRemove rest k') =
          (mapKeys rest).filter fun x => !(x == k') := by
        simpa [hfilter] using hrem
      simpa [mapKeys] using this
    · simpa [mapRemove, mapKeys, beq_false_of_ne h] using ih hrest

theorem mapVals_insert_fresh [BEq K] [LawfulBEq K] (m : List (K × V)) (k : K) (v : V)
    (h : mapLookup m k = none) :
    mapVals (mapInsert m k v) = mapVals m ++ [v] := by
  induction m with
  | nil =>
    simp [mapInsert, mapVals]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    by_cases hk : k' = k
    · subst hk
      simp [mapLookup] at h
    · simp [mapLookup, beq_false_of_ne hk] at h
      simpa [mapInsert, mapVals, beq_false_of_ne hk] using ih h

theorem mem_mapKeys_of_lookup [BEq K] [LawfulBEq K] (m : List (K × V)) (k : K) (v : V)
    (h : mapLookup m k = some v) : k ∈ mapKeys m := by
  induction m with
  | nil =>
    simp [mapLookup] at h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    by_cases hk : k' = k
    · subst hk
      simp [mapKeys]
    · simp [mapLookup, beq_false_of_ne hk] at h
      simpa [mapKeys] using Or.inr (ih h)

theorem mem_mapVals_of_lookup [BEq K] [LawfulBEq K] (m : List (K × V)) (k : K) (v : V)
    (h : mapLookup m k = some v) : v ∈ mapVals m := by
  induction m with
  | nil =>
    simp [mapLookup] at h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    by_cases hk : k' = k
    · subst hk
      simp [mapLookup] at h
      subst h
      simp [mapVals]
    · simp [mapLookup, beq_false_of_ne hk] at h
      simpa [mapVals] using Or.inr (ih h)

theorem lookup_of_mem_nodup [BEq K] [LawfulBEq K] (m : List (K × V)) (k : K) (v : V)
    (hnd : (mapKeys m).Nodup) (hm : (k, v) ∈ m) : mapLookup m k = some v := by
  induction m with
  | nil =>
    cases hm
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    have hnd' : (k' :: mapKeys rest).Nodup := by
      simpa [mapKeys] using hnd
    cases hm with
    | head =>
      simp [mapLookup]
    | tail _ hm' =>
      have hk : k' ≠ k := by
        intro heq
        subst heq
        have : k' ∈ mapKeys rest := List.mem_map.mpr ⟨(k', v), hm', rfl⟩
        exact (List.nodup_cons.mp hnd').1 this
      simp [mapLookup, beq_false_of_ne hk]
      exact ih (List.nodup_cons.mp hnd').2 hm'

theorem nodup_append_singleton {α : Type} (xs : List α) (a : α)
    (hnd : xs.Nodup) (hn : a ∉ xs) : (xs ++ [a]).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hnd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
  intro x hx y hy
  simp at hy
  subst hy
  intro heq
  exact hn (heq ▸ hx)

theorem listGet?_append_left {α : Type} (xs ys : List α) (i : Nat) (h : i < xs.length) :
    listGet? (xs ++ ys) i = listGet? xs i := by
  simp [listGet?, List.getElem?_append, h]

theorem listGet?_append_last {α : Type} (xs : List α) (a : α) :
    listGet? (xs ++ [a]) xs.length = some a := by
  simp [listGet?]

theorem listGet?_set_eq {α : Type} (xs : List α) (i : Nat) (a : α) (h : i < xs.length) :
    listGet? (listSet xs i a) i = some a := by
  induction xs generalizing i with
  | nil =>
    cases h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp [listSet, listGet?]
    | succ n =>
      simp [listSet, listGet?] at h ⊢
      exact ih n h

theorem listGet?_set_ne {α : Type} (xs : List α) (i j : Nat) (a : α) (h : i ≠ j) :
    listGet? (listSet xs i a) j = listGet? xs j := by
  induction xs generalizing i j with
  | nil =>
    simp [listSet, listGet?]
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero =>
        exact (h rfl).elim
      | succ n =>
        simp [listSet, listGet?]
    | succ m =>
      cases j with
      | zero =>
        simp [listSet, listGet?]
      | succ n =>
        simp [listSet, listGet?]
        exact ih m n (fun heq => h (congrArg Nat.succ heq))

theorem listSet_length {α : Type} (xs : List α) (i : Nat) (a : α) :
    (listSet xs i a).length = xs.length := by
  induction xs generalizing i with
  | nil =>
    simp [listSet]
  | cons x xs ih =>
    cases i with
    | zero =>
      simp [listSet]
    | succ n =>
      simp [listSet, ih]

theorem liveRowsOf_append_true (rows : List Nat) (live : List Bool) (row : Nat)
    (h : rows.length = live.length) :
    liveRowsOf (rows ++ [row]) (live ++ [true]) = liveRowsOf rows live ++ [row] := by
  simp [liveRowsOf, zipLive, List.zip_append h]

theorem liveRev_append_true (rows : List Nat) (live : List Bool) (row : Nat)
    (h : rows.length = live.length) :
    liveRevOf (rows ++ [row]) (live ++ [true]) = row :: liveRevOf rows live := by
  simp [liveRevOf, liveRowsOf_append_true rows live row h]

theorem listGet?_replicate_true (n i : Nat) (h : i < n) :
    listGet? (List.replicate n true) i = some true := by
  simp [listGet?, List.getElem?_replicate, h]

theorem empty_wf [BEq K] [LawfulBEq K] (keyOf : Nat → Option K) :
    LiveSlotsWF (LiveSlots.empty : LiveSlots K) keyOf := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [posKeysUnique, LiveSlots.empty, mapKeys]
  · simp [posValsUnique, LiveSlots.empty, mapVals]
  · intro k i h
    simp [LiveSlots.empty, mapLookup] at h
  · intro i hi
    simp [LiveSlots.empty] at hi

theorem empty_offsets (n : Nat) :
    offsetsBelow (LiveSlots.empty : LiveSlots K) n := by
  intro r hr
  simp [LiveSlots.empty] at hr

theorem insert_fresh_lookup [BEq K] [LawfulBEq K] (s : LiveSlots K) (key : K) (row : Nat)
    (hfresh : mapLookup s.pos key = none) :
    mapLookup (s.insert key row).pos key = some s.rows.length := by
  simp [LiveSlots.insert, mapLookup_insert_eq]

theorem insert_preserves_wf [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (key : K) (row : Nat) (hwf : LiveSlotsWF s keyOf)
    (hfresh : mapLookup s.pos key = none)
    (hkey : keyOf row = some key) :
    LiveSlotsWF (s.insert key row) keyOf := by
  have hlen := hwf.lenEq
  have hnin : key ∉ mapKeys s.pos := lookup_none_not_mem_keys s.pos key hfresh
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [LiveSlots.insert, hlen]
  · simp [posKeysUnique, LiveSlots.insert, mapKeys_insert_fresh s.pos key s.rows.length hfresh]
    exact nodup_append_singleton _ _ hwf.keysNodup hnin
  · simp [posValsUnique, LiveSlots.insert, mapVals_insert_fresh s.pos key s.rows.length hfresh]
    apply nodup_append_singleton
    · exact hwf.valsNodup
    · intro hm
      rcases List.mem_map.mp hm with ⟨p, hp, hv⟩
      have hlt : p.2 < s.rows.length :=
        (hwf.posSound p.1 p.2 (lookup_of_mem_nodup s.pos p.1 p.2 hwf.keysNodup hp)).1
      exact Nat.ne_of_lt hlt hv
  · intro k i hlook
    by_cases hk : k = key
    · subst hk
      have hi : i = s.rows.length := by
        have := mapLookup_insert_eq s.pos k s.rows.length
        simp [LiveSlots.insert] at hlook
        exact Option.some.inj (hlook.symm.trans this)
      subst hi
      refine ⟨?_, ?_, ?_⟩
      · simp [LiveSlots.insert]
      · simp [slotLive, LiveSlots.insert, listGet?, hlen]
      · simp [LiveSlots.insert, listGet?_append_last, hkey]
    · have hlook' : mapLookup s.pos k = some i := by
        simpa [LiveSlots.insert, mapLookup_insert_ne s.pos key k s.rows.length hk] using hlook
      have hs := hwf.posSound k i hlook'
      refine ⟨?_, ?_, ?_⟩
      · simp [LiveSlots.insert]
        exact Nat.lt_succ_of_lt hs.1
      · have hi : i < s.live.length := by
          rw [← hlen]
          exact hs.1
        simp [slotLive, LiveSlots.insert, listGet?_append_left s.live [true] i hi]
        exact hs.2.1
      · simp [LiveSlots.insert, listGet?_append_left s.rows [row] i hs.1]
        exact hs.2.2
  · intro i hi hlive
    simp [LiveSlots.insert] at hi
    by_cases hlast : i = s.rows.length
    · subst hlast
      refine ⟨key, ?_, ?_⟩
      · simp [LiveSlots.insert, mapLookup_insert_eq]
      · simp [LiveSlots.insert, listGet?_append_last, hkey]
    · have hi' : i < s.rows.length := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hlast
      have hlive' : slotLive s i = true := by
        have hib : i < s.live.length := by
          rw [← hlen]
          exact hi'
        simp [slotLive, LiveSlots.insert] at hlive ⊢
        rwa [listGet?_append_left s.live [true] i hib] at hlive
      rcases hwf.liveMapped i hi' hlive' with ⟨k, hk, hkeyi⟩
      have hkne : k ≠ key := by
        intro heq
        subst heq
        simp [hfresh] at hk
      refine ⟨k, ?_, ?_⟩
      · simp [LiveSlots.insert, mapLookup_insert_ne s.pos key k s.rows.length hkne, hk]
      · simp [LiveSlots.insert, listGet?_append_left s.rows [row] i hi']
        exact hkeyi

theorem insert_preserves_offsets [BEq K] (s : LiveSlots K) (key : K) (row n : Nat)
    (hoff : offsetsBelow s n) (hrow : row < n) :
    offsetsBelow (s.insert key row) n := by
  intro r hr
  simp [LiveSlots.insert] at hr
  cases hr with
  | inl h => exact hoff r h
  | inr h =>
    subst h
    exact hrow

theorem insert_liveRev [BEq K] (s : LiveSlots K) (key : K) (row : Nat)
    (hlen : s.rows.length = s.live.length) :
    (s.insert key row).liveRev = row :: s.liveRev := by
  simp [LiveSlots.liveRev, LiveSlots.insert, liveRev_append_true s.rows s.live row hlen]

theorem insert_offset_eq [BEq K] [LawfulBEq K] (s : LiveSlots K) (key : K) (row : Nat)
    (hfresh : mapLookup s.pos key = none) :
    (s.insert key row).offset key = some row := by
  simp [LiveSlots.offset, LiveSlots.insert, mapLookup_insert_eq, listGet?_append_last]

theorem insert_offset_ne [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (key k : K) (row : Nat) (hwf : LiveSlotsWF s keyOf) (h : k ≠ key) :
    (s.insert key row).offset k = s.offset k := by
  simp [LiveSlots.offset, LiveSlots.insert, mapLookup_insert_ne s.pos key k s.rows.length h]
  cases hlook : mapLookup s.pos k with
  | none =>
    simp
  | some i =>
    have hi : i < s.rows.length := (hwf.posSound k i hlook).1
    simp [listGet?_append_left s.rows [row] i hi]

theorem liveRowsOf_cons_true (r : Nat) (rows : List Nat) (live : List Bool) :
    liveRowsOf (r :: rows) (true :: live) = r :: liveRowsOf rows live := by
  simp [liveRowsOf, zipLive]

theorem liveRowsOf_cons_false (r : Nat) (rows : List Nat) (live : List Bool) :
    liveRowsOf (r :: rows) (false :: live) = liveRowsOf rows live := by
  simp [liveRowsOf, zipLive]

theorem liveRowsOf_set_false_zero (r : Nat) (rows : List Nat) (live : List Bool) :
    liveRowsOf (r :: rows) (listSet (true :: live) 0 false) = liveRowsOf rows live := by
  simp [listSet, liveRowsOf_cons_false]

theorem liveRowsOf_replicate_true (rows : List Nat) :
    liveRowsOf rows (List.replicate rows.length true) = rows := by
  induction rows with
  | nil =>
    simp [liveRowsOf, zipLive]
  | cons r rs ih =>
    simp [List.replicate, liveRowsOf_cons_true, ih]

theorem tombstone_absent [BEq K] [LawfulBEq K] (s : LiveSlots K) (key : K)
    (h : mapLookup s.pos key = none) : s.tombstone key = s := by
  simp [LiveSlots.tombstone, h]

theorem tombstone_preserves_len [BEq K] (s : LiveSlots K) (key : K)
    (hlen : s.rows.length = s.live.length) :
    (s.tombstone key).rows.length = (s.tombstone key).live.length := by
  unfold LiveSlots.tombstone
  cases hlook : mapLookup s.pos key with
  | none =>
    simp [hlen]
  | some i =>
    simp [listSet_length, hlen]

theorem tombstone_live_eq [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (key : K) (i : Nat) (hwf : LiveSlotsWF s keyOf) (hlook : mapLookup s.pos key = some i) :
    slotLive (s.tombstone key) i = false := by
  have hi : i < s.rows.length := (hwf.posSound key i hlook).1
  have hil : i < s.live.length := by
    rw [← hwf.lenEq]
    exact hi
  simp [LiveSlots.tombstone, hlook, slotLive, listGet?_set_eq s.live i false hil]

theorem tombstone_live_ne [BEq K] [LawfulBEq K] (s : LiveSlots K) (key : K) (i j : Nat)
    (hlook : mapLookup s.pos key = some i) (hne : j ≠ i) :
    slotLive (s.tombstone key) j = slotLive s j := by
  simp [LiveSlots.tombstone, hlook, slotLive, listGet?_set_ne s.live i j false (Ne.symm hne)]

theorem mapVals_remove_mem [BEq K] [LawfulBEq K] (m : List (K × V)) (k : K) (v : V)
    (h : v ∈ mapVals (mapRemove m k)) : v ∈ mapVals m := by
  induction m with
  | nil =>
    simp [mapRemove, mapVals] at h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    by_cases hk : k' = k
    · subst hk
      simp [mapRemove] at h
      simpa [mapVals] using Or.inr (ih h)
    · simp [mapRemove, beq_false_of_ne hk] at h
      have h' : v = v' ∨ v ∈ mapVals (mapRemove rest k) := by
        simpa [mapVals] using h
      cases h' with
      | inl hvv =>
        simp [mapVals, hvv]
      | inr hvr =>
        simpa [mapVals] using Or.inr (ih hvr)

theorem mapRemove_vals_nodup [BEq K] [LawfulBEq K] (m : List (K × V)) (k : K)
    (hnd : (mapVals m).Nodup) : (mapVals (mapRemove m k)).Nodup := by
  induction m with
  | nil =>
    simp [mapRemove, mapVals]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    have hnd' : (v' :: mapVals rest).Nodup := by
      simpa [mapVals] using hnd
    by_cases hk : k' = k
    · subst hk
      simp [mapRemove]
      exact ih (List.nodup_cons.mp hnd').2
    · have hgoal : (v' :: mapVals (mapRemove rest k)).Nodup := by
        apply List.nodup_cons.mpr
        refine ⟨?_, ih (List.nodup_cons.mp hnd').2⟩
        intro hm
        exact (List.nodup_cons.mp hnd').1 (mapVals_remove_mem rest k v' hm)
      simpa [mapRemove, mapVals, beq_false_of_ne hk] using hgoal

theorem lookup_idx_ne_of_ne [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (hwf : LiveSlotsWF s keyOf) (k1 k2 : K) (i1 i2 : Nat)
    (h1 : mapLookup s.pos k1 = some i1) (h2 : mapLookup s.pos k2 = some i2) (hne : k1 ≠ k2) :
    i1 ≠ i2 := by
  intro heq
  subst heq
  have hm1 : i1 ∈ mapVals s.pos := mem_mapVals_of_lookup s.pos k1 i1 h1
  have : (mapVals s.pos).Nodup := hwf.valsNodup
  have hk : k1 = k2 := by
    have hs1 := hwf.posSound k1 i1 h1
    have hs2 := hwf.posSound k2 i1 h2
    have : some k1 = some k2 := hs1.2.2.symm.trans hs2.2.2
    exact Option.some.inj this
  exact hne hk

theorem tombstone_preserves_wf [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (key : K) (hwf : LiveSlotsWF s keyOf) :
    LiveSlotsWF (s.tombstone key) keyOf := by
  cases hlook : mapLookup s.pos key with
  | none =>
    simpa [tombstone_absent s key hlook] using hwf
  | some i =>
    have hs := hwf.posSound key i hlook
    have hlen := hwf.lenEq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [LiveSlots.tombstone, hlook, listSet_length, hlen]
    · simp [posKeysUnique, LiveSlots.tombstone, hlook]
      have hfilt := mapKeys_remove s.pos key hwf.keysNodup
      rw [hfilt]
      exact (List.filter_sublist).nodup hwf.keysNodup
    · simp [posValsUnique, LiveSlots.tombstone, hlook]
      exact mapRemove_vals_nodup s.pos key hwf.valsNodup
    · intro k j hkj
      have hpos : (s.tombstone key).pos = mapRemove s.pos key := by
        simp [LiveSlots.tombstone, hlook]
      have hkj0 : mapLookup (mapRemove s.pos key) k = some j := by
        simpa [hpos] using hkj
      have hkne : k ≠ key := by
        intro heq
        have hnone := mapLookup_remove_eq s.pos key hwf.keysNodup
        rw [heq, hnone] at hkj0
        cases hkj0
      have hkj' : mapLookup s.pos k = some j := by
        rwa [mapLookup_remove_ne s.pos key k hkne] at hkj0
      have hsj := hwf.posSound k j hkj'
      have hji : j ≠ i := lookup_idx_ne_of_ne s keyOf hwf k key j i hkj' hlook hkne
      refine ⟨?_, ?_, ?_⟩
      · simpa [LiveSlots.tombstone, hlook] using hsj.1
      · have hslot : slotLive (s.tombstone key) j = slotLive s j :=
          tombstone_live_ne s key i j hlook hji
        simp [hslot, hsj.2.1]
      · simpa [LiveSlots.tombstone, hlook] using hsj.2.2
    · intro j hj hlive
      have hj' : j < s.rows.length := by
        simpa [LiveSlots.tombstone, hlook] using hj
      have hne : j ≠ i := by
        intro heq
        have hdead : slotLive (s.tombstone key) i = false :=
          tombstone_live_eq s keyOf key i hwf hlook
        rw [heq] at hlive
        simp [hdead] at hlive
      have hlive' : slotLive s j = true := by
        have hslot := tombstone_live_ne s key i j hlook hne
        have hliveT : slotLive (s.tombstone key) j = true := hlive
        rwa [hslot] at hliveT
      rcases hwf.liveMapped j hj' hlive' with ⟨k, hk, hkeyj⟩
      have hkne : k ≠ key := by
        intro heq
        have : i = j := Option.some.inj (hlook.symm.trans (heq ▸ hk))
        exact hne this.symm
      refine ⟨k, ?_, ?_⟩
      · simp [LiveSlots.tombstone, hlook, mapLookup_remove_ne s.pos key k hkne, hk]
      · simpa [LiveSlots.tombstone, hlook] using hkeyj

theorem tombstone_rows [BEq K] (s : LiveSlots K) (key : K) :
    (s.tombstone key).rows = s.rows := by
  unfold LiveSlots.tombstone
  cases mapLookup s.pos key <;> rfl

theorem tombstone_preserves_offsets [BEq K] (s : LiveSlots K) (key : K) (n : Nat)
    (h : offsetsBelow s n) : offsetsBelow (s.tombstone key) n := by
  intro r hr
  rw [tombstone_rows] at hr
  exact h r hr

theorem buildPos_lookup_none_of_empty [BEq K] (keyOf : Nat → Option K) (i : Nat) (k : K) :
    mapLookup (buildPos keyOf [] i []) k = none := by
  simp [buildPos, mapLookup]

theorem mem_mapKeys_insert [BEq K] [LawfulBEq K] (m : List (K × Nat)) (key : K) (i : Nat) (k : K)
    (h : k ∈ mapKeys (mapInsert m key i)) : k = key ∨ k ∈ mapKeys m := by
  induction m with
  | nil =>
    simp [mapInsert, mapKeys] at h
    exact Or.inl h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    by_cases hk : k' = key
    · subst hk
      simp [mapInsert] at h
      simpa [mapKeys] using h
    · simp [mapInsert, beq_false_of_ne hk] at h
      have h' : k = k' ∨ k ∈ mapKeys (mapInsert rest key i) := by
        simpa [mapKeys] using h
      cases h' with
      | inl heq =>
        simp [mapKeys, heq]
      | inr hin =>
        rcases ih hin with heq | hm
        · exact Or.inl heq
        · exact Or.inr (by simpa [mapKeys] using Or.inr hm)

theorem mem_buildPos_keys [BEq K] [LawfulBEq K] (keyOf : Nat → Option K)
    (rows : List Nat) (i : Nat) (acc : List (K × Nat)) (k : K)
    (h : k ∈ mapKeys (buildPos keyOf rows i acc)) :
    k ∈ mapKeys acc ∨ ∃ r ∈ rows, keyOf r = some k := by
  induction rows generalizing i acc with
  | nil =>
    simp [buildPos] at h
    exact Or.inl h
  | cons r rs ih =>
    simp [buildPos] at h
    cases hkey : keyOf r with
    | none =>
      simp [hkey] at h
      rcases ih (i + 1) acc h with hacc | ⟨r', hr', hk⟩
      · exact Or.inl hacc
      · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', hk⟩
    | some key =>
      simp [hkey] at h
      rcases ih (i + 1) (mapInsert acc key i) h with hacc | ⟨r', hr', hk⟩
      · rcases mem_mapKeys_insert acc key i k hacc with heq | hin
        · subst heq
          exact Or.inr ⟨r, List.mem_cons_self, hkey⟩
        · exact Or.inl hin
      · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', hk⟩

theorem offsetsBelow_grow (s : LiveSlots K) (n m : Nat)
    (h : offsetsBelow s n) (hle : n ≤ m) : offsetsBelow s m := by
  intro r hr
  exact Nat.lt_of_lt_of_le (h r hr) hle

theorem compact_threshold_skip [BEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (h : s.rows.length ≤ 2 * s.pos.length + 8) :
    s.compact keyOf = s := by
  simp [LiveSlots.compact, h]

theorem compact_rows_of_skip [BEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (h : s.rows.length ≤ 2 * s.pos.length + 8) :
    (s.compact keyOf).rows = s.rows := by
  simp [compact_threshold_skip s keyOf h]

theorem reindex_rows [BEq K] (s : LiveSlots K) (keyOf : Nat → Option K) :
    (s.reindex keyOf).rows = s.rows :=
  rfl

theorem reindex_live [BEq K] (s : LiveSlots K) (keyOf : Nat → Option K) :
    (s.reindex keyOf).live = List.replicate s.rows.length true :=
  rfl

theorem buildPos_nil [BEq K] (keyOf : Nat → Option K) (i : Nat) (acc : List (K × Nat)) :
    buildPos keyOf [] i acc = acc :=
  rfl

theorem lookup_buildPos_none_row [BEq K] [LawfulBEq K] (keyOf : Nat → Option K)
    (r : Nat) (rs : List Nat) (i : Nat) (acc : List (K × Nat)) (k : K)
    (h : keyOf r = none) :
    mapLookup (buildPos keyOf (r :: rs) i acc) k =
      mapLookup (buildPos keyOf rs (i + 1) acc) k := by
  simp [buildPos, h]

theorem lookup_buildPos_later [BEq K] [LawfulBEq K] (keyOf : Nat → Option K)
    (rows : List Nat) (i : Nat) (acc : List (K × Nat)) (key : K)
    (hnot : ∀ r ∈ rows, keyOf r ≠ some key) :
    mapLookup (buildPos keyOf rows i acc) key = mapLookup acc key := by
  induction rows generalizing i acc with
  | nil =>
    simp [buildPos]
  | cons r rs ih =>
    simp [buildPos]
    cases hkey : keyOf r with
    | none =>
      simp [hkey]
      exact ih (i + 1) acc (fun r' hr' => hnot r' (List.mem_cons_of_mem _ hr'))
    | some key' =>
      have hne : key' ≠ key := by
        intro heq
        exact hnot r List.mem_cons_self (by simp [hkey, heq])
      simp [hkey]
      have := ih (i + 1) (mapInsert acc key' i) (fun r' hr' => hnot r' (List.mem_cons_of_mem _ hr'))
      rw [this, mapLookup_insert_ne acc key' key i (Ne.symm hne)]

theorem lookup_buildPos_some_eq [BEq K] [LawfulBEq K] (keyOf : Nat → Option K)
    (r : Nat) (rs : List Nat) (i : Nat) (acc : List (K × Nat)) (key : K)
    (h : keyOf r = some key)
    (hnot : ∀ r' ∈ rs, keyOf r' ≠ some key) :
    mapLookup (buildPos keyOf (r :: rs) i acc) key = some i := by
  simp [buildPos, h]
  rw [lookup_buildPos_later keyOf rs (i + 1) (mapInsert acc key i) key hnot]
  exact mapLookup_insert_eq acc key i

theorem listGet?_cons_zero {α : Type} (x : α) (xs : List α) :
    listGet? (x :: xs) 0 = some x := by
  simp [listGet?]

theorem listGet?_cons_succ {α : Type} (x : α) (xs : List α) (i : Nat) :
    listGet? (x :: xs) (i + 1) = listGet? xs i := by
  simp [listGet?]

def keysOfRows (keyOf : Nat → Option K) (rows : List Nat) : List K :=
  rows.filterMap keyOf

theorem mem_keysOfRows (keyOf : Nat → Option K) (rows : List Nat) (k : K)
    (h : k ∈ keysOfRows keyOf rows) : ∃ r ∈ rows, keyOf r = some k := by
  simpa [keysOfRows, List.mem_filterMap] using h

theorem nodup_keys_head_not_tail [BEq K] [LawfulBEq K] (keyOf : Nat → Option K)
    (r : Nat) (rs : List Nat) (key : K)
    (hnd : (keysOfRows keyOf (r :: rs)).Nodup)
    (h : keyOf r = some key) :
    ∀ r' ∈ rs, keyOf r' ≠ some key := by
  intro r' hr' heq
  have hmem : key ∈ keysOfRows keyOf rs := by
    simp [keysOfRows, List.mem_filterMap]
    exact ⟨r', hr', heq⟩
  have hnin : key ∉ keysOfRows keyOf rs :=
    (List.nodup_cons.mp (by simpa [keysOfRows, h] using hnd)).1
  exact hnin hmem

theorem mem_liveRowsOf (rows : List Nat) (live : List Bool) (r : Nat)
    (h : r ∈ liveRowsOf rows live) : r ∈ rows := by
  induction rows generalizing live with
  | nil =>
    simp [liveRowsOf, zipLive] at h
  | cons x xs ih =>
    cases live with
    | nil =>
      simp [liveRowsOf, zipLive] at h
    | cons b bs =>
      cases b with
      | false =>
        simp [liveRowsOf_cons_false] at h
        exact List.mem_cons_of_mem _ (ih bs h)
      | true =>
        simp [liveRowsOf_cons_true] at h
        cases h with
        | inl heq =>
          subst heq
          exact List.mem_cons_self
        | inr hin =>
          exact List.mem_cons_of_mem _ (ih bs hin)

theorem compact_preserves_offsets [BEq K] (s : LiveSlots K) (keyOf : Nat → Option K) (n : Nat)
    (h : offsetsBelow s n) : offsetsBelow (s.compact keyOf) n := by
  intro r hr
  by_cases hskip : s.rows.length ≤ 2 * s.pos.length + 8
  · simp [LiveSlots.compact, hskip] at hr
    exact h r hr
  · simp [LiveSlots.compact, hskip, LiveSlots.reindex] at hr
    exact h r (mem_liveRowsOf s.rows s.live r hr)

theorem compact_skip_liveRev [BEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (h : s.rows.length ≤ 2 * s.pos.length + 8) :
    (s.compact keyOf).liveRev = s.liveRev := by
  simp [compact_threshold_skip s keyOf h]

theorem compact_skip_offset [BEq K] (s : LiveSlots K) (keyOf : Nat → Option K) (key : K)
    (h : s.rows.length ≤ 2 * s.pos.length + 8) :
    (s.compact keyOf).offset key = s.offset key := by
  simp [compact_threshold_skip s keyOf h]

theorem insert_preserves_slot_wf [BEq K] [LawfulBEq K] (s : LiveSlots K)
    (keyOf : Nat → Option K) (key : K) (row : Nat)
    (hwf : LiveSlotsWF s keyOf) (hfresh : mapLookup s.pos key = none)
    (hkey : keyOf row = some key) :
    LiveSlotsWF (s.insert key row) keyOf :=
  insert_preserves_wf s keyOf key row hwf hfresh hkey

theorem tombstone_preserves_slot_wf [BEq K] [LawfulBEq K] (s : LiveSlots K)
    (keyOf : Nat → Option K) (key : K) (hwf : LiveSlotsWF s keyOf) :
    LiveSlotsWF (s.tombstone key) keyOf :=
  tombstone_preserves_wf s keyOf key hwf

def nodeSlotKey (nodes : List NodeRow) (idx : Nat) : Option (NodeId × Kind) :=
  match listGet? nodes idx with
  | some row => some (row.nodeId, row.kind)
  | none => none

def edgeSlotKey (edges : List EdgeRow) (idx : Nat) : Option EdgeId :=
  match listGet? edges idx with
  | some row => some row.edgeId
  | none => none

def leaseSlotKey (claims : List ClaimRow) (idx : Nat) : Option ClaimId :=
  match listGet? claims idx with
  | some row => some row.claimId
  | none => none

structure GraphIndex where
  kinds : List (Kind × Bool)
  nodeExists : List NodeId
  retiredNodes : List NodeId
  nodeIdsOldest : List NodeId
  carriedKinds : List (NodeId × List Kind)
  activeNodes : LiveSlots (NodeId × Kind)
  activeNodesById : List (NodeId × List Nat)
  nodeHistory : List (NodeId × List Nat)
  edgeExists : List EdgeId
  retiredEdges : List EdgeId
  edgeFirst : List (EdgeId × Nat)
  activeEdges : LiveSlots EdgeId
  edgesFrom : List (NodeId × List Nat)
  edgesTo : List (NodeId × List Nat)
  claimExists : List ClaimId
  retiredClaims : List ClaimId
  claimLease : List (ClaimId × Nat)
  liveLeases : LiveSlots ClaimId
  leasesByNode : List (NodeId × List Nat)
  claimHistory : List (NodeId × List Nat)
  changesAt : List (EventId × List Change)
  deriving Repr

def GraphIndex.empty : GraphIndex :=
  { kinds := []
    nodeExists := []
    retiredNodes := []
    nodeIdsOldest := []
    carriedKinds := []
    activeNodes := LiveSlots.empty
    activeNodesById := []
    nodeHistory := []
    edgeExists := []
    retiredEdges := []
    edgeFirst := []
    activeEdges := LiveSlots.empty
    edgesFrom := []
    edgesTo := []
    claimExists := []
    retiredClaims := []
    claimLease := []
    liveLeases := LiveSlots.empty
    leasesByNode := []
    claimHistory := []
    changesAt := [] }

structure RecState where
  events : List EventRow
  vocab : List VocabRow
  nodes : List NodeRow
  edges : List EdgeRow
  claims : List ClaimRow
  index : GraphIndex
  deriving Repr

def vocabWire (vocab : List VocabRow) : List VocabRow :=
  let split := (vocab.findIdx? fun row => row.eventId != 1).getD vocab.length
  (vocab.drop split).reverse ++ vocab.take split

def vocabIsGenesis (row : VocabRow) : Bool :=
  row.eventId == 1

theorem vocab_not_genesis_eq (row : VocabRow) :
    (row.eventId != 1) = !vocabIsGenesis row := by
  unfold vocabIsGenesis
  cases h : row.eventId == 1 with
  | false =>
    have : ¬ row.eventId = 1 := by
      intro heq
      simp [heq] at h
    simp [h, this]
  | true =>
    have : row.eventId = 1 := (beq_iff_eq).mp h
    simp [h, this]

theorem vocab_split_eq (vocab : List VocabRow) :
    vocab.drop ((vocab.findIdx? fun row => row.eventId != 1).getD vocab.length) =
        vocab.dropWhile vocabIsGenesis ∧
      vocab.take ((vocab.findIdx? fun row => row.eventId != 1).getD vocab.length) =
        vocab.takeWhile vocabIsGenesis := by
  induction vocab with
  | nil =>
    simp
  | cons a t ih =>
    cases h : vocabIsGenesis a with
    | false =>
      have hne : (a.eventId != 1) = true := by
        simp [vocab_not_genesis_eq, h]
      simp [List.findIdx?_cons, List.dropWhile, List.takeWhile, h, hne]
    | true =>
      have hne : (a.eventId != 1) = false := by
        simp [vocab_not_genesis_eq, h]
      cases hf : t.findIdx? (fun r => r.eventId != 1) with
      | none =>
        simpa [List.findIdx?_cons, List.dropWhile, List.takeWhile, h, hne, hf] using ih
      | some i =>
        simpa [List.findIdx?_cons, List.dropWhile, List.takeWhile, h, hne, hf] using ih

theorem vocab_while_append_last (vocab : List VocabRow) (row : VocabRow)
    (h : vocabIsGenesis row = false) :
    (vocab ++ [row]).dropWhile vocabIsGenesis = vocab.dropWhile vocabIsGenesis ++ [row] ∧
      (vocab ++ [row]).takeWhile vocabIsGenesis = vocab.takeWhile vocabIsGenesis := by
  induction vocab with
  | nil =>
    simp [List.dropWhile, List.takeWhile, h]
  | cons a t ih =>
    cases ha : vocabIsGenesis a with
    | false =>
      simp [List.dropWhile, List.takeWhile, ha]
    | true =>
      simpa [List.dropWhile, List.takeWhile, ha] using ih

theorem vocabWire_eq_while (vocab : List VocabRow) :
    vocabWire vocab =
      (vocab.dropWhile vocabIsGenesis).reverse ++ vocab.takeWhile vocabIsGenesis := by
  unfold vocabWire
  simp only [(vocab_split_eq vocab).1, (vocab_split_eq vocab).2]

theorem vocabWire_append (vocab : List VocabRow) (row : VocabRow)
    (h : vocabIsGenesis row = false) :
    vocabWire (vocab ++ [row]) = row :: vocabWire vocab := by
  rw [vocabWire_eq_while, vocabWire_eq_while, (vocab_while_append_last vocab row h).1,
    (vocab_while_append_last vocab row h).2, List.reverse_append, List.reverse_singleton,
    List.singleton_append]
  simp

theorem reverse_append_row {α : Type} (xs : List α) (row : α) :
    (xs ++ [row]).reverse = row :: xs.reverse := by
  simp [List.reverse_append]

def toCore (s : RecState) : GraphState :=
  { events := s.events.reverse
    vocab := vocabWire s.vocab
    nodes := s.nodes.reverse
    edges := s.edges.reverse
    claims := s.claims.reverse }

theorem toCore_push_event (s : RecState) (ev : EventRow) :
    toCore { s with events := s.events ++ [ev] } =
      { toCore s with events := ev :: (toCore s).events } := by
  simp [toCore, reverse_append_row]

theorem toCore_push_vocab (s : RecState) (row : VocabRow) (h : row.eventId ≠ 1) :
    toCore { s with vocab := s.vocab ++ [row] } =
      { toCore s with vocab := row :: (toCore s).vocab } := by
  have hg : vocabIsGenesis row = false := by
    simp [vocabIsGenesis, h]
  simp [toCore, vocabWire_append s.vocab row hg]

theorem toCore_push_node (s : RecState) (row : NodeRow) :
    toCore { s with nodes := s.nodes ++ [row] } =
      { toCore s with nodes := row :: (toCore s).nodes } := by
  simp [toCore, reverse_append_row]

theorem toCore_push_edge (s : RecState) (row : EdgeRow) :
    toCore { s with edges := s.edges ++ [row] } =
      { toCore s with edges := row :: (toCore s).edges } := by
  simp [toCore, reverse_append_row]

theorem toCore_push_claim (s : RecState) (row : ClaimRow) :
    toCore { s with claims := s.claims ++ [row] } =
      { toCore s with claims := row :: (toCore s).claims } := by
  simp [toCore, reverse_append_row]

def genesisRec (t0 : Timestamp) : RecState :=
  { events := [{ eventId := 1, recordedAt := t0 }]
    vocab := seedKinds.reverse.map fun k =>
      { eventId := 1, kind := k, action := .add, version := 1 }
    nodes := []
    edges := []
    claims := []
    index := GraphIndex.empty }

theorem findIdx_genesis_vocab :
    (List.findIdx? (fun row : VocabRow => row.eventId != 1)
        [{ eventId := 1, kind := kLease, action := .add, version := 1 },
          { eventId := 1, kind := kRetired, action := .add, version := 1 }]) =
      none := by
  decide

theorem vocabWire_genesis :
    vocabWire
        [{ eventId := 1, kind := kLease, action := .add, version := 1 },
          { eventId := 1, kind := kRetired, action := .add, version := 1 }] =
      [{ eventId := 1, kind := kLease, action := .add, version := 1 },
        { eventId := 1, kind := kRetired, action := .add, version := 1 }] := by
  simp [vocabWire, findIdx_genesis_vocab]

theorem genesis_toCore (t0 : Timestamp) : toCore (genesisRec t0) = GraphState.init t0 := by
  simp [toCore, genesisRec, GraphState.init, seedKinds, vocabWire_genesis]

theorem empty_active_nodes_wf :
    LiveSlotsWF (GraphIndex.empty.activeNodes) (nodeSlotKey []) :=
  empty_wf _

theorem empty_active_edges_wf :
    LiveSlotsWF (GraphIndex.empty.activeEdges) (edgeSlotKey []) :=
  empty_wf _

theorem empty_live_leases_wf :
    LiveSlotsWF (GraphIndex.empty.liveLeases) (leaseSlotKey []) :=
  empty_wf _

theorem slot_insert_wf_nodes (s : LiveSlots (NodeId × Kind)) (nodes : List NodeRow)
    (key : NodeId × Kind) (row : Nat)
    (hwf : LiveSlotsWF s (nodeSlotKey nodes))
    (hfresh : mapLookup s.pos key = none)
    (hkey : nodeSlotKey nodes row = some key) :
    LiveSlotsWF (s.insert key row) (nodeSlotKey nodes) :=
  insert_preserves_wf s (nodeSlotKey nodes) key row hwf hfresh hkey

theorem slot_tombstone_wf_nodes (s : LiveSlots (NodeId × Kind)) (nodes : List NodeRow)
    (key : NodeId × Kind) (hwf : LiveSlotsWF s (nodeSlotKey nodes)) :
    LiveSlotsWF (s.tombstone key) (nodeSlotKey nodes) :=
  tombstone_preserves_wf s (nodeSlotKey nodes) key hwf

theorem slot_offsets_grow_nodes (s : LiveSlots (NodeId × Kind)) (n : Nat)
    (h : offsetsBelow s n) : offsetsBelow s (n + 1) :=
  offsetsBelow_grow s n (n + 1) h (Nat.le_succ n)

def listContains [BEq K] (xs : List K) (k : K) : Bool :=
  xs.contains k

def pushListMap [BEq K] (m : List (K × List Nat)) (k : K) (v : Nat) : List (K × List Nat) :=
  match mapLookup m k with
  | none => mapInsert m k [v]
  | some xs => mapInsert m k (xs ++ [v])

def rebuildKinds (vocab : List VocabRow) : List (Kind × Bool) :=
  vocab.foldl
    (fun kinds row =>
      let kinds := if mapLookup kinds row.kind = none then mapInsert kinds row.kind false else kinds
      match row.action with
      | .retire => mapInsert kinds row.kind true
      | .add => kinds)
    []

def edgePickStep (edges : List EdgeRow) (retired : List EdgeId) (nodeActive : NodeId → Bool)
    (acc : List EdgeId × List Nat × List (NodeId × List Nat) × List (NodeId × List Nat))
    (p : EdgeRow × Nat) :
    List EdgeId × List Nat × List (NodeId × List Nat) × List (NodeId × List Nat) :=
  match listContains retired p.1.edgeId || acc.1.contains p.1.edgeId with
  | true => acc
  | false =>
    match nodeActive p.1.srcNodeId && nodeActive p.1.dstNodeId with
    | true =>
      (p.1.edgeId :: acc.1, p.2 :: acc.2.1, pushListMap acc.2.2.1 p.1.srcNodeId p.2,
        pushListMap acc.2.2.2 p.1.dstNodeId p.2)
    | false =>
      (p.1.edgeId :: acc.1, acc.2.1, acc.2.2.1, acc.2.2.2)

def edgePickFold (edges : List EdgeRow) (retired : List EdgeId) (nodeActive : NodeId → Bool)
    (xs : List (EdgeRow × Nat))
    (acc : List EdgeId × List Nat × List (NodeId × List Nat) × List (NodeId × List Nat)) :
    List EdgeId × List Nat × List (NodeId × List Nat) × List (NodeId × List Nat) :=
  xs.foldl (edgePickStep edges retired nodeActive) acc

def leasePickStep (claims : List ClaimRow) (retiredClaims : List ClaimId)
    (retiredNodes : List NodeId)
    (acc : List Nat × List (NodeId × List Nat)) (p : ClaimRow × Nat) :
    List Nat × List (NodeId × List Nat) :=
  let leaseLive :=
    p.1.kind == kLease && !listContains retiredClaims p.1.claimId &&
      !listContains retiredNodes p.1.nodeId
  match leaseLive with
  | true => (p.2 :: acc.1, pushListMap acc.2 p.1.nodeId p.2)
  | false => acc

def leasePickFold (claims : List ClaimRow) (retiredClaims : List ClaimId)
    (retiredNodes : List NodeId) (xs : List (ClaimRow × Nat))
    (acc : List Nat × List (NodeId × List Nat)) :
    List Nat × List (NodeId × List Nat) :=
  xs.foldl (leasePickStep claims retiredClaims retiredNodes) acc

def rebuildIndex (s : RecState) : GraphIndex :=
  let kinds := rebuildKinds s.vocab
  let nodeExists := s.nodes.foldl (fun acc row => setInsert acc row.nodeId) []
  let retiredNodes :=
    s.nodes.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.nodeId else acc) []
  let nodeIdsOldest :=
    s.nodes.foldl
      (fun acc row => if listContains acc row.nodeId then acc else acc ++ [row.nodeId]) []
  let carriedKinds :=
    s.nodes.foldl
      (fun acc row =>
        match mapLookup acc row.nodeId with
        | none => mapInsert acc row.nodeId [row.kind]
        | some ks => mapInsert acc row.nodeId (setInsert ks row.kind))
      []
  let nodeHistory :=
    s.nodes.zipIdx.foldl (fun acc p => pushListMap acc p.1.nodeId p.2) []
  let pickedNodes :=
    s.nodes.zipIdx.reverse.foldl
      (fun (seen, rows, byId) p =>
        if listContains retiredNodes p.1.nodeId then
          (seen, rows, byId)
        else
          let key := (p.1.nodeId, p.1.kind)
          if seen.contains key then
            (seen, rows, byId)
          else
            (key :: seen, p.2 :: rows, pushListMap byId p.1.nodeId p.2))
      ([], [], [])
  let activeNodeRows := pickedNodes.2.1
  let activeNodesById := pickedNodes.2.2.map fun p => (p.1, p.2.reverse)
  let activeNodes :=
    LiveSlots.reindex { rows := activeNodeRows, live := [], pos := [] } (nodeSlotKey s.nodes)
  let edgeExists := s.edges.foldl (fun acc row => setInsert acc row.edgeId) []
  let retiredEdges :=
    s.edges.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.edgeId else acc) []
  let edgeFirst :=
    s.edges.zipIdx.foldl
      (fun acc p => if mapLookup acc p.1.edgeId = none then mapInsert acc p.1.edgeId p.2 else acc) []
  let nodeActive := fun nid => listContains nodeExists nid && !listContains retiredNodes nid
  let pickedEdges :=
    edgePickFold s.edges retiredEdges nodeActive s.edges.zipIdx.reverse ([], [], [], [])
  let activeEdges :=
    LiveSlots.reindex { rows := pickedEdges.2.1, live := [], pos := [] } (edgeSlotKey s.edges)
  let edgesFrom := pickedEdges.2.2.1.map fun p => (p.1, p.2.reverse)
  let edgesTo := pickedEdges.2.2.2.map fun p => (p.1, p.2.reverse)
  let claimExists := s.claims.foldl (fun acc row => setInsert acc row.claimId) []
  let retiredClaims :=
    s.claims.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.claimId else acc) []
  let claimLease :=
    s.claims.zipIdx.foldl
      (fun acc p => if p.1.kind == kLease then mapInsert acc p.1.claimId p.2 else acc) []
  let claimHistory :=
    s.claims.zipIdx.foldl (fun acc p => pushListMap acc p.1.nodeId p.2) []
  let pickedLeases :=
    leasePickFold s.claims retiredClaims retiredNodes s.claims.zipIdx.reverse ([], [])
  let liveLeases :=
    LiveSlots.reindex { rows := pickedLeases.1, live := [], pos := [] } (leaseSlotKey s.claims)
  let leasesByNode := pickedLeases.2.map fun p => (p.1, p.2.reverse)
  let changesAt :=
    s.events.map fun ev =>
      let kindsC :=
        (vocabWire s.vocab).filterMap fun row =>
          if row.eventId == ev.eventId then some (Change.vocab row) else none
      let nodesC :=
        s.nodes.reverse.filterMap fun row =>
          if row.eventId == ev.eventId then some (Change.node row) else none
      let edgesC :=
        s.edges.reverse.filterMap fun row =>
          if row.eventId == ev.eventId then some (Change.edge row) else none
      let claimsC :=
        s.claims.reverse.filterMap fun row =>
          if row.eventId == ev.eventId then some (Change.claim row) else none
      (ev.eventId, (kindsC ++ nodesC ++ edgesC ++ claimsC).reverse)
  { kinds
    nodeExists
    retiredNodes
    nodeIdsOldest
    carriedKinds
    activeNodes
    activeNodesById
    nodeHistory
    edgeExists
    retiredEdges
    edgeFirst
    activeEdges
    edgesFrom
    edgesTo
    claimExists
    retiredClaims
    claimLease
    liveLeases
    leasesByNode
    claimHistory
    changesAt }

def assemble (events : List EventRow) (vocab : List VocabRow) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) : RecState :=
  let s : RecState :=
    { events, vocab, nodes, edges, claims, index := GraphIndex.empty }
  { s with index := rebuildIndex s }

def noteVocab (idx : GraphIndex) (row : VocabRow) : GraphIndex :=
  match row.action with
  | .add => { idx with kinds := mapInsert idx.kinds row.kind false }
  | .retire => { idx with kinds := mapInsert idx.kinds row.kind true }

def bumpActiveNode (idx : GraphIndex) (nodes : List NodeRow) (i : Nat) : GraphIndex :=
  match listGet? nodes i with
  | none => idx
  | some row =>
    let key := (row.nodeId, row.kind)
    let activeNodes := ((idx.activeNodes.tombstone key).insert key i).compact (nodeSlotKey nodes)
    let prev := (mapLookup idx.activeNodesById row.nodeId).getD []
    let kept := prev.filter fun item =>
      match listGet? nodes item with
      | some r => r.kind != row.kind
      | none => true
    { idx with
      activeNodes
      activeNodesById := mapInsert idx.activeNodesById row.nodeId (kept ++ [i]) }

def retainEdgeId (edges : List EdgeRow) (edgeId : EdgeId) (item : Nat) : Bool :=
  match listGet? edges item with
  | some r => r.edgeId != edgeId
  | none => true

def retainClaimId (claims : List ClaimRow) (claimId : ClaimId) (item : Nat) : Bool :=
  match listGet? claims item with
  | some r => r.claimId != claimId
  | none => true

def dropActiveEdge (idx : GraphIndex) (edges : List EdgeRow) (edgeId : EdgeId) : GraphIndex :=
  match idx.activeEdges.offset edgeId with
  | none => idx
  | some off =>
    match listGet? edges off with
    | none => idx
    | some row =>
      let activeEdges := (idx.activeEdges.tombstone edgeId).compact (edgeSlotKey edges)
      let edgesFrom :=
        match mapLookup idx.edgesFrom row.srcNodeId with
        | none => idx.edgesFrom
        | some xs => mapInsert idx.edgesFrom row.srcNodeId (xs.filter (retainEdgeId edges edgeId))
      let edgesTo :=
        match mapLookup idx.edgesTo row.dstNodeId with
        | none => idx.edgesTo
        | some xs => mapInsert idx.edgesTo row.dstNodeId (xs.filter (retainEdgeId edges edgeId))
      { idx with activeEdges, edgesFrom, edgesTo }

def touchingEdgeIds (idx : GraphIndex) (edges : List EdgeRow) (nid : NodeId) : List EdgeId :=
  let fromIds :=
    ((mapLookup idx.edgesFrom nid).getD []).filterMap fun i =>
      match listGet? edges i with
      | some row => some row.edgeId
      | none => none
  let toIds :=
    ((mapLookup idx.edgesTo nid).getD []).filterMap fun i =>
      match listGet? edges i with
      | some row => some row.edgeId
      | none => none
  (fromIds ++ toIds).foldl (fun acc eid => setInsert acc eid) []

def dropEdgesTouching (idx : GraphIndex) (edges : List EdgeRow) (nid : NodeId) : GraphIndex :=
  (touchingEdgeIds idx edges nid).foldl (fun acc eid => dropActiveEdge acc edges eid) idx

def dropEdgesTouchingOrder (idx : GraphIndex) (edges : List EdgeRow) (order : List EdgeId) :
    GraphIndex :=
  order.foldl (fun acc eid => dropActiveEdge acc edges eid) idx

def dropLeasesForNode (idx : GraphIndex) (claims : List ClaimRow) (nid : NodeId) : GraphIndex :=
  let leaseRows := (mapLookup idx.leasesByNode nid).getD []
  let liveLeases :=
    (leaseRows.foldl
        (fun slots i =>
          match listGet? claims i with
          | some row => slots.tombstone row.claimId
          | none => slots)
        idx.liveLeases).compact (leaseSlotKey claims)
  { idx with liveLeases, leasesByNode := mapRemove idx.leasesByNode nid }

def retireNodeIndex (idx : GraphIndex) (nodes : List NodeRow) (edges : List EdgeRow)
    (claims : List ClaimRow) (nid : NodeId) : GraphIndex :=
  let retiredNodes := setInsert idx.retiredNodes nid
  let rows := (mapLookup idx.activeNodesById nid).getD []
  let afterNodes :=
    { idx with
      retiredNodes
      activeNodes :=
        rows.foldl
          (fun slots i =>
            match nodeSlotKey nodes i with
            | some key => slots.tombstone key
            | none => slots)
          idx.activeNodes
      activeNodesById := mapRemove idx.activeNodesById nid }
  let afterLeases := dropLeasesForNode afterNodes claims nid
  let afterEdges := dropEdgesTouching afterLeases edges nid
  { afterEdges with activeNodes := afterEdges.activeNodes.compact (nodeSlotKey nodes) }

def noteNode (idx : GraphIndex) (nodes : List NodeRow) (edges : List EdgeRow)
    (claims : List ClaimRow) (i : Nat) : GraphIndex :=
  match listGet? nodes i with
  | none => idx
  | some row =>
    let idx :=
      { idx with
        nodeExists := setInsert idx.nodeExists row.nodeId
        nodeIdsOldest :=
          if listContains idx.nodeExists row.nodeId then idx.nodeIdsOldest
          else idx.nodeIdsOldest ++ [row.nodeId]
        nodeHistory := pushListMap idx.nodeHistory row.nodeId i
        carriedKinds :=
          match mapLookup idx.carriedKinds row.nodeId with
          | none => mapInsert idx.carriedKinds row.nodeId [row.kind]
          | some ks => mapInsert idx.carriedKinds row.nodeId (setInsert ks row.kind) }
    if row.kind == kRetired then
      retireNodeIndex idx nodes edges claims row.nodeId
    else if listContains idx.retiredNodes row.nodeId then
      idx
    else
      bumpActiveNode idx nodes i

def nodeActiveIdx (idx : GraphIndex) (nid : NodeId) : Bool :=
  listContains idx.nodeExists nid && !listContains idx.retiredNodes nid

def bumpActiveEdge (idx : GraphIndex) (edges : List EdgeRow) (i : Nat) : GraphIndex :=
  match listGet? edges i with
  | none => idx
  | some row =>
    { idx with
      activeEdges := (idx.activeEdges.insert row.edgeId i).compact (edgeSlotKey edges)
      edgesFrom := pushListMap idx.edgesFrom row.srcNodeId i
      edgesTo := pushListMap idx.edgesTo row.dstNodeId i }

def noteEdge (idx : GraphIndex) (edges : List EdgeRow) (i : Nat) : GraphIndex :=
  match listGet? edges i with
  | none => idx
  | some row =>
    let idx :=
      { idx with
        edgeExists := setInsert idx.edgeExists row.edgeId
        edgeFirst :=
          if mapLookup idx.edgeFirst row.edgeId = none then
            mapInsert idx.edgeFirst row.edgeId i
          else
            idx.edgeFirst }
    if row.kind == kRetired then
      dropActiveEdge { idx with retiredEdges := setInsert idx.retiredEdges row.edgeId } edges
        row.edgeId
    else if listContains idx.retiredEdges row.edgeId then
      idx
    else if nodeActiveIdx idx row.srcNodeId && nodeActiveIdx idx row.dstNodeId then
      bumpActiveEdge (dropActiveEdge idx edges row.edgeId) edges i
    else
      idx

def leaseLiveIdx (idx : GraphIndex) (row : ClaimRow) : Bool :=
  row.kind == kLease && !listContains idx.retiredClaims row.claimId &&
    !listContains idx.retiredNodes row.nodeId

def dropLiveLease (idx : GraphIndex) (claims : List ClaimRow) (claimId : ClaimId)
    (nodeId : NodeId) : GraphIndex :=
  let liveLeases := (idx.liveLeases.tombstone claimId).compact (leaseSlotKey claims)
  let leasesByNode :=
    match mapLookup idx.leasesByNode nodeId with
    | none => idx.leasesByNode
    | some xs => mapInsert idx.leasesByNode nodeId (xs.filter (retainClaimId claims claimId))
  { idx with liveLeases, leasesByNode }

def noteClaim (idx : GraphIndex) (claims : List ClaimRow) (i : Nat) : GraphIndex :=
  match listGet? claims i with
  | none => idx
  | some row =>
    let idx :=
      { idx with
        claimExists := setInsert idx.claimExists row.claimId
        claimHistory := pushListMap idx.claimHistory row.nodeId i
        claimLease :=
          if row.kind == kLease then mapInsert idx.claimLease row.claimId i else idx.claimLease }
    if row.kind == kRetired then
      dropLiveLease { idx with retiredClaims := setInsert idx.retiredClaims row.claimId } claims
        row.claimId row.nodeId
    else if leaseLiveIdx idx row then
      { idx with
        liveLeases := (idx.liveLeases.insert row.claimId i).compact (leaseSlotKey claims)
        leasesByNode := pushListMap idx.leasesByNode row.nodeId i }
    else
      idx

def noteEvent (idx : GraphIndex) (event : EventRow) : GraphIndex :=
  if mapLookup idx.changesAt event.eventId = none then
    { idx with changesAt := mapInsert idx.changesAt event.eventId [] }
  else
    idx

def takeWhileEvent {α : Type} (eventId : EventId) (eid : α → EventId) : List α → List α
  | [] => []
  | x :: xs => if eid x == eventId then x :: takeWhileEvent eventId eid xs else []

def sealChanges (s : RecState) : GraphIndex :=
  match s.events.getLast? with
  | none => s.index
  | some event =>
    let eid := event.eventId
    let kindsC :=
      (takeWhileEvent eid (fun r : VocabRow => r.eventId) s.vocab.reverse).map Change.vocab
    let nodesC :=
      (takeWhileEvent eid (fun r : NodeRow => r.eventId) s.nodes.reverse).map Change.node
    let edgesC :=
      (takeWhileEvent eid (fun r : EdgeRow => r.eventId) s.edges.reverse).map Change.edge
    let claimsC :=
      (takeWhileEvent eid (fun r : ClaimRow => r.eventId) s.claims.reverse).map Change.claim
    { s.index with
      changesAt := mapInsert s.index.changesAt eid (kindsC ++ nodesC ++ edgesC ++ claimsC).reverse }

def lastEventIdRec (s : RecState) : EventId :=
  match s.events.getLast? with
  | some e => e.eventId
  | none => 0

def lastRecordedAtRec (s : RecState) : Timestamp :=
  match s.events.getLast? with
  | some e => e.recordedAt
  | none => 0

def vocabVersionRec (s : RecState) : Nat :=
  match s.vocab.getLast? with
  | some v => v.version
  | none => 0

def kindExistsQ (s : RecState) (k : Kind) : Bool :=
  (mapLookup s.index.kinds k).isSome

def kindRetiredQ (s : RecState) (k : Kind) : Bool :=
  (mapLookup s.index.kinds k).getD false

def kindActiveQ (s : RecState) (k : Kind) : Bool :=
  kindExistsQ s k && !kindRetiredQ s k

def nodeExistsQ (s : RecState) (nid : NodeId) : Bool :=
  listContains s.index.nodeExists nid

def nodeRetiredQ (s : RecState) (nid : NodeId) : Bool :=
  listContains s.index.retiredNodes nid

def nodeActiveQ (s : RecState) (nid : NodeId) : Bool :=
  nodeExistsQ s nid && !nodeRetiredQ s nid

def edgeExistsQ (s : RecState) (eid : EdgeId) : Bool :=
  listContains s.index.edgeExists eid

def edgeRetiredQ (s : RecState) (eid : EdgeId) : Bool :=
  listContains s.index.retiredEdges eid

def edgeEndpointsQ (s : RecState) (eid : EdgeId) : Option (NodeId × NodeId) :=
  match mapLookup s.index.edgeFirst eid with
  | none => none
  | some i =>
    match listGet? s.edges i with
    | none => none
    | some row => some (row.srcNodeId, row.dstNodeId)

def edgeEndpointsMismatchQ (s : RecState) (eid : EdgeId) (src dst : NodeId) : Bool :=
  match edgeEndpointsQ s eid with
  | some (esrc, edst) => esrc != src || edst != dst
  | none => false

def claimExistsQ (s : RecState) (cid : ClaimId) : Bool :=
  listContains s.index.claimExists cid

def claimRetiredQ (s : RecState) (cid : ClaimId) : Bool :=
  listContains s.index.retiredClaims cid

def claimLeaseQ (s : RecState) (cid : ClaimId) : Option ClaimRow :=
  match mapLookup s.index.claimLease cid with
  | none => none
  | some i => listGet? s.claims i

def liveNodesRevQ (s : RecState) : List NodeRow :=
  s.index.activeNodes.liveRev.filterMap fun i => listGet? s.nodes i

def liveEdgesRevQ (s : RecState) : List EdgeRow :=
  s.index.activeEdges.liveRev.filterMap fun i => listGet? s.edges i

def liveLeasesRevQ (s : RecState) : List ClaimRow :=
  s.index.liveLeases.liveRev.filterMap fun i => listGet? s.claims i

def activeNodesQ (s : RecState) : List NodeRow :=
  liveNodesRevQ s

def activeEdgesQ (s : RecState) : List EdgeRow :=
  liveEdgesRevQ s

def activeClaimsQ (s : RecState) (now : Timestamp) : List ClaimRow :=
  let clock := maxTs (lastRecordedAtRec s) now
  (liveLeasesRevQ s).filter fun c => decide (clock < c.expiresAt)

def leaseRowsQ (s : RecState) (nid : NodeId) : List ClaimRow :=
  ((mapLookup s.index.leasesByNode nid).getD []).filterMap fun i => listGet? s.claims i

def nodeHasActiveClaimQ (s : RecState) (nid : NodeId) (now : Timestamp) : Bool :=
  let clock := maxTs (lastRecordedAtRec s) now
  (leaseRowsQ s nid).any fun c => decide (clock < c.expiresAt)

def activeNodeQ (s : RecState) (nid : NodeId) : List NodeRow :=
  ((mapLookup s.index.activeNodesById nid).getD []).reverse.filterMap fun i => listGet? s.nodes i

def activeEdgeQ (s : RecState) (eid : EdgeId) : Option EdgeRow :=
  match s.index.activeEdges.offset eid with
  | none => none
  | some i => listGet? s.edges i

def activeLeaseQ (s : RecState) (nid : NodeId) (now : Timestamp) : Option ClaimRow :=
  let clock := maxTs (lastRecordedAtRec s) now
  ((mapLookup s.index.leasesByNode nid).getD []).reverse.filterMap (fun i => listGet? s.claims i)
    |>.find? fun c => decide (clock < c.expiresAt)

def carriesQ (s : RecState) (nid : NodeId) (k : Kind) : Bool :=
  if nodeRetiredQ s nid then
    false
  else
    listContains ((mapLookup s.index.carriedKinds nid).getD []) k

def matchesKindsQ (s : RecState) (allOf noneOf : List Kind) (nid : NodeId) : Bool :=
  allOf.all (carriesQ s nid) && !noneOf.any (carriesQ s nid)

def distinctIdsRec : List NodeId → List NodeId
  | [] => []
  | x :: xs => x :: (distinctIdsRec xs).filter fun y => y != x

def nodesByKindsQ (s : RecState) (allOf noneOf : List Kind) (limit : Nat) : List NodeRow :=
  let matching := (liveNodesRevQ s).filter fun r => matchesKindsQ s allOf noneOf r.nodeId
  let ids := (distinctIdsRec (matching.map (·.nodeId))).take limit
  (liveNodesRevQ s).filter fun r => ids.contains r.nodeId

def unclaimedMatchQ (s : RecState) (nid : NodeId) (allOf noneOf : List Kind) (now : Timestamp) :
    Bool :=
  nodeActiveQ s nid && matchesKindsQ s allOf noneOf nid && !nodeHasActiveClaimQ s nid now

def unclaimedNodesQ (s : RecState) (allOf noneOf : List Kind) (now : Timestamp) (limit : Nat) :
    List NodeRow :=
  let rec go (taken : Nat) : List NodeId → List NodeRow
    | [] => []
    | nid :: rest =>
      if taken == limit then
        []
      else if unclaimedMatchQ s nid allOf noneOf now then
        activeNodeQ s nid ++ go (taken + 1) rest
      else
        go taken rest
  go 0 s.index.nodeIdsOldest

def edgesFromQ (s : RecState) (nid : NodeId) : List EdgeRow :=
  ((mapLookup s.index.edgesFrom nid).getD []).reverse.filterMap fun i => listGet? s.edges i

def edgesToQ (s : RecState) (nid : NodeId) : List EdgeRow :=
  ((mapLookup s.index.edgesTo nid).getD []).reverse.filterMap fun i => listGet? s.edges i

def recordedAtQ (s : RecState) (eid : EventId) : Timestamp :=
  match s.events.find? fun e => e.eventId == eid with
  | some e => e.recordedAt
  | none => 0

def nodeHistoryQ (s : RecState) (nid : NodeId) : List (Timestamp × NodeRow) :=
  ((mapLookup s.index.nodeHistory nid).getD []).reverse.filterMap fun i =>
    match listGet? s.nodes i with
    | some r => some (recordedAtQ s r.eventId, r)
    | none => none

def claimHistoryQ (s : RecState) (nid : NodeId) : List (Timestamp × ClaimRow) :=
  ((mapLookup s.index.claimHistory nid).getD []).reverse.filterMap fun i =>
    match listGet? s.claims i with
    | some c => some (recordedAtQ s c.eventId, c)
    | none => none

def eventsAfterQ (s : RecState) (after : EventId) (limit : Nat) : List (Timestamp × Change) :=
  let rec go (taken : Nat) : List EventRow → List (Timestamp × Change)
    | [] => []
    | event :: rest =>
      if event.eventId ≤ after then
        go taken rest
      else if taken == limit then
        []
      else
        match mapLookup s.index.changesAt event.eventId with
        | none => go (taken + 1) rest
        | some changes =>
          changes.map (fun c => (event.recordedAt, c)) ++ go (taken + 1) rest
  go 0 s.events

def activeVocabularyQ (s : RecState) : List Kind :=
  (vocabWire s.vocab).filterMap fun v =>
    if v.action == .add && !kindRetiredQ s v.kind then some v.kind else none

inductive CheckErr where
  | invariantViolation (msg : String)
  | claimConflict (msg : String)
  | notFound (msg : String)
  deriving DecidableEq, Repr

def nextEventRec (s : RecState) (now : Timestamp) : EventRow :=
  { eventId := lastEventIdRec s + 1, recordedAt := maxTs (lastRecordedAtRec s) now }

def checkOp (s : RecState) (now : Timestamp) (op : WriteOp) : Except CheckErr EventRow :=
  let ev := nextEventRec s now
  match op with
  | .addKind k =>
    if isReserved k then
      .error (.invariantViolation "INVARIANT: kind name is reserved")
    else if kindRetiredQ s k then
      .error (.invariantViolation "INVARIANT: cannot re-add retired kind")
    else if kindExistsQ s k then
      .error (.invariantViolation "INVARIANT: kind already exists")
    else
      .ok ev
  | .retireKind k =>
    if isSeedKind k then
      .error (.invariantViolation "INVARIANT: seed kind is permanently locked")
    else if !kindExistsQ s k then
      .error (.notFound "NOT_FOUND: unknown kind")
    else if kindRetiredQ s k then
      .error (.invariantViolation "INVARIANT: kind already retired")
    else
      .ok ev
  | .recordNode nid k val =>
    if !kindActiveQ s k then
      .error (.invariantViolation "INVARIANT: kind unknown or retired")
    else if k == kLease then
      .error (.invariantViolation "INVARIANT: flygraph:lease cannot label a node or an edge")
    else if nodeRetiredQ s nid then
      .error (.invariantViolation "INVARIANT: node is permanently retired")
    else if k == kRetired && !nodeExistsQ s nid then
      .error (.notFound "NOT_FOUND: cannot retire unknown node")
    else if k == kRetired && val.isSome then
      .error (.invariantViolation "INVARIANT: node retirement value must be None")
    else
      .ok ev
  | .recordEdge eid src dst k =>
    if !kindActiveQ s k then
      .error (.invariantViolation "INVARIANT: kind unknown or retired")
    else if k == kLease then
      .error (.invariantViolation "INVARIANT: flygraph:lease cannot label a node or an edge")
    else if edgeRetiredQ s eid then
      .error (.invariantViolation "INVARIANT: edge is permanently retired")
    else if !nodeExistsQ s src || !nodeExistsQ s dst then
      .error (.notFound "NOT_FOUND: edge endpoint node does not exist")
    else if nodeRetiredQ s src || nodeRetiredQ s dst then
      .error (.invariantViolation "INVARIANT: edge endpoint node is retired")
    else if edgeEndpointsMismatchQ s eid src dst then
      .error (.invariantViolation "INVARIANT: edge endpoints are immutable")
    else if k == kRetired && !edgeExistsQ s eid then
      .error (.notFound "NOT_FOUND: cannot retire unknown edge")
    else
      .ok ev
  | .acquireClaim nid _ exp cid =>
    if !nodeExistsQ s nid then
      .error (.notFound "NOT_FOUND: claim target node does not exist")
    else if nodeRetiredQ s nid then
      .error (.invariantViolation "INVARIANT: cannot claim retired node")
    else if claimExistsQ s cid then
      .error (.invariantViolation "INVARIANT: claim_id must be fresh")
    else if exp ≤ ev.recordedAt then
      .error (.invariantViolation "INVARIANT: expires_at must be > recorded_at")
    else if nodeHasActiveClaimQ s nid ev.recordedAt then
      .error (.claimConflict "CONFLICT: node already holds an active lease")
    else
      .ok ev
  | .retireClaim cid =>
    match claimLeaseQ s cid with
    | none => .error (.notFound "NOT_FOUND: unknown claim_id")
    | some _ =>
      if claimRetiredQ s cid then
        .error (.invariantViolation "INVARIANT: claim already retired")
      else
        .ok ev
  | .transferClaim oldCid _ newExp newCid =>
    match claimLeaseQ s oldCid with
    | none => .error (.notFound "NOT_FOUND: unknown claim_id")
    | some old =>
      if claimRetiredQ s oldCid then
        .error (.invariantViolation "INVARIANT: claim already retired")
      else if nodeRetiredQ s old.nodeId then
        .error (.invariantViolation "INVARIANT: target node is retired")
      else if ev.recordedAt ≥ old.expiresAt then
        .error (.claimConflict "CONFLICT: old claim expired at recorded_at")
      else if claimExistsQ s newCid || newCid == oldCid then
        .error (.invariantViolation "INVARIANT: new_claim_id must be fresh")
      else if newExp ≤ ev.recordedAt then
        .error (.invariantViolation "INVARIANT: new_expires_at must be > recorded_at")
      else
        .ok ev

def retiredClaimRow (ev : EventRow) (cid : ClaimId) (old : ClaimRow) : ClaimRow :=
  { eventId := ev.eventId
    claimId := cid
    nodeId := old.nodeId
    holder := old.holder
    kind := kRetired
    expiresAt := old.expiresAt }

def applyChecked (s : RecState) (ev : EventRow) (op : WriteOp) : RecState :=
  let s := { s with events := s.events ++ [ev], index := noteEvent s.index ev }
  match op with
  | .addKind k =>
    let row : VocabRow :=
      { eventId := ev.eventId, kind := k, action := .add, version := vocabVersionRec s + 1 }
    let s := { s with vocab := s.vocab ++ [row], index := noteVocab s.index row }
    { s with index := sealChanges s }
  | .retireKind k =>
    let row : VocabRow :=
      { eventId := ev.eventId, kind := k, action := .retire, version := vocabVersionRec s + 1 }
    let s := { s with vocab := s.vocab ++ [row], index := noteVocab s.index row }
    { s with index := sealChanges s }
  | .recordNode nid k val =>
    let row : NodeRow := { eventId := ev.eventId, nodeId := nid, kind := k, value := val }
    let nodes := s.nodes ++ [row]
    let s := { s with nodes, index := noteNode s.index nodes s.edges s.claims (nodes.length - 1) }
    { s with index := sealChanges s }
  | .recordEdge eid src dst k =>
    let row : EdgeRow :=
      { eventId := ev.eventId, edgeId := eid, srcNodeId := src, dstNodeId := dst, kind := k }
    let edges := s.edges ++ [row]
    let s := { s with edges, index := noteEdge s.index edges (edges.length - 1) }
    { s with index := sealChanges s }
  | .acquireClaim nid holder exp cid =>
    let row : ClaimRow :=
      { eventId := ev.eventId, claimId := cid, nodeId := nid, holder := holder, kind := kLease,
        expiresAt := exp }
    let claims := s.claims ++ [row]
    let s := { s with claims, index := noteClaim s.index claims (claims.length - 1) }
    { s with index := sealChanges s }
  | .retireClaim cid =>
    match claimLeaseQ s cid with
    | none => s
    | some old =>
      let claims := s.claims ++ [retiredClaimRow ev cid old]
      let s := { s with claims, index := noteClaim s.index claims (claims.length - 1) }
      { s with index := sealChanges s }
  | .transferClaim oldCid newHolder newExp newCid =>
    match claimLeaseQ s oldCid with
    | none => s
    | some old =>
      let claims1 := s.claims ++ [retiredClaimRow ev oldCid old]
      let s1 := { s with claims := claims1, index := noteClaim s.index claims1 (claims1.length - 1) }
      let row : ClaimRow :=
        { eventId := ev.eventId, claimId := newCid, nodeId := old.nodeId, holder := newHolder,
          kind := kLease, expiresAt := newExp }
      let claims2 := s1.claims ++ [row]
      let s2 := { s1 with claims := claims2, index := noteClaim s1.index claims2 (claims2.length - 1) }
      { s2 with index := sealChanges s2 }

def stepIndexed (s : RecState) (now : Timestamp) (op : WriteOp) : Except CheckErr RecState :=
  match checkOp s now op with
  | .error err => .error err
  | .ok ev => .ok (applyChecked s ev op)

def assembledGenesis (t0 : Timestamp) : RecState :=
  assemble
    [{ eventId := 1, recordedAt := t0 }]
    (seedKinds.reverse.map fun k => { eventId := 1, kind := k, action := .add, version := 1 })
    [] [] []

theorem rebuild_empty_nodes_wf (s : RecState) (h : s.nodes = []) :
    (rebuildIndex s).activeNodes.rows = [] := by
  simp [rebuildIndex, h, LiveSlots.reindex, LiveSlots.empty]

theorem retire_node_drops_touching_edges (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).activeEdges =
      (dropEdgesTouching
          (dropLeasesForNode
            { idx with
              retiredNodes := setInsert idx.retiredNodes nid
              activeNodes :=
                ((mapLookup idx.activeNodesById nid).getD []).foldl
                  (fun slots i =>
                    match nodeSlotKey nodes i with
                    | some key => slots.tombstone key
                    | none => slots)
                  idx.activeNodes
              activeNodesById := mapRemove idx.activeNodesById nid }
            claims nid)
          edges nid).activeEdges := by
  simp [retireNodeIndex]

theorem keysOfRows_cons_some (keyOf : Nat → Option K) (r : Nat) (rs : List Nat) (k : K)
    (h : keyOf r = some k) :
    keysOfRows keyOf (r :: rs) = k :: keysOfRows keyOf rs := by
  simp [keysOfRows, h]

theorem keysOfRows_tail_nodup [BEq K] [LawfulBEq K] (keyOf : Nat → Option K)
    (r : Nat) (rs : List Nat) (k : K)
    (hnd : (keysOfRows keyOf (r :: rs)).Nodup) (h : keyOf r = some k) :
    (keysOfRows keyOf rs).Nodup :=
  (List.nodup_cons.mp (by simpa [keysOfRows_cons_some keyOf r rs k h] using hnd)).2

theorem allSome_tail (keyOf : Nat → Option K) (r : Nat) (rs : List Nat)
    (h : ∀ x ∈ r :: rs, (keyOf x).isSome = true) :
    ∀ x ∈ rs, (keyOf x).isSome = true :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem exists_key_of_allSome (keyOf : Nat → Option K) (r : Nat)
    (h : (keyOf r).isSome = true) : ∃ k, keyOf r = some k :=
  Option.isSome_iff_exists.mp h

theorem listGet?_of_lt {α : Type} (xs : List α) (i : Nat) (h : i < xs.length) :
    ∃ x, listGet? xs i = some x :=
  ⟨xs[i], List.getElem?_eq_getElem h⟩

theorem listGet?_getD_of_lt {α : Type} [Inhabited α] (xs : List α) (i : Nat) (h : i < xs.length) :
    listGet? xs i = some (xs[i]) :=
  List.getElem?_eq_getElem h

theorem keysOfRows_get (keyOf : Nat → Option K) (rows : List Nat) (i : Nat) (k : K)
    (hi : i < rows.length) (h : keyOf rows[i] = some k) :
    k ∈ keysOfRows keyOf rows := by
  simp [keysOfRows, List.mem_filterMap]
  exact ⟨rows[i], List.getElem_mem hi, h⟩

theorem nodup_keys_head_ne_get [BEq K] [LawfulBEq K] (keyOf : Nat → Option K)
    (r : Nat) (rs : List Nat) (k k' : K) (j : Nat)
    (hnd : (keysOfRows keyOf (r :: rs)).Nodup)
    (hk : keyOf r = some k)
    (hj : j < rs.length)
    (hk' : keyOf rs[j] = some k') : k ≠ k' := by
  intro heq
  subst heq
  have hmem : k ∈ keysOfRows keyOf rs := keysOfRows_get keyOf rs j k hj hk'
  have hnin : k ∉ keysOfRows keyOf rs :=
    (List.nodup_cons.mp (by simpa [keysOfRows_cons_some keyOf r rs k hk] using hnd)).1
  exact hnin hmem

theorem lookup_buildPos_eq_of_lookup_eq [BEq K] [LawfulBEq K] (keyOf : Nat → Option K)
    (rows : List Nat) (i : Nat) (acc1 acc2 : List (K × Nat)) (k : K)
    (h : mapLookup acc1 k = mapLookup acc2 k) :
    mapLookup (buildPos keyOf rows i acc1) k =
      mapLookup (buildPos keyOf rows i acc2) k := by
  induction rows generalizing i acc1 acc2 with
  | nil =>
    simpa [buildPos] using h
  | cons r rs ih =>
    simp [buildPos]
    cases hkey : keyOf r with
    | none =>
      simp [hkey]
      exact ih (i + 1) acc1 acc2 h
    | some key =>
      simp [hkey]
      by_cases hk : key = k
      · subst hk
        have h1 : mapLookup (mapInsert acc1 key i) key = some i := mapLookup_insert_eq acc1 key i
        have h2 : mapLookup (mapInsert acc2 key i) key = some i := mapLookup_insert_eq acc2 key i
        exact ih (i + 1) (mapInsert acc1 key i) (mapInsert acc2 key i) (h1.trans h2.symm)
      · have h1 : mapLookup (mapInsert acc1 key i) k = mapLookup acc1 k :=
          mapLookup_insert_ne acc1 key k i (Ne.symm hk)
        have h2 : mapLookup (mapInsert acc2 key i) k = mapLookup acc2 k :=
          mapLookup_insert_ne acc2 key k i (Ne.symm hk)
        exact ih (i + 1) (mapInsert acc1 key i) (mapInsert acc2 key i) (h1.trans (h.trans h2.symm))

theorem lookup_buildPos_insert_ne [BEq K] [LawfulBEq K] (keyOf : Nat → Option K)
    (rows : List Nat) (i : Nat) (acc : List (K × Nat)) (kh k : K) (v : Nat)
    (hne : k ≠ kh) :
    mapLookup (buildPos keyOf rows i (mapInsert acc kh v)) k =
      mapLookup (buildPos keyOf rows i acc) k :=
  lookup_buildPos_eq_of_lookup_eq keyOf rows i (mapInsert acc kh v) acc k
    (mapLookup_insert_ne acc kh k v hne)

theorem lookup_buildPos_index [BEq K] [LawfulBEq K] (keyOf : Nat → Option K)
    (rows : List Nat) (start i : Nat) (k : K)
    (hsome : ∀ r ∈ rows, (keyOf r).isSome = true)
    (hnd : (keysOfRows keyOf rows).Nodup)
    (hi : i < rows.length)
    (hk : keyOf rows[i] = some k) :
    mapLookup (buildPos keyOf rows start []) k = some (start + i) := by
  induction rows generalizing start i with
  | nil =>
    cases hi
  | cons r rs ih =>
    have hr : (keyOf r).isSome = true := hsome r List.mem_cons_self
    cases hkey : keyOf r with
    | none =>
      simp [hkey] at hr
    | some kh =>
      cases i with
      | zero =>
        have hk0 : keyOf r = some k := by
          simpa using hk
        have hkeq : kh = k := Option.some.inj (hkey.symm.trans hk0)
        subst hkeq
        have hnot := nodup_keys_head_not_tail keyOf r rs kh hnd hkey
        simpa using lookup_buildPos_some_eq keyOf r rs start [] kh hkey hnot
      | succ j =>
        have hj : j < rs.length := Nat.lt_of_succ_lt_succ hi
        have hkj : keyOf rs[j] = some k := by
          simpa using hk
        have hne : kh ≠ k :=
          nodup_keys_head_ne_get keyOf r rs kh k j hnd hkey hj hkj
        have htail := ih (start + 1) j (allSome_tail keyOf r rs hsome)
          (keysOfRows_tail_nodup keyOf r rs kh hnd hkey) hj hkj
        simp [buildPos, hkey]
        have hne' : k ≠ kh := Ne.symm hne
        rw [lookup_buildPos_insert_ne keyOf rs (start + 1) [] kh k start hne']
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using htail

theorem mem_mapKeys_insert_iff [BEq K] [LawfulBEq K] (m : List (K × V)) (k k' : K) (v : V) :
    k' ∈ mapKeys (mapInsert m k v) ↔ k' = k ∨ k' ∈ mapKeys m := by
  induction m with
  | nil =>
    simp [mapInsert, mapKeys]
  | cons p rest ih =>
    rcases p with ⟨k0, v0⟩
    by_cases hk : k0 = k
    · subst hk
      simp [mapInsert, mapKeys]
    · constructor
      · intro h
        have h' : k' = k0 ∨ k' ∈ mapKeys (mapInsert rest k v) := by
          simpa [mapInsert, mapKeys, beq_false_of_ne hk] using h
        cases h' with
        | inl heq =>
          exact Or.inr (by simp [mapKeys, heq])
        | inr hin =>
          rcases (ih.mp hin) with heq | hm
          · exact Or.inl heq
          · exact Or.inr (by simpa [mapKeys] using Or.inr hm)
      · intro h
        cases h with
        | inl heq =>
          have : k' ∈ mapKeys (mapInsert rest k v) := ih.mpr (Or.inl heq)
          simpa [mapInsert, mapKeys, beq_false_of_ne hk] using Or.inr this
        | inr hm =>
          have h' : k' = k0 ∨ k' ∈ mapKeys rest := by
            simpa [mapKeys] using hm
          cases h' with
          | inl heq =>
            simp [mapInsert, mapKeys, beq_false_of_ne hk, heq]
          | inr hin =>
            have : k' ∈ mapKeys (mapInsert rest k v) := ih.mpr (Or.inr hin)
            simpa [mapInsert, mapKeys, beq_false_of_ne hk] using Or.inr this

theorem mapKeys_insert_nodup [BEq K] [LawfulBEq K] (m : List (K × V)) (k : K) (v : V)
    (hnd : (mapKeys m).Nodup) : (mapKeys (mapInsert m k v)).Nodup := by
  induction m with
  | nil =>
    simp [mapInsert, mapKeys]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    have hnd' : (k' :: mapKeys rest).Nodup := by
      simpa [mapKeys] using hnd
    by_cases hk : k' = k
    · subst hk
      simpa [mapInsert, mapKeys] using hnd
    · have hgoal : (k' :: mapKeys (mapInsert rest k v)).Nodup := by
        apply List.nodup_cons.mpr
        refine ⟨?_, ih (List.nodup_cons.mp hnd').2⟩
        intro hm
        have := (mem_mapKeys_insert_iff rest k k' v).mp hm
        cases this with
        | inl heq =>
          exact hk heq
        | inr hin =>
          exact (List.nodup_cons.mp hnd').1 hin
      simpa [mapInsert, mapKeys, beq_false_of_ne hk] using hgoal

theorem buildPos_keys_nodup [BEq K] [LawfulBEq K] (keyOf : Nat → Option K)
    (rows : List Nat) (i : Nat) (acc : List (K × Nat))
    (hnd : (mapKeys acc).Nodup) :
    (mapKeys (buildPos keyOf rows i acc)).Nodup := by
  induction rows generalizing i acc with
  | nil =>
    simpa [buildPos] using hnd
  | cons r rs ih =>
    simp [buildPos]
    cases keyOf r with
    | none =>
      exact ih (i + 1) acc hnd
    | some key =>
      exact ih (i + 1) (mapInsert acc key i) (mapKeys_insert_nodup acc key i hnd)

theorem reindex_lenEq [BEq K] (s : LiveSlots K) (keyOf : Nat → Option K) :
    (s.reindex keyOf).rows.length = (s.reindex keyOf).live.length := by
  simp [LiveSlots.reindex]

theorem reindex_slotLive [BEq K] (s : LiveSlots K) (keyOf : Nat → Option K) (i : Nat)
    (hi : i < s.rows.length) :
    slotLive (s.reindex keyOf) i = true := by
  simp [slotLive, LiveSlots.reindex, listGet?_replicate_true s.rows.length i hi]

theorem mem_mapVals_insert [BEq K] [LawfulBEq K] (m : List (K × Nat)) (k : K) (v w : Nat)
    (h : w ∈ mapVals (mapInsert m k v)) : w = v ∨ w ∈ mapVals m := by
  induction m with
  | nil =>
    simp [mapInsert, mapVals] at h
    exact Or.inl h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    by_cases hk : k' = k
    · subst hk
      have h' : w = v ∨ w ∈ mapVals rest := by
        simpa [mapInsert, mapVals] using h
      cases h' with
      | inl heq =>
        exact Or.inl heq
      | inr hin =>
        exact Or.inr (by simpa [mapVals] using Or.inr hin)
    · have h' : w = v' ∨ w ∈ mapVals (mapInsert rest k v) := by
        simpa [mapInsert, mapVals, beq_false_of_ne hk] using h
      cases h' with
      | inl heq =>
        exact Or.inr (by simp [mapVals, heq])
      | inr hin =>
        rcases ih hin with heq | hm
        · exact Or.inl heq
        · exact Or.inr (by simpa [mapVals] using Or.inr hm)

theorem mapVals_insert_bound [BEq K] [LawfulBEq K] (m : List (K × Nat)) (k : K) (start : Nat)
    (hacc : ∀ w ∈ mapVals m, w < start) :
    ∀ w ∈ mapVals (mapInsert m k start), w < start + 1 := by
  intro w hw
  rcases mem_mapVals_insert m k start w hw with heq | hin
  · rw [heq]
    exact Nat.lt_succ_self start
  · exact Nat.lt_succ_of_lt (hacc w hin)

theorem mapVals_insert_nodup [BEq K] [LawfulBEq K] (m : List (K × Nat)) (k : K) (v : Nat)
    (hnd : (mapVals m).Nodup) (hfresh : v ∉ mapVals m) :
    (mapVals (mapInsert m k v)).Nodup := by
  induction m with
  | nil =>
    simp [mapInsert, mapVals]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    have hnd' : (v' :: mapVals rest).Nodup := by
      simpa [mapVals] using hnd
    have hfresh' : v ∉ mapVals rest := by
      intro hm
      exact hfresh (by simpa [mapVals] using Or.inr hm)
    have hvne : v ≠ v' := by
      intro heq
      exact hfresh (by simp [mapVals, heq])
    by_cases hk : k' = k
    · subst hk
      have hgoal : (v :: mapVals rest).Nodup :=
        List.nodup_cons.mpr ⟨hfresh', (List.nodup_cons.mp hnd').2⟩
      simpa [mapInsert, mapVals] using hgoal
    · have hgoal : (v' :: mapVals (mapInsert rest k v)).Nodup := by
        apply List.nodup_cons.mpr
        refine ⟨?_, ih (List.nodup_cons.mp hnd').2 hfresh'⟩
        intro hm
        rcases mem_mapVals_insert rest k v v' hm with heq | hin
        · exact hvne heq.symm
        · exact (List.nodup_cons.mp hnd').1 hin
      simpa [mapInsert, mapVals, beq_false_of_ne hk] using hgoal

theorem buildPos_vals_nodup [BEq K] [LawfulBEq K] (keyOf : Nat → Option K)
    (rows : List Nat) (start : Nat) (acc : List (K × Nat))
    (hnd : (mapVals acc).Nodup)
    (hacc : ∀ v ∈ mapVals acc, v < start) :
    (mapVals (buildPos keyOf rows start acc)).Nodup := by
  induction rows generalizing start acc with
  | nil =>
    simpa [buildPos] using hnd
  | cons r rs ih =>
    simp [buildPos]
    cases keyOf r with
    | none =>
      exact ih (start + 1) acc hnd (fun v hv => Nat.lt_succ_of_lt (hacc v hv))
    | some key =>
      have hfresh : start ∉ mapVals acc := fun hm => Nat.lt_irrefl start (hacc start hm)
      exact ih (start + 1) (mapInsert acc key start)
        (mapVals_insert_nodup acc key start hnd hfresh)
        (mapVals_insert_bound acc key start hacc)

theorem reindex_preserves_wf [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (hsome : ∀ r ∈ s.rows, (keyOf r).isSome = true)
    (hnd : (keysOfRows keyOf s.rows).Nodup) :
    LiveSlotsWF (s.reindex keyOf) keyOf := by
  refine ⟨reindex_lenEq s keyOf, ?_, ?_, ?_, ?_⟩
  · simp [posKeysUnique, LiveSlots.reindex]
    exact buildPos_keys_nodup keyOf s.rows 0 [] (by simp [mapKeys])
  · simp [posValsUnique, LiveSlots.reindex]
    exact buildPos_vals_nodup keyOf s.rows 0 [] (by simp [mapVals]) (by intro v hv; simp [mapVals] at hv)
  · intro k i hlook
    have hlook' : mapLookup (buildPos keyOf s.rows 0 []) k = some i := by
      simpa [LiveSlots.reindex] using hlook
    have hmem : k ∈ mapKeys (buildPos keyOf s.rows 0 []) :=
      mem_mapKeys_of_lookup _ k i hlook'
    have hfrom := mem_buildPos_keys keyOf s.rows 0 [] k hmem
    have hkrow : ∃ r ∈ s.rows, keyOf r = some k := by
      cases hfrom with
      | inl hnil =>
        simp [mapKeys] at hnil
      | inr hex =>
        exact hex
    rcases hkrow with ⟨r, hr, hkr⟩
    rcases List.mem_iff_getElem.mp hr with ⟨j, hj, hget⟩
    have hkj : keyOf s.rows[j] = some k := by
      simpa [hget] using hkr
    have hidx := lookup_buildPos_index keyOf s.rows 0 j k hsome hnd hj hkj
    have hiEq : i = j := Option.some.inj (hlook'.symm.trans (by simpa using hidx))
    subst hiEq
    refine ⟨?_, ?_, ?_⟩
    · simpa [LiveSlots.reindex] using hj
    · exact reindex_slotLive s keyOf i hj
    · have hgeti : listGet? s.rows i = some s.rows[i] := List.getElem?_eq_getElem hj
      have hrow : (listGet? s.rows i).getD 0 = s.rows[i] := by
        simp [hgeti]
      simpa [LiveSlots.reindex, hrow] using hkj
  · intro i hi hlive
    have hi' : i < s.rows.length := by
      simpa [LiveSlots.reindex] using hi
    have hr : s.rows[i] ∈ s.rows := List.getElem_mem hi'
    have hs : (keyOf s.rows[i]).isSome = true := hsome _ hr
    rcases exists_key_of_allSome keyOf s.rows[i] hs with ⟨k, hk⟩
    refine ⟨k, ?_, ?_⟩
    · have := lookup_buildPos_index keyOf s.rows 0 i k hsome hnd hi' hk
      simpa [LiveSlots.reindex] using this
    · have hgeti : listGet? s.rows i = some s.rows[i] := List.getElem?_eq_getElem hi'
      have hrow : (listGet? s.rows i).getD 0 = s.rows[i] := by
        simp [hgeti]
      simpa [LiveSlots.reindex, hrow] using hk

theorem liveRowsOf_mem_index (rows : List Nat) (live : List Bool) (i : Nat)
    (hlen : rows.length = live.length) (hi : i < rows.length)
    (hlive : (listGet? live i).getD false = true) :
    rows[i] ∈ liveRowsOf rows live := by
  induction rows generalizing live i with
  | nil =>
    cases hi
  | cons r rs ih =>
    cases live with
    | nil =>
      simp at hlen
    | cons b bs =>
      have hlen' : rs.length = bs.length := Nat.succ.inj hlen
      cases i with
      | zero =>
        have hb : b = true := by
          simpa [listGet?] using hlive
        subst hb
        simp [liveRowsOf_cons_true]
      | succ j =>
        have hj : j < rs.length := Nat.lt_of_succ_lt_succ hi
        have hlive' : (listGet? bs j).getD false = true := by
          simpa [listGet?] using hlive
        have := ih bs j hlen' hj hlive'
        cases b with
        | false =>
          simpa [liveRowsOf_cons_false] using this
        | true =>
          simpa [liveRowsOf_cons_true] using Or.inr this

theorem live_index_of_mem_liveRows (rows : List Nat) (live : List Bool) (r : Nat)
    (hlen : rows.length = live.length) (hr : r ∈ liveRowsOf rows live) :
    ∃ i, i < rows.length ∧ listGet? rows i = some r ∧ (listGet? live i).getD false = true := by
  induction rows generalizing live with
  | nil =>
    simp [liveRowsOf, zipLive] at hr
  | cons x xs ih =>
    cases live with
    | nil =>
      simp at hlen
    | cons b bs =>
      have hlen' : xs.length = bs.length := Nat.succ.inj hlen
      cases b with
      | false =>
        simp [liveRowsOf_cons_false] at hr
        rcases ih bs hlen' hr with ⟨i, hi, hget, hlive⟩
        refine ⟨i + 1, Nat.succ_lt_succ hi, ?_, ?_⟩
        · simpa [listGet?] using hget
        · simpa [listGet?] using hlive
      | true =>
        simp [liveRowsOf_cons_true] at hr
        cases hr with
        | inl heq =>
          refine ⟨0, by simp, ?_, ?_⟩
          · simp [listGet?, heq]
          · simp [listGet?]
        | inr hin =>
          rcases ih bs hlen' hin with ⟨i, hi, hget, hlive⟩
          refine ⟨i + 1, Nat.succ_lt_succ hi, ?_, ?_⟩
          · simpa [listGet?] using hget
          · simpa [listGet?] using hlive

theorem keysOfRows_live_allSome [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (hwf : LiveSlotsWF s keyOf) :
    ∀ r ∈ liveRowsOf s.rows s.live, (keyOf r).isSome = true := by
  intro r hr
  rcases live_index_of_mem_liveRows s.rows s.live r hwf.lenEq hr with ⟨i, hi, hget, hlive⟩
  have hlive' : slotLive s i = true := hlive
  rcases hwf.liveMapped i hi hlive' with ⟨k, _, hkey⟩
  have hrow : (listGet? s.rows i).getD 0 = r := by
    simp [hget]
  have : keyOf r = some k := by
    simpa [hrow] using hkey
  simp [this]

theorem compact_fire_rows [BEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (h : ¬ s.rows.length ≤ 2 * s.pos.length + 8) :
    (s.compact keyOf).rows = liveRowsOf s.rows s.live := by
  simp [LiveSlots.compact, h, LiveSlots.reindex]

theorem compact_fire_reindex [BEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (h : ¬ s.rows.length ≤ 2 * s.pos.length + 8) :
    s.compact keyOf =
      ({ rows := liveRowsOf s.rows s.live
         live := List.replicate (liveRowsOf s.rows s.live).length true
         pos := [] } : LiveSlots K).reindex keyOf := by
  simp [LiveSlots.compact, h, LiveSlots.reindex]

theorem compact_preserves_liveRev [BEq K] (s : LiveSlots K) (keyOf : Nat → Option K) :
    (s.compact keyOf).liveRev = s.liveRev := by
  by_cases hskip : s.rows.length ≤ 2 * s.pos.length + 8
  · exact compact_skip_liveRev s keyOf hskip
  · have hrows := compact_fire_rows s keyOf hskip
    simp [LiveSlots.liveRev, liveRevOf, hrows, LiveSlots.compact, hskip, LiveSlots.reindex,
      liveRowsOf_replicate_true]

theorem live_same_key_same_slot [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (hwf : LiveSlotsWF s keyOf) (i j : Nat) (k : K)
    (hi : i < s.rows.length) (hj : j < s.rows.length)
    (hli : slotLive s i = true) (hlj : slotLive s j = true)
    (hki : keyOf ((listGet? s.rows i).getD 0) = some k)
    (hkj : keyOf ((listGet? s.rows j).getD 0) = some k) :
    i = j := by
  rcases hwf.liveMapped i hi hli with ⟨ki, hlooki, hkeyi⟩
  rcases hwf.liveMapped j hj hlj with ⟨kj, hlookj, hkeyj⟩
  have hki' : ki = k := Option.some.inj (hkeyi.symm.trans hki)
  have hkj' : kj = k := Option.some.inj (hkeyj.symm.trans hkj)
  subst hki'
  subst hkj'
  exact Option.some.inj (hlooki.symm.trans hlookj)

theorem liveRowsOf_drop_succ_true (rows : List Nat) (live : List Bool) (off : Nat)
    (hlen : rows.length = live.length) (hoff : off < rows.length)
    (hlive : (listGet? live off).getD false = true) :
    liveRowsOf (rows.drop off) (live.drop off) =
      (listGet? rows off).getD 0 :: liveRowsOf (rows.drop (off + 1)) (live.drop (off + 1)) := by
  induction rows generalizing live off with
  | nil =>
    cases hoff
  | cons r rs ih =>
    cases live with
    | nil =>
      simp at hlen
    | cons b bs =>
      cases off with
      | zero =>
        have hb : b = true := by
          simpa [listGet?] using hlive
        subst hb
        simp [liveRowsOf_cons_true, listGet?]
      | succ n =>
        have hlen' : rs.length = bs.length := Nat.succ.inj hlen
        have hn : n < rs.length := Nat.lt_of_succ_lt_succ hoff
        have hlive' : (listGet? bs n).getD false = true := by
          simpa [listGet?] using hlive
        have ih' := ih bs n hlen' hn hlive'
        simpa [List.drop_succ_cons, listGet?] using ih'

theorem liveRowsOf_drop_succ_false (rows : List Nat) (live : List Bool) (off : Nat)
    (hlen : rows.length = live.length) (hoff : off < rows.length)
    (hlive : (listGet? live off).getD false = false) :
    liveRowsOf (rows.drop off) (live.drop off) =
      liveRowsOf (rows.drop (off + 1)) (live.drop (off + 1)) := by
  induction rows generalizing live off with
  | nil =>
    cases hoff
  | cons r rs ih =>
    cases live with
    | nil =>
      simp at hlen
    | cons b bs =>
      cases off with
      | zero =>
        have hb : b = false := by
          simpa [listGet?] using hlive
        subst hb
        simp [liveRowsOf_cons_false]
      | succ n =>
        have hlen' : rs.length = bs.length := Nat.succ.inj hlen
        have hn : n < rs.length := Nat.lt_of_succ_lt_succ hoff
        have hlive' : (listGet? bs n).getD false = false := by
          simpa [listGet?] using hlive
        simpa [List.drop_succ_cons] using ih bs n hlen' hn hlive'

theorem keys_live_suffix_nodup [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (hwf : LiveSlotsWF s keyOf) (off : Nat) :
    (keysOfRows keyOf (liveRowsOf (s.rows.drop off) (s.live.drop off))).Nodup := by
  induction hrem : s.rows.length - off generalizing off with
  | zero =>
    have : s.rows.length ≤ off := Nat.le_of_sub_eq_zero hrem
    have hrows : s.rows.drop off = [] := List.drop_eq_nil_of_le this
    have hlive : s.live.drop off = [] := by
      apply List.drop_eq_nil_of_le
      simpa [hwf.lenEq] using this
    simp [hrows, hlive, liveRowsOf, zipLive, keysOfRows]
  | succ n ih =>
    have hoff : off < s.rows.length := by
      have : 0 < s.rows.length - off := by
        simp [hrem]
      exact Nat.lt_of_sub_pos this
    have hliveOff : off < s.live.length := by
      simpa [hwf.lenEq] using hoff
    cases hflag : (listGet? s.live off).getD false with
    | false =>
      have hdrop := liveRowsOf_drop_succ_false s.rows s.live off hwf.lenEq hoff hflag
      have hnext : s.rows.length - (off + 1) = n := by
        have : off + 1 ≤ s.rows.length := Nat.succ_le_of_lt hoff
        omega
      simpa [hdrop] using ih (off + 1) hnext
    | true =>
      have hdrop := liveRowsOf_drop_succ_true s.rows s.live off hwf.lenEq hoff hflag
      have hrow : listGet? s.rows off = some s.rows[off] := List.getElem?_eq_getElem hoff
      have hget : (listGet? s.rows off).getD 0 = s.rows[off] := by
        simp [hrow]
      have hliveSlot : slotLive s off = true := hflag
      rcases hwf.liveMapped off hoff hliveSlot with ⟨k, _, hkey⟩
      have hkey' : keyOf s.rows[off] = some k := by
        simpa [hget] using hkey
      have hnext : s.rows.length - (off + 1) = n := by
        have : off + 1 ≤ s.rows.length := Nat.succ_le_of_lt hoff
        omega
      have htail := ih (off + 1) hnext
      have hnin : k ∉ keysOfRows keyOf (liveRowsOf (s.rows.drop (off + 1)) (s.live.drop (off + 1))) := by
        intro hm
        rcases mem_keysOfRows keyOf _ k hm with ⟨r, hr, hkr⟩
        have hlenDrop : (s.rows.drop (off + 1)).length = (s.live.drop (off + 1)).length := by
          simp [hwf.lenEq]
        rcases live_index_of_mem_liveRows (s.rows.drop (off + 1)) (s.live.drop (off + 1)) r
            hlenDrop hr with ⟨j, hj, hgetj, hlivej⟩
        have hidx : off + 1 + j < s.rows.length := by
          have : j < s.rows.length - (off + 1) := by
            simpa [List.length_drop] using hj
          omega
        have hrowj : listGet? s.rows (off + 1 + j) = some r := by
          have : listGet? (s.rows.drop (off + 1)) j = some r := hgetj
          simpa [listGet?, List.getElem?_drop] using this
        have hliveIdx : slotLive s (off + 1 + j) = true := by
          have : (listGet? (s.live.drop (off + 1)) j).getD false = true := hlivej
          simpa [slotLive, listGet?, List.getElem?_drop] using this
        have hkeyj : keyOf ((listGet? s.rows (off + 1 + j)).getD 0) = some k := by
          simpa [hrowj] using hkr
        have hkeyOff : keyOf ((listGet? s.rows off).getD 0) = some k := by
          simpa [hget] using hkey'
        have := live_same_key_same_slot s keyOf hwf off (off + 1 + j) k hoff hidx
          hliveSlot hliveIdx hkeyOff hkeyj
        omega
      have hkeys :
          keysOfRows keyOf (liveRowsOf (s.rows.drop off) (s.live.drop off)) =
            k :: keysOfRows keyOf (liveRowsOf (s.rows.drop (off + 1)) (s.live.drop (off + 1))) := by
        simp [hdrop, keysOfRows, hget, hkey']
      rw [hkeys]
      exact List.nodup_cons.mpr ⟨hnin, htail⟩

theorem keysOfRows_live_nodup [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (hwf : LiveSlotsWF s keyOf) :
    (keysOfRows keyOf (liveRowsOf s.rows s.live)).Nodup := by
  simpa using keys_live_suffix_nodup s keyOf hwf 0

theorem compact_preserves_wf [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (hwf : LiveSlotsWF s keyOf) :
    LiveSlotsWF (s.compact keyOf) keyOf := by
  by_cases hskip : s.rows.length ≤ 2 * s.pos.length + 8
  · simpa [compact_threshold_skip s keyOf hskip] using hwf
  · have hre := compact_fire_reindex s keyOf hskip
    rw [hre]
    exact reindex_preserves_wf _ keyOf (keysOfRows_live_allSome s keyOf hwf)
      (keysOfRows_live_nodup s keyOf hwf)

theorem offset_eq_live_row [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (hwf : LiveSlotsWF s keyOf) (key : K) (row : Nat)
    (h : s.offset key = some row) :
    ∃ i, i < s.rows.length ∧ slotLive s i = true ∧ listGet? s.rows i = some row ∧
      keyOf row = some key := by
  unfold LiveSlots.offset at h
  cases hlook : mapLookup s.pos key with
  | none =>
    simp [hlook] at h
  | some i =>
    simp [hlook] at h
    have hs := hwf.posSound key i hlook
    refine ⟨i, hs.1, hs.2.1, h, ?_⟩
    have hget : listGet? s.rows i = some row := h
    have : (listGet? s.rows i).getD 0 = row := by
      simp [hget]
    simpa [this] using hs.2.2

theorem offset_none_of_no_live [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (hwf : LiveSlotsWF s keyOf) (key : K)
    (h : mapLookup s.pos key = none) :
    s.offset key = none := by
  simp [LiveSlots.offset, h]

theorem live_row_offset [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (hwf : LiveSlotsWF s keyOf) (key : K) (i : Nat)
    (hi : i < s.rows.length) (hlive : slotLive s i = true)
    (hkey : keyOf ((listGet? s.rows i).getD 0) = some key) :
    s.offset key = listGet? s.rows i := by
  rcases hwf.liveMapped i hi hlive with ⟨k, hlook, hkey'⟩
  have : k = key := Option.some.inj (hkey'.symm.trans hkey)
  subst this
  simp [LiveSlots.offset, hlook]

theorem compact_preserves_offset [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (key : K) (hwf : LiveSlotsWF s keyOf) :
    (s.compact keyOf).offset key = s.offset key := by
  by_cases hskip : s.rows.length ≤ 2 * s.pos.length + 8
  · exact compact_skip_offset s keyOf key hskip
  · have hwf' := compact_preserves_wf s keyOf hwf
    have hfire := compact_fire_rows s keyOf hskip
    cases hlook : mapLookup s.pos key with
    | none =>
      cases hL : mapLookup (s.compact keyOf).pos key with
      | none =>
        simp [LiveSlots.offset, hlook, hL]
      | some j =>
        have hs := hwf'.posSound key j hL
        have hj : j < (liveRowsOf s.rows s.live).length := by
          simpa [hfire] using hs.1
        have hmem : (liveRowsOf s.rows s.live)[j] ∈ liveRowsOf s.rows s.live :=
          List.getElem_mem hj
        rcases live_index_of_mem_liveRows s.rows s.live _ hwf.lenEq hmem with
          ⟨i, hi, hrow, hlive⟩
        have hkeyi : keyOf ((listGet? s.rows i).getD 0) = some key := by
          have hget : listGet? (liveRowsOf s.rows s.live) j =
              some (liveRowsOf s.rows s.live)[j] :=
            List.getElem?_eq_getElem hj
          have hcj : (listGet? (s.compact keyOf).rows j).getD 0 =
              (liveRowsOf s.rows s.live)[j] := by
            simp [hfire, hget]
          have hkeyj : keyOf ((listGet? (s.compact keyOf).rows j).getD 0) = some key := hs.2.2
          have hsame : (liveRowsOf s.rows s.live)[j] = (listGet? s.rows i).getD 0 := by
            simp [hrow]
          rw [← hsame, ← hcj]
          exact hkeyj
        have hoff := live_row_offset s keyOf hwf key i hi hlive hkeyi
        have hnone : s.offset key = none := offset_none_of_no_live s keyOf hwf key hlook
        simp [hnone] at hoff
        cases hrow.symm.trans hoff.symm
    | some i =>
      have hs := hwf.posSound key i hlook
      have hrow : listGet? s.rows i = some s.rows[i] := List.getElem?_eq_getElem hs.1
      have hmem : s.rows[i] ∈ liveRowsOf s.rows s.live :=
        liveRowsOf_mem_index s.rows s.live i hwf.lenEq hs.1 hs.2.1
      have hsome := keysOfRows_live_allSome s keyOf hwf
      have hnd := keysOfRows_live_nodup s keyOf hwf
      rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hget⟩
      have hkj : keyOf (liveRowsOf s.rows s.live)[j] = some key := by
        have : (liveRowsOf s.rows s.live)[j] = s.rows[i] := hget
        have : keyOf s.rows[i] = some key := by
          have : (listGet? s.rows i).getD 0 = s.rows[i] := by simp [hrow]
          simpa [this] using hs.2.2
        simpa [hget] using this
      have hidx := lookup_buildPos_index keyOf (liveRowsOf s.rows s.live) 0 j key hsome hnd hj hkj
      have hpos : mapLookup (s.compact keyOf).pos key = some j := by
        have hre := compact_fire_reindex s keyOf hskip
        simpa [hre, LiveSlots.reindex] using hidx
      have hcoff : listGet? (s.compact keyOf).rows j = some s.rows[i] := by
        have hjc : j < (s.compact keyOf).rows.length := by
          simpa [hfire] using hj
        have : listGet? (s.compact keyOf).rows j = some ((s.compact keyOf).rows[j]'hjc) :=
          List.getElem?_eq_getElem hjc
        have heq : (s.compact keyOf).rows[j]'hjc = s.rows[i] := by
          simpa [hfire] using hget
        simp [this, heq]
      simp [LiveSlots.offset, hlook, hrow, hpos, hcoff]

theorem liveRowsOf_kill (rows : List Nat) (live : List Bool) (i : Nat)
    (hlen : rows.length = live.length) (hi : i < rows.length) :
    liveRowsOf rows (listSet live i false) =
      liveRowsOf (rows.take i) (live.take i) ++
        liveRowsOf (rows.drop (i + 1)) (live.drop (i + 1)) := by
  induction rows generalizing live i with
  | nil =>
    cases hi
  | cons r rs ih =>
    cases live with
    | nil =>
      simp at hlen
    | cons b bs =>
      have hlen' : rs.length = bs.length := Nat.succ.inj hlen
      cases i with
      | zero =>
        simp [listSet, liveRowsOf_cons_false, liveRowsOf, zipLive]
      | succ j =>
        have hj : j < rs.length := Nat.lt_of_succ_lt_succ hi
        have ih' := ih bs j hlen' hj
        cases b with
        | false =>
          simp [listSet, liveRowsOf_cons_false, List.take_succ_cons, List.drop_succ_cons, ih']
        | true =>
          simp [listSet, liveRowsOf_cons_true, List.take_succ_cons, List.drop_succ_cons, ih']

theorem liveRowsOf_split_live (rows : List Nat) (live : List Bool) (i : Nat)
    (hlen : rows.length = live.length) (hi : i < rows.length)
    (hlive : (listGet? live i).getD false = true) :
    liveRowsOf rows live =
      liveRowsOf (rows.take i) (live.take i) ++
        rows[i] :: liveRowsOf (rows.drop (i + 1)) (live.drop (i + 1)) := by
  induction rows generalizing live i with
  | nil =>
    cases hi
  | cons r rs ih =>
    cases live with
    | nil =>
      simp at hlen
    | cons b bs =>
      have hlen' : rs.length = bs.length := Nat.succ.inj hlen
      cases i with
      | zero =>
        have hb : b = true := by simpa [listGet?] using hlive
        subst hb
        simp [liveRowsOf_cons_true, liveRowsOf, zipLive]
      | succ j =>
        have hj : j < rs.length := Nat.lt_of_succ_lt_succ hi
        have hlive' : (listGet? bs j).getD false = true := by
          simpa [listGet?] using hlive
        have ih' := ih bs j hlen' hj hlive'
        cases b with
        | false =>
          simp [liveRowsOf_cons_false, List.take_succ_cons, List.drop_succ_cons, ih']
        | true =>
          simp [liveRowsOf_cons_true, List.take_succ_cons, List.drop_succ_cons, ih']

theorem tombstone_liveRows [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (key : K) (i : Nat) (hwf : LiveSlotsWF s keyOf)
    (hlook : mapLookup s.pos key = some i) :
    (s.tombstone key).liveRows =
      liveRowsOf (s.rows.take i) (s.live.take i) ++
        liveRowsOf (s.rows.drop (i + 1)) (s.live.drop (i + 1)) := by
  have hs := hwf.posSound key i hlook
  simp [LiveSlots.tombstone, LiveSlots.liveRows, hlook]
  exact liveRowsOf_kill s.rows s.live i hwf.lenEq hs.1

def edgeObsFrom (idx : GraphIndex) (nid : NodeId) : List Nat :=
  (mapLookup idx.edgesFrom nid).getD []

def edgeObsTo (idx : GraphIndex) (nid : NodeId) : List Nat :=
  (mapLookup idx.edgesTo nid).getD []

def EdgeObsEq (a b : GraphIndex) : Prop :=
  a.activeEdges.liveRev = b.activeEdges.liveRev ∧
    (∀ eid, a.activeEdges.offset eid = b.activeEdges.offset eid) ∧
      (∀ nid, edgeObsFrom a nid = edgeObsFrom b nid) ∧
        (∀ nid, edgeObsTo a nid = edgeObsTo b nid)

theorem dropActiveEdge_absent (idx : GraphIndex) (edges : List EdgeRow) (edgeId : EdgeId)
    (h : idx.activeEdges.offset edgeId = none) :
    dropActiveEdge idx edges edgeId = idx := by
  simp [dropActiveEdge, h]

theorem dropActiveEdge_preserves_wf (idx : GraphIndex) (edges : List EdgeRow) (edgeId : EdgeId)
    (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges)) :
    LiveSlotsWF (dropActiveEdge idx edges edgeId).activeEdges (edgeSlotKey edges) := by
  unfold dropActiveEdge
  cases h : idx.activeEdges.offset edgeId with
  | none =>
    simpa [h] using hwf
  | some off =>
    cases hrow : listGet? edges off with
    | none =>
      simpa [h, hrow] using hwf
    | some row =>
      simp [h, hrow]
      exact compact_preserves_wf _ _ (tombstone_preserves_wf _ _ _ hwf)

theorem live_offsets_unique [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (hwf : LiveSlotsWF s keyOf) (i j : Nat)
    (hi : i < s.rows.length) (hj : j < s.rows.length)
    (hli : slotLive s i = true) (hlj : slotLive s j = true)
    (hrow : s.rows[i] = s.rows[j]) : i = j := by
  have hgeti : listGet? s.rows i = some s.rows[i] := List.getElem?_eq_getElem hi
  have hgetj : listGet? s.rows j = some s.rows[j] := List.getElem?_eq_getElem hj
  have hkeyi := (hwf.liveMapped i hi hli).choose_spec.2
  have hkeyj := (hwf.liveMapped j hj hlj).choose_spec.2
  have : keyOf ((listGet? s.rows i).getD 0) = keyOf ((listGet? s.rows j).getD 0) := by
    simp [hgeti, hgetj, hrow]
  rcases hwf.liveMapped i hi hli with ⟨ki, _, hki⟩
  rcases hwf.liveMapped j hj hlj with ⟨kj, _, hkj⟩
  have hkeq : ki = kj := by
    have : some ki = some kj := by
      rw [← hki, ← hkj, this]
    exact Option.some.inj this
  subst hkeq
  exact live_same_key_same_slot s keyOf hwf i j ki hi hj hli hlj hki hkj

def dropEdgeIds (idx : GraphIndex) (edges : List EdgeRow) (ids : List EdgeId) : GraphIndex :=
  ids.foldl (fun acc eid => dropActiveEdge acc edges eid) idx

theorem dropEdgeIds_preserves_wf (idx : GraphIndex) (edges : List EdgeRow) (ids : List EdgeId)
    (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges)) :
    LiveSlotsWF (dropEdgeIds idx edges ids).activeEdges (edgeSlotKey edges) := by
  induction ids generalizing idx with
  | nil =>
    simpa [dropEdgeIds] using hwf
  | cons eid rest ih =>
    simp [dropEdgeIds]
    exact ih _ (dropActiveEdge_preserves_wf idx edges eid hwf)

def keepEdgeId (edges : List EdgeRow) (ids : List EdgeId) (off : Nat) : Bool :=
  match edgeSlotKey edges off with
  | some eid => !ids.contains eid
  | none => true

theorem tombstone_offset_ne [BEq K] [LawfulBEq K] (s : LiveSlots K) (key k : K)
    (hne : k ≠ key) :
    (s.tombstone key).offset k = s.offset k := by
  cases hlook : mapLookup s.pos key with
  | none =>
    simp [LiveSlots.tombstone, hlook]
  | some i =>
    simp [LiveSlots.offset, LiveSlots.tombstone, hlook, tombstone_rows,
      mapLookup_remove_ne s.pos key k hne]

theorem dropActiveEdge_offset_ne (idx : GraphIndex) (edges : List EdgeRow)
    (edgeId other : EdgeId) (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hne : other ≠ edgeId) :
    (dropActiveEdge idx edges edgeId).activeEdges.offset other =
      idx.activeEdges.offset other := by
  unfold dropActiveEdge
  cases h : idx.activeEdges.offset edgeId with
  | none =>
    simp [h]
  | some off =>
    cases hrow : listGet? edges off with
    | none =>
      simp [h, hrow]
    | some row =>
      simp [h, hrow]
      have hwfT := tombstone_preserves_wf idx.activeEdges (edgeSlotKey edges) edgeId hwf
      rw [compact_preserves_offset _ _ other hwfT]
      exact tombstone_offset_ne idx.activeEdges edgeId other hne

theorem dropActiveEdge_offset_self (idx : GraphIndex) (edges : List EdgeRow) (edgeId : EdgeId)
    (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hrowOk : ∀ off, idx.activeEdges.offset edgeId = some off → off < edges.length) :
    (dropActiveEdge idx edges edgeId).activeEdges.offset edgeId = none := by
  unfold dropActiveEdge
  cases h : idx.activeEdges.offset edgeId with
  | none =>
    simp [h]
  | some off =>
    have hoff : off < edges.length := hrowOk off h
    have hrow : listGet? edges off = some edges[off] := List.getElem?_eq_getElem hoff
    simp [h, hrow]
    have hwfT := tombstone_preserves_wf idx.activeEdges (edgeSlotKey edges) edgeId hwf
    rw [compact_preserves_offset _ _ edgeId hwfT]
    have hlook : mapLookup idx.activeEdges.pos edgeId = none ∨
        ∃ i, mapLookup idx.activeEdges.pos edgeId = some i := by
      cases mapLookup idx.activeEdges.pos edgeId <;> simp
    cases hlook with
    | inl hnone =>
      have : idx.activeEdges.offset edgeId = none := by
        simp [LiveSlots.offset, hnone]
      simp [this] at h
    | inr hex =>
      rcases hex with ⟨i, hi⟩
      simp [LiveSlots.offset, LiveSlots.tombstone, hi, mapLookup_remove_eq _ _ hwf.keysNodup]

theorem mem_liveRows_take_slot [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (hwf : LiveSlotsWF s keyOf) (i : Nat) (hi : i < s.rows.length)
    (hlive : slotLive s i = true) (item : Nat)
    (hitem : item ∈ liveRowsOf (s.rows.take i) (s.live.take i)) :
    item ≠ s.rows[i] := by
  intro heq
  have hlenTake : (s.rows.take i).length = (s.live.take i).length := by
    simp [hwf.lenEq, Nat.min_eq_left (Nat.le_of_lt hi)]
  rcases live_index_of_mem_liveRows (s.rows.take i) (s.live.take i) item hlenTake hitem with
    ⟨j, hj, hgetj, hlj⟩
  have htakeLen : (s.rows.take i).length = i := by
    simp [Nat.min_eq_left (Nat.le_of_lt hi)]
  have hjlt : j < i := by simpa [htakeLen] using hj
  have hjrow : j < s.rows.length := Nat.lt_trans hjlt hi
  have hlivej : slotLive s j = true := by
    simpa [slotLive, listGet?, List.getElem?_take_of_lt hjlt] using hlj
  have hrowj : s.rows[j] = s.rows[i] := by
    have hget : listGet? s.rows j = some s.rows[j] := List.getElem?_eq_getElem hjrow
    have hgetTake : listGet? (s.rows.take i) j = some item := hgetj
    have : listGet? s.rows j = some item := by
      simpa [listGet?, List.getElem?_take_of_lt hjlt] using hgetTake
    have : s.rows[j] = item := Option.some.inj (hget.symm.trans this)
    simpa [heq] using this
  have : j = i := live_offsets_unique s keyOf hwf j i hjrow hi hlivej hlive hrowj
  exact Nat.ne_of_lt hjlt this

theorem mem_liveRows_drop_slot [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (hwf : LiveSlotsWF s keyOf) (i : Nat) (hi : i < s.rows.length)
    (hlive : slotLive s i = true) (item : Nat)
    (hitem : item ∈ liveRowsOf (s.rows.drop (i + 1)) (s.live.drop (i + 1))) :
    item ≠ s.rows[i] := by
  intro heq
  have hlenDrop : (s.rows.drop (i + 1)).length = (s.live.drop (i + 1)).length := by
    simp [hwf.lenEq]
  rcases live_index_of_mem_liveRows (s.rows.drop (i + 1)) (s.live.drop (i + 1)) item hlenDrop hitem with
    ⟨j, hj, hgetj, hlj⟩
  have hidx : i + 1 + j < s.rows.length := by
    have : j < s.rows.length - (i + 1) := by simpa [List.length_drop] using hj
    omega
  have hlivej : slotLive s (i + 1 + j) = true := by
    simpa [slotLive, listGet?, List.getElem?_drop] using hlj
  have hrowj : s.rows[i + 1 + j] = s.rows[i] := by
    have hget : listGet? s.rows (i + 1 + j) = some s.rows[i + 1 + j] :=
      List.getElem?_eq_getElem hidx
    have : listGet? s.rows (i + 1 + j) = some item := by
      simpa [listGet?, List.getElem?_drop] using hgetj
    have : s.rows[i + 1 + j] = item := Option.some.inj (hget.symm.trans this)
    simpa [heq] using this
  have : i + 1 + j = i :=
    live_offsets_unique s keyOf hwf (i + 1 + j) i hidx hi hlivej hlive hrowj
  omega

theorem tombstone_liveRows_filter [BEq K] [LawfulBEq K] (s : LiveSlots K) (keyOf : Nat → Option K)
    (key : K) (i : Nat) (hwf : LiveSlotsWF s keyOf)
    (hlook : mapLookup s.pos key = some i) :
    (s.tombstone key).liveRows =
      s.liveRows.filter fun item => item != (listGet? s.rows i).getD 0 := by
  have hs := hwf.posSound key i hlook
  have hget : listGet? s.rows i = some s.rows[i] := List.getElem?_eq_getElem hs.1
  have hrow : (listGet? s.rows i).getD 0 = s.rows[i] := by simp [hget]
  have hkill := tombstone_liveRows s keyOf key i hwf hlook
  have hsplit := liveRowsOf_split_live s.rows s.live i hwf.lenEq hs.1 hs.2.1
  rw [hkill, LiveSlots.liveRows, hsplit]
  have hpref : ∀ item ∈ liveRowsOf (s.rows.take i) (s.live.take i),
      (item != (listGet? s.rows i).getD 0) = true := by
    intro item hitem
    have hne := mem_liveRows_take_slot s keyOf hwf i hs.1 hs.2.1 item hitem
    simp [hrow, hne]
  have hsuf : ∀ item ∈ liveRowsOf (s.rows.drop (i + 1)) (s.live.drop (i + 1)),
      (item != (listGet? s.rows i).getD 0) = true := by
    intro item hitem
    have hne := mem_liveRows_drop_slot s keyOf hwf i hs.1 hs.2.1 item hitem
    simp [hrow, hne]
  have hrowNe : (s.rows[i] != (listGet? s.rows i).getD 0) = false := by
    simp [hrow]
  simp [List.filter_append, List.filter_eq_self.mpr hpref, List.filter_eq_self.mpr hsuf, hrowNe]

theorem dropActiveEdge_liveRev (idx : GraphIndex) (edges : List EdgeRow) (edgeId : EdgeId)
    (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hrowOk : ∀ off, idx.activeEdges.offset edgeId = some off → off < edges.length) :
    (dropActiveEdge idx edges edgeId).activeEdges.liveRev =
      idx.activeEdges.liveRev.filter fun off =>
        match idx.activeEdges.offset edgeId with
        | none => true
        | some dropped => off != dropped := by
  cases h : idx.activeEdges.offset edgeId with
  | none =>
    have hdrop := dropActiveEdge_absent idx edges edgeId h
    simp [hdrop, List.filter_eq_self.mpr (fun _ _ => rfl)]
  | some dropped =>
    have hlt : dropped < edges.length := hrowOk dropped h
    have hrow : listGet? edges dropped = some edges[dropped] := List.getElem?_eq_getElem hlt
    have hlook : ∃ i, mapLookup idx.activeEdges.pos edgeId = some i := by
      unfold LiveSlots.offset at h
      cases hl : mapLookup idx.activeEdges.pos edgeId with
      | none => simp [hl] at h
      | some i => exact ⟨i, rfl⟩
    rcases hlook with ⟨i, hiLook⟩
    have hs := hwf.posSound edgeId i hiLook
    have hrowi : (listGet? idx.activeEdges.rows i).getD 0 = dropped := by
      have hget : listGet? idx.activeEdges.rows i = some dropped := by
        simpa [LiveSlots.offset, hiLook] using h
      simp [hget]
    have hfilter := tombstone_liveRows_filter idx.activeEdges (edgeSlotKey edges) edgeId i hwf hiLook
    have hliveRev :
        (dropActiveEdge idx edges edgeId).activeEdges.liveRev =
          ((idx.activeEdges.tombstone edgeId).liveRows).reverse := by
      simp [dropActiveEdge, h, hrow, LiveSlots.liveRev, liveRevOf, LiveSlots.liveRows]
      have := compact_preserves_liveRev (idx.activeEdges.tombstone edgeId) (edgeSlotKey edges)
      simpa [LiveSlots.liveRev, liveRevOf, LiveSlots.liveRows] using this
    rw [hliveRev, hfilter, hrowi]
    simp [LiveSlots.liveRev, liveRevOf, LiveSlots.liveRows, List.filter_reverse]

theorem mem_liveRev_live_slot (idx : GraphIndex) (edges : List EdgeRow) (r : Nat)
    (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hr : r ∈ idx.activeEdges.liveRev) :
    ∃ i, i < idx.activeEdges.rows.length ∧ slotLive idx.activeEdges i = true ∧
      listGet? idx.activeEdges.rows i = some r := by
  have hmem : r ∈ idx.activeEdges.liveRows := by
    have : r ∈ idx.activeEdges.liveRev.reverse := by
      simpa [LiveSlots.liveRev, liveRevOf] using hr
    simpa [LiveSlots.liveRows, LiveSlots.liveRev, liveRevOf] using this
  rcases live_index_of_mem_liveRows idx.activeEdges.rows idx.activeEdges.live r hwf.lenEq hmem with
    ⟨i, hi, hget, hlive⟩
  exact ⟨i, hi, hlive, hget⟩

theorem liveRev_key_of_mem (idx : GraphIndex) (edges : List EdgeRow) (r : Nat)
    (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hr : r ∈ idx.activeEdges.liveRev) :
    ∃ eid, edgeSlotKey edges r = some eid ∧ idx.activeEdges.offset eid = some r := by
  rcases mem_liveRev_live_slot idx edges r hwf hr with ⟨i, hi, hlive, hget⟩
  rcases hwf.liveMapped i hi hlive with ⟨eid, _, hkey⟩
  have hrow : (listGet? idx.activeEdges.rows i).getD 0 = r := by simp [hget]
  have hkey' : edgeSlotKey edges r = some eid := by simpa [hrow] using hkey
  have hoff := live_row_offset idx.activeEdges (edgeSlotKey edges) hwf eid i hi hlive
    (by simpa [hrow] using hkey')
  refine ⟨eid, hkey', ?_⟩
  simpa [hget] using hoff

theorem dropActiveEdge_liveRev_key (idx : GraphIndex) (edges : List EdgeRow) (eid : EdgeId)
    (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hrowOk : ∀ off, idx.activeEdges.offset eid = some off → off < edges.length) :
    (dropActiveEdge idx edges eid).activeEdges.liveRev =
      idx.activeEdges.liveRev.filter fun r => decide (edgeSlotKey edges r ≠ some eid) := by
  have hprev := dropActiveEdge_liveRev idx edges eid hwf hrowOk
  rw [hprev]
  apply List.filter_congr
  intro r hr
  cases h : idx.activeEdges.offset eid with
  | none =>
    rcases liveRev_key_of_mem idx edges r hwf hr with ⟨k, hk, hoff⟩
    have hne : k ≠ eid := by
      intro heq
      subst heq
      simp [h] at hoff
    simp [hk, hne]
  | some dropped =>
    have hlt : dropped < edges.length := hrowOk dropped h
    have hkeyDrop : edgeSlotKey edges dropped = some eid := by
      rcases offset_eq_live_row idx.activeEdges (edgeSlotKey edges) hwf eid dropped h with
        ⟨_, _, _, _, hkey⟩
      exact hkey
    by_cases heq : r = dropped
    · subst heq
      simp [hkeyDrop]
    · rcases liveRev_key_of_mem idx edges r hwf hr with ⟨k, hk, hoff⟩
      have hne : k ≠ eid := by
        intro hkEq
        subst hkEq
        have : some r = some dropped := hoff.symm.trans h
        exact heq (Option.some.inj this)
      simp [heq, hk, hne]

def keepKeyNotIn (edges : List EdgeRow) (ids : List EdgeId) (r : Nat) : Bool :=
  match edgeSlotKey edges r with
  | some eid => !ids.contains eid
  | none => true

theorem keepKeyNotIn_cons (edges : List EdgeRow) (eid : EdgeId) (ids : List EdgeId) (r : Nat) :
    keepKeyNotIn edges (eid :: ids) r =
      (decide (edgeSlotKey edges r ≠ some eid) && keepKeyNotIn edges ids r) := by
  cases hk : edgeSlotKey edges r with
  | none =>
    simp [keepKeyNotIn, hk]
  | some id =>
    by_cases h : id = eid
    · subst h
      simp [keepKeyNotIn, hk]
    · simp [keepKeyNotIn, hk, h]

theorem dropActiveEdge_range (idx : GraphIndex) (edges : List EdgeRow) (eid : EdgeId)
    (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hrowOk : ∀ key off, idx.activeEdges.offset key = some off → off < edges.length) :
    ∀ key off, (dropActiveEdge idx edges eid).activeEdges.offset key = some off →
      off < edges.length := by
  intro key off hoff
  by_cases heq : key = eid
  · have hnone : (dropActiveEdge idx edges eid).activeEdges.offset eid = none :=
      dropActiveEdge_offset_self idx edges eid hwf (hrowOk eid)
    rw [heq, hnone] at hoff
    cases hoff
  · have hne := dropActiveEdge_offset_ne idx edges eid key hwf heq
    exact hrowOk key off (by simpa [hne] using hoff)

theorem dropEdgeIds_liveRev (idx : GraphIndex) (edges : List EdgeRow) (ids : List EdgeId)
    (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hrowOk : ∀ key off, idx.activeEdges.offset key = some off → off < edges.length) :
    (dropEdgeIds idx edges ids).activeEdges.liveRev =
      idx.activeEdges.liveRev.filter (keepKeyNotIn edges ids) := by
  induction ids generalizing idx with
  | nil =>
    simp [dropEdgeIds]
    symm
    apply List.filter_eq_self.mpr
    intro r _
    simp [keepKeyNotIn]
    cases edgeSlotKey edges r <;> simp
  | cons eid rest ih =>
    have hdrop := dropActiveEdge_liveRev_key idx edges eid hwf (hrowOk eid)
    have hwf' := dropActiveEdge_preserves_wf idx edges eid hwf
    have hrowOk' := dropActiveEdge_range idx edges eid hwf hrowOk
    have ih' := ih (dropActiveEdge idx edges eid) hwf' hrowOk'
    simp [dropEdgeIds] at ih' ⊢
    rw [ih', hdrop, List.filter_filter]
    apply List.filter_congr
    intro r _
    have := keepKeyNotIn_cons edges eid rest r
    simpa [Bool.and_comm] using this.symm

theorem keepKeyNotIn_perm (edges : List EdgeRow) (ids₁ ids₂ : List EdgeId)
    (hp : ids₁.Perm ids₂) (r : Nat) :
    keepKeyNotIn edges ids₁ r = keepKeyNotIn edges ids₂ r := by
  cases hk : edgeSlotKey edges r with
  | none =>
    simp [keepKeyNotIn, hk]
  | some eid =>
    simp [keepKeyNotIn, hk, List.contains_eq_mem, hp.mem_iff]

theorem dropEdgeIds_liveRev_perm (idx : GraphIndex) (edges : List EdgeRow)
    (ids₁ ids₂ : List EdgeId) (hp : ids₁.Perm ids₂)
    (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hrowOk : ∀ key off, idx.activeEdges.offset key = some off → off < edges.length) :
    (dropEdgeIds idx edges ids₁).activeEdges.liveRev =
      (dropEdgeIds idx edges ids₂).activeEdges.liveRev := by
  rw [dropEdgeIds_liveRev idx edges ids₁ hwf hrowOk, dropEdgeIds_liveRev idx edges ids₂ hwf hrowOk]
  apply List.filter_congr
  intro r _
  exact keepKeyNotIn_perm edges ids₁ ids₂ hp r

theorem dropEdgeIds_offset (idx : GraphIndex) (edges : List EdgeRow) (ids : List EdgeId)
    (key : EdgeId) (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hrowOk : ∀ k off, idx.activeEdges.offset k = some off → off < edges.length) :
    (dropEdgeIds idx edges ids).activeEdges.offset key =
      if ids.contains key then none else idx.activeEdges.offset key := by
  induction ids generalizing idx with
  | nil =>
    simp [dropEdgeIds]
  | cons eid rest ih =>
    have hwf' := dropActiveEdge_preserves_wf idx edges eid hwf
    have hrowOk' := dropActiveEdge_range idx edges eid hwf hrowOk
    have ih' := ih (dropActiveEdge idx edges eid) hwf' hrowOk'
    simp [dropEdgeIds] at ih' ⊢
    rw [ih']
    by_cases hmem : key = eid
    · subst hmem
      have hnone := dropActiveEdge_offset_self idx edges key hwf (hrowOk key)
      simp [hnone]
    · have hne := dropActiveEdge_offset_ne idx edges eid key hwf hmem
      simp [hmem, hne]

theorem dropEdgeIds_offset_perm (idx : GraphIndex) (edges : List EdgeRow)
    (ids₁ ids₂ : List EdgeId) (hp : ids₁.Perm ids₂) (key : EdgeId)
    (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hrowOk : ∀ k off, idx.activeEdges.offset k = some off → off < edges.length) :
    (dropEdgeIds idx edges ids₁).activeEdges.offset key =
      (dropEdgeIds idx edges ids₂).activeEdges.offset key := by
  rw [dropEdgeIds_offset idx edges ids₁ key hwf hrowOk,
    dropEdgeIds_offset idx edges ids₂ key hwf hrowOk]
  simp [List.contains_eq_mem, hp.mem_iff]

def EdgeFromSound (idx : GraphIndex) (edges : List EdgeRow) : Prop :=
  ∀ nid off, off ∈ (mapLookup idx.edgesFrom nid).getD [] →
    ∃ row, listGet? edges off = some row ∧ row.srcNodeId = nid ∧
      idx.activeEdges.offset row.edgeId = some off

def EdgeToSound (idx : GraphIndex) (edges : List EdgeRow) : Prop :=
  ∀ nid off, off ∈ (mapLookup idx.edgesTo nid).getD [] →
    ∃ row, listGet? edges off = some row ∧ row.dstNodeId = nid ∧
      idx.activeEdges.offset row.edgeId = some off

theorem retainEdgeId_eq_keep (edges : List EdgeRow) (eid : EdgeId) (off : Nat)
    (hrow : ∃ row, listGet? edges off = some row) :
    retainEdgeId edges eid off = decide (edgeSlotKey edges off ≠ some eid) := by
  rcases hrow with ⟨row, hget⟩
  simp [retainEdgeId, edgeSlotKey, hget]
  by_cases h : row.edgeId = eid
  · subst h
    simp
  · simp [h]

theorem dropActiveEdge_edgesFrom (idx : GraphIndex) (edges : List EdgeRow) (eid : EdgeId)
    (nid : NodeId) (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hrowOk : ∀ key off, idx.activeEdges.offset key = some off → off < edges.length)
    (hsound : EdgeFromSound idx edges) :
    (mapLookup (dropActiveEdge idx edges eid).edgesFrom nid).getD [] =
      ((mapLookup idx.edgesFrom nid).getD []).filter (retainEdgeId edges eid) := by
  cases h : idx.activeEdges.offset eid with
  | none =>
    have hdrop := dropActiveEdge_absent idx edges eid h
    rw [hdrop]
    symm
    apply List.filter_eq_self.mpr
    intro off hoff
    rcases hsound nid off hoff with ⟨row, hget, _, hoffLive⟩
    have hne : row.edgeId ≠ eid := by
      intro heq
      subst heq
      simp [h] at hoffLive
    simp [retainEdgeId, hget, hne]
  | some dropped =>
    have hlt : dropped < edges.length := hrowOk eid dropped h
    have hrow : listGet? edges dropped = some edges[dropped] := List.getElem?_eq_getElem hlt
    have hkey : (edges[dropped]).edgeId = eid := by
      rcases offset_eq_live_row idx.activeEdges (edgeSlotKey edges) hwf eid dropped h with
        ⟨_, _, _, _, hk⟩
      simpa [edgeSlotKey, hrow] using hk
    by_cases hsrc : nid = (edges[dropped]).srcNodeId
    · have hsrc' : nid = (edges[dropped]).srcNodeId := hsrc
      cases hlook : mapLookup idx.edgesFrom nid with
      | none =>
        have hlookSrc : mapLookup idx.edgesFrom (edges[dropped]).srcNodeId = none := by
          simpa [hsrc'] using hlook
        have hfrom : (dropActiveEdge idx edges eid).edgesFrom = idx.edgesFrom := by
          simp [dropActiveEdge, h, hrow, hlookSrc]
        simp [hfrom, hlook]
      | some xs =>
        have hlookSrc : mapLookup idx.edgesFrom (edges[dropped]).srcNodeId = some xs := by
          simpa [hsrc'] using hlook
        have hfrom :
            mapLookup (dropActiveEdge idx edges eid).edgesFrom nid =
              some (xs.filter (retainEdgeId edges eid)) := by
          simp [dropActiveEdge, h, hrow, hlookSrc, hsrc', mapLookup_insert_eq]
        simp [hfrom, hlook]
    · cases hlook : mapLookup idx.edgesFrom nid with
      | none =>
        have hsrcNe : (edges[dropped]).srcNodeId ≠ nid := fun heq => hsrc heq.symm
        have hfrom :
            mapLookup (dropActiveEdge idx edges eid).edgesFrom nid = none := by
          cases hsrcLook : mapLookup idx.edgesFrom (edges[dropped]).srcNodeId with
          | none =>
            simp [dropActiveEdge, h, hrow, hsrcLook, hlook]
          | some ys =>
            simp [dropActiveEdge, h, hrow, hsrcLook]
            rw [mapLookup_insert_ne _ _ _ _ (Ne.symm hsrcNe), hlook]
        simp [hfrom, hlook]
      | some xs =>
        have hsrcNe : (edges[dropped]).srcNodeId ≠ nid := fun heq => hsrc heq.symm
        have hfrom :
            mapLookup (dropActiveEdge idx edges eid).edgesFrom nid = some xs := by
          cases hsrcLook : mapLookup idx.edgesFrom (edges[dropped]).srcNodeId with
          | none =>
            simp [dropActiveEdge, h, hrow, hsrcLook, hlook]
          | some ys =>
            simp [dropActiveEdge, h, hrow, hsrcLook]
            rw [mapLookup_insert_ne _ _ _ _ (Ne.symm hsrcNe), hlook]
        simp [hfrom, hlook]
        symm
        apply List.filter_eq_self.mpr
        intro off hoff
        rcases hsound nid off (by simpa [hlook] using hoff) with ⟨row, hget, hsrcRow, hoffLive⟩
        have hne : row.edgeId ≠ eid := by
          intro heq
          have hoffEq : off = dropped := by
            have : idx.activeEdges.offset eid = some off := by simpa [heq] using hoffLive
            exact Option.some.inj (this.symm.trans h)
          have hrowEq : row = edges[dropped] := by
            have : listGet? edges dropped = some row := by simpa [hoffEq] using hget
            exact Option.some.inj (this.symm.trans hrow)
          have : nid = (edges[dropped]).srcNodeId := by
            simpa [hrowEq] using hsrcRow.symm
          exact hsrc this
        simp [retainEdgeId, hget, hne]

theorem dropActiveEdge_from_sound (idx : GraphIndex) (edges : List EdgeRow) (eid : EdgeId)
    (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hrowOk : ∀ key off, idx.activeEdges.offset key = some off → off < edges.length)
    (hsound : EdgeFromSound idx edges) :
    EdgeFromSound (dropActiveEdge idx edges eid) edges := by
  intro nid off hoff
  have hfilter := dropActiveEdge_edgesFrom idx edges eid nid hwf hrowOk hsound
  have hoffOld : off ∈ (mapLookup idx.edgesFrom nid).getD [] := by
    have : off ∈ ((mapLookup idx.edgesFrom nid).getD []).filter (retainEdgeId edges eid) := by
      simpa [hfilter] using hoff
    exact (List.mem_filter.mp this).1
  have hkeep : retainEdgeId edges eid off = true := by
    have : off ∈ ((mapLookup idx.edgesFrom nid).getD []).filter (retainEdgeId edges eid) := by
      simpa [hfilter] using hoff
    exact (List.mem_filter.mp this).2
  rcases hsound nid off hoffOld with ⟨row, hget, hsrc, hoffLive⟩
  refine ⟨row, hget, hsrc, ?_⟩
  have hne : row.edgeId ≠ eid := by
    simp [retainEdgeId, hget] at hkeep
    exact hkeep
  have hwf' := dropActiveEdge_preserves_wf idx edges eid hwf
  have := dropActiveEdge_offset_ne idx edges eid row.edgeId hwf hne
  simpa [this] using hoffLive

theorem dropEdgeIds_edgesFrom (idx : GraphIndex) (edges : List EdgeRow) (ids : List EdgeId)
    (nid : NodeId) (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hrowOk : ∀ key off, idx.activeEdges.offset key = some off → off < edges.length)
    (hsound : EdgeFromSound idx edges) :
    (mapLookup (dropEdgeIds idx edges ids).edgesFrom nid).getD [] =
      ((mapLookup idx.edgesFrom nid).getD []).filter fun off =>
        match edgeSlotKey edges off with
        | some key => !ids.contains key
        | none => true := by
  induction ids generalizing idx with
  | nil =>
    simp [dropEdgeIds]
    symm
    apply List.filter_eq_self.mpr
    intro off _
    cases edgeSlotKey edges off <;> simp
  | cons eid rest ih =>
    have hwf' := dropActiveEdge_preserves_wf idx edges eid hwf
    have hrowOk' := dropActiveEdge_range idx edges eid hwf hrowOk
    have hsound' := dropActiveEdge_from_sound idx edges eid hwf hrowOk hsound
    have ih' := ih (dropActiveEdge idx edges eid) hwf' hrowOk' hsound'
    have hdrop := dropActiveEdge_edgesFrom idx edges eid nid hwf hrowOk hsound
    simp [dropEdgeIds] at ih' ⊢
    rw [ih', hdrop, List.filter_filter]
    apply List.filter_congr
    intro off hoff
    rcases hsound nid off hoff with ⟨row, hget, _, _⟩
    have hret := retainEdgeId_eq_keep edges eid off ⟨row, hget⟩
    cases hk : edgeSlotKey edges off with
    | none =>
      simp [edgeSlotKey, hget] at hk
    | some key =>
      simp [hk, hret]
      by_cases h : key = eid
      · subst h
        simp
      · simp [h]

theorem dropEdgeIds_edgesFrom_perm (idx : GraphIndex) (edges : List EdgeRow)
    (ids₁ ids₂ : List EdgeId) (hp : ids₁.Perm ids₂) (nid : NodeId)
    (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hrowOk : ∀ key off, idx.activeEdges.offset key = some off → off < edges.length)
    (hsound : EdgeFromSound idx edges) :
    (mapLookup (dropEdgeIds idx edges ids₁).edgesFrom nid).getD [] =
      (mapLookup (dropEdgeIds idx edges ids₂).edgesFrom nid).getD [] := by
  rw [dropEdgeIds_edgesFrom idx edges ids₁ nid hwf hrowOk hsound,
    dropEdgeIds_edgesFrom idx edges ids₂ nid hwf hrowOk hsound]
  apply List.filter_congr
  intro off _
  cases edgeSlotKey edges off with
  | none =>
    simp
  | some key =>
    simp [List.contains_eq_mem, hp.mem_iff]

theorem dropActiveEdge_edgesTo (idx : GraphIndex) (edges : List EdgeRow) (eid : EdgeId)
    (nid : NodeId) (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hrowOk : ∀ key off, idx.activeEdges.offset key = some off → off < edges.length)
    (hsound : EdgeToSound idx edges) :
    (mapLookup (dropActiveEdge idx edges eid).edgesTo nid).getD [] =
      ((mapLookup idx.edgesTo nid).getD []).filter (retainEdgeId edges eid) := by
  cases h : idx.activeEdges.offset eid with
  | none =>
    have hdrop := dropActiveEdge_absent idx edges eid h
    rw [hdrop]
    symm
    apply List.filter_eq_self.mpr
    intro off hoff
    rcases hsound nid off hoff with ⟨row, hget, _, hoffLive⟩
    have hne : row.edgeId ≠ eid := by
      intro heq
      subst heq
      simp [h] at hoffLive
    simp [retainEdgeId, hget, hne]
  | some dropped =>
    have hlt : dropped < edges.length := hrowOk eid dropped h
    have hrow : listGet? edges dropped = some edges[dropped] := List.getElem?_eq_getElem hlt
    have hkey : (edges[dropped]).edgeId = eid := by
      rcases offset_eq_live_row idx.activeEdges (edgeSlotKey edges) hwf eid dropped h with
        ⟨_, _, _, _, hk⟩
      simpa [edgeSlotKey, hrow] using hk
    by_cases hdst : nid = (edges[dropped]).dstNodeId
    · have hdst' : nid = (edges[dropped]).dstNodeId := hdst
      cases hlook : mapLookup idx.edgesTo nid with
      | none =>
        have hlookSrc : mapLookup idx.edgesTo (edges[dropped]).dstNodeId = none := by
          simpa [hdst'] using hlook
        have hto : (dropActiveEdge idx edges eid).edgesTo = idx.edgesTo := by
          simp [dropActiveEdge, h, hrow, hlookSrc]
        simp [hto, hlook]
      | some xs =>
        have hlookSrc : mapLookup idx.edgesTo (edges[dropped]).dstNodeId = some xs := by
          simpa [hdst'] using hlook
        have hto :
            mapLookup (dropActiveEdge idx edges eid).edgesTo nid =
              some (xs.filter (retainEdgeId edges eid)) := by
          simp [dropActiveEdge, h, hrow, hlookSrc, hdst', mapLookup_insert_eq]
        simp [hto, hlook]
    · cases hlook : mapLookup idx.edgesTo nid with
      | none =>
        have hdstNe : (edges[dropped]).dstNodeId ≠ nid := fun heq => hdst heq.symm
        have hto :
            mapLookup (dropActiveEdge idx edges eid).edgesTo nid = none := by
          cases hdstLook : mapLookup idx.edgesTo (edges[dropped]).dstNodeId with
          | none =>
            simp [dropActiveEdge, h, hrow, hdstLook, hlook]
          | some ys =>
            simp [dropActiveEdge, h, hrow, hdstLook]
            rw [mapLookup_insert_ne _ _ _ _ (Ne.symm hdstNe), hlook]
        simp [hto, hlook]
      | some xs =>
        have hdstNe : (edges[dropped]).dstNodeId ≠ nid := fun heq => hdst heq.symm
        have hto :
            mapLookup (dropActiveEdge idx edges eid).edgesTo nid = some xs := by
          cases hdstLook : mapLookup idx.edgesTo (edges[dropped]).dstNodeId with
          | none =>
            simp [dropActiveEdge, h, hrow, hdstLook, hlook]
          | some ys =>
            simp [dropActiveEdge, h, hrow, hdstLook]
            rw [mapLookup_insert_ne _ _ _ _ (Ne.symm hdstNe), hlook]
        simp [hto, hlook]
        symm
        apply List.filter_eq_self.mpr
        intro off hoff
        rcases hsound nid off (by simpa [hlook] using hoff) with ⟨row, hget, hdstRow, hoffLive⟩
        have hne : row.edgeId ≠ eid := by
          intro heq
          have hoffEq : off = dropped := by
            have : idx.activeEdges.offset eid = some off := by simpa [heq] using hoffLive
            exact Option.some.inj (this.symm.trans h)
          have hrowEq : row = edges[dropped] := by
            have : listGet? edges dropped = some row := by simpa [hoffEq] using hget
            exact Option.some.inj (this.symm.trans hrow)
          have : nid = (edges[dropped]).dstNodeId := by
            simpa [hrowEq] using hdstRow.symm
          exact hdst this
        simp [retainEdgeId, hget, hne]

theorem dropActiveEdge_to_sound (idx : GraphIndex) (edges : List EdgeRow) (eid : EdgeId)
    (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hrowOk : ∀ key off, idx.activeEdges.offset key = some off → off < edges.length)
    (hsound : EdgeToSound idx edges) :
    EdgeToSound (dropActiveEdge idx edges eid) edges := by
  intro nid off hoff
  have hfilter := dropActiveEdge_edgesTo idx edges eid nid hwf hrowOk hsound
  have hoffOld : off ∈ (mapLookup idx.edgesTo nid).getD [] := by
    have : off ∈ ((mapLookup idx.edgesTo nid).getD []).filter (retainEdgeId edges eid) := by
      simpa [hfilter] using hoff
    exact (List.mem_filter.mp this).1
  have hkeep : retainEdgeId edges eid off = true := by
    have : off ∈ ((mapLookup idx.edgesTo nid).getD []).filter (retainEdgeId edges eid) := by
      simpa [hfilter] using hoff
    exact (List.mem_filter.mp this).2
  rcases hsound nid off hoffOld with ⟨row, hget, hdst, hoffLive⟩
  refine ⟨row, hget, hdst, ?_⟩
  have hne : row.edgeId ≠ eid := by
    simp [retainEdgeId, hget] at hkeep
    exact hkeep
  have hwf' := dropActiveEdge_preserves_wf idx edges eid hwf
  have := dropActiveEdge_offset_ne idx edges eid row.edgeId hwf hne
  simpa [this] using hoffLive

theorem dropEdgeIds_edgesTo (idx : GraphIndex) (edges : List EdgeRow) (ids : List EdgeId)
    (nid : NodeId) (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hrowOk : ∀ key off, idx.activeEdges.offset key = some off → off < edges.length)
    (hsound : EdgeToSound idx edges) :
    (mapLookup (dropEdgeIds idx edges ids).edgesTo nid).getD [] =
      ((mapLookup idx.edgesTo nid).getD []).filter fun off =>
        match edgeSlotKey edges off with
        | some key => !ids.contains key
        | none => true := by
  induction ids generalizing idx with
  | nil =>
    simp [dropEdgeIds]
    symm
    apply List.filter_eq_self.mpr
    intro off _
    cases edgeSlotKey edges off <;> simp
  | cons eid rest ih =>
    have hwf' := dropActiveEdge_preserves_wf idx edges eid hwf
    have hrowOk' := dropActiveEdge_range idx edges eid hwf hrowOk
    have hsound' := dropActiveEdge_to_sound idx edges eid hwf hrowOk hsound
    have ih' := ih (dropActiveEdge idx edges eid) hwf' hrowOk' hsound'
    have hdrop := dropActiveEdge_edgesTo idx edges eid nid hwf hrowOk hsound
    simp [dropEdgeIds] at ih' ⊢
    rw [ih', hdrop, List.filter_filter]
    apply List.filter_congr
    intro off hoff
    rcases hsound nid off hoff with ⟨row, hget, _, _⟩
    have hret := retainEdgeId_eq_keep edges eid off ⟨row, hget⟩
    cases hk : edgeSlotKey edges off with
    | none =>
      simp [edgeSlotKey, hget] at hk
    | some key =>
      simp [hk, hret]
      by_cases h : key = eid
      · subst h
        simp
      · simp [h]

theorem dropEdgeIds_edgesTo_perm (idx : GraphIndex) (edges : List EdgeRow)
    (ids₁ ids₂ : List EdgeId) (hp : ids₁.Perm ids₂) (nid : NodeId)
    (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hrowOk : ∀ key off, idx.activeEdges.offset key = some off → off < edges.length)
    (hsound : EdgeToSound idx edges) :
    (mapLookup (dropEdgeIds idx edges ids₁).edgesTo nid).getD [] =
      (mapLookup (dropEdgeIds idx edges ids₂).edgesTo nid).getD [] := by
  rw [dropEdgeIds_edgesTo idx edges ids₁ nid hwf hrowOk hsound,
    dropEdgeIds_edgesTo idx edges ids₂ nid hwf hrowOk hsound]
  apply List.filter_congr
  intro off _
  cases edgeSlotKey edges off with
  | none =>
    simp
  | some key =>
    simp [List.contains_eq_mem, hp.mem_iff]

theorem dropEdgesTouchingOrder_perm (idx : GraphIndex) (edges : List EdgeRow)
    (order₁ order₂ : List EdgeId) (hp : order₁.Perm order₂)
    (_hnodup : order₁.Nodup)
    (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hrowOk : ∀ key off, idx.activeEdges.offset key = some off → off < edges.length)
    (hfrom : EdgeFromSound idx edges) (hto : EdgeToSound idx edges) :
    (dropEdgesTouchingOrder idx edges order₁).activeEdges.liveRev =
        (dropEdgesTouchingOrder idx edges order₂).activeEdges.liveRev ∧
      (∀ key, (dropEdgesTouchingOrder idx edges order₁).activeEdges.offset key =
        (dropEdgesTouchingOrder idx edges order₂).activeEdges.offset key) ∧
      (∀ nid, (mapLookup (dropEdgesTouchingOrder idx edges order₁).edgesFrom nid).getD [] =
        (mapLookup (dropEdgesTouchingOrder idx edges order₂).edgesFrom nid).getD []) ∧
      (∀ nid, (mapLookup (dropEdgesTouchingOrder idx edges order₁).edgesTo nid).getD [] =
        (mapLookup (dropEdgesTouchingOrder idx edges order₂).edgesTo nid).getD []) := by
  have hfold : ∀ order, dropEdgesTouchingOrder idx edges order = dropEdgeIds idx edges order := by
    intro order
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hfold] using dropEdgeIds_liveRev_perm idx edges order₁ order₂ hp hwf hrowOk
  · intro key
    simpa [hfold] using dropEdgeIds_offset_perm idx edges order₁ order₂ hp key hwf hrowOk
  · intro nid
    simpa [hfold] using dropEdgeIds_edgesFrom_perm idx edges order₁ order₂ hp nid hwf hrowOk hfrom
  · intro nid
    simpa [hfold] using dropEdgeIds_edgesTo_perm idx edges order₁ order₂ hp nid hwf hrowOk hto

def findKeyOffset [BEq K] (keyOf : Nat → Option K) : List Nat → K → Option Nat
  | [], _ => none
  | r :: rs, k =>
    if keyOf r == some k then some r else findKeyOffset keyOf rs k

theorem findKeyOffset_append_fresh [BEq K] [LawfulBEq K] (keyOf : Nat → Option K)
    (expected : List Nat) (row : Nat) (key k : K)
    (hkey : keyOf row = some key)
    (hnone : findKeyOffset keyOf expected key = none) :
    findKeyOffset keyOf (expected ++ [row]) k =
      if k == key then some row else findKeyOffset keyOf expected k := by
  induction expected with
  | nil =>
    by_cases hk : k = key
    · subst hk
      simp [findKeyOffset, hkey]
    · have hbeq : (k == key) = false := beq_false_of_ne hk
      have hrow : (key == k) = false := beq_false_of_ne (Ne.symm hk)
      simp [findKeyOffset, hkey, hbeq, hrow]
  | cons r rs ih =>
    have hhead : (keyOf r == some key) = false := by
      cases hkr : keyOf r with
      | none =>
        simp
      | some k' =>
        have hk' : k' ≠ key := by
          intro heq
          subst heq
          simp [findKeyOffset, hkr] at hnone
        simp [beq_false_of_ne hk']
    have hnone' : findKeyOffset keyOf rs key = none := by
      simpa [findKeyOffset, hhead] using hnone
    have ih' := ih hnone'
    by_cases hrk : keyOf r = some k
    · have hkne : k ≠ key := by
        intro heq
        subst heq
        simp [findKeyOffset, hrk] at hnone
      simp [findKeyOffset, hrk, beq_false_of_ne hkne]
    · have hbeq : (keyOf r == some k) = false := by
        cases hkr : keyOf r with
        | none => simp
        | some k' =>
          have : k' ≠ k := by
            intro heq
            subst heq
            exact hrk hkr
          simp [beq_false_of_ne this]
      simp [findKeyOffset, hbeq, ih']

structure RepresentsSlots [BEq K] [LawfulBEq K] (slots : LiveSlots K) (keyOf : Nat → Option K)
    (expected : List Nat) : Prop where
  wf : LiveSlotsWF slots keyOf
  liveRows : slots.liveRows = expected
  lookup : ∀ k, slots.offset k = findKeyOffset keyOf expected k

theorem offset_none_mapLookup [BEq K] [LawfulBEq K] (slots : LiveSlots K) (keyOf : Nat → Option K)
    (key : K) (hwf : LiveSlotsWF slots keyOf) (h : slots.offset key = none) :
    mapLookup slots.pos key = none := by
  cases hl : mapLookup slots.pos key with
  | none =>
    rfl
  | some i =>
    have hs := hwf.posSound key i hl
    have hget : listGet? slots.rows i = some slots.rows[i] := List.getElem?_eq_getElem hs.1
    simp [LiveSlots.offset, hl, hget] at h

theorem compact_liveRows [BEq K] (slots : LiveSlots K) (keyOf : Nat → Option K) :
    (slots.compact keyOf).liveRows = slots.liveRows := by
  have := compact_preserves_liveRev slots keyOf
  simpa [LiveSlots.liveRev, liveRevOf, LiveSlots.liveRows] using congrArg List.reverse this

theorem represents_insert [BEq K] [LawfulBEq K] (slots : LiveSlots K) (keyOf : Nat → Option K)
    (expected : List Nat) (key : K) (row : Nat)
    (hrep : RepresentsSlots slots keyOf expected)
    (hfresh : slots.offset key = none)
    (hkey : keyOf row = some key) :
    RepresentsSlots ((slots.insert key row).compact keyOf) keyOf (expected ++ [row]) := by
  have hlookNone := offset_none_mapLookup slots keyOf key hrep.wf hfresh
  have hwfIns := insert_preserves_wf slots keyOf key row hrep.wf hlookNone hkey
  have hwf := compact_preserves_wf (slots.insert key row) keyOf hwfIns
  have hliveIns : (slots.insert key row).liveRows = expected ++ [row] := by
    have happ := liveRowsOf_append_true slots.rows slots.live row hrep.wf.lenEq
    simp [LiveSlots.liveRows, LiveSlots.insert, happ]
    exact hrep.liveRows
  have hlive : ((slots.insert key row).compact keyOf).liveRows = expected ++ [row] := by
    simpa [hliveIns] using compact_liveRows (slots.insert key row) keyOf
  refine ⟨hwf, hlive, ?_⟩
  intro k
  have hnone : findKeyOffset keyOf expected key = none := by
    simpa [hrep.lookup] using hfresh
  have hfind := findKeyOffset_append_fresh keyOf expected row key k hkey hnone
  rw [compact_preserves_offset _ _ k hwfIns, hfind]
  by_cases hk : k = key
  · subst hk
    simp [insert_offset_eq slots k row hlookNone]
  · have hne := insert_offset_ne slots keyOf key k row hrep.wf hk
    have hbeq : (k == key) = false := beq_false_of_ne hk
    simp [hbeq, hne, hrep.lookup]

theorem represents_inactive [BEq K] [LawfulBEq K] (slots : LiveSlots K) (keyOf : Nat → Option K)
    (expected : List Nat) (hrep : RepresentsSlots slots keyOf expected) :
    RepresentsSlots slots keyOf expected :=
  hrep

theorem findKeyOffset_none_of_absent [BEq K] [LawfulBEq K] (keyOf : Nat → Option K)
    (xs : List Nat) (key : K) (h : ∀ r ∈ xs, keyOf r ≠ some key) :
    findKeyOffset keyOf xs key = none := by
  induction xs with
  | nil =>
    simp [findKeyOffset]
  | cons r rs ih =>
    have hr : keyOf r ≠ some key := h r (by simp)
    have hbeq : (keyOf r == some key) = false := by
      cases hkr : keyOf r with
      | none =>
        simp
      | some k' =>
        have : k' ≠ key := by
          intro heq
          subst heq
          exact hr hkr
        simp [beq_false_of_ne this]
    simp [findKeyOffset, hbeq]
    exact ih (fun r' hr' => h r' (List.mem_cons_of_mem r hr'))

theorem findKeyOffset_filter_other [BEq K] [LawfulBEq K] (keyOf : Nat → Option K)
    (xs : List Nat) (row : Nat) (key k : K)
    (hkey : keyOf row = some key) (hne : k ≠ key) :
    findKeyOffset keyOf (xs.filter fun r => r != row) k = findKeyOffset keyOf xs k := by
  induction xs with
  | nil =>
    simp [findKeyOffset]
  | cons r rs ih =>
    by_cases hr : r = row
    · subst hr
      have hbeq : (keyOf r == some k) = false := by
        have : key ≠ k := Ne.symm hne
        simp [hkey, beq_false_of_ne this]
      simp [findKeyOffset, hbeq, ih]
    · have hkeep : (r != row) = true := by simp [hr]
      simp [List.filter, hkeep, findKeyOffset, ih]

theorem findKeyOffset_filter_self [BEq K] [LawfulBEq K] (keyOf : Nat → Option K)
    (xs : List Nat) (row : Nat) (key : K)
    (hkey : keyOf row = some key)
    (huniq : ∀ r ∈ xs, keyOf r = some key → r = row) :
    findKeyOffset keyOf (xs.filter fun r => r != row) key = none := by
  apply findKeyOffset_none_of_absent
  intro r hr hkr
  have hmem : r ∈ xs := (List.mem_filter.mp hr).1
  have hne : (r != row) = true := (List.mem_filter.mp hr).2
  have hrow : r = row := huniq r hmem hkr
  subst hrow
  simp at hne

theorem represents_key_unique [BEq K] [LawfulBEq K] (slots : LiveSlots K) (keyOf : Nat → Option K)
    (expected : List Nat) (hrep : RepresentsSlots slots keyOf expected)
    (row : Nat) (key : K) (hmem : row ∈ expected) (hkey : keyOf row = some key) :
    slots.offset key = some row := by
  have hmemLive : row ∈ slots.liveRows := by
    simpa [hrep.liveRows] using hmem
  rcases live_index_of_mem_liveRows slots.rows slots.live row hrep.wf.lenEq hmemLive with
    ⟨i, hi, hget, hlive⟩
  have hlive' : slotLive slots i = true := hlive
  have hrow : (listGet? slots.rows i).getD 0 = row := by simp [hget]
  have hoff := live_row_offset slots keyOf hrep.wf key i hi hlive' (by simpa [hrow] using hkey)
  simpa [hget] using hoff

theorem findKeyOffset_mem [BEq K] [LawfulBEq K] (keyOf : Nat → Option K)
    (xs : List Nat) (k : K) (row : Nat)
    (h : findKeyOffset keyOf xs k = some row) :
    row ∈ xs ∧ keyOf row = some k := by
  induction xs with
  | nil =>
    simp [findKeyOffset] at h
  | cons r rs ih =>
    by_cases hr : keyOf r = some k
    · simp [findKeyOffset, hr] at h
      subst h
      exact ⟨by simp, hr⟩
    · have hbeq : (keyOf r == some k) = false := by
        cases hkr : keyOf r with
        | none => simp
        | some k' =>
          have : k' ≠ k := by
            intro heq
            subst heq
            exact hr hkr
          simp [beq_false_of_ne this]
      have htail : findKeyOffset keyOf rs k = some row := by
        simpa [findKeyOffset, hbeq] using h
      rcases ih htail with ⟨hmem, hkey⟩
      exact ⟨List.mem_cons_of_mem r hmem, hkey⟩

theorem findKeyOffset_none_imp_absent [BEq K] [LawfulBEq K] (keyOf : Nat → Option K)
    (xs : List Nat) (k : K) (h : findKeyOffset keyOf xs k = none) :
    ∀ r ∈ xs, keyOf r ≠ some k := by
  induction xs with
  | nil =>
    intro r hr
    simp at hr
  | cons x xs ih =>
    intro r hr hkr
    by_cases hx : keyOf x = some k
    · simp [findKeyOffset, hx] at h
    · have hbeq : (keyOf x == some k) = false := by
        cases hkx : keyOf x with
        | none => simp
        | some kx =>
          have : kx ≠ k := by
            intro heq
            subst heq
            exact hx hkx
          simp [beq_false_of_ne this]
      have htail : findKeyOffset keyOf xs k = none := by
        simpa [findKeyOffset, hbeq] using h
      cases hr with
      | head _ =>
        exact hx hkr
      | tail _ hin =>
        exact ih htail r hin hkr

theorem reindex_offset_find [BEq K] [LawfulBEq K] (slots : LiveSlots K) (keyOf : Nat → Option K)
    (k : K) (hsome : ∀ r ∈ slots.rows, (keyOf r).isSome = true)
    (hnd : (keysOfRows keyOf slots.rows).Nodup) :
    (slots.reindex keyOf).offset k = findKeyOffset keyOf slots.rows k := by
  cases hfind : findKeyOffset keyOf slots.rows k with
  | none =>
    cases hlook : mapLookup (slots.reindex keyOf).pos k with
    | none =>
      simp [LiveSlots.offset, hlook]
    | some i =>
      have hwf := reindex_preserves_wf slots keyOf hsome hnd
      have hs := hwf.posSound k i hlook
      have hrow : keyOf ((listGet? (slots.reindex keyOf).rows i).getD 0) = some k := hs.2.2
      have hi : i < slots.rows.length := by
        simpa [LiveSlots.reindex] using hs.1
      have hget : listGet? slots.rows i = some slots.rows[i] := List.getElem?_eq_getElem hi
      have hkey : keyOf slots.rows[i] = some k := by
        simpa [LiveSlots.reindex, hget] using hrow
      have hmem : slots.rows[i] ∈ slots.rows := List.getElem_mem hi
      exact (findKeyOffset_none_imp_absent keyOf slots.rows k hfind _ hmem hkey).elim
  | some row =>
    rcases findKeyOffset_mem keyOf slots.rows k row hfind with ⟨hmem, hkey⟩
    rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hget⟩
    have hkj : keyOf slots.rows[j] = some k := by simpa [hget] using hkey
    have hidx := lookup_buildPos_index keyOf slots.rows 0 j k hsome hnd hj hkj
    have hpos : mapLookup (slots.reindex keyOf).pos k = some j := by
      simpa [LiveSlots.reindex] using hidx
    have hrow : listGet? (slots.reindex keyOf).rows j = some row := by
      have : listGet? slots.rows j = some slots.rows[j] := List.getElem?_eq_getElem hj
      simpa [LiveSlots.reindex, hget] using this
    simp [LiveSlots.offset, hpos, hrow]

theorem reindex_represents [BEq K] [LawfulBEq K] (expected : List Nat) (keyOf : Nat → Option K)
    (hsome : ∀ r ∈ expected, (keyOf r).isSome = true)
    (hnd : (keysOfRows keyOf expected).Nodup) :
    RepresentsSlots
      (({ rows := expected, live := List.replicate expected.length true, pos := [] } :
          LiveSlots K).reindex keyOf)
      keyOf expected := by
  let slots : LiveSlots K :=
    { rows := expected, live := List.replicate expected.length true, pos := [] }
  have hwf := reindex_preserves_wf slots keyOf hsome hnd
  have hlive : (slots.reindex keyOf).liveRows = expected := by
    simp [LiveSlots.liveRows, LiveSlots.reindex, slots, liveRowsOf_replicate_true]
  refine ⟨hwf, hlive, ?_⟩
  intro k
  exact reindex_offset_find slots keyOf k hsome hnd

theorem nodup_reverse {α : Type} (xs : List α) (h : xs.Nodup) : xs.reverse.Nodup :=
  (List.reverse_perm xs).symm.nodup h

theorem keysOfRows_reverse [BEq K] (keyOf : Nat → Option K) (rows : List Nat)
    (hsome : ∀ r ∈ rows, (keyOf r).isSome = true) :
    keysOfRows keyOf rows.reverse = (keysOfRows keyOf rows).reverse := by
  induction rows with
  | nil =>
    simp [keysOfRows]
  | cons r rs ih =>
    have hr : (keyOf r).isSome = true := hsome r (by simp)
    have hrs : ∀ r' ∈ rs, (keyOf r').isSome = true := fun r' hr' => hsome r' (by simp [hr'])
    rcases exists_key_of_allSome keyOf r hr with ⟨k, hk⟩
    simp [keysOfRows, List.reverse_cons, List.filterMap_append, ih hrs, hk]

def nodePickStep (nodes : List NodeRow) (retired : List NodeId)
    (acc : List (NodeId × Kind) × List Nat × List (NodeId × List Nat))
    (p : NodeRow × Nat) :
    List (NodeId × Kind) × List Nat × List (NodeId × List Nat) :=
  if listContains retired p.1.nodeId then
    acc
  else
    let key := (p.1.nodeId, p.1.kind)
    if acc.1.contains key then
      acc
    else
      (key :: acc.1, p.2 :: acc.2.1, pushListMap acc.2.2 p.1.nodeId p.2)

def nodePickFold (nodes : List NodeRow) (retired : List NodeId)
    (xs : List (NodeRow × Nat))
    (acc : List (NodeId × Kind) × List Nat × List (NodeId × List Nat)) :
    List (NodeId × Kind) × List Nat × List (NodeId × List Nat) :=
  xs.foldl (nodePickStep nodes retired) acc

theorem nodeSlotKey_zip (nodes : List NodeRow) (p : NodeRow × Nat)
    (hp : p ∈ nodes.zipIdx) :
    nodeSlotKey nodes p.2 = some (p.1.nodeId, p.1.kind) := by
  have h := List.mem_zipIdx hp
  have hi : p.2 < nodes.length := by
    simpa using h.2.1
  have hrow : nodes[p.2] = p.1 := by
    simpa using h.2.2.symm
  have hget : listGet? nodes p.2 = some nodes[p.2] := List.getElem?_eq_getElem hi
  simp [nodeSlotKey, hget, hrow]

theorem nodePick_keys_nodup (nodes : List NodeRow) (retired : List NodeId)
    (xs : List (NodeRow × Nat))
    (seen : List (NodeId × Kind)) (rows : List Nat) (byId : List (NodeId × List Nat))
    (hseen : seen.Nodup)
    (hkeys : (keysOfRows (nodeSlotKey nodes) rows).Nodup)
    (hsub : ∀ r ∈ rows, ∃ k, nodeSlotKey nodes r = some k ∧ k ∈ seen)
    (hzip : ∀ p ∈ xs, nodeSlotKey nodes p.2 = some (p.1.nodeId, p.1.kind)) :
    (keysOfRows (nodeSlotKey nodes) (nodePickFold nodes retired xs (seen, rows, byId)).2.1).Nodup ∧
      (nodePickFold nodes retired xs (seen, rows, byId)).1.Nodup ∧
        ∀ r ∈ (nodePickFold nodes retired xs (seen, rows, byId)).2.1,
          ∃ k, nodeSlotKey nodes r = some k ∧
            k ∈ (nodePickFold nodes retired xs (seen, rows, byId)).1 := by
  induction xs generalizing seen rows byId with
  | nil =>
    refine ⟨hkeys, hseen, hsub⟩
  | cons p rest ih =>
    have hzipRest : ∀ q ∈ rest, nodeSlotKey nodes q.2 = some (q.1.nodeId, q.1.kind) :=
      fun q hq => hzip q (List.mem_cons_of_mem p hq)
    have hpkey := hzip p (by simp)
    have hfold :
        nodePickFold nodes retired (p :: rest) (seen, rows, byId) =
          nodePickFold nodes retired rest (nodePickStep nodes retired (seen, rows, byId) p) :=
      rfl
    rw [hfold]
    by_cases hret : listContains retired p.1.nodeId = true
    · have hstep : nodePickStep nodes retired (seen, rows, byId) p = (seen, rows, byId) := by
        simp [nodePickStep, hret]
      rw [hstep]
      exact ih seen rows byId hseen hkeys hsub hzipRest
    · have hret' : listContains retired p.1.nodeId = false := by
        cases h : listContains retired p.1.nodeId <;> simp_all
      by_cases hseenMem : (p.1.nodeId, p.1.kind) ∈ seen
      · have hcont : seen.contains (p.1.nodeId, p.1.kind) = true := by
          simpa [List.contains_eq_mem] using hseenMem
        have hstep : nodePickStep nodes retired (seen, rows, byId) p = (seen, rows, byId) := by
          simp [nodePickStep, hret', hcont, hseenMem]
        rw [hstep]
        exact ih seen rows byId hseen hkeys hsub hzipRest
      · have hcont : seen.contains (p.1.nodeId, p.1.kind) = false := by
          simpa [List.contains_eq_mem] using hseenMem
        have hstep :
            nodePickStep nodes retired (seen, rows, byId) p =
              ((p.1.nodeId, p.1.kind) :: seen, p.2 :: rows, pushListMap byId p.1.nodeId p.2) := by
          simp [nodePickStep, hret', hcont, hseenMem]
        rw [hstep]
        have hseen' : ((p.1.nodeId, p.1.kind) :: seen).Nodup :=
          List.nodup_cons.mpr ⟨hseenMem, hseen⟩
        have hkeyFresh : (p.1.nodeId, p.1.kind) ∉ keysOfRows (nodeSlotKey nodes) rows := by
          intro hm
          rcases mem_keysOfRows (nodeSlotKey nodes) rows _ hm with ⟨r, hr, hk⟩
          rcases hsub r hr with ⟨k, hk', hmem⟩
          have : k = (p.1.nodeId, p.1.kind) := Option.some.inj (hk'.symm.trans hk)
          subst this
          exact hseenMem hmem
        have hkeys' :
            (keysOfRows (nodeSlotKey nodes) (p.2 :: rows)).Nodup := by
          have hkeysEq :
              keysOfRows (nodeSlotKey nodes) (p.2 :: rows) =
                (p.1.nodeId, p.1.kind) :: keysOfRows (nodeSlotKey nodes) rows := by
            simp [keysOfRows, hpkey]
          rw [hkeysEq]
          exact List.nodup_cons.mpr ⟨hkeyFresh, hkeys⟩
        have hsub' : ∀ r ∈ p.2 :: rows, ∃ k, nodeSlotKey nodes r = some k ∧
            k ∈ (p.1.nodeId, p.1.kind) :: seen := by
          intro r hr
          cases hr with
          | head _ =>
            exact ⟨(p.1.nodeId, p.1.kind), hpkey, by simp⟩
          | tail _ hin =>
            rcases hsub r hin with ⟨k, hk, hmem⟩
            exact ⟨k, hk, List.mem_cons_of_mem _ hmem⟩
        exact ih _ _ _ hseen' hkeys' hsub' hzipRest

theorem rebuild_activeNode_keys_nodup (s : RecState) :
    (keysOfRows (nodeSlotKey s.nodes) (rebuildIndex s).activeNodes.rows).Nodup := by
  let retired :=
    s.nodes.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.nodeId else acc) []
  let picked := nodePickFold s.nodes retired s.nodes.zipIdx.reverse ([], [], [])
  have hzip : ∀ p ∈ s.nodes.zipIdx.reverse,
      nodeSlotKey s.nodes p.2 = some (p.1.nodeId, p.1.kind) := by
    intro p hp
    have : p ∈ s.nodes.zipIdx := (List.reverse_perm s.nodes.zipIdx).mem_iff.mp hp
    exact nodeSlotKey_zip s.nodes p this
  have hinv := nodePick_keys_nodup s.nodes retired s.nodes.zipIdx.reverse [] [] []
    (by simp) (by simp [keysOfRows]) (by intro r hr; simp at hr) hzip
  have hrows : (rebuildIndex s).activeNodes.rows = picked.2.1 := by
    simp [rebuildIndex, LiveSlots.reindex, picked, nodePickFold, nodePickStep, retired]
  rw [hrows]
  exact hinv.1

theorem edgeSlotKey_zip (edges : List EdgeRow) (p : EdgeRow × Nat)
    (hp : p ∈ edges.zipIdx) :
    edgeSlotKey edges p.2 = some p.1.edgeId := by
  have h := List.mem_zipIdx hp
  have hi : p.2 < edges.length := by
    simpa using h.2.1
  have hrow : edges[p.2] = p.1 := by
    simpa using h.2.2.symm
  have hget : listGet? edges p.2 = some edges[p.2] := List.getElem?_eq_getElem hi
  simp [edgeSlotKey, hget, hrow]

theorem edgePick_keys_nodup (edges : List EdgeRow) (retired : List EdgeId)
    (nodeActive : NodeId → Bool) (xs : List (EdgeRow × Nat))
    (seen : List EdgeId) (rows : List Nat)
    (froms tos : List (NodeId × List Nat))
    (hseen : seen.Nodup)
    (hkeys : (keysOfRows (edgeSlotKey edges) rows).Nodup)
    (hsub : ∀ r ∈ rows, ∃ k, edgeSlotKey edges r = some k ∧ k ∈ seen)
    (hzip : ∀ p ∈ xs, edgeSlotKey edges p.2 = some p.1.edgeId) :
    (keysOfRows (edgeSlotKey edges)
        (edgePickFold edges retired nodeActive xs (seen, rows, froms, tos)).2.1).Nodup ∧
      (edgePickFold edges retired nodeActive xs (seen, rows, froms, tos)).1.Nodup ∧
        ∀ r ∈ (edgePickFold edges retired nodeActive xs (seen, rows, froms, tos)).2.1,
          ∃ k, edgeSlotKey edges r = some k ∧
            k ∈ (edgePickFold edges retired nodeActive xs (seen, rows, froms, tos)).1 := by
  induction xs generalizing seen rows froms tos with
  | nil =>
    exact ⟨hkeys, hseen, hsub⟩
  | cons p rest ih =>
    have hzipRest : ∀ q ∈ rest, edgeSlotKey edges q.2 = some q.1.edgeId :=
      fun q hq => hzip q (List.mem_cons_of_mem p hq)
    have hpkey := hzip p (by simp)
    have hfold :
        edgePickFold edges retired nodeActive (p :: rest) (seen, rows, froms, tos) =
          edgePickFold edges retired nodeActive rest
            (edgePickStep edges retired nodeActive (seen, rows, froms, tos) p) :=
      rfl
    rw [hfold]
    by_cases hskip : (listContains retired p.1.edgeId || seen.contains p.1.edgeId) = true
    · have hstep :
          edgePickStep edges retired nodeActive (seen, rows, froms, tos) p =
            (seen, rows, froms, tos) := by
        unfold edgePickStep
        rw [hskip]
      rw [hstep]
      exact ih seen rows froms tos hseen hkeys hsub hzipRest
    · have hskip' : (listContains retired p.1.edgeId || seen.contains p.1.edgeId) = false := by
        cases h : listContains retired p.1.edgeId || seen.contains p.1.edgeId <;> simp_all
      have hseenMem : p.1.edgeId ∉ seen := by
        intro hm
        have hcont : seen.contains p.1.edgeId = true := by
          simpa [List.contains_eq_mem] using hm
        have hor : (listContains retired p.1.edgeId || seen.contains p.1.edgeId) = true := by
          exact Bool.or_eq_true_iff.mpr (Or.inr hcont)
        rw [hskip'] at hor
        cases hor
      have hseen' : (p.1.edgeId :: seen).Nodup := List.nodup_cons.mpr ⟨hseenMem, hseen⟩
      by_cases hact : (nodeActive p.1.srcNodeId && nodeActive p.1.dstNodeId) = true
      · have hstep :
            edgePickStep edges retired nodeActive (seen, rows, froms, tos) p =
              (p.1.edgeId :: seen, p.2 :: rows, pushListMap froms p.1.srcNodeId p.2,
                pushListMap tos p.1.dstNodeId p.2) := by
          unfold edgePickStep
          rw [hskip', hact]
        rw [hstep]
        have hkeyFresh : p.1.edgeId ∉ keysOfRows (edgeSlotKey edges) rows := by
          intro hm
          rcases mem_keysOfRows (edgeSlotKey edges) rows _ hm with ⟨r, hr, hk⟩
          rcases hsub r hr with ⟨k, hk', hmem⟩
          have : k = p.1.edgeId := Option.some.inj (hk'.symm.trans hk)
          subst this
          exact hseenMem hmem
        have hkeys' : (keysOfRows (edgeSlotKey edges) (p.2 :: rows)).Nodup := by
          have hkeysEq :
              keysOfRows (edgeSlotKey edges) (p.2 :: rows) =
                p.1.edgeId :: keysOfRows (edgeSlotKey edges) rows := by
            simp [keysOfRows, hpkey]
          rw [hkeysEq]
          exact List.nodup_cons.mpr ⟨hkeyFresh, hkeys⟩
        have hsub' : ∀ r ∈ p.2 :: rows, ∃ k, edgeSlotKey edges r = some k ∧
            k ∈ p.1.edgeId :: seen := by
          intro r hr
          cases hr with
          | head _ =>
            exact ⟨p.1.edgeId, hpkey, by simp⟩
          | tail _ hin =>
            rcases hsub r hin with ⟨k, hk, hmem⟩
            exact ⟨k, hk, List.mem_cons_of_mem _ hmem⟩
        exact ih _ _ _ _ hseen' hkeys' hsub' hzipRest
      · have hact' : (nodeActive p.1.srcNodeId && nodeActive p.1.dstNodeId) = false := by
          cases h : nodeActive p.1.srcNodeId && nodeActive p.1.dstNodeId <;> simp_all
        have hstep :
            edgePickStep edges retired nodeActive (seen, rows, froms, tos) p =
              (p.1.edgeId :: seen, rows, froms, tos) := by
          unfold edgePickStep
          rw [hskip', hact']
        rw [hstep]
        have hsub' : ∀ r ∈ rows, ∃ k, edgeSlotKey edges r = some k ∧ k ∈ p.1.edgeId :: seen := by
          intro r hr
          rcases hsub r hr with ⟨k, hk, hmem⟩
          exact ⟨k, hk, List.mem_cons_of_mem _ hmem⟩
        exact ih _ _ _ _ hseen' hkeys hsub' hzipRest

theorem rebuild_activeEdge_keys_nodup (s : RecState) :
    (keysOfRows (edgeSlotKey s.edges) (rebuildIndex s).activeEdges.rows).Nodup := by
  let retired :=
    s.edges.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.edgeId else acc) []
  let nodeExists := s.nodes.foldl (fun acc row => setInsert acc row.nodeId) []
  let retiredNodes :=
    s.nodes.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.nodeId else acc) []
  let nodeActive := fun nid => listContains nodeExists nid && !listContains retiredNodes nid
  let picked := edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse ([], [], [], [])
  have hzip : ∀ p ∈ s.edges.zipIdx.reverse, edgeSlotKey s.edges p.2 = some p.1.edgeId := by
    intro p hp
    have : p ∈ s.edges.zipIdx := (List.reverse_perm s.edges.zipIdx).mem_iff.mp hp
    exact edgeSlotKey_zip s.edges p this
  have hinv := edgePick_keys_nodup s.edges retired nodeActive s.edges.zipIdx.reverse [] [] [] []
    (by simp) (by simp [keysOfRows]) (by intro r hr; simp at hr) hzip
  have hrows : (rebuildIndex s).activeEdges.rows = picked.2.1 := by
    simp [rebuildIndex, LiveSlots.reindex, picked, edgePickFold, edgePickStep, retired, nodeExists,
      retiredNodes, nodeActive]
  rw [hrows]
  exact hinv.1

theorem rec_claims_nodup (s : RecState) (h : Reachable (toCore s)) : s.claims.Nodup := by
  have hn := (reachable_noDuplicateRows (toCore s) h).claims
  have hrev : s.claims.reverse.Nodup := by
    simpa [toCore] using hn
  simpa using nodup_reverse s.claims.reverse hrev

theorem lease_offsets_unique (s : RecState) (h : Reachable (toCore s))
    (i j : Nat) (hi : i < s.claims.length) (hj : j < s.claims.length)
    (hli : s.claims[i].kind = kLease) (hlj : s.claims[j].kind = kLease)
    (hid : s.claims[i].claimId = s.claims[j].claimId) : i = j := by
  have hnd := rec_claims_nodup s h
  have hlu := reachable_leaseIdsUnique (toCore s) h
  have hmemi : s.claims[i] ∈ (toCore s).claims := by
    have : s.claims[i] ∈ s.claims := List.getElem_mem hi
    simp [toCore, List.mem_reverse]
  have hmemj : s.claims[j] ∈ (toCore s).claims := by
    have : s.claims[j] ∈ s.claims := List.getElem_mem hj
    simp [toCore, List.mem_reverse]
  have hiEq := hlu s.claims[i] hmemi hli
  have hjEq := hlu s.claims[j] hmemj hlj
  have hrow : s.claims[i] = s.claims[j] := by
    have : (toCore s).claimLease s.claims[i].claimId = some s.claims[i] := hiEq
    have : (toCore s).claimLease s.claims[j].claimId = some s.claims[j] := hjEq
    rw [hid] at hiEq
    exact Option.some.inj (hiEq.symm.trans hjEq)
  exact (List.Nodup.getElem_inj hnd).mp hrow

theorem leasePick_keys_nodup (s : RecState) (h : Reachable (toCore s))
    (retiredClaims : List ClaimId) (retiredNodes : List NodeId)
    (xs : List (ClaimRow × Nat)) (rows : List Nat) (byNode : List (NodeId × List Nat))
    (hkeys : (keysOfRows (leaseSlotKey s.claims) rows).Nodup)
    (hlease : ∀ r ∈ rows, ∃ c, listGet? s.claims r = some c ∧ c.kind = kLease)
    (hzip : ∀ p ∈ xs, listGet? s.claims p.2 = some p.1)
    (hdisj : ∀ p ∈ xs, p.2 ∉ rows)
    (huniq : ∀ p ∈ xs, ∀ q ∈ xs, p.2 = q.2 → p = q)
    (hxs : xs.Nodup) :
    (keysOfRows (leaseSlotKey s.claims)
        (leasePickFold s.claims retiredClaims retiredNodes xs (rows, byNode)).1).Nodup := by
  induction xs generalizing rows byNode with
  | nil =>
    simpa [leasePickFold] using hkeys
  | cons p rest ih =>
    have hzipRest : ∀ q ∈ rest, listGet? s.claims q.2 = some q.1 :=
      fun q hq => hzip q (List.mem_cons_of_mem p hq)
    have hp := hzip p (by simp)
    have hpNot : p.2 ∉ rows := hdisj p (by simp)
    have hfold :
        leasePickFold s.claims retiredClaims retiredNodes (p :: rest) (rows, byNode) =
          leasePickFold s.claims retiredClaims retiredNodes rest
            (leasePickStep s.claims retiredClaims retiredNodes (rows, byNode) p) :=
      rfl
    rw [hfold]
    cases hlive :
        (p.1.kind == kLease && !listContains retiredClaims p.1.claimId &&
          !listContains retiredNodes p.1.nodeId) with
    | false =>
      have hstep :
          leasePickStep s.claims retiredClaims retiredNodes (rows, byNode) p = (rows, byNode) := by
        simp [leasePickStep, hlive]
      rw [hstep]
      have hdisj' : ∀ q ∈ rest, q.2 ∉ rows :=
        fun q hq => hdisj q (List.mem_cons_of_mem p hq)
      have huniq' : ∀ q ∈ rest, ∀ r ∈ rest, q.2 = r.2 → q = r :=
        fun q hq r hr heq => huniq q (List.mem_cons_of_mem p hq) r (List.mem_cons_of_mem p hr) heq
      have hxs' : rest.Nodup := (List.nodup_cons.mp hxs).2
      exact ih rows byNode hkeys hlease hzipRest hdisj' huniq' hxs'
    | true =>
      have hstep :
          leasePickStep s.claims retiredClaims retiredNodes (rows, byNode) p =
            (p.2 :: rows, pushListMap byNode p.1.nodeId p.2) := by
        simp [leasePickStep, hlive]
      rw [hstep]
      have hkind : p.1.kind = kLease := by
        have := hlive
        simp [Bool.and_eq_true, beq_iff_eq] at this
        exact this.1.1
      have hkey : leaseSlotKey s.claims p.2 = some p.1.claimId := by
        simp [leaseSlotKey, hp]
      have hfresh : p.1.claimId ∉ keysOfRows (leaseSlotKey s.claims) rows := by
        intro hm
        rcases mem_keysOfRows (leaseSlotKey s.claims) rows _ hm with ⟨r, hr, hk⟩
        rcases hlease r hr with ⟨c, hget, hck⟩
        have hi : r < s.claims.length :=
          (List.getElem?_eq_some_iff.mp (by simpa [listGet?] using hget)).1
        have hj : p.2 < s.claims.length :=
          (List.getElem?_eq_some_iff.mp (by simpa [listGet?] using hp)).1
        have hri : s.claims[r] = c :=
          (List.getElem?_eq_some_iff.mp (by simpa [listGet?] using hget)).2
        have hpj : s.claims[p.2] = p.1 :=
          (List.getElem?_eq_some_iff.mp (by simpa [listGet?] using hp)).2
        have hid : s.claims[r].claimId = s.claims[p.2].claimId := by
          have hc : c.claimId = p.1.claimId := by
            have hkc : leaseSlotKey s.claims r = some c.claimId := by
              simp [leaseSlotKey, hget]
            exact Option.some.inj (hkc.symm.trans hk)
          simpa [hri, hpj] using hc
        have heq : r = p.2 :=
          lease_offsets_unique s h r p.2 hi hj (by simpa [hri] using hck)
            (by simpa [hpj] using hkind) hid
        exact hpNot (by simpa [heq] using hr)
      have hkeys' : (keysOfRows (leaseSlotKey s.claims) (p.2 :: rows)).Nodup := by
        have hkeysEq :
            keysOfRows (leaseSlotKey s.claims) (p.2 :: rows) =
              p.1.claimId :: keysOfRows (leaseSlotKey s.claims) rows := by
          simp [keysOfRows, hkey]
        rw [hkeysEq]
        exact List.nodup_cons.mpr ⟨hfresh, hkeys⟩
      have hlease' : ∀ r ∈ p.2 :: rows, ∃ c, listGet? s.claims r = some c ∧ c.kind = kLease := by
        intro r hr
        cases hr with
        | head _ =>
          exact ⟨p.1, hp, hkind⟩
        | tail _ hin =>
          exact hlease r hin
      have hdisj' : ∀ q ∈ rest, q.2 ∉ p.2 :: rows := by
        intro q hq hmem
        have hmem' : q.2 = p.2 ∨ q.2 ∈ rows := by
          simpa using hmem
        cases hmem' with
        | inl heq =>
          have hqeq : q = p :=
            huniq q (List.mem_cons_of_mem p hq) p (by simp) heq
          have hpNotRest : p ∉ rest := (List.nodup_cons.mp hxs).1
          exact hpNotRest (by simpa [hqeq] using hq)
        | inr hin =>
          exact hdisj q (List.mem_cons_of_mem p hq) hin
      have huniq' : ∀ q ∈ rest, ∀ r ∈ rest, q.2 = r.2 → q = r :=
        fun q hq r hr heq => huniq q (List.mem_cons_of_mem p hq) r (List.mem_cons_of_mem p hr) heq
      have hxs' : rest.Nodup := (List.nodup_cons.mp hxs).2
      exact ih _ _ hkeys' hlease' hzipRest hdisj' huniq' hxs'

theorem zipIdx_offset_unique {α : Type} (xs : List α) (p q : α × Nat)
    (hp : p ∈ xs.zipIdx) (hq : q ∈ xs.zipIdx) (heq : p.2 = q.2) : p = q := by
  have hp' := List.mem_zipIdx hp
  have hq' := List.mem_zipIdx hq
  have hpLen : p.2 < xs.length := by simpa using hp'.2.1
  have hqLen : q.2 < xs.length := by simpa using hq'.2.1
  have hpRow : xs[p.2] = p.1 := by simpa using hp'.2.2.symm
  have hqRow : xs[q.2] = q.1 := by simpa using hq'.2.2.symm
  apply Prod.ext
  · simp [← hpRow, ← hqRow, heq]
  · exact heq

theorem zipIdx_from_nodup {α : Type} (xs : List α) (i : Nat) : (xs.zipIdx i).Nodup := by
  induction xs generalizing i with
  | nil =>
    simp
  | cons x rest ih =>
    simp [List.zipIdx_cons]
    constructor
    · intro hmem
      have h := List.mem_zipIdx hmem
      have : i + 1 ≤ i := by
        simpa using h.1
      exact Nat.not_succ_le_self i this
    · exact ih (i + 1)

theorem zipIdx_nodup {α : Type} (xs : List α) : xs.zipIdx.Nodup :=
  zipIdx_from_nodup xs 0

theorem leasePick_row_source (claims : List ClaimRow) (retiredClaims : List ClaimId)
    (retiredNodes : List NodeId) (xs : List (ClaimRow × Nat))
    (rows : List Nat) (byNode : List (NodeId × List Nat)) (r : Nat)
    (hr : r ∈ (leasePickFold claims retiredClaims retiredNodes xs (rows, byNode)).1) :
    r ∈ rows ∨ ∃ p ∈ xs, p.2 = r := by
  induction xs generalizing rows byNode with
  | nil =>
    exact Or.inl (by simpa [leasePickFold] using hr)
  | cons p rest ih =>
    have hfold :
        leasePickFold claims retiredClaims retiredNodes (p :: rest) (rows, byNode) =
          leasePickFold claims retiredClaims retiredNodes rest
            (leasePickStep claims retiredClaims retiredNodes (rows, byNode) p) :=
      rfl
    rw [hfold] at hr
    cases hlive :
        (p.1.kind == kLease && !listContains retiredClaims p.1.claimId &&
          !listContains retiredNodes p.1.nodeId) with
    | false =>
      have hstep :
          leasePickStep claims retiredClaims retiredNodes (rows, byNode) p = (rows, byNode) := by
        simp [leasePickStep, hlive]
      rw [hstep] at hr
      rcases ih rows byNode hr with h | ⟨q, hq, heq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, heq⟩
    | true =>
      have hstep :
          leasePickStep claims retiredClaims retiredNodes (rows, byNode) p =
            (p.2 :: rows, pushListMap byNode p.1.nodeId p.2) := by
        simp [leasePickStep, hlive]
      rw [hstep] at hr
      rcases ih _ _ hr with h | ⟨q, hq, heq⟩
      · have hmem : r = p.2 ∨ r ∈ rows := by
          simpa using h
        cases hmem with
        | inl heq =>
          exact Or.inr ⟨p, by simp, heq.symm⟩
        | inr hin =>
          exact Or.inl hin
      · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, heq⟩

theorem rebuild_liveLease_keys_nodup (s : RecState) (h : Reachable (toCore s)) :
    (keysOfRows (leaseSlotKey s.claims) (rebuildIndex s).liveLeases.rows).Nodup := by
  let retiredClaims :=
    s.claims.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.claimId else acc) []
  let retiredNodes :=
    s.nodes.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.nodeId else acc) []
  let picked := leasePickFold s.claims retiredClaims retiredNodes s.claims.zipIdx.reverse ([], [])
  have hzip : ∀ p ∈ s.claims.zipIdx.reverse, listGet? s.claims p.2 = some p.1 := by
    intro p hp
    have hp' : p ∈ s.claims.zipIdx := (List.reverse_perm s.claims.zipIdx).mem_iff.mp hp
    have h := List.mem_zipIdx hp'
    have hi : p.2 < s.claims.length := by simpa using h.2.1
    have hrow : s.claims[p.2] = p.1 := by simpa using h.2.2.symm
    have hget : listGet? s.claims p.2 = some s.claims[p.2] := List.getElem?_eq_getElem hi
    simp [hget, hrow]
  have huniq : ∀ p ∈ s.claims.zipIdx.reverse, ∀ q ∈ s.claims.zipIdx.reverse, p.2 = q.2 → p = q := by
    intro p hp q hq heq
    have hp' : p ∈ s.claims.zipIdx := (List.reverse_perm s.claims.zipIdx).mem_iff.mp hp
    have hq' : q ∈ s.claims.zipIdx := (List.reverse_perm s.claims.zipIdx).mem_iff.mp hq
    exact zipIdx_offset_unique s.claims p q hp' hq' heq
  have hnd : s.claims.zipIdx.reverse.Nodup :=
    nodup_reverse _ (zipIdx_nodup s.claims)
  have hkeys := leasePick_keys_nodup s h retiredClaims retiredNodes s.claims.zipIdx.reverse [] []
    (by simp [keysOfRows]) (by intro r hr; simp at hr) hzip (by intro p hp; simp) huniq hnd
  have hrows : (rebuildIndex s).liveLeases.rows = picked.1 := by
    simp [rebuildIndex, LiveSlots.reindex, picked, retiredClaims, retiredNodes]
  rw [hrows]
  exact hkeys

theorem rebuild_activeNode_keys_allSome (s : RecState) :
    ∀ r ∈ (rebuildIndex s).activeNodes.rows, (nodeSlotKey s.nodes r).isSome = true := by
  intro r hr
  let retired :=
    s.nodes.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.nodeId else acc) []
  let picked := nodePickFold s.nodes retired s.nodes.zipIdx.reverse ([], [], [])
  have hzip : ∀ p ∈ s.nodes.zipIdx.reverse,
      nodeSlotKey s.nodes p.2 = some (p.1.nodeId, p.1.kind) := by
    intro p hp
    have : p ∈ s.nodes.zipIdx := (List.reverse_perm s.nodes.zipIdx).mem_iff.mp hp
    exact nodeSlotKey_zip s.nodes p this
  have hinv := nodePick_keys_nodup s.nodes retired s.nodes.zipIdx.reverse [] [] []
    (by simp) (by simp [keysOfRows]) (by intro r hr; simp at hr) hzip
  have hrows : (rebuildIndex s).activeNodes.rows = picked.2.1 := by
    simp [rebuildIndex, LiveSlots.reindex, picked, nodePickFold, nodePickStep, retired]
  have hr' : r ∈ picked.2.1 := by
    simpa [hrows] using hr
  rcases hinv.2.2 r hr' with ⟨k, hk, _⟩
  simp [hk]

theorem rebuild_activeEdge_keys_allSome (s : RecState) :
    ∀ r ∈ (rebuildIndex s).activeEdges.rows, (edgeSlotKey s.edges r).isSome = true := by
  intro r hr
  let retired :=
    s.edges.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.edgeId else acc) []
  let nodeExists := s.nodes.foldl (fun acc row => setInsert acc row.nodeId) []
  let retiredNodes :=
    s.nodes.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.nodeId else acc) []
  let nodeActive := fun nid => listContains nodeExists nid && !listContains retiredNodes nid
  let picked := edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse ([], [], [], [])
  have hzip : ∀ p ∈ s.edges.zipIdx.reverse, edgeSlotKey s.edges p.2 = some p.1.edgeId := by
    intro p hp
    have : p ∈ s.edges.zipIdx := (List.reverse_perm s.edges.zipIdx).mem_iff.mp hp
    exact edgeSlotKey_zip s.edges p this
  have hinv := edgePick_keys_nodup s.edges retired nodeActive s.edges.zipIdx.reverse [] [] [] []
    (by simp) (by simp [keysOfRows]) (by intro r hr; simp at hr) hzip
  have hrows : (rebuildIndex s).activeEdges.rows = picked.2.1 := by
    simp [rebuildIndex, LiveSlots.reindex, picked, retired, nodeExists, retiredNodes, nodeActive]
  have hr' : r ∈ picked.2.1 := by
    simpa [hrows] using hr
  rcases hinv.2.2 r hr' with ⟨k, hk, _⟩
  simp [hk]

theorem rebuild_liveLease_keys_allSome (s : RecState) :
    ∀ r ∈ (rebuildIndex s).liveLeases.rows, (leaseSlotKey s.claims r).isSome = true := by
  intro r hr
  let retiredClaims :=
    s.claims.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.claimId else acc) []
  let retiredNodes :=
    s.nodes.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.nodeId else acc) []
  let picked := leasePickFold s.claims retiredClaims retiredNodes s.claims.zipIdx.reverse ([], [])
  have hzip : ∀ p ∈ s.claims.zipIdx.reverse, listGet? s.claims p.2 = some p.1 := by
    intro p hp
    have hp' : p ∈ s.claims.zipIdx := (List.reverse_perm s.claims.zipIdx).mem_iff.mp hp
    have h := List.mem_zipIdx hp'
    have hi : p.2 < s.claims.length := by simpa using h.2.1
    have hrow : s.claims[p.2] = p.1 := by simpa using h.2.2.symm
    have hget : listGet? s.claims p.2 = some s.claims[p.2] := List.getElem?_eq_getElem hi
    simp [hget, hrow]
  have hrows : (rebuildIndex s).liveLeases.rows = picked.1 := by
    simp [rebuildIndex, LiveSlots.reindex, picked, retiredClaims, retiredNodes]
  have hr' : r ∈ picked.1 := by
    simpa [hrows] using hr
  rcases leasePick_row_source s.claims retiredClaims retiredNodes s.claims.zipIdx.reverse [] [] r hr' with
    h | ⟨p, hp, heq⟩
  · simp at h
  · have hget := hzip p hp
    simp [leaseSlotKey, ← heq, hget]

theorem rebuild_activeNodes_represents (s : RecState) :
    RepresentsSlots (rebuildIndex s).activeNodes (nodeSlotKey s.nodes)
      (rebuildIndex s).activeNodes.rows := by
  have h := reindex_represents (K := NodeId × Kind) (rebuildIndex s).activeNodes.rows
    (nodeSlotKey s.nodes) (rebuild_activeNode_keys_allSome s) (rebuild_activeNode_keys_nodup s)
  have hslots :
      (rebuildIndex s).activeNodes =
        (({ rows := (rebuildIndex s).activeNodes.rows
            live := List.replicate (rebuildIndex s).activeNodes.rows.length true
            pos := [] } : LiveSlots (NodeId × Kind)).reindex (nodeSlotKey s.nodes)) := by
    unfold rebuildIndex
    rfl
  rw [hslots]
  exact h

theorem rebuild_activeEdges_represents (s : RecState) :
    RepresentsSlots (rebuildIndex s).activeEdges (edgeSlotKey s.edges)
      (rebuildIndex s).activeEdges.rows := by
  have h := reindex_represents (K := EdgeId) (rebuildIndex s).activeEdges.rows
    (edgeSlotKey s.edges) (rebuild_activeEdge_keys_allSome s) (rebuild_activeEdge_keys_nodup s)
  have hslots :
      (rebuildIndex s).activeEdges =
        (({ rows := (rebuildIndex s).activeEdges.rows
            live := List.replicate (rebuildIndex s).activeEdges.rows.length true
            pos := [] } : LiveSlots EdgeId).reindex (edgeSlotKey s.edges)) := by
    unfold rebuildIndex
    rfl
  exact hslots ▸ h

theorem rebuild_liveLeases_represents (s : RecState) (hreach : Reachable (toCore s)) :
    RepresentsSlots (rebuildIndex s).liveLeases (leaseSlotKey s.claims)
      (rebuildIndex s).liveLeases.rows := by
  have h := reindex_represents (K := ClaimId) (rebuildIndex s).liveLeases.rows
    (leaseSlotKey s.claims) (rebuild_liveLease_keys_allSome s)
    (rebuild_liveLease_keys_nodup s hreach)
  have hslots :
      (rebuildIndex s).liveLeases =
        (({ rows := (rebuildIndex s).liveLeases.rows
            live := List.replicate (rebuildIndex s).liveLeases.rows.length true
            pos := [] } : LiveSlots ClaimId).reindex (leaseSlotKey s.claims)) := by
    unfold rebuildIndex
    rfl
  exact hslots ▸ h

def coreOffset (len idx : Nat) : Nat :=
  len - 1 - idx

theorem coreOffset_lt (len idx : Nat) (h : idx < len) : coreOffset len idx < len := by
  unfold coreOffset
  omega

def KindsRepresent (idx : GraphIndex) (s : GraphState) : Prop :=
  ∀ k, (mapLookup idx.kinds k).isSome = s.kindExists k ∧
    (mapLookup idx.kinds k).getD false = s.kindRetired k

def ChangesRepresent (idx : GraphIndex) (s : GraphState) : Prop :=
  ∀ eid, (mapLookup idx.changesAt eid).getD [] = s.changesAt eid

def nodeRetiredIn (nodes : List NodeRow) (nid : NodeId) : Bool :=
  nodes.any fun n => n.nodeId == nid && n.kind == kRetired

def nodeExistsIn (nodes : List NodeRow) (nid : NodeId) : Bool :=
  nodes.any fun n => n.nodeId == nid

def nodeActiveIn (nodes : List NodeRow) (nid : NodeId) : Bool :=
  nodeExistsIn nodes nid && !nodeRetiredIn nodes nid

def laterSameNodeKey (nodes : List NodeRow) (r : Nat) : Bool :=
  match listGet? nodes r with
  | none => false
  | some row =>
    (List.range nodes.length).any fun i =>
      decide (r < i) &&
        match listGet? nodes i with
        | some later => later.nodeId == row.nodeId && later.kind == row.kind
        | none => false

def nodeRowActive (nodes : List NodeRow) (r : Nat) : Bool :=
  match listGet? nodes r with
  | none => false
  | some row => !nodeRetiredIn nodes row.nodeId && !laterSameNodeKey nodes r

def activeNodeRows (nodes : List NodeRow) : List Nat :=
  (List.range nodes.length).filter (nodeRowActive nodes)

def edgeRetiredIn (edges : List EdgeRow) (eid : EdgeId) : Bool :=
  edges.any fun e => e.edgeId == eid && e.kind == kRetired

def laterSameEdge (edges : List EdgeRow) (r : Nat) : Bool :=
  match listGet? edges r with
  | none => false
  | some row =>
    (List.range edges.length).any fun i =>
      decide (r < i) &&
        match listGet? edges i with
        | some later => later.edgeId == row.edgeId
        | none => false

def edgeRowActive (nodes : List NodeRow) (edges : List EdgeRow) (r : Nat) : Bool :=
  match listGet? edges r with
  | none => false
  | some row =>
    !edgeRetiredIn edges row.edgeId && !laterSameEdge edges r &&
      nodeActiveIn nodes row.srcNodeId && nodeActiveIn nodes row.dstNodeId

def activeEdgeRows (nodes : List NodeRow) (edges : List EdgeRow) : List Nat :=
  (List.range edges.length).filter (edgeRowActive nodes edges)

def edgeFromRows (nodes : List NodeRow) (edges : List EdgeRow) (nid : NodeId) : List Nat :=
  (activeEdgeRows nodes edges).filter fun off =>
    match listGet? edges off with
    | some row => row.srcNodeId == nid
    | none => false

def edgeToRows (nodes : List NodeRow) (edges : List EdgeRow) (nid : NodeId) : List Nat :=
  (activeEdgeRows nodes edges).filter fun off =>
    match listGet? edges off with
    | some row => row.dstNodeId == nid
    | none => false

def EdgesFromRepresent (idx : GraphIndex) (s : RecState) : Prop :=
  ∀ nid, (mapLookup idx.edgesFrom nid).getD [] = edgeFromRows s.nodes s.edges nid

def EdgesToRepresent (idx : GraphIndex) (s : RecState) : Prop :=
  ∀ nid, (mapLookup idx.edgesTo nid).getD [] = edgeToRows s.nodes s.edges nid

def nodeByIdRows (nodes : List NodeRow) (nid : NodeId) : List Nat :=
  (activeNodeRows nodes).filter fun off =>
    match listGet? nodes off with
    | some row => row.nodeId == nid
    | none => false

def ActiveNodesByIdRepresent (idx : GraphIndex) (s : RecState) : Prop :=
  ∀ nid, (mapLookup idx.activeNodesById nid).getD [] = nodeByIdRows s.nodes nid

def claimRetiredIn (claims : List ClaimRow) (cid : ClaimId) : Bool :=
  claims.any fun c => c.claimId == cid && c.kind == kRetired

def leaseRowLive (claims : List ClaimRow) (nodeRetired : NodeId → Bool) (r : Nat) : Bool :=
  match listGet? claims r with
  | some row => row.kind == kLease && !claimRetiredIn claims row.claimId && !nodeRetired row.nodeId
  | none => false

def liveLeaseRows (claims : List ClaimRow) (nodeRetired : NodeId → Bool) : List Nat :=
  (List.range claims.length).filter (leaseRowLive claims nodeRetired)

def SlotsRepresentIndex (idx : GraphIndex) (s : RecState) : Prop :=
  RepresentsSlots idx.activeNodes (nodeSlotKey s.nodes) (activeNodeRows s.nodes) ∧
    RepresentsSlots idx.activeEdges (edgeSlotKey s.edges) (activeEdgeRows s.nodes s.edges)

def SetsRepresent (idx : GraphIndex) (s : GraphState) : Prop :=
  (∀ nid, listContains idx.nodeExists nid = s.nodeExists nid) ∧
    (∀ nid, listContains idx.retiredNodes nid = s.nodeRetired nid) ∧
      (∀ eid, listContains idx.edgeExists eid = s.edgeExists eid) ∧
        (∀ eid, listContains idx.retiredEdges eid = s.edgeRetired eid) ∧
          (∀ cid, listContains idx.claimExists cid = s.claimExists cid) ∧
            (∀ cid, listContains idx.retiredClaims cid = s.claimRetired cid)

def claimHistoryOffsets (claims : List ClaimRow) (nid : NodeId) : List Nat :=
  claims.zipIdx.filterMap fun p => if p.1.nodeId == nid then some p.2 else none

def claimLeaseRow (claims : List ClaimRow) (idx : GraphIndex) (cid : ClaimId) : Option ClaimRow :=
  match mapLookup idx.claimLease cid with
  | none => none
  | some i => listGet? claims i

def coreLiveLease (g : GraphState) (cid : ClaimId) : Bool :=
  g.claims.any fun c =>
    c.claimId == cid && c.kind == kLease && !g.claimRetired cid && !g.nodeRetired c.nodeId

def LeasesCanonical (idx : GraphIndex) (claims : List ClaimRow) (nr : NodeId → Bool) : Prop :=
  RepresentsSlots idx.liveLeases (leaseSlotKey claims) (liveLeaseRows claims nr) ∧
    (∀ r ∈ idx.liveLeases.rows, r < claims.length)

def leaseNodeRows (claims : List ClaimRow) (nr : NodeId → Bool) (nid : NodeId) : List Nat :=
  (liveLeaseRows claims nr).filter fun r =>
    match listGet? claims r with
    | some row => row.nodeId == nid
    | none => false

def ClaimsRepresent (idx : GraphIndex) (s : RecState) : Prop :=
  (∀ cid, listContains idx.claimExists cid = (toCore s).claimExists cid) ∧
    (∀ cid, listContains idx.retiredClaims cid = (toCore s).claimRetired cid) ∧
      (∀ cid, claimLeaseRow s.claims idx cid = (toCore s).claimLease cid) ∧
        (∀ nid, (mapLookup idx.claimHistory nid).getD [] = claimHistoryOffsets s.claims nid) ∧
          LeasesCanonical idx s.claims (toCore s).nodeRetired ∧
            (∀ cid i, mapLookup idx.claimLease cid = some i → i < s.claims.length) ∧
              (∀ nid, (mapLookup idx.leasesByNode nid).getD [] =
                leaseNodeRows s.claims (toCore s).nodeRetired nid)

def IndexRepresents (s : RecState) : Prop :=
  KindsRepresent s.index (toCore s) ∧
    SlotsRepresentIndex s.index s ∧
      ChangesRepresent s.index (toCore s) ∧
        SetsRepresent s.index (toCore s) ∧
          ClaimsRepresent s.index s ∧
            EdgesFromRepresent s.index s ∧
              EdgesToRepresent s.index s ∧
                ActiveNodesByIdRepresent s.index s

theorem noteEvent_activeNodesById (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).activeNodesById = idx.activeNodesById := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> rfl

theorem sealChanges_activeNodesById (s : RecState) :
    (sealChanges s).activeNodesById = s.index.activeNodesById := by
  unfold sealChanges
  cases s.events.getLast? <;> rfl

theorem activeNodesById_frame (s s' : RecState)
    (hnodes : s'.nodes = s.nodes)
    (hmap : s'.index.activeNodesById = s.index.activeNodesById)
    (h : ActiveNodesByIdRepresent s.index s) :
    ActiveNodesByIdRepresent s'.index s' := by
  intro nid
  simpa [ActiveNodesByIdRepresent, nodeByIdRows, hnodes, hmap] using h nid

theorem noteVocab_activeNodesById (idx : GraphIndex) (row : VocabRow) :
    (noteVocab idx row).activeNodesById = idx.activeNodesById := by
  unfold noteVocab
  cases row.action <;> rfl

theorem dropLiveLease_activeNodesById (idx : GraphIndex) (claims : List ClaimRow)
    (claimId : ClaimId) (nodeId : NodeId) :
    (dropLiveLease idx claims claimId nodeId).activeNodesById = idx.activeNodesById := by
  simp [dropLiveLease]

theorem noteClaim_activeNodesById (idx : GraphIndex) (claims : List ClaimRow) (i : Nat) :
    (noteClaim idx claims i).activeNodesById = idx.activeNodesById := by
  unfold noteClaim
  cases hg : listGet? claims i with
  | none =>
    simp [hg]
  | some row =>
    simp [hg]
    by_cases hr : row.kind = kRetired
    · simp [hr, dropLiveLease]
    · simp [hr]
      split
      · split <;> rfl
      · split <;> rfl

theorem dropActiveEdge_activeNodesById (idx : GraphIndex) (edges : List EdgeRow) (eid : EdgeId) :
    (dropActiveEdge idx edges eid).activeNodesById = idx.activeNodesById := by
  unfold dropActiveEdge
  cases h : idx.activeEdges.offset eid with
  | none =>
    simp [h]
  | some off =>
    cases h2 : listGet? edges off with
    | none =>
      simp [h, h2]
    | some row =>
      simp [h, h2]

theorem bumpActiveEdge_activeNodesById (idx : GraphIndex) (edges : List EdgeRow) (i : Nat) :
    (bumpActiveEdge idx edges i).activeNodesById = idx.activeNodesById := by
  unfold bumpActiveEdge
  cases listGet? edges i <;> rfl

theorem noteEdge_activeNodesById (idx : GraphIndex) (edges : List EdgeRow) (i : Nat) :
    (noteEdge idx edges i).activeNodesById = idx.activeNodesById := by
  unfold noteEdge
  cases hg : listGet? edges i with
  | none =>
    simp [hg]
  | some row =>
    simp [hg]
    by_cases hr : row.kind = kRetired
    · simp [hr, dropActiveEdge_activeNodesById]
    · simp [hr]
      split
      · rfl
      · split
        · split
          · simp [bumpActiveEdge_activeNodesById, dropActiveEdge_activeNodesById]
          · rfl
        · split
          · simp [bumpActiveEdge_activeNodesById, dropActiveEdge_activeNodesById]
          · rfl

theorem setInsert_contains [BEq K] [LawfulBEq K] (acc : List K) (a k : K) :
    listContains (setInsert acc a) k = (listContains acc k || a == k) := by
  unfold setInsert listContains
  by_cases hin : acc.contains a = true
  · have hmem : a ∈ acc := by
      simpa [List.contains_eq_mem] using hin
    simp [hin, hmem]
    intro hk
    subst hk
    exact hmem
  · have hin' : acc.contains a = false := by
      cases hb : acc.contains a <;> simp_all
    have hmem : a ∉ acc := by
      simpa [List.contains_eq_mem] using hin'
    simp [hin', hmem, List.mem_cons]
    by_cases hk : k = a
    · subst hk
      simp
    · have hbeq : (a == k) = false := beq_false_of_ne (Ne.symm hk)
      simp [hk, hbeq]

theorem setFold_contains [BEq K] [LawfulBEq K] {α : Type} (keyOf : α → K)
    (rows : List α) (acc : List K) (k : K) :
    listContains (rows.foldl (fun acc row => setInsert acc (keyOf row)) acc) k =
      (listContains acc k || rows.any fun row => keyOf row == k) := by
  induction rows generalizing acc with
  | nil =>
    simp [listContains]
  | cons row rest ih =>
    simp [List.foldl_cons, List.any_cons]
    rw [ih, setInsert_contains]
    simp [listContains, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]

theorem retiredFold_contains [BEq K] [LawfulBEq K] {α : Type} (keyOf : α → K) (isRet : α → Bool)
    (rows : List α) (acc : List K) (k : K) :
    listContains
        (rows.foldl (fun acc row => if isRet row then setInsert acc (keyOf row) else acc) acc) k =
      (listContains acc k || rows.any fun row => keyOf row == k && isRet row) := by
  induction rows generalizing acc with
  | nil =>
    simp [listContains]
  | cons row rest ih =>
    simp [List.foldl_cons, List.any_cons]
    cases hret : isRet row with
    | false =>
      rw [ih]
      simp [hret, listContains]
    | true =>
      simp [hret]
      rw [ih, setInsert_contains]
      simp [listContains, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]

def rebuildKindsFrom (kinds : List (Kind × Bool)) (vocab : List VocabRow) : List (Kind × Bool) :=
  vocab.foldl
    (fun kinds row =>
      let kinds := if mapLookup kinds row.kind = none then mapInsert kinds row.kind false else kinds
      match row.action with
      | .retire => mapInsert kinds row.kind true
      | .add => kinds)
    kinds

theorem rebuildKinds_eq_from (vocab : List VocabRow) :
    rebuildKinds vocab = rebuildKindsFrom [] vocab :=
  rfl

theorem rebuildKindsFrom_cons (kinds : List (Kind × Bool)) (row : VocabRow) (rest : List VocabRow) :
    rebuildKindsFrom kinds (row :: rest) =
      rebuildKindsFrom
        (match row.action with
          | .retire =>
            mapInsert
              (if mapLookup kinds row.kind = none then mapInsert kinds row.kind false else kinds)
              row.kind true
          | .add =>
            if mapLookup kinds row.kind = none then mapInsert kinds row.kind false else kinds)
        rest :=
  rfl

theorem mapLookup_isSome_insert_self (m : List (Kind × Bool)) (k : Kind) (v : Bool) :
    (mapLookup (mapInsert m k v) k).isSome = true := by
  simp [mapLookup_insert_eq]

theorem rebuildKindsFrom_exists (kinds : List (Kind × Bool)) (vocab : List VocabRow) (k : Kind) :
    (mapLookup (rebuildKindsFrom kinds vocab) k).isSome =
      ((mapLookup kinds k).isSome || vocab.any fun row => row.kind == k) := by
  induction vocab generalizing kinds with
  | nil =>
    simp [rebuildKindsFrom]
  | cons row rest ih =>
    rw [rebuildKindsFrom_cons, ih]
    by_cases hk : row.kind = k
    · subst hk
      cases row.action with
      | add =>
        cases hlook : mapLookup kinds row.kind with
        | none =>
          simp [hlook, mapLookup_insert_eq, List.any_cons]
        | some v =>
          simp [hlook, List.any_cons]
      | retire =>
        cases hlook : mapLookup kinds row.kind with
        | none =>
          simp [hlook, mapLookup_insert_eq, List.any_cons]
        | some v =>
          simp [hlook, mapLookup_insert_eq, List.any_cons]
    · have hne : row.kind ≠ k := hk
      have hbeq : (row.kind == k) = false := beq_false_of_ne hne
      cases row.action with
      | add =>
        cases hlook : mapLookup kinds row.kind with
        | none =>
          simp [hlook, mapLookup_insert_ne _ _ _ _ (Ne.symm hne), hbeq, List.any_cons]
        | some v =>
          simp [hlook, hbeq, List.any_cons]
      | retire =>
        cases hlook : mapLookup kinds row.kind with
        | none =>
          simp [hlook, mapLookup_insert_ne _ _ _ _ (Ne.symm hne),
            mapLookup_insert_ne _ _ _ _ (Ne.symm hne), hbeq, List.any_cons]
        | some v =>
          simp [hlook, mapLookup_insert_ne _ _ _ _ (Ne.symm hne), hbeq, List.any_cons]

theorem rebuildKindsFrom_retired (kinds : List (Kind × Bool)) (vocab : List VocabRow) (k : Kind) :
    (mapLookup (rebuildKindsFrom kinds vocab) k).getD false =
      ((mapLookup kinds k).getD false ||
        vocab.any fun row => row.kind == k && row.action == .retire) := by
  induction vocab generalizing kinds with
  | nil =>
    simp [rebuildKindsFrom]
  | cons row rest ih =>
    rw [rebuildKindsFrom_cons, ih]
    by_cases hk : row.kind = k
    · subst hk
      cases hact : row.action with
      | add =>
        cases hlook : mapLookup kinds row.kind with
        | none =>
          simp [hact, hlook, mapLookup_insert_eq, List.any_cons]
        | some v =>
          simp [hact, hlook, List.any_cons]
          rfl
      | retire =>
        cases hlook : mapLookup kinds row.kind with
        | none =>
          simp [hact, hlook, mapLookup_insert_eq, List.any_cons]
        | some v =>
          simp [hact, hlook, mapLookup_insert_eq, List.any_cons]
    · have hne : row.kind ≠ k := hk
      have hbeq : (row.kind == k) = false := beq_false_of_ne hne
      cases hact : row.action with
      | add =>
        cases hlook : mapLookup kinds row.kind with
        | none =>
          simp [hact, hlook, mapLookup_insert_ne _ _ _ _ (Ne.symm hne), hbeq, List.any_cons]
        | some v =>
          simp [hact, hlook, hbeq, List.any_cons]
      | retire =>
        cases hlook : mapLookup kinds row.kind with
        | none =>
          simp [hact, hlook, mapLookup_insert_ne _ _ _ _ (Ne.symm hne),
            mapLookup_insert_ne _ _ _ _ (Ne.symm hne), hbeq, List.any_cons]
        | some v =>
          simp [hact, hlook, mapLookup_insert_ne _ _ _ _ (Ne.symm hne), hbeq, List.any_cons]

theorem vocabWire_any (vocab : List VocabRow) (f : VocabRow → Bool) :
    (vocabWire vocab).any f = vocab.any f := by
  unfold vocabWire
  cases hfind : vocab.findIdx? (fun row => row.eventId != 1) with
  | none =>
    have hlen : (vocab.findIdx? fun row => row.eventId != 1).getD vocab.length = vocab.length := by
      simp [hfind]
    simp [hlen, List.any_reverse]
  | some i =>
    have hsplit : (vocab.findIdx? fun row => row.eventId != 1).getD vocab.length = i := by
      simp [hfind]
    simp [hfind, List.any_append, List.any_reverse]
    rw [Bool.or_comm, ← List.any_append, List.take_append_drop]

theorem rebuild_kinds_represent (s : RecState) :
    KindsRepresent (rebuildIndex s) (toCore s) := by
  intro k
  have hkinds : (rebuildIndex s).kinds = rebuildKinds s.vocab := by
    unfold rebuildIndex
    rfl
  constructor
  · rw [hkinds, rebuildKinds_eq_from, rebuildKindsFrom_exists]
    simp [toCore, GraphState.kindExists, vocabWire_any, mapLookup]
  · rw [hkinds, rebuildKinds_eq_from, rebuildKindsFrom_retired]
    simp [toCore, GraphState.kindRetired, vocabWire_any, mapLookup]

theorem filterMap_event_eq_filter_map {α : Type} (rows : List α) (eidOf : α → EventId)
    (changeOf : α → Change) (eid : EventId) :
    rows.filterMap (fun row => if eidOf row = eid then some (changeOf row) else none) =
      (rows.filter fun row => eidOf row == eid).map changeOf := by
  induction rows with
  | nil =>
    simp
  | cons row rest ih =>
    by_cases h : eidOf row = eid
    · have hb : (eidOf row == eid) = true := by simp [h]
      simp [List.filterMap_cons, List.filter_cons, h, hb, ih]
    · simp [List.filterMap_cons, List.filter_cons, h, beq_false_of_ne h, ih]

def rebuildChangesFor (s : RecState) (eid : EventId) : List Change :=
  let kindsC :=
    (vocabWire s.vocab).filterMap fun row =>
      if row.eventId = eid then some (Change.vocab row) else none
  let nodesC :=
    s.nodes.reverse.filterMap fun row =>
      if row.eventId = eid then some (Change.node row) else none
  let edgesC :=
    s.edges.reverse.filterMap fun row =>
      if row.eventId = eid then some (Change.edge row) else none
  let claimsC :=
    s.claims.reverse.filterMap fun row =>
      if row.eventId = eid then some (Change.claim row) else none
  (kindsC ++ nodesC ++ edgesC ++ claimsC).reverse

theorem filterMap_reverse {α β : Type} (f : α → Option β) (xs : List α) :
    xs.reverse.filterMap f = (xs.filterMap f).reverse := by
  induction xs with
  | nil =>
    simp
  | cons x rest ih =>
    rw [List.reverse_cons, List.filterMap_append, List.filterMap_cons, ih]
    cases hx : f x with
    | none =>
      simp [hx, List.filterMap_cons]
    | some b =>
      simp [hx, List.filterMap_cons, List.reverse_cons]

theorem rebuildChangesFor_eq_core (s : RecState) (eid : EventId) :
    rebuildChangesFor s eid = (toCore s).changesAt eid := by
  simp [rebuildChangesFor, toCore, GraphState.changesAt, List.reverse_append, filterMap_reverse,
    filterMap_event_eq_filter_map, List.filter_reverse, List.map_reverse]

theorem filterMap_beq_eq_event {α : Type} (rows : List α) (eidOf : α → EventId)
    (changeOf : α → Change) (eid : EventId) :
    rows.filterMap (fun row => if eidOf row == eid then some (changeOf row) else none) =
      rows.filterMap (fun row => if eidOf row = eid then some (changeOf row) else none) := by
  induction rows with
  | nil =>
    simp
  | cons row rest ih =>
    by_cases h : eidOf row = eid
    · simp [h, ih]
    · simp [h, beq_false_of_ne h, ih]

theorem rebuild_changesAt_eq (s : RecState) :
    (rebuildIndex s).changesAt =
      s.events.map fun ev => (ev.eventId, rebuildChangesFor s ev.eventId) := by
  unfold rebuildIndex
  simp [rebuildChangesFor, filterMap_beq_eq_event]

theorem monotonic_later_id_lt (head : EventRow) (rest : List EventRow)
    (h : MonotonicClock (head :: rest)) :
    ∀ x ∈ rest, x.eventId < head.eventId := by
  intro x hx
  induction rest generalizing head x with
  | nil =>
    simp at hx
  | cons e1 rest' ih =>
    have hclock : e1.eventId < head.eventId ∧ e1.recordedAt ≤ head.recordedAt ∧
        MonotonicClock (e1 :: rest') := h
    have hx' : x = e1 ∨ x ∈ rest' := by
      simpa using hx
    cases hx' with
    | inl heq =>
      subst heq
      exact hclock.1
    | inr hin =>
      exact Nat.lt_trans (ih e1 hclock.2.2 x hin) hclock.1

theorem monotonic_eventIds_nodup (events : List EventRow) (h : MonotonicClock events) :
    (events.map (·.eventId)).Nodup := by
  induction events with
  | nil =>
    simp
  | cons e rest ih =>
    cases rest with
    | nil =>
      simp
    | cons e1 rest' =>
      have hclock : e1.eventId < e.eventId ∧ e1.recordedAt ≤ e.recordedAt ∧
          MonotonicClock (e1 :: rest') := h
      have htail := ih hclock.2.2
      have hlt : ∀ x ∈ e1 :: rest', x.eventId < e.eventId :=
        monotonic_later_id_lt e (e1 :: rest') h
      refine List.nodup_cons.mpr ⟨?_, htail⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨x, hx, heq⟩
      exact Nat.ne_of_lt (hlt x hx) heq

theorem rec_eventIds_nodup (s : RecState) (h : Reachable (toCore s)) :
    (s.events.map (·.eventId)).Nodup := by
  have hclock := (reachable_wellFormed (toCore s) h).monotonicClock
  have hcore := monotonic_eventIds_nodup (toCore s).events hclock
  simpa [toCore, List.map_reverse] using nodup_reverse _ hcore

theorem mapLookup_event_changes (events : List EventRow) (f : EventId → List Change)
    (eid : EventId) (hnd : (events.map (·.eventId)).Nodup)
    (hev : ∃ ev ∈ events, ev.eventId = eid) :
    mapLookup (events.map fun ev => (ev.eventId, f ev.eventId)) eid = some (f eid) := by
  induction events with
  | nil =>
    rcases hev with ⟨_, hmem, _⟩
    simp at hmem
  | cons ev rest ih =>
    by_cases h : ev.eventId = eid
    · simp [List.map_cons, mapLookup, h]
    · have hbeq : (ev.eventId == eid) = false := beq_false_of_ne h
      have hrest : ∃ ev' ∈ rest, ev'.eventId = eid := by
        rcases hev with ⟨e, hmem, hid⟩
        have hmem' : e = ev ∨ e ∈ rest := by
          simpa using hmem
        cases hmem' with
        | inl heq =>
          subst heq
          exact (h hid).elim
        | inr hin =>
          exact ⟨e, hin, hid⟩
      have hnd' : (rest.map (·.eventId)).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
      simp [List.map_cons, mapLookup, hbeq]
      exact ih hnd' hrest

def changeEventId : Change → EventId
  | .vocab r => r.eventId
  | .node r => r.eventId
  | .edge r => r.eventId
  | .claim r => r.eventId

theorem mem_changesAt_hasChange (s : GraphState) (eid : EventId) (c : Change)
    (hc : c ∈ s.changesAt eid) : s.hasChange c ∧ changeEventId c = eid := by
  have hmem : c ∈
      ((s.vocab.filter fun r => r.eventId == eid).map Change.vocab
        ++ (s.nodes.filter fun r => r.eventId == eid).map Change.node
        ++ (s.edges.filter fun r => r.eventId == eid).map Change.edge
        ++ (s.claims.filter fun r => r.eventId == eid).map Change.claim) :=
    List.mem_reverse.mp (by simpa [GraphState.changesAt] using hc)
  have happ : c ∈ (s.vocab.filter fun r => r.eventId == eid).map Change.vocab ∨
      c ∈ (s.nodes.filter fun r => r.eventId == eid).map Change.node ∨
      c ∈ (s.edges.filter fun r => r.eventId == eid).map Change.edge ∨
      c ∈ (s.claims.filter fun r => r.eventId == eid).map Change.claim := by
    simpa [List.mem_append] using hmem
  rcases happ with h | h | h | h
  · rcases List.mem_map.mp h with ⟨r, hr, rfl⟩
    exact ⟨(List.mem_filter.mp hr).1, by simpa [changeEventId] using (List.mem_filter.mp hr).2⟩
  · rcases List.mem_map.mp h with ⟨r, hr, rfl⟩
    exact ⟨(List.mem_filter.mp hr).1, by simpa [changeEventId] using (List.mem_filter.mp hr).2⟩
  · rcases List.mem_map.mp h with ⟨r, hr, rfl⟩
    exact ⟨(List.mem_filter.mp hr).1, by simpa [changeEventId] using (List.mem_filter.mp hr).2⟩
  · rcases List.mem_map.mp h with ⟨r, hr, rfl⟩
    exact ⟨(List.mem_filter.mp hr).1, by simpa [changeEventId] using (List.mem_filter.mp hr).2⟩

theorem mapLookup_event_changes_none (events : List EventRow) (f : EventId → List Change)
    (eid : EventId) (h : ¬ ∃ ev ∈ events, ev.eventId = eid) :
    mapLookup (events.map fun ev => (ev.eventId, f ev.eventId)) eid = none := by
  induction events with
  | nil =>
    simp [mapLookup]
  | cons ev rest ih =>
    have hne : ev.eventId ≠ eid := by
      intro heq
      exact h ⟨ev, by simp, heq⟩
    have hrest : ¬ ∃ ev' ∈ rest, ev'.eventId = eid := by
      intro hex
      rcases hex with ⟨e, hmem, hid⟩
      exact h ⟨e, List.mem_cons_of_mem ev hmem, hid⟩
    simp [List.map_cons, mapLookup, beq_false_of_ne hne]
    exact ih hrest

theorem rebuild_changes_represent (s : RecState) (h : Reachable (toCore s)) :
    ChangesRepresent (rebuildIndex s) (toCore s) := by
  intro eid
  have hnd := rec_eventIds_nodup s h
  rw [rebuild_changesAt_eq]
  by_cases hev : ∃ ev ∈ s.events, ev.eventId = eid
  · have hlook := mapLookup_event_changes s.events (rebuildChangesFor s) eid hnd hev
    have hfun : (fun ev : EventRow => (ev.eventId, rebuildChangesFor s ev.eventId)) =
        fun ev => (ev.eventId, (toCore s).changesAt ev.eventId) := by
      funext ev
      simp [rebuildChangesFor_eq_core]
    rw [hlook]
    simp [rebuildChangesFor_eq_core]
  · have hnone := mapLookup_event_changes_none s.events (rebuildChangesFor s) eid hev
    have hrows : (toCore s).changesAt eid = [] := by
      cases hc : (toCore s).changesAt eid with
      | nil =>
        rfl
      | cons c cs =>
        have hmem : c ∈ (toCore s).changesAt eid := by simp [hc]
        rcases mem_changesAt_hasChange (toCore s) eid c hmem with ⟨hhas, hid⟩
        rcases (reachable_eventsMatchRows (toCore s) h).rowsHaveEvents c hhas with ⟨e, he, heid⟩
        have hev' : ∃ ev ∈ s.events, ev.eventId = eid := by
          refine ⟨e, ?_, heid.trans hid⟩
          simpa [toCore, List.mem_reverse] using he
        exact (hev hev').elim
    simp [hnone, hrows]

theorem any_reverse_eq {α : Type} (xs : List α) (f : α → Bool) :
    xs.reverse.any f = xs.any f :=
  List.any_reverse

theorem rebuild_sets_represent (s : RecState) :
    SetsRepresent (rebuildIndex s) (toCore s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro nid
    have hfold := setFold_contains (fun row : NodeRow => row.nodeId) s.nodes [] nid
    simp [rebuildIndex, toCore, GraphState.nodeExists, listContains] at hfold ⊢
    exact hfold
  · intro nid
    have hfold := retiredFold_contains (fun row : NodeRow => row.nodeId)
      (fun row => row.kind == kRetired) s.nodes [] nid
    simp [rebuildIndex, toCore, GraphState.nodeRetired, listContains] at hfold ⊢
    exact hfold
  · intro eid
    have hfold := setFold_contains (fun row : EdgeRow => row.edgeId) s.edges [] eid
    simp [rebuildIndex, toCore, GraphState.edgeExists, listContains] at hfold ⊢
    exact hfold
  · intro eid
    have hfold := retiredFold_contains (fun row : EdgeRow => row.edgeId)
      (fun row => row.kind == kRetired) s.edges [] eid
    simp [rebuildIndex, toCore, GraphState.edgeRetired, listContains] at hfold ⊢
    exact hfold
  · intro cid
    have hfold := setFold_contains (fun row : ClaimRow => row.claimId) s.claims [] cid
    simp [rebuildIndex, toCore, GraphState.claimExists, listContains] at hfold ⊢
    exact hfold
  · intro cid
    have hfold := retiredFold_contains (fun row : ClaimRow => row.claimId)
      (fun row => row.kind == kRetired) s.claims [] cid
    simp [rebuildIndex, toCore, GraphState.claimRetired, listContains] at hfold ⊢
    exact hfold

theorem pushListMap_lookup_self [BEq K] [LawfulBEq K] (m : List (K × List Nat)) (k : K) (v : Nat) :
    mapLookup (pushListMap m k v) k = some ((mapLookup m k).getD [] ++ [v]) := by
  unfold pushListMap
  cases h : mapLookup m k with
  | none =>
    simp [h, mapLookup_insert_eq]
  | some xs =>
    simp [h, mapLookup_insert_eq]

theorem pushListMap_lookup_ne [BEq K] [LawfulBEq K] (m : List (K × List Nat)) (k k' : K) (v : Nat)
    (h : k' ≠ k) :
    mapLookup (pushListMap m k v) k' = mapLookup m k' := by
  unfold pushListMap
  cases hl : mapLookup m k with
  | none =>
    simp [hl, mapLookup_insert_ne _ _ _ _ h]
  | some xs =>
    simp [hl, mapLookup_insert_ne _ _ _ _ h]

theorem takeWhileEvent_all {α : Type} (eidOf : α → EventId) (e : EventId) (xs : List α)
    (h : ∀ x ∈ xs, eidOf x = e) :
    takeWhileEvent e eidOf xs = xs := by
  induction xs with
  | nil =>
    simp [takeWhileEvent]
  | cons x rest ih =>
    have hx : eidOf x = e := h x (by simp)
    have hbeq : (eidOf x == e) = true := by simp [hx]
    simp [takeWhileEvent, hbeq]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem takeWhileEvent_none {α : Type} (eidOf : α → EventId) (e : EventId) (xs : List α)
    (h : ∀ x ∈ xs, eidOf x ≠ e) :
    takeWhileEvent e eidOf xs = [] := by
  induction xs with
  | nil =>
    simp [takeWhileEvent]
  | cons x rest ih =>
    have hx : eidOf x ≠ e := h x (by simp)
    have hbeq : (eidOf x == e) = false := beq_false_of_ne hx
    simp [takeWhileEvent, hbeq]

theorem takeWhileEvent_append_all {α : Type} (eidOf : α → EventId) (e : EventId)
    (pref rest : List α) (h : ∀ x ∈ pref, eidOf x = e) :
    takeWhileEvent e eidOf (pref ++ rest) =
      pref ++ takeWhileEvent e eidOf rest := by
  induction pref with
  | nil =>
    simp
  | cons x xs ih =>
    have hx : eidOf x = e := h x (by simp)
    have hbeq : (eidOf x == e) = true := by simp [hx]
    simp [takeWhileEvent, hbeq]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem takeWhileEvent_append_new {α : Type} (eidOf : α → EventId) (e : EventId)
    (old new : List α)
    (hold : ∀ x ∈ old, eidOf x ≠ e)
    (hnew : ∀ x ∈ new, eidOf x = e) :
    takeWhileEvent e eidOf (old ++ new).reverse = new.reverse := by
  have hrevNew : ∀ x ∈ new.reverse, eidOf x = e := by
    intro x hx
    exact hnew x (List.mem_reverse.mp hx)
  have hrevOld : ∀ x ∈ old.reverse, eidOf x ≠ e := by
    intro x hx
    exact hold x (List.mem_reverse.mp hx)
  rw [List.reverse_append, takeWhileEvent_append_all eidOf e new.reverse old.reverse hrevNew,
    takeWhileEvent_none eidOf e old.reverse hrevOld]
  simp

theorem filter_append_new {α : Type} (eidOf : α → EventId) (e : EventId)
    (old new : List α)
    (hold : ∀ x ∈ old, eidOf x ≠ e)
    (hnew : ∀ x ∈ new, eidOf x = e) :
    (old ++ new).filter (fun x => eidOf x == e) = new := by
  have holdF : ∀ xs : List α, (∀ x ∈ xs, eidOf x ≠ e) → xs.filter (fun x => eidOf x == e) = [] := by
    intro xs hxs
    induction xs with
    | nil =>
      simp
    | cons x rest ih =>
      have hx : eidOf x ≠ e := hxs x (by simp)
      rw [List.filter_cons, beq_false_of_ne hx]
      exact ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))
  have hnewF : ∀ xs : List α, (∀ x ∈ xs, eidOf x = e) → xs.filter (fun x => eidOf x == e) = xs := by
    intro xs hxs
    induction xs with
    | nil =>
      simp
    | cons x rest ih =>
      have hx : eidOf x = e := hxs x (by simp)
      have hbeq : (eidOf x == e) = true := by simp [hx]
      rw [List.filter_cons, hbeq]
      simp [ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))]
  rw [List.filter_append, holdF old hold, hnewF new hnew]
  simp

theorem range_filter_pairwise (n : Nat) (p : Nat → Bool) :
    ((List.range n).filter p).Pairwise (· < ·) :=
  List.Pairwise.filter p List.pairwise_lt_range

theorem mem_range_filter (n r : Nat) (p : Nat → Bool) :
    r ∈ (List.range n).filter p ↔ r < n ∧ p r = true := by
  simp [List.mem_filter, List.mem_range]

theorem eq_of_pairwise_lt_mem (xs ys : List Nat)
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (hm : ∀ r, r ∈ xs ↔ r ∈ ys) : xs = ys := by
  apply List.Perm.eq_of_pairwise (le := (· < ·))
  · intro a b _ _ hab hba
    exact (Nat.lt_asymm hab hba).elim
  · exact hx
  · exact hy
  · exact (List.perm_ext_iff_of_nodup (hx.imp Nat.ne_of_lt) (hy.imp Nat.ne_of_lt)).2 hm

theorem nodeRetiredIn_toCore (s : RecState) (nid : NodeId) :
    (toCore s).nodeRetired nid = nodeRetiredIn s.nodes nid := by
  simp [toCore, GraphState.nodeRetired, nodeRetiredIn, List.any_reverse]

theorem rebuild_retiredNodes_contains (s : RecState) (nid : NodeId) :
    listContains
        (s.nodes.foldl
          (fun acc row => if row.kind == kRetired then setInsert acc row.nodeId else acc) [])
        nid =
      nodeRetiredIn s.nodes nid := by
  have hfold := retiredFold_contains (fun row : NodeRow => row.nodeId)
    (fun row => row.kind == kRetired) s.nodes [] nid
  simpa [nodeRetiredIn, listContains] using hfold

theorem laterSameNodeKey_iff (nodes : List NodeRow) (r : Nat) (row : NodeRow)
    (hg : listGet? nodes r = some row) :
    laterSameNodeKey nodes r = true ↔
      ∃ i, r < i ∧ i < nodes.length ∧
        ∃ later, listGet? nodes i = some later ∧ later.nodeId = row.nodeId ∧ later.kind = row.kind := by
  unfold laterSameNodeKey
  simp [hg, List.any_eq_true, List.mem_range]
  constructor
  · intro ⟨i, hi, hlt, hlat⟩
    cases hl : listGet? nodes i with
    | none =>
      simp [hl] at hlat
    | some later =>
      simp [hl] at hlat
      exact ⟨i, hlt, hi, later, hl, hlat.1, hlat.2⟩
  · intro ⟨i, hlt, hi, later, hl, hid, hk⟩
    refine ⟨i, hi, hlt, ?_⟩
    simp [hl, hid, hk]

theorem zipIdx_pairwise_from (nodes : List NodeRow) (i : Nat) :
    (nodes.zipIdx i).Pairwise (fun a b => a.2 < b.2) := by
  induction nodes generalizing i with
  | nil =>
    simp
  | cons row rest ih =>
    rw [List.zipIdx_cons, List.pairwise_cons]
    constructor
    · intro p hp
      have h := List.mem_zipIdx hp
      exact Nat.lt_of_succ_le h.1
    · exact ih (i + 1)

theorem zipIdx_reverse_pairwise (nodes : List NodeRow) :
    nodes.zipIdx.reverse.Pairwise (fun a b => b.2 < a.2) := by
  simpa [List.pairwise_reverse] using zipIdx_pairwise_from nodes 0

theorem nodePick_rows_pairwise (nodes : List NodeRow) (retired : List NodeId)
    (xs : List (NodeRow × Nat))
    (seen : List (NodeId × Kind)) (rows : List Nat) (byId : List (NodeId × List Nat))
    (hxs : xs.Pairwise (fun a b => b.2 < a.2))
    (hrows : rows.Pairwise (· < ·))
    (hsep : ∀ r ∈ rows, ∀ p ∈ xs, p.2 < r) :
    (nodePickFold nodes retired xs (seen, rows, byId)).2.1.Pairwise (· < ·) := by
  induction xs generalizing seen rows byId with
  | nil =>
    simpa [nodePickFold] using hrows
  | cons p rest ih =>
    have hrest : rest.Pairwise (fun a b => b.2 < a.2) := (List.pairwise_cons.mp hxs).2
    have hp : ∀ q ∈ rest, q.2 < p.2 := (List.pairwise_cons.mp hxs).1
    have hfold :
        nodePickFold nodes retired (p :: rest) (seen, rows, byId) =
          nodePickFold nodes retired rest (nodePickStep nodes retired (seen, rows, byId) p) :=
      rfl
    rw [hfold]
    by_cases hret : listContains retired p.1.nodeId = true
    · have hstep : nodePickStep nodes retired (seen, rows, byId) p = (seen, rows, byId) := by
        simp [nodePickStep, hret]
      rw [hstep]
      exact ih seen rows byId hrest hrows (fun r hr q hq => hsep r hr q (List.mem_cons_of_mem p hq))
    · have hret' : listContains retired p.1.nodeId = false := by
        cases hb : listContains retired p.1.nodeId <;> simp_all
      by_cases hseen : seen.contains (p.1.nodeId, p.1.kind) = true
      · have hmem : (p.1.nodeId, p.1.kind) ∈ seen := by
          simpa [List.contains_eq_mem] using hseen
        have hstep : nodePickStep nodes retired (seen, rows, byId) p = (seen, rows, byId) := by
          simp [nodePickStep, hret', hmem]
        rw [hstep]
        exact ih seen rows byId hrest hrows (fun r hr q hq => hsep r hr q (List.mem_cons_of_mem p hq))
      · have hseen' : seen.contains (p.1.nodeId, p.1.kind) = false := by
          cases hb : seen.contains (p.1.nodeId, p.1.kind) <;> simp_all
        have hnot : (p.1.nodeId, p.1.kind) ∉ seen := by
          simpa [List.contains_eq_mem] using hseen'
        have hstep :
            nodePickStep nodes retired (seen, rows, byId) p =
              ((p.1.nodeId, p.1.kind) :: seen, p.2 :: rows,
                pushListMap byId p.1.nodeId p.2) := by
          simp [nodePickStep, hret', hnot]
        rw [hstep]
        have hrows' : (p.2 :: rows).Pairwise (· < ·) := by
          rw [List.pairwise_cons]
          exact ⟨fun r hr => hsep r hr p (by simp), hrows⟩
        have hsep' : ∀ r ∈ p.2 :: rows, ∀ q ∈ rest, q.2 < r := by
          intro r hr q hq
          cases hr with
          | head =>
            exact hp q hq
          | tail _ hr' =>
            exact hsep r hr' q (List.mem_cons_of_mem p hq)
        exact ih _ _ _ hrest hrows' hsep'

theorem nodePick_mem_iff (nodes : List NodeRow) (retired : List NodeId)
    (hret : ∀ nid, listContains retired nid = nodeRetiredIn nodes nid)
    (xs : List (NodeRow × Nat))
    (seen : List (NodeId × Kind)) (rows : List Nat) (byId : List (NodeId × List Nat))
    (hzip : ∀ p ∈ xs, p.2 < nodes.length ∧ listGet? nodes p.2 = some p.1)
    (hxs : xs.Pairwise (fun a b => b.2 < a.2))
    (hseen : ∀ key, key ∈ seen ↔
      ∃ q ∈ rows, nodeSlotKey nodes q = some key)
    (r : Nat) :
    r ∈ (nodePickFold nodes retired xs (seen, rows, byId)).2.1 ↔
      r ∈ rows ∨
        ∃ p ∈ xs, p.2 = r ∧ nodeRetiredIn nodes p.1.nodeId = false ∧
          (p.1.nodeId, p.1.kind) ∉ seen ∧
            ∀ q ∈ xs, p.2 < q.2 → (q.1.nodeId, q.1.kind) ≠ (p.1.nodeId, p.1.kind) := by
  induction xs generalizing seen rows byId with
  | nil =>
    simp [nodePickFold]
  | cons p rest ih =>
    have hrestZip : ∀ q ∈ rest, q.2 < nodes.length ∧ listGet? nodes q.2 = some q.1 :=
      fun q hq => hzip q (List.mem_cons_of_mem p hq)
    have hrestPw : rest.Pairwise (fun a b => b.2 < a.2) := (List.pairwise_cons.mp hxs).2
    have hpgt : ∀ q ∈ rest, q.2 < p.2 := (List.pairwise_cons.mp hxs).1
    have hfold :
        nodePickFold nodes retired (p :: rest) (seen, rows, byId) =
          nodePickFold nodes retired rest (nodePickStep nodes retired (seen, rows, byId) p) :=
      rfl
    rw [hfold]
    by_cases hnr : listContains retired p.1.nodeId = true
    · have hstep : nodePickStep nodes retired (seen, rows, byId) p = (seen, rows, byId) := by
        simp [nodePickStep, hnr]
      rw [hstep, ih seen rows byId hrestZip hrestPw hseen]
      constructor
      · intro h
        rcases h with h | ⟨q, hq, heq, hnq, hns, hlat⟩
        · exact Or.inl h
        · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, heq, hnq, hns, fun q' hq' hlt =>
            Or.elim (show q' = p ∨ q' ∈ rest from by simpa using hq')
              (fun heq' hkey => by
                have hnid : q.1.nodeId = p.1.nodeId := by
                  simpa [heq'] using (congrArg Prod.fst hkey).symm
                have : nodeRetiredIn nodes q.1.nodeId = true := by
                  simpa [hnid, hret] using hnr
                simp [this] at hnq)
              (fun hr => hlat q' hr hlt)⟩
      · intro h
        rcases h with h | ⟨q, hq, heq, hnq, hns, hlat⟩
        · exact Or.inl h
        · have hq' : q = p ∨ q ∈ rest := by simpa using hq
          cases hq' with
          | inl heqp =>
            subst heqp
            have : nodeRetiredIn nodes q.1.nodeId = true := by
              simpa [hret] using hnr
            simp [this] at hnq
          | inr hrest =>
            exact Or.inr ⟨q, hrest, heq, hnq, hns, fun q' hq'' hlt =>
              hlat q' (List.mem_cons_of_mem p hq'') hlt⟩
    · have hnr' : nodeRetiredIn nodes p.1.nodeId = false := by
        have : listContains retired p.1.nodeId = false := by
          cases hb : listContains retired p.1.nodeId <;> simp_all
        simpa [hret] using this
      by_cases hseenP : (p.1.nodeId, p.1.kind) ∈ seen
      · have hstep : nodePickStep nodes retired (seen, rows, byId) p = (seen, rows, byId) := by
          have hretF : listContains retired p.1.nodeId = false := by
            cases hb : listContains retired p.1.nodeId <;> simp_all
          simp [nodePickStep, hretF, hseenP]
        rw [hstep, ih seen rows byId hrestZip hrestPw hseen]
        constructor
        · intro h
          rcases h with h | ⟨q, hq, heq, hnq, hns, hlat⟩
          · exact Or.inl h
          · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, heq, hnq, hns, fun q' hq' hlt =>
              Or.elim (show q' = p ∨ q' ∈ rest from by simpa using hq')
                (fun heq' hkey =>
                  hns (by
                    have : (q.1.nodeId, q.1.kind) = (p.1.nodeId, p.1.kind) := by
                      simpa [heq'] using hkey.symm
                    simpa [this] using hseenP))
                (fun hr => hlat q' hr hlt)⟩
        · intro h
          rcases h with h | ⟨q, hq, heq, hnq, hns, hlat⟩
          · exact Or.inl h
          · have hq' : q = p ∨ q ∈ rest := by simpa using hq
            cases hq' with
            | inl heqp =>
              subst heqp
              exact (hns hseenP).elim
            | inr hrest =>
              exact Or.inr ⟨q, hrest, heq, hnq, hns, fun q' hq'' hlt =>
                hlat q' (List.mem_cons_of_mem p hq'') hlt⟩
      · have hstep :
            nodePickStep nodes retired (seen, rows, byId) p =
              ((p.1.nodeId, p.1.kind) :: seen, p.2 :: rows, pushListMap byId p.1.nodeId p.2) := by
          have hretF : listContains retired p.1.nodeId = false := by
            cases hb : listContains retired p.1.nodeId <;> simp_all
          simp [nodePickStep, hretF, hseenP]
        rw [hstep]
        have hseen' : ∀ key, key ∈ (p.1.nodeId, p.1.kind) :: seen ↔
            ∃ q ∈ p.2 :: rows, nodeSlotKey nodes q = some key := by
          intro key
          constructor
          · intro hk
            cases hk with
            | head =>
              refine ⟨p.2, by simp, ?_⟩
              have hpz := hzip p (by simp)
              simp [nodeSlotKey, hpz.2]
            | tail _ hk' =>
              rcases (hseen key).mp hk' with ⟨q, hq, hkey⟩
              exact ⟨q, List.mem_cons_of_mem _ hq, hkey⟩
          · intro ⟨q, hq, hkey⟩
            cases hq with
            | head =>
              have hpz := hzip p (by simp)
              have : key = (p.1.nodeId, p.1.kind) := by
                have := hkey
                simp [nodeSlotKey, hpz.2] at this
                exact this.symm
              simp [this]
            | tail _ hq' =>
              exact List.mem_cons_of_mem _ ((hseen key).mpr ⟨q, hq', hkey⟩)
        rw [ih _ _ _ hrestZip hrestPw hseen']
        constructor
        · intro h
          rcases h with h | ⟨q, hq, heq, hnq, hns, hlat⟩
          · cases h with
            | head =>
              refine Or.inr ⟨p, by simp, rfl, hnr', hseenP, ?_⟩
              intro q hq hlt
              have hqrest : q ∈ rest := by
                have : q = p ∨ q ∈ rest := by simpa using hq
                cases this with
                | inl heq =>
                  subst heq
                  exact (Nat.lt_irrefl _ hlt).elim
                | inr hr =>
                  exact hr
              have := hpgt q hqrest
              exact (Nat.lt_asymm hlt this).elim
            | tail _ hr =>
              exact Or.inl hr
          · refine Or.inr ⟨q, List.mem_cons_of_mem p hq, heq, hnq, ?_, ?_⟩
            · intro hmem
              exact hns (List.mem_cons_of_mem (p.1.nodeId, p.1.kind) hmem)
            · intro q' hq' hlt
              have hq'' : q' = p ∨ q' ∈ rest := by simpa using hq'
              cases hq'' with
              | inl heqp =>
                subst heqp
                intro heqk
                have hmem : (q.1.nodeId, q.1.kind) ∈ (q.1.nodeId, q.1.kind) :: seen := by
                  simp
                exact hns (by
                  have : (q.1.nodeId, q.1.kind) = (q'.1.nodeId, q'.1.kind) := heqk.symm
                  simp [this])
              | inr hrest =>
                exact hlat q' hrest hlt
        · intro h
          rcases h with h | ⟨q, hq, heq, hnq, hns, hlat⟩
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · have hq' : q = p ∨ q ∈ rest := by simpa using hq
            cases hq' with
            | inl heqp =>
              have hr : r ∈ q.2 :: rows := by
                simp [heq]
              simpa [heqp] using Or.inl hr
            | inr hrest =>
              refine Or.inr ⟨q, hrest, heq, hnq, ?_, ?_⟩
              · intro hmem
                rcases List.mem_cons.mp hmem with hkey | hs
                · exact (hlat p (by simp) (hpgt q hrest) hkey.symm).elim
                · exact hns hs
              · intro q' hq'' hlt
                exact hlat q' (List.mem_cons_of_mem p hq'') hlt

theorem nodeRowActive_iff (nodes : List NodeRow) (r : Nat) (row : NodeRow)
    (hg : listGet? nodes r = some row) :
    nodeRowActive nodes r = true ↔
      nodeRetiredIn nodes row.nodeId = false ∧ laterSameNodeKey nodes r = false := by
  simp [nodeRowActive, hg]

theorem rebuild_activeNode_rows_canonical (s : RecState) :
    (rebuildIndex s).activeNodes.rows = activeNodeRows s.nodes := by
  let retired :=
    s.nodes.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.nodeId else acc) []
  have hrows : (rebuildIndex s).activeNodes.rows =
      (nodePickFold s.nodes retired s.nodes.zipIdx.reverse ([], [], [])).2.1 := by
    simp [rebuildIndex, LiveSlots.reindex, nodePickFold, nodePickStep, retired]
  have hret : ∀ nid, listContains retired nid = nodeRetiredIn s.nodes nid :=
    rebuild_retiredNodes_contains s
  have hzip : ∀ p ∈ s.nodes.zipIdx.reverse,
      p.2 < s.nodes.length ∧ listGet? s.nodes p.2 = some p.1 := by
    intro p hp
    have hp' : p ∈ s.nodes.zipIdx := (List.reverse_perm s.nodes.zipIdx).mem_iff.mp hp
    have h := List.mem_zipIdx hp'
    have hi : p.2 < s.nodes.length := by simpa using h.2.1
    have hrow : s.nodes[p.2] = p.1 := by simpa using h.2.2.symm
    have hget : listGet? s.nodes p.2 = some s.nodes[p.2] := List.getElem?_eq_getElem hi
    exact ⟨hi, by simp [hget, hrow]⟩
  have hpw := nodePick_rows_pairwise s.nodes retired s.nodes.zipIdx.reverse [] [] []
    (zipIdx_reverse_pairwise s.nodes) (by simp) (by intro r hr; simp at hr)
  have hcan := range_filter_pairwise s.nodes.length (nodeRowActive s.nodes)
  apply eq_of_pairwise_lt_mem _ _ hpw hcan
  intro r
  constructor
  · intro hr
    have hr' : r ∈ (nodePickFold s.nodes retired s.nodes.zipIdx.reverse ([], [], [])).2.1 := by
      simpa [hrows] using hr
    have hmem := (nodePick_mem_iff s.nodes retired hret s.nodes.zipIdx.reverse [] [] []
      hzip (zipIdx_reverse_pairwise s.nodes) (by intro key; simp) r).mp hr'
    rcases hmem with h | ⟨p, hp, heq, hnq, _, hlat⟩
    · simp at h
    · have hpz := hzip p hp
      have hg : listGet? s.nodes r = some p.1 := by simpa [heq] using hpz.2
      have hlt : r < s.nodes.length := by simpa [heq] using hpz.1
      refine (mem_range_filter s.nodes.length r (nodeRowActive s.nodes)).mpr ⟨hlt, ?_⟩
      have hlater : laterSameNodeKey s.nodes r = false := by
        cases hb : laterSameNodeKey s.nodes r
        · rfl
        · rcases (laterSameNodeKey_iff s.nodes r p.1 hg).mp hb with
            ⟨i, hri, hi, later, hl, hid, hk⟩
          have hpair : (later, i) ∈ s.nodes.zipIdx.reverse := by
            have hzi : i < s.nodes.zipIdx.length := by simpa using hi
            have hmemi : s.nodes.zipIdx[i] ∈ s.nodes.zipIdx := List.getElem_mem hzi
            have hgeti : listGet? s.nodes i = some s.nodes[i] := List.getElem?_eq_getElem hi
            have hlater : later = s.nodes[i] := by
              simp [hl] at hgeti
              exact hgeti
            have : (later, i) ∈ s.nodes.zipIdx := by
              simpa [List.getElem_zipIdx, hlater] using hmemi
            exact (List.reverse_perm s.nodes.zipIdx).mem_iff.mpr this
          have hne := hlat (later, i) hpair (by simpa [heq] using hri)
          exact (hne (by simp [hid, hk])).elim
      simp [nodeRowActive, hg, hnq, hlater]
  · intro hr
    have hrf := (mem_range_filter s.nodes.length r (nodeRowActive s.nodes)).mp (by
      simpa [activeNodeRows] using hr)
    have hg : listGet? s.nodes r = some s.nodes[r] := List.getElem?_eq_getElem hrf.1
    have hact := (nodeRowActive_iff s.nodes r s.nodes[r] hg).mp hrf.2
    have hp : (s.nodes[r], r) ∈ s.nodes.zipIdx.reverse := by
      have hzi : r < s.nodes.zipIdx.length := by simpa using hrf.1
      have hmemi : s.nodes.zipIdx[r] ∈ s.nodes.zipIdx := List.getElem_mem hzi
      have : (s.nodes[r], r) ∈ s.nodes.zipIdx := by
        simpa [List.getElem_zipIdx] using hmemi
      exact (List.reverse_perm s.nodes.zipIdx).mem_iff.mpr this
    have hmem : r ∈ (nodePickFold s.nodes retired s.nodes.zipIdx.reverse ([], [], [])).2.1 := by
      refine (nodePick_mem_iff s.nodes retired hret s.nodes.zipIdx.reverse [] [] []
        hzip (zipIdx_reverse_pairwise s.nodes) (by intro key; simp) r).mpr ?_
      refine Or.inr ⟨(s.nodes[r], r), hp, rfl, hact.1, by simp, ?_⟩
      intro q hq hlt hkey
      have hqz := hzip q hq
      have hsame : laterSameNodeKey s.nodes r = true := by
        refine (laterSameNodeKey_iff s.nodes r s.nodes[r] hg).mpr ?_
        refine ⟨q.2, hlt, hqz.1, q.1, hqz.2, ?_, ?_⟩
        · exact congrArg Prod.fst hkey
        · exact congrArg Prod.snd hkey
      simp [hact.2] at hsame
    simpa [hrows] using hmem

theorem zipIdx_reverse_pairwise_edges (edges : List EdgeRow) :
    edges.zipIdx.reverse.Pairwise (fun a b => b.2 < a.2) := by
  have h : ∀ (xs : List EdgeRow) (i : Nat), (xs.zipIdx i).Pairwise (fun a b => a.2 < b.2) := by
    intro xs
    induction xs with
    | nil =>
      intro i
      simp
    | cons row rest ih =>
      intro i
      rw [List.zipIdx_cons, List.pairwise_cons]
      constructor
      · intro p hp
        have hm := List.mem_zipIdx hp
        exact Nat.lt_of_succ_le hm.1
      · exact ih (i + 1)
  simpa [List.pairwise_reverse] using h edges 0

theorem laterSameEdge_iff (edges : List EdgeRow) (r : Nat) (row : EdgeRow)
    (hg : listGet? edges r = some row) :
    laterSameEdge edges r = true ↔
      ∃ i, r < i ∧ i < edges.length ∧
        ∃ later, listGet? edges i = some later ∧ later.edgeId = row.edgeId := by
  unfold laterSameEdge
  simp [hg, List.any_eq_true, List.mem_range]
  constructor
  · intro ⟨i, hi, hlt, hlat⟩
    cases hl : listGet? edges i with
    | none =>
      simp [hl] at hlat
    | some later =>
      simp [hl] at hlat
      exact ⟨i, hlt, hi, later, hl, hlat⟩
  · intro ⟨i, hlt, hi, later, hl, hid⟩
    refine ⟨i, hi, hlt, ?_⟩
    simp [hl, hid]

theorem edgePick_rows_pairwise (edges : List EdgeRow) (retired : List EdgeId)
    (nodeActive : NodeId → Bool) (xs : List (EdgeRow × Nat))
    (seen : List EdgeId) (rows : List Nat)
    (froms tos : List (NodeId × List Nat))
    (hxs : xs.Pairwise (fun a b => b.2 < a.2))
    (hrows : rows.Pairwise (· < ·))
    (hsep : ∀ r ∈ rows, ∀ p ∈ xs, p.2 < r) :
    (edgePickFold edges retired nodeActive xs (seen, rows, froms, tos)).2.1.Pairwise (· < ·) := by
  induction xs generalizing seen rows froms tos with
  | nil =>
    simpa [edgePickFold] using hrows
  | cons p rest ih =>
    have hrest : rest.Pairwise (fun a b => b.2 < a.2) := (List.pairwise_cons.mp hxs).2
    have hp : ∀ q ∈ rest, q.2 < p.2 := (List.pairwise_cons.mp hxs).1
    have hfold :
        edgePickFold edges retired nodeActive (p :: rest) (seen, rows, froms, tos) =
          edgePickFold edges retired nodeActive rest
            (edgePickStep edges retired nodeActive (seen, rows, froms, tos) p) :=
      rfl
    rw [hfold]
    by_cases hskip : (listContains retired p.1.edgeId || seen.contains p.1.edgeId) = true
    · have hstep :
          edgePickStep edges retired nodeActive (seen, rows, froms, tos) p =
            (seen, rows, froms, tos) := by
        unfold edgePickStep
        rw [hskip]
      rw [hstep]
      exact ih seen rows froms tos hrest hrows
        (fun r hr q hq => hsep r hr q (List.mem_cons_of_mem p hq))
    · have hskip' : (listContains retired p.1.edgeId || seen.contains p.1.edgeId) = false := by
        cases hb : listContains retired p.1.edgeId || seen.contains p.1.edgeId <;> simp_all
      by_cases hact : (nodeActive p.1.srcNodeId && nodeActive p.1.dstNodeId) = true
      · have hstep :
            edgePickStep edges retired nodeActive (seen, rows, froms, tos) p =
              (p.1.edgeId :: seen, p.2 :: rows, pushListMap froms p.1.srcNodeId p.2,
                pushListMap tos p.1.dstNodeId p.2) := by
          unfold edgePickStep
          rw [hskip', hact]
        rw [hstep]
        have hrows' : (p.2 :: rows).Pairwise (· < ·) := by
          rw [List.pairwise_cons]
          exact ⟨fun r hr => hsep r hr p (by simp), hrows⟩
        have hsep' : ∀ r ∈ p.2 :: rows, ∀ q ∈ rest, q.2 < r := by
          intro r hr q hq
          cases hr with
          | head =>
            exact hp q hq
          | tail _ hr' =>
            exact hsep r hr' q (List.mem_cons_of_mem p hq)
        exact ih _ _ _ _ hrest hrows' hsep'
      · have hact' : (nodeActive p.1.srcNodeId && nodeActive p.1.dstNodeId) = false := by
          cases hb : nodeActive p.1.srcNodeId && nodeActive p.1.dstNodeId <;> simp_all
        have hstep :
            edgePickStep edges retired nodeActive (seen, rows, froms, tos) p =
              (p.1.edgeId :: seen, rows, froms, tos) := by
          unfold edgePickStep
          rw [hskip', hact']
        rw [hstep]
        exact ih _ rows froms tos hrest hrows
          (fun r hr q hq => hsep r hr q (List.mem_cons_of_mem p hq))

theorem edgePick_mem_iff (edges : List EdgeRow) (retired : List EdgeId)
    (nodeActive : NodeId → Bool)
    (hret : ∀ eid, listContains retired eid = edgeRetiredIn edges eid)
    (xs done : List (EdgeRow × Nat))
    (seen : List EdgeId) (rows : List Nat)
    (froms tos : List (NodeId × List Nat))
    (hzip : ∀ p ∈ xs, p.2 < edges.length ∧ listGet? edges p.2 = some p.1)
    (hxs : xs.Pairwise (fun a b => b.2 < a.2))
    (hcover : ∀ q ∈ done, q.1.edgeId ∈ seen ∨ edgeRetiredIn edges q.1.edgeId = true)
    (hfresh : ∀ eid ∈ seen, ∃ q ∈ done, q.1.edgeId = eid)
    (r : Nat) :
    r ∈ (edgePickFold edges retired nodeActive xs (seen, rows, froms, tos)).2.1 ↔
      r ∈ rows ∨
        ∃ p ∈ xs, p.2 = r ∧ edgeRetiredIn edges p.1.edgeId = false ∧
          p.1.edgeId ∉ seen ∧
            nodeActive p.1.srcNodeId = true ∧ nodeActive p.1.dstNodeId = true ∧
              ∀ q ∈ xs, p.2 < q.2 → q.1.edgeId ≠ p.1.edgeId := by
  induction xs generalizing done seen rows froms tos with
  | nil =>
    simp [edgePickFold]
  | cons p rest ih =>
    have hrestZip : ∀ q ∈ rest, q.2 < edges.length ∧ listGet? edges q.2 = some q.1 :=
      fun q hq => hzip q (List.mem_cons_of_mem p hq)
    have hrestPw : rest.Pairwise (fun a b => b.2 < a.2) := (List.pairwise_cons.mp hxs).2
    have hpgt : ∀ q ∈ rest, q.2 < p.2 := (List.pairwise_cons.mp hxs).1
    have hfold :
        edgePickFold edges retired nodeActive (p :: rest) (seen, rows, froms, tos) =
          edgePickFold edges retired nodeActive rest
            (edgePickStep edges retired nodeActive (seen, rows, froms, tos) p) :=
      rfl
    rw [hfold]
    by_cases hskip : (listContains retired p.1.edgeId || seen.contains p.1.edgeId) = true
    · have hstep :
          edgePickStep edges retired nodeActive (seen, rows, froms, tos) p =
            (seen, rows, froms, tos) := by
        unfold edgePickStep
        rw [hskip]
      have hcover' : ∀ q ∈ p :: done, q.1.edgeId ∈ seen ∨ edgeRetiredIn edges q.1.edgeId = true := by
        intro q hq
        cases hq with
        | head =>
          have hskip' : listContains retired p.1.edgeId = true ∨ p.1.edgeId ∈ seen := by
            simpa [Bool.or_eq_true, List.contains_eq_mem] using hskip
          cases hskip' with
          | inl hr =>
            exact Or.inr (by simpa [hret] using hr)
          | inr hs =>
            exact Or.inl hs
        | tail _ hq' =>
          exact hcover q hq'
      have hfresh' : ∀ eid ∈ seen, ∃ q ∈ p :: done, q.1.edgeId = eid := by
        intro eid he
        rcases hfresh eid he with ⟨q, hq, hid⟩
        exact ⟨q, List.mem_cons_of_mem p hq, hid⟩
      rw [hstep, ih (p :: done) seen rows froms tos hrestZip hrestPw hcover' hfresh']
      constructor
      · intro h
        rcases h with h | ⟨q, hq, heq, hnq, hns, hsa, hda, hlat⟩
        · exact Or.inl h
        · refine Or.inr ⟨q, List.mem_cons_of_mem p hq, heq, hnq, hns, hsa, hda, ?_⟩
          intro q' hq' hlt
          exact Or.elim (show q' = p ∨ q' ∈ rest from by simpa using hq')
            (fun heq' hkey => by
              have hskip' : listContains retired p.1.edgeId = true ∨ p.1.edgeId ∈ seen := by
                simpa [Bool.or_eq_true, List.contains_eq_mem] using hskip
              cases hskip' with
              | inl hr =>
                have hid : q.1.edgeId = p.1.edgeId := by simpa [heq'] using hkey.symm
                have : edgeRetiredIn edges q.1.edgeId = true := by simpa [hid, hret] using hr
                simp [this] at hnq
              | inr hs =>
                have hid : q.1.edgeId = p.1.edgeId := by simpa [heq'] using hkey.symm
                exact hns (by simpa [hid] using hs))
            (fun hr => hlat q' hr hlt)
      · intro h
        rcases h with h | ⟨q, hq, heq, hnq, hns, hsa, hda, hlat⟩
        · exact Or.inl h
        · have hq' : q = p ∨ q ∈ rest := by simpa using hq
          cases hq' with
          | inl heqp =>
            subst heqp
            have hskip' : listContains retired q.1.edgeId = true ∨ q.1.edgeId ∈ seen := by
              simpa [Bool.or_eq_true, List.contains_eq_mem] using hskip
            cases hskip' with
            | inl hr =>
              have : edgeRetiredIn edges q.1.edgeId = true := by simpa [hret] using hr
              simp [this] at hnq
            | inr hs =>
              exact (hns hs).elim
          | inr hrest =>
            exact Or.inr ⟨q, hrest, heq, hnq, hns, hsa, hda, fun q' hq'' hlt =>
              hlat q' (List.mem_cons_of_mem p hq'') hlt⟩
    · have hskip' : (listContains retired p.1.edgeId || seen.contains p.1.edgeId) = false := by
        cases hb : listContains retired p.1.edgeId || seen.contains p.1.edgeId <;> simp_all
      have hnr : edgeRetiredIn edges p.1.edgeId = false := by
        have hparts := (Bool.or_eq_false_iff).mp hskip'
        simpa [hret] using hparts.1
      have hnsP : p.1.edgeId ∉ seen := by
        have hparts := (Bool.or_eq_false_iff).mp hskip'
        simpa [List.contains_eq_mem] using hparts.2
      have hcover' : ∀ q ∈ p :: done,
          q.1.edgeId ∈ p.1.edgeId :: seen ∨ edgeRetiredIn edges q.1.edgeId = true := by
        intro q hq
        cases hq with
        | head =>
          exact Or.inl (by simp)
        | tail _ hq' =>
          rcases hcover q hq' with hs | hr
          · exact Or.inl (List.mem_cons_of_mem _ hs)
          · exact Or.inr hr
      have hfresh' : ∀ eid ∈ p.1.edgeId :: seen, ∃ q ∈ p :: done, q.1.edgeId = eid := by
        intro eid he
        rcases List.mem_cons.mp he with hid | hs
        · exact ⟨p, by simp, hid.symm⟩
        · rcases hfresh eid hs with ⟨q, hq, hqid⟩
          exact ⟨q, List.mem_cons_of_mem p hq, hqid⟩
      by_cases hact : (nodeActive p.1.srcNodeId && nodeActive p.1.dstNodeId) = true
      · have hparts := (Bool.and_eq_true_iff).mp hact
        have hstep :
            edgePickStep edges retired nodeActive (seen, rows, froms, tos) p =
              (p.1.edgeId :: seen, p.2 :: rows, pushListMap froms p.1.srcNodeId p.2,
                pushListMap tos p.1.dstNodeId p.2) := by
          unfold edgePickStep
          rw [hskip', hact]
        rw [hstep, ih (p :: done) _ _ _ _ hrestZip hrestPw hcover' hfresh']
        constructor
        · intro h
          rcases h with h | ⟨q, hq, heq, hnq, hns, hsa, hda, hlat⟩
          · cases h with
            | head =>
              refine Or.inr ⟨p, by simp, rfl, hnr, hnsP, hparts.1, hparts.2, ?_⟩
              intro q hq hlt
              have hqrest : q ∈ rest := by
                have : q = p ∨ q ∈ rest := by simpa using hq
                cases this with
                | inl heq' =>
                  subst heq'
                  exact (Nat.lt_irrefl _ hlt).elim
                | inr hr =>
                  exact hr
              exact (Nat.lt_asymm hlt (hpgt q hqrest)).elim
            | tail _ hr =>
              exact Or.inl hr
          · refine Or.inr ⟨q, List.mem_cons_of_mem p hq, heq, hnq, ?_, hsa, hda, ?_⟩
            · intro hmem
              exact hns (List.mem_cons_of_mem p.1.edgeId hmem)
            · intro q' hq' hlt
              exact Or.elim (show q' = p ∨ q' ∈ rest from by simpa using hq')
                (fun heq' hkey =>
                  hns (by
                    have : q.1.edgeId = p.1.edgeId := by simpa [heq'] using hkey.symm
                    simp [this]))
                (fun hr => hlat q' hr hlt)
        · intro h
          rcases h with h | ⟨q, hq, heq, hnq, hns, hsa, hda, hlat⟩
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · have hq' : q = p ∨ q ∈ rest := by simpa using hq
            cases hq' with
            | inl heqp =>
              have hr : r ∈ q.2 :: rows := by simp [heq]
              simpa [heqp] using Or.inl hr
            | inr hrest =>
              refine Or.inr ⟨q, hrest, heq, hnq, ?_, hsa, hda, ?_⟩
              · intro hmem
                rcases List.mem_cons.mp hmem with hkey | hs
                · exact (hlat p (by simp) (hpgt q hrest) hkey.symm).elim
                · exact hns hs
              · intro q' hq'' hlt
                exact hlat q' (List.mem_cons_of_mem p hq'') hlt
      · have hact' : (nodeActive p.1.srcNodeId && nodeActive p.1.dstNodeId) = false := by
          cases hb : nodeActive p.1.srcNodeId && nodeActive p.1.dstNodeId <;> simp_all
        have hstep :
            edgePickStep edges retired nodeActive (seen, rows, froms, tos) p =
              (p.1.edgeId :: seen, rows, froms, tos) := by
          unfold edgePickStep
          rw [hskip', hact']
        rw [hstep, ih (p :: done) _ rows froms tos hrestZip hrestPw hcover' hfresh']
        constructor
        · intro h
          rcases h with h | ⟨q, hq, heq, hnq, hns, hsa, hda, hlat⟩
          · exact Or.inl h
          · refine Or.inr ⟨q, List.mem_cons_of_mem p hq, heq, hnq, ?_, hsa, hda, ?_⟩
            · intro hmem
              exact hns (List.mem_cons_of_mem p.1.edgeId hmem)
            · intro q' hq' hlt
              exact Or.elim (show q' = p ∨ q' ∈ rest from by simpa using hq')
                (fun heq' hkey =>
                  hns (by
                    have : q.1.edgeId = p.1.edgeId := by simpa [heq'] using hkey.symm
                    simp [this]))
                (fun hr => hlat q' hr hlt)
        · intro h
          rcases h with h | ⟨q, hq, heq, hnq, hns, hsa, hda, hlat⟩
          · exact Or.inl h
          · have hq' : q = p ∨ q ∈ rest := by simpa using hq
            cases hq' with
            | inl heqp =>
              subst heqp
              have hparts := (Bool.and_eq_false_iff).mp hact'
              cases hparts with
              | inl hs =>
                simp [hs] at hsa
              | inr hd =>
                simp [hd] at hda
            | inr hrest =>
              refine Or.inr ⟨q, hrest, heq, hnq, ?_, hsa, hda, ?_⟩
              · intro hmem
                rcases List.mem_cons.mp hmem with hkey | hs
                · exact (hlat p (by simp) (hpgt q hrest) hkey.symm).elim
                · exact hns hs
              · intro q' hq'' hlt
                exact hlat q' (List.mem_cons_of_mem p hq'') hlt

theorem rebuild_nodeActive_eq (s : RecState) (nid : NodeId) :
    (listContains (s.nodes.foldl (fun acc row => setInsert acc row.nodeId) []) nid &&
        !listContains
          (s.nodes.foldl
            (fun acc row => if row.kind == kRetired then setInsert acc row.nodeId else acc) [])
          nid) =
      nodeActiveIn s.nodes nid := by
  have hex := setFold_contains (fun row : NodeRow => row.nodeId) s.nodes [] nid
  have hret := retiredFold_contains (fun row : NodeRow => row.nodeId)
    (fun row => row.kind == kRetired) s.nodes [] nid
  simp [nodeActiveIn, nodeExistsIn, nodeRetiredIn, listContains] at hex hret ⊢
  simp [hex, hret]

theorem rebuild_activeEdge_rows_canonical (s : RecState) :
    (rebuildIndex s).activeEdges.rows = activeEdgeRows s.nodes s.edges := by
  let retired :=
    s.edges.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.edgeId else acc) []
  let nodeExists := s.nodes.foldl (fun acc row => setInsert acc row.nodeId) []
  let retiredNodes :=
    s.nodes.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.nodeId else acc) []
  let nodeActive := fun nid => listContains nodeExists nid && !listContains retiredNodes nid
  have hrows : (rebuildIndex s).activeEdges.rows =
      (edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse ([], [], [], [])).2.1 := by
    simp [rebuildIndex, LiveSlots.reindex, edgePickFold, edgePickStep, retired, nodeExists,
      retiredNodes, nodeActive]
  have hret : ∀ eid, listContains retired eid = edgeRetiredIn s.edges eid := by
    intro eid
    have hfold := retiredFold_contains (fun row : EdgeRow => row.edgeId)
      (fun row => row.kind == kRetired) s.edges [] eid
    simpa [edgeRetiredIn, listContains, retired] using hfold
  have hna : ∀ nid, nodeActive nid = nodeActiveIn s.nodes nid := rebuild_nodeActive_eq s
  have hzip : ∀ p ∈ s.edges.zipIdx.reverse,
      p.2 < s.edges.length ∧ listGet? s.edges p.2 = some p.1 := by
    intro p hp
    have hp' : p ∈ s.edges.zipIdx := (List.reverse_perm s.edges.zipIdx).mem_iff.mp hp
    have h := List.mem_zipIdx hp'
    have hi : p.2 < s.edges.length := by simpa using h.2.1
    have hrow : s.edges[p.2] = p.1 := by simpa using h.2.2.symm
    have hget : listGet? s.edges p.2 = some s.edges[p.2] := List.getElem?_eq_getElem hi
    exact ⟨hi, by simp [hget, hrow]⟩
  have hpw := edgePick_rows_pairwise s.edges retired nodeActive s.edges.zipIdx.reverse [] [] [] []
    (zipIdx_reverse_pairwise_edges s.edges) (by simp) (by intro r hr; simp at hr)
  have hcan := range_filter_pairwise s.edges.length (edgeRowActive s.nodes s.edges)
  apply eq_of_pairwise_lt_mem _ _ hpw hcan
  intro r
  constructor
  · intro hr
    have hr' : r ∈ (edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse
        ([], [], [], [])).2.1 := by
      simpa [hrows] using hr
    have hmem := (edgePick_mem_iff s.edges retired nodeActive hret s.edges.zipIdx.reverse [] [] [] [] []
      hzip (zipIdx_reverse_pairwise_edges s.edges) (by intro q hq; simp at hq)
      (by intro eid he; simp at he) r).mp hr'
    rcases hmem with h | ⟨p, hp, heq, hnq, _, hsa, hda, hlat⟩
    · simp at h
    · have hpz := hzip p hp
      have hg : listGet? s.edges r = some p.1 := by simpa [heq] using hpz.2
      have hlt : r < s.edges.length := by simpa [heq] using hpz.1
      refine (mem_range_filter s.edges.length r (edgeRowActive s.nodes s.edges)).mpr ⟨hlt, ?_⟩
      have hlater : laterSameEdge s.edges r = false := by
        cases hb : laterSameEdge s.edges r
        · rfl
        · rcases (laterSameEdge_iff s.edges r p.1 hg).mp hb with ⟨i, hri, hi, later, hl, hid⟩
          have hzi : i < s.edges.zipIdx.length := by simpa using hi
          have hmemi : s.edges.zipIdx[i] ∈ s.edges.zipIdx := List.getElem_mem hzi
          have hgeti : listGet? s.edges i = some s.edges[i] := List.getElem?_eq_getElem hi
          have hlater : later = s.edges[i] := by
            simp [hl] at hgeti
            exact hgeti
          have hpair : (later, i) ∈ s.edges.zipIdx.reverse := by
            have : (later, i) ∈ s.edges.zipIdx := by
              simpa [List.getElem_zipIdx, hlater] using hmemi
            exact (List.reverse_perm s.edges.zipIdx).mem_iff.mpr this
          have hne := hlat (later, i) hpair (by simpa [heq] using hri)
          exact (hne hid).elim
      have hsa' : nodeActiveIn s.nodes p.1.srcNodeId = true := by
        simpa [hna] using hsa
      have hda' : nodeActiveIn s.nodes p.1.dstNodeId = true := by
        simpa [hna] using hda
      simp [edgeRowActive, hg, hnq, hlater, hsa', hda']
  · intro hr
    have hrf := (mem_range_filter s.edges.length r (edgeRowActive s.nodes s.edges)).mp (by
      simpa [activeEdgeRows] using hr)
    have hg : listGet? s.edges r = some s.edges[r] := List.getElem?_eq_getElem hrf.1
    have hact := hrf.2
    simp [edgeRowActive, hg, Bool.and_eq_true, Bool.not_eq_true'] at hact
    rcases hact with ⟨⟨⟨hretE, hlaterE⟩, hsrcE⟩, hdstE⟩
    have hzi : r < s.edges.zipIdx.length := by simpa using hrf.1
    have hmemi : s.edges.zipIdx[r] ∈ s.edges.zipIdx := List.getElem_mem hzi
    have hp : (s.edges[r], r) ∈ s.edges.zipIdx.reverse := by
      have : (s.edges[r], r) ∈ s.edges.zipIdx := by
        simpa [List.getElem_zipIdx] using hmemi
      exact (List.reverse_perm s.edges.zipIdx).mem_iff.mpr this
    have hmem : r ∈ (edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse
        ([], [], [], [])).2.1 := by
      refine (edgePick_mem_iff s.edges retired nodeActive hret s.edges.zipIdx.reverse [] [] [] [] []
        hzip (zipIdx_reverse_pairwise_edges s.edges) (by intro q hq; simp at hq)
        (by intro eid he; simp at he) r).mpr ?_
      refine Or.inr ⟨(s.edges[r], r), hp, rfl, hretE, by simp, ?_, ?_, ?_⟩
      · simpa [hna] using hsrcE
      · simpa [hna] using hdstE
      · intro q hq hlt hkey
        have hqz := hzip q hq
        have hsame : laterSameEdge s.edges r = true := by
          refine (laterSameEdge_iff s.edges r s.edges[r] hg).mpr ?_
          exact ⟨q.2, hlt, hqz.1, q.1, hqz.2, hkey⟩
        simp [hlaterE] at hsame
    simpa [hrows] using hmem

theorem rebuild_activeEdges_represents_canonical (s : RecState) :
    RepresentsSlots (rebuildIndex s).activeEdges (edgeSlotKey s.edges)
      (activeEdgeRows s.nodes s.edges) := by
  have h := rebuild_activeEdges_represents s
  have hrows := rebuild_activeEdge_rows_canonical s
  simpa [hrows] using h

theorem rebuild_activeNodes_represents_canonical (s : RecState) :
    RepresentsSlots (rebuildIndex s).activeNodes (nodeSlotKey s.nodes) (activeNodeRows s.nodes) := by
  have h := rebuild_activeNodes_represents s
  have hrows := rebuild_activeNode_rows_canonical s
  simpa [hrows] using h

theorem rebuild_represents (s : RecState) (h : Reachable (toCore s)) :
    KindsRepresent (rebuildIndex s) (toCore s) ∧
      SlotsRepresentIndex (rebuildIndex s) s ∧
        ChangesRepresent (rebuildIndex s) (toCore s) ∧
          SetsRepresent (rebuildIndex s) (toCore s) := by
  refine ⟨rebuild_kinds_represent s, ?_, rebuild_changes_represent s h, rebuild_sets_represent s⟩
  exact ⟨rebuild_activeNodes_represents_canonical s, rebuild_activeEdges_represents_canonical s⟩

theorem genesis_represents (t0 : Timestamp) :
    KindsRepresent (rebuildIndex (genesisRec t0)) (GraphState.init t0) ∧
      SlotsRepresentIndex (rebuildIndex (genesisRec t0)) (genesisRec t0) ∧
        ChangesRepresent (rebuildIndex (genesisRec t0)) (GraphState.init t0) ∧
          SetsRepresent (rebuildIndex (genesisRec t0)) (GraphState.init t0) := by
  have hreach : Reachable (toCore (genesisRec t0)) := by
    rw [genesis_toCore]
    exact Reachable.init t0
  have h := rebuild_represents (genesisRec t0) hreach
  simpa [genesis_toCore] using h

theorem lastEventId_toCore (s : RecState) :
    (toCore s).lastEventId = lastEventIdRec s := by
  unfold lastEventIdRec GraphState.lastEventId toCore
  cases hg : s.events.getLast? with
  | none =>
    have : s.events = [] := List.getLast?_eq_none_iff.mp hg
    simp [this]
  | some ev =>
    have hrev : s.events.reverse.head? = some ev := by
      simp [List.head?_reverse, hg]
    cases hr : s.events.reverse with
    | nil =>
      simp [hr] at hrev
    | cons x xs =>
      have : x = ev := by
        simp [hr] at hrev
        exact hrev
      simp [this]

theorem old_rows_event_ne {α : Type} (eidOf : α → EventId) (rows : List α) (last : EventId)
    (h : ∀ x ∈ rows, eidOf x ≤ last) :
    ∀ x ∈ rows, eidOf x ≠ last + 1 := by
  intro x hx heq
  have hle : eidOf x ≤ last := h x hx
  have hlt : last < last + 1 := Nat.lt_succ_self last
  have hlt' : eidOf x < last + 1 := Nat.lt_of_le_of_lt hle hlt
  rw [heq] at hlt'
  exact Nat.lt_irrefl (last + 1) hlt'

theorem rebuild_activeEdges_rows (s : RecState) :
    (rebuildIndex s).activeEdges.liveRows = (rebuildIndex s).activeEdges.rows := by
  have hlive : (rebuildIndex s).activeEdges.live =
      List.replicate (rebuildIndex s).activeEdges.rows.length true := by
    simp [rebuildIndex, LiveSlots.reindex]
  simp [LiveSlots.liveRows, hlive, liveRowsOf_replicate_true]

theorem rebuild_activeNodes_rows (s : RecState) :
    (rebuildIndex s).activeNodes.liveRows = (rebuildIndex s).activeNodes.rows := by
  have hlive : (rebuildIndex s).activeNodes.live =
      List.replicate (rebuildIndex s).activeNodes.rows.length true := by
    simp [rebuildIndex, LiveSlots.reindex]
  simp [LiveSlots.liveRows, hlive, liveRowsOf_replicate_true]

theorem rebuild_liveLeases_rows (s : RecState) :
    (rebuildIndex s).liveLeases.liveRows = (rebuildIndex s).liveLeases.rows := by
  have hlive : (rebuildIndex s).liveLeases.live =
      List.replicate (rebuildIndex s).liveLeases.rows.length true := by
    simp [rebuildIndex, LiveSlots.reindex]
  simp [LiveSlots.liveRows, hlive, liveRowsOf_replicate_true]

theorem represents_retire [BEq K] [LawfulBEq K] (slots : LiveSlots K) (keyOf : Nat → Option K)
    (expected : List Nat) (key : K)
    (hrep : RepresentsSlots slots keyOf expected) :
    RepresentsSlots ((slots.tombstone key).compact keyOf) keyOf
      (match slots.offset key with
        | none => expected
        | some row => expected.filter fun r => r != row) := by
  have hwfT := tombstone_preserves_wf slots keyOf key hrep.wf
  have hwf := compact_preserves_wf (slots.tombstone key) keyOf hwfT
  cases h : slots.offset key with
  | none =>
    have hlook := offset_none_mapLookup slots keyOf key hrep.wf h
    have htomb : slots.tombstone key = slots := tombstone_absent slots key hlook
    have hlive : ((slots.tombstone key).compact keyOf).liveRows = expected := by
      simpa [htomb, hrep.liveRows] using compact_liveRows (slots.tombstone key) keyOf
    refine ⟨hwf, hlive, ?_⟩
    intro k
    have hoff : ((slots.tombstone key).compact keyOf).offset k = slots.offset k := by
      rw [compact_preserves_offset _ _ k hwfT, htomb]
    simp [hoff, hrep.lookup]
  | some row =>
    have hlook : ∃ i, mapLookup slots.pos key = some i := by
      cases hl : mapLookup slots.pos key with
      | none =>
        simp [LiveSlots.offset, hl] at h
      | some i =>
        exact ⟨i, rfl⟩
    rcases hlook with ⟨i, hi⟩
    have hfilter := tombstone_liveRows_filter slots keyOf key i hrep.wf hi
    have hrow : (listGet? slots.rows i).getD 0 = row := by
      have : listGet? slots.rows i = some row := by
        simpa [LiveSlots.offset, hi] using h
      simp [this]
    have hliveT : (slots.tombstone key).liveRows = expected.filter fun r => r != row := by
      have := hfilter
      simp [hrep.liveRows, hrow] at this
      exact this
    have hlive : ((slots.tombstone key).compact keyOf).liveRows =
        expected.filter fun r => r != row := by
      simpa [hliveT] using compact_liveRows (slots.tombstone key) keyOf
    have hkey : keyOf row = some key := by
      rcases offset_eq_live_row slots keyOf hrep.wf key row h with ⟨_, _, _, _, hk⟩
      exact hk
    have huniq : ∀ r ∈ expected, keyOf r = some key → r = row := by
      intro r hr hkr
      have := represents_key_unique slots keyOf expected hrep r key hr hkr
      exact Option.some.inj (this.symm.trans h)
    refine ⟨hwf, hlive, ?_⟩
    intro k
    rw [compact_preserves_offset _ _ k hwfT]
    by_cases hk : k = key
    · subst hk
      have hnone : (slots.tombstone k).offset k = none := by
        simp [LiveSlots.offset, LiveSlots.tombstone, hi, mapLookup_remove_eq _ _ hrep.wf.keysNodup]
      have hfind := findKeyOffset_filter_self keyOf expected row k hkey huniq
      simp [hnone, hfind]
    · have hoff := tombstone_offset_ne slots key k hk
      have hfind := findKeyOffset_filter_other keyOf expected row key k hkey hk
      simp [hoff, hfind, hrep.lookup]

theorem lastRecordedAt_toCore (s : RecState) :
    (toCore s).lastRecordedAt = lastRecordedAtRec s := by
  unfold lastRecordedAtRec GraphState.lastRecordedAt toCore
  cases hg : s.events.getLast? with
  | none =>
    have : s.events = [] := List.getLast?_eq_none_iff.mp hg
    simp [this]
  | some ev =>
    have hrev : s.events.reverse.head? = some ev := by
      simp [List.head?_reverse, hg]
    cases hr : s.events.reverse with
    | nil =>
      simp [hr] at hrev
    | cons x xs =>
      have : x = ev := by
        simp [hr] at hrev
        exact hrev
      simp [this]

theorem nextEventRec_eq (s : RecState) (now : Timestamp) :
    nextEventRec s now = nextEvent (toCore s) now := by
  simp [nextEventRec, nextEvent, lastEventId_toCore, lastRecordedAt_toCore]

theorem dropWhile_genesis_eq_nil (vocab : List VocabRow)
    (h : ∀ row ∈ vocab, vocabIsGenesis row = true) :
    vocab.dropWhile vocabIsGenesis = [] := by
  induction vocab with
  | nil =>
    simp
  | cons row rest ih =>
    have hr : vocabIsGenesis row = true := h row (by simp)
    simp [List.dropWhile, hr]
    exact ih (fun r hr => h r (List.mem_cons_of_mem row hr))

theorem takeWhile_genesis_eq_self (vocab : List VocabRow)
    (h : ∀ row ∈ vocab, vocabIsGenesis row = true) :
    vocab.takeWhile vocabIsGenesis = vocab := by
  induction vocab with
  | nil =>
    simp
  | cons row rest ih =>
    have hr : vocabIsGenesis row = true := h row (by simp)
    simp [List.takeWhile, hr]
    exact ih (fun r hr => h r (List.mem_cons_of_mem row hr))

theorem vocabWire_all_genesis (vocab : List VocabRow)
    (h : ∀ row ∈ vocab, vocabIsGenesis row = true) :
    vocabWire vocab = vocab := by
  rw [vocabWire_eq_while, dropWhile_genesis_eq_nil vocab h, takeWhile_genesis_eq_self vocab h]
  simp

theorem reachable_lastEventId_pos (g : GraphState) (h : Reachable g) :
    g.lastEventId ≥ 1 := by
  induction h with
  | init t0 =>
    simp [GraphState.init, GraphState.lastEventId]
  | step s s' now op eid hs hstep ih =>
    have ⟨_, hev⟩ := step_event_id_and_clock s s' now op eid hstep
    simp [GraphState.lastEventId, hev, nextEvent]

theorem reachable_genesis_vocab_version (g : GraphState) (h : Reachable g) :
    ∀ row ∈ g.vocab, row.eventId = 1 → row.version = 1 := by
  induction h with
  | init t0 =>
    intro row hmem hid
    simp [GraphState.init, seedKinds] at hmem
    rcases hmem with hrow | hrow
    · subst hrow
      rfl
    · subst hrow
      rfl
  | step s s' now op eid hs hstep ih =>
    intro row hmem hid
    unfold step at hstep
    cases op <;> dsimp only at hstep <;>
      repeat (any_goals (first | contradiction | split at hstep))
    all_goals
      simp only [Except.ok.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨_, rfl⟩
      first
      | exact ih row hmem hid
      | (simp at hmem
         rcases hmem with hrow | hold
         · subst hrow
           have hpos := reachable_lastEventId_pos s hs
           have hge : (nextEvent s now).eventId ≥ 2 := Nat.succ_le_succ hpos
           have hid' : (nextEvent s now).eventId = 1 := hid
           rw [hid'] at hge
           exact (Nat.not_succ_le_self 1 hge).elim
         · exact ih row hold hid)

theorem dropWhile_genesis_ne_nil_getLast (vocab : List VocabRow)
    (h : vocab.dropWhile vocabIsGenesis ≠ []) :
    vocab.getLast? = (vocab.dropWhile vocabIsGenesis).getLast? := by
  have hsplit : vocab.takeWhile vocabIsGenesis ++ vocab.dropWhile vocabIsGenesis = vocab :=
    List.takeWhile_append_dropWhile
  rw [← hsplit, List.getLast?_append]
  cases hg : (vocab.dropWhile vocabIsGenesis).getLast? with
  | none =>
    have : vocab.dropWhile vocabIsGenesis = [] := List.getLast?_eq_none_iff.mp hg
    exact (h this).elim
  | some row =>
    simp [hg]

theorem mem_takeWhile_pred {α : Type} (p : α → Bool) (xs : List α) (x : α)
    (h : x ∈ xs.takeWhile p) : p x = true := by
  induction xs with
  | nil =>
    simp at h
  | cons a t ih =>
    cases ha : p a with
    | false =>
      simp [List.takeWhile, ha] at h
    | true =>
      simp [List.takeWhile, ha] at h
      cases h with
      | inl heq =>
        simp [heq, ha]
      | inr hm =>
        exact ih hm

theorem all_version_one_getLast (vocab : List VocabRow)
    (h : ∀ row ∈ vocab, row.version = 1) (hne : vocab ≠ []) :
    vocab.getLast?.map (·.version) = some 1 := by
  cases hv : vocab with
  | nil =>
    exact (hne hv).elim
  | cons row rest =>
    cases rest with
    | nil =>
      have : row.version = 1 := h row (by simp [hv])
      simp [this]
    | cons r rs =>
      have : ((r :: rs).getLast (by simp)).version = 1 :=
        h _ (by
          have hm : (r :: rs).getLast (by simp) ∈ r :: rs := List.getLast_mem (by simp)
          simp [hv, hm])
      simp [List.getLast?_eq_some_getLast, this]

theorem vocabWire_head_version (vocab : List VocabRow)
    (hgen : ∀ row ∈ vocab, row.eventId = 1 → row.version = 1)
    (hne : vocab ≠ []) :
    (vocabWire vocab).head?.map (·.version) = vocab.getLast?.map (·.version) := by
  cases hd : vocab.dropWhile vocabIsGenesis with
  | nil =>
    have hall : ∀ row ∈ vocab, vocabIsGenesis row = true := by
      intro row hmem
      have hsplit : row ∈ vocab.takeWhile vocabIsGenesis ++ vocab.dropWhile vocabIsGenesis := by
        simpa [List.takeWhile_append_dropWhile] using hmem
      have hin : row ∈ vocab.takeWhile vocabIsGenesis := by
        simpa [hd] using hsplit
      exact mem_takeWhile_pred vocabIsGenesis vocab row hin
    have hwire : vocabWire vocab = vocab := vocabWire_all_genesis vocab hall
    have hver : ∀ row ∈ vocab, row.version = 1 := by
      intro row hmem
      have hg : row.eventId = 1 := by
        have := hall row hmem
        simpa [vocabIsGenesis] using this
      exact hgen row hmem hg
    have hhead : vocab.head?.map (·.version) = some 1 := by
      cases hv : vocab with
      | nil =>
        exact (hne hv).elim
      | cons row rest =>
        have : row.version = 1 := hver row (by simp [hv])
        simp [this]
    have hlast := all_version_one_getLast vocab hver hne
    simp [hwire, hhead, hlast]
  | cons row rest =>
    have hneDrop : vocab.dropWhile vocabIsGenesis ≠ [] := by
      simp [hd]
    have hlast := dropWhile_genesis_ne_nil_getLast vocab hneDrop
    have hhead :
        (vocabWire vocab).head? = (vocab.dropWhile vocabIsGenesis).getLast? := by
      rw [vocabWire_eq_while]
      cases hrev : (vocab.dropWhile vocabIsGenesis).reverse with
      | nil =>
        have : vocab.dropWhile vocabIsGenesis = [] := by
          simpa using congrArg List.reverse hrev
        exact (hneDrop this).elim
      | cons x xs =>
        have hx : some x = (vocab.dropWhile vocabIsGenesis).getLast? := by
          have := List.head?_reverse (l := vocab.dropWhile vocabIsGenesis)
          simpa [hrev] using this
        simp [hx]
    rw [hhead, hlast]

theorem vocabWire_mem (vocab : List VocabRow) (row : VocabRow) :
    row ∈ vocabWire vocab ↔ row ∈ vocab := by
  have hany := vocabWire_any vocab (fun r => r == row)
  constructor
  · intro hm
    have : (vocabWire vocab).any (fun r => r == row) = true := by
      rw [List.any_eq_true]
      exact ⟨row, hm, by simp⟩
    have : vocab.any (fun r => r == row) = true := by
      simpa [hany] using this
    rw [List.any_eq_true] at this
    rcases this with ⟨r, hr, heq⟩
    have : r = row := by
      simpa using heq
    simpa [this] using hr
  · intro hm
    have : vocab.any (fun r => r == row) = true := by
      rw [List.any_eq_true]
      exact ⟨row, hm, by simp⟩
    have : (vocabWire vocab).any (fun r => r == row) = true := by
      simpa [hany] using this
    rw [List.any_eq_true] at this
    rcases this with ⟨r, hr, heq⟩
    have : r = row := by
      simpa using heq
    simpa [this] using hr

theorem vocabVersion_toCore (s : RecState) (h : Reachable (toCore s)) :
    vocabVersionRec s = (toCore s).vocabVersion := by
  have hw := reachable_wellFormed (toCore s) h
  have hne : (toCore s).vocab ≠ [] := by
    intro hv
    have : (toCore s).vocabVersion ≥ 1 := hw.seedLocked.2
    simp [GraphState.vocabVersion, hv] at this
  have hrec : s.vocab ≠ [] := by
    intro hv
    apply hne
    simp [toCore, hv, vocabWire]
  have hgen := reachable_genesis_vocab_version (toCore s) h
  have hhead := vocabWire_head_version s.vocab
    (fun row hmem hid =>
      hgen row (by simpa [toCore] using (vocabWire_mem s.vocab row).mpr hmem) hid)
    hrec
  unfold vocabVersionRec GraphState.vocabVersion toCore
  cases hg : s.vocab.getLast? with
  | none =>
    have : s.vocab = [] := List.getLast?_eq_none_iff.mp hg
    exact (hrec this).elim
  | some row =>
    have hh : (vocabWire s.vocab).head?.map (·.version) = some row.version := by
      simpa [hg] using hhead
    cases hwv : vocabWire s.vocab with
    | nil =>
      simp [hwv] at hh
    | cons v vs =>
      have : v.version = row.version := by
        simpa [hwv] using hh
      simp [this]

theorem reachable_vocab_event_le (s : RecState) (h : Reachable (toCore s)) :
    ∀ row ∈ s.vocab, row.eventId ≤ (toCore s).lastEventId := by
  intro row hmem
  have hb := (reachable_noDuplicateRows (toCore s) h).bounded (Change.vocab row)
  have hin : row ∈ (toCore s).vocab := (vocabWire_mem s.vocab row).mpr hmem
  exact hb hin

theorem reachable_node_event_le (s : RecState) (h : Reachable (toCore s)) :
    ∀ row ∈ s.nodes, row.eventId ≤ (toCore s).lastEventId := by
  intro row hmem
  have hb := (reachable_noDuplicateRows (toCore s) h).bounded (Change.node row)
  have hin : row ∈ (toCore s).nodes := by
    simpa [toCore] using List.mem_reverse.mpr hmem
  exact hb hin

theorem reachable_edge_event_le (s : RecState) (h : Reachable (toCore s)) :
    ∀ row ∈ s.edges, row.eventId ≤ (toCore s).lastEventId := by
  intro row hmem
  have hb := (reachable_noDuplicateRows (toCore s) h).bounded (Change.edge row)
  have hin : row ∈ (toCore s).edges := by
    simpa [toCore] using List.mem_reverse.mpr hmem
  exact hb hin

theorem reachable_claim_event_le (s : RecState) (h : Reachable (toCore s)) :
    ∀ row ∈ s.claims, row.eventId ≤ (toCore s).lastEventId := by
  intro row hmem
  have hb := (reachable_noDuplicateRows (toCore s) h).bounded (Change.claim row)
  have hin : row ∈ (toCore s).claims := by
    simpa [toCore] using List.mem_reverse.mpr hmem
  exact hb hin

theorem vocabWire_append_suffix (old new : List VocabRow)
    (hnew : ∀ row ∈ new, row.eventId ≠ 1) :
    vocabWire (old ++ new) = new.reverse ++ vocabWire old := by
  induction new generalizing old with
  | nil =>
    simp
  | cons row rest ih =>
    have hrow : row.eventId ≠ 1 := hnew row (by simp)
    have hrest : ∀ r ∈ rest, r.eventId ≠ 1 := fun r hr => hnew r (List.mem_cons_of_mem row hr)
    have hg : vocabIsGenesis row = false := by
      simp [vocabIsGenesis, hrow]
    rw [List.append_cons, ih (old ++ [row]) hrest, vocabWire_append old row hg,
      List.reverse_cons, List.append_assoc]
    simp

theorem filter_event_all {α : Type} (eidOf : α → EventId) (e : EventId) (xs : List α)
    (h : ∀ x ∈ xs, eidOf x = e) :
    xs.filter (fun x => eidOf x == e) = xs := by
  have := filter_append_new eidOf e [] xs (by intro x hx; simp at hx) h
  simpa using this

theorem filter_event_none {α : Type} (eidOf : α → EventId) (e : EventId) (xs : List α)
    (h : ∀ x ∈ xs, eidOf x ≠ e) :
    xs.filter (fun x => eidOf x == e) = [] := by
  have := filter_append_new eidOf e xs [] h (by intro x hx; simp at hx)
  simpa using this

theorem takeWhile_reverse_eq_filter_reverse {α : Type} (eidOf : α → EventId) (e : EventId)
    (old new : List α)
    (hold : ∀ x ∈ old, eidOf x ≠ e)
    (hnew : ∀ x ∈ new, eidOf x = e) :
    takeWhileEvent e eidOf (old ++ new).reverse =
      ((old ++ new).filter fun x => eidOf x == e).reverse := by
  rw [takeWhileEvent_append_new eidOf e old new hold hnew, filter_append_new eidOf e old new hold hnew]

theorem sealChanges_kinds (s : RecState) (ev : EventRow) (old new : List VocabRow)
    (hvocab : s.vocab = old ++ new)
    (hold : ∀ row ∈ old, row.eventId ≠ ev.eventId)
    (hnew : ∀ row ∈ new, row.eventId = ev.eventId)
    (hgen : ∀ row ∈ new, row.eventId ≠ 1) :
    (takeWhileEvent ev.eventId (fun r : VocabRow => r.eventId) s.vocab.reverse).map Change.vocab =
      ((toCore s).vocab.filter fun r => r.eventId == ev.eventId).map Change.vocab := by
  have holdW : ∀ row ∈ vocabWire old, row.eventId ≠ ev.eventId := by
    intro row hmem
    exact hold row ((vocabWire_mem old row).mp hmem)
  have hfilter :
      (toCore s).vocab.filter (fun r => r.eventId == ev.eventId) = new.reverse := by
    have hnewF : new.reverse.filter (fun r => r.eventId == ev.eventId) = new.reverse :=
      filter_event_all _ _ _ (fun x hx => hnew x (List.mem_reverse.mp hx))
    have holdF : (vocabWire old).filter (fun r => r.eventId == ev.eventId) = [] :=
      filter_event_none _ _ _ holdW
    simp [toCore, hvocab, vocabWire_append_suffix old new hgen, List.filter_append, hnewF, holdF]
  have htake :
      takeWhileEvent ev.eventId (fun r : VocabRow => r.eventId) s.vocab.reverse = new.reverse := by
    rw [hvocab]
    exact takeWhileEvent_append_new _ _ old new hold hnew
  rw [htake, hfilter]

theorem sealChanges_nodes (s : RecState) (ev : EventRow) (old new : List NodeRow)
    (hnodes : s.nodes = old ++ new)
    (hold : ∀ row ∈ old, row.eventId ≠ ev.eventId)
    (hnew : ∀ row ∈ new, row.eventId = ev.eventId) :
    (takeWhileEvent ev.eventId (fun r : NodeRow => r.eventId) s.nodes.reverse).map Change.node =
      ((toCore s).nodes.filter fun r => r.eventId == ev.eventId).map Change.node := by
  have htake :
      takeWhileEvent ev.eventId (fun r : NodeRow => r.eventId) s.nodes.reverse = new.reverse := by
    rw [hnodes]
    exact takeWhileEvent_append_new _ _ old new hold hnew
  have hfilter :
      (toCore s).nodes.filter (fun r => r.eventId == ev.eventId) = new.reverse := by
    have hnewF : new.reverse.filter (fun r => r.eventId == ev.eventId) = new.reverse :=
      filter_event_all _ _ _ (fun x hx => hnew x (List.mem_reverse.mp hx))
    have holdF : old.reverse.filter (fun r => r.eventId == ev.eventId) = [] :=
      filter_event_none _ _ _ (fun x hx => hold x (List.mem_reverse.mp hx))
    simp [toCore, hnodes, List.reverse_append, List.filter_append, hnewF, holdF]
  rw [htake, hfilter]

theorem sealChanges_edges (s : RecState) (ev : EventRow) (old new : List EdgeRow)
    (hedges : s.edges = old ++ new)
    (hold : ∀ row ∈ old, row.eventId ≠ ev.eventId)
    (hnew : ∀ row ∈ new, row.eventId = ev.eventId) :
    (takeWhileEvent ev.eventId (fun r : EdgeRow => r.eventId) s.edges.reverse).map Change.edge =
      ((toCore s).edges.filter fun r => r.eventId == ev.eventId).map Change.edge := by
  have htake :
      takeWhileEvent ev.eventId (fun r : EdgeRow => r.eventId) s.edges.reverse = new.reverse := by
    rw [hedges]
    exact takeWhileEvent_append_new _ _ old new hold hnew
  have hfilter :
      (toCore s).edges.filter (fun r => r.eventId == ev.eventId) = new.reverse := by
    have hnewF : new.reverse.filter (fun r => r.eventId == ev.eventId) = new.reverse :=
      filter_event_all _ _ _ (fun x hx => hnew x (List.mem_reverse.mp hx))
    have holdF : old.reverse.filter (fun r => r.eventId == ev.eventId) = [] :=
      filter_event_none _ _ _ (fun x hx => hold x (List.mem_reverse.mp hx))
    simp [toCore, hedges, List.reverse_append, List.filter_append, hnewF, holdF]
  rw [htake, hfilter]

theorem sealChanges_claims (s : RecState) (ev : EventRow) (old new : List ClaimRow)
    (hclaims : s.claims = old ++ new)
    (hold : ∀ row ∈ old, row.eventId ≠ ev.eventId)
    (hnew : ∀ row ∈ new, row.eventId = ev.eventId) :
    (takeWhileEvent ev.eventId (fun r : ClaimRow => r.eventId) s.claims.reverse).map Change.claim =
      ((toCore s).claims.filter fun r => r.eventId == ev.eventId).map Change.claim := by
  have htake :
      takeWhileEvent ev.eventId (fun r : ClaimRow => r.eventId) s.claims.reverse = new.reverse := by
    rw [hclaims]
    exact takeWhileEvent_append_new _ _ old new hold hnew
  have hfilter :
      (toCore s).claims.filter (fun r => r.eventId == ev.eventId) = new.reverse := by
    have hnewF : new.reverse.filter (fun r => r.eventId == ev.eventId) = new.reverse :=
      filter_event_all _ _ _ (fun x hx => hnew x (List.mem_reverse.mp hx))
    have holdF : old.reverse.filter (fun r => r.eventId == ev.eventId) = [] :=
      filter_event_none _ _ _ (fun x hx => hold x (List.mem_reverse.mp hx))
    simp [toCore, hclaims, List.reverse_append, List.filter_append, hnewF, holdF]
  rw [htake, hfilter]

theorem sealChanges_eq_core (s : RecState) (ev : EventRow)
    (hlast : s.events.getLast? = some ev)
    (oldV newV : List VocabRow) (oldN newN : List NodeRow)
    (oldE newE : List EdgeRow) (oldC newC : List ClaimRow)
    (hvocab : s.vocab = oldV ++ newV)
    (hnodes : s.nodes = oldN ++ newN)
    (hedges : s.edges = oldE ++ newE)
    (hclaims : s.claims = oldC ++ newC)
    (holdV : ∀ row ∈ oldV, row.eventId ≠ ev.eventId)
    (hnewV : ∀ row ∈ newV, row.eventId = ev.eventId)
    (hgenV : ∀ row ∈ newV, row.eventId ≠ 1)
    (holdN : ∀ row ∈ oldN, row.eventId ≠ ev.eventId)
    (hnewN : ∀ row ∈ newN, row.eventId = ev.eventId)
    (holdE : ∀ row ∈ oldE, row.eventId ≠ ev.eventId)
    (hnewE : ∀ row ∈ newE, row.eventId = ev.eventId)
    (holdC : ∀ row ∈ oldC, row.eventId ≠ ev.eventId)
    (hnewC : ∀ row ∈ newC, row.eventId = ev.eventId) :
    mapLookup (sealChanges s).changesAt ev.eventId = some ((toCore s).changesAt ev.eventId) := by
  have hk := sealChanges_kinds s ev oldV newV hvocab holdV hnewV hgenV
  have hn := sealChanges_nodes s ev oldN newN hnodes holdN hnewN
  have he := sealChanges_edges s ev oldE newE hedges holdE hnewE
  have hc := sealChanges_claims s ev oldC newC hclaims holdC hnewC
  unfold sealChanges
  simp [hlast, GraphState.changesAt, hk, hn, he, hc, mapLookup_insert_eq]

theorem reachable_events_ne_nil (g : GraphState) (h : Reachable g) : g.events ≠ [] := by
  induction h with
  | init t0 =>
    simp [GraphState.init]
  | step s s' now op eid hs hstep ih =>
    have ⟨_, hev⟩ := step_event_id_and_clock s s' now op eid hstep
    simp [hev]

theorem reachable_next_id_fresh (s : RecState) (h : Reachable (toCore s)) :
    ∀ ev ∈ s.events, ev.eventId ≠ (toCore s).lastEventId + 1 := by
  intro ev hmem
  have hb : ev.eventId ≤ (toCore s).lastEventId := by
    have hw := reachable_wellFormed (toCore s) h
    have hmem' : ev ∈ (toCore s).events := by
      simpa [toCore] using List.mem_reverse.mpr hmem
    have hmono := hw.monotonicClock
    cases he : (toCore s).events with
    | nil =>
      exact (reachable_events_ne_nil (toCore s) h he).elim
    | cons head rest =>
      have hlast : (toCore s).lastEventId = head.eventId := by
        simp [GraphState.lastEventId, he]
      rw [hlast]
      have hmem'' : ev ∈ head :: rest := by
        simpa [he] using hmem'
      cases hmem'' with
      | head =>
        exact Nat.le_refl _
      | tail _ ht =>
        have hlt := monotonic_later_id_lt head rest (by simpa [he] using hmono) ev ht
        exact Nat.le_of_lt hlt
  have hlt : (toCore s).lastEventId < (toCore s).lastEventId + 1 :=
    Nat.lt_succ_self _
  have hne : ev.eventId < (toCore s).lastEventId + 1 := Nat.lt_of_le_of_lt hb hlt
  exact Nat.ne_of_lt hne

theorem kindExists_cons (g : GraphState) (row : VocabRow) (k : Kind) :
    ({ g with vocab := row :: g.vocab }).kindExists k =
      (row.kind == k || g.kindExists k) := by
  simp [GraphState.kindExists, List.any_cons]

theorem kindRetired_cons_add (g : GraphState) (row : VocabRow) (k : Kind)
    (h : row.action = .add) :
    ({ g with vocab := row :: g.vocab }).kindRetired k = g.kindRetired k := by
  simp [GraphState.kindRetired, List.any_cons, h]

theorem kindRetired_cons_retire (g : GraphState) (row : VocabRow) (k : Kind)
    (h : row.action = .retire) :
    ({ g with vocab := row :: g.vocab }).kindRetired k =
      ((row.kind == k) || g.kindRetired k) := by
  simp [GraphState.kindRetired, List.any_cons, h]

theorem filter_event_cons_ne {α : Type} (eidOf : α → EventId) (row : α) (rows : List α)
    (eid : EventId) (h : eidOf row ≠ eid) :
    (row :: rows).filter (fun x => eidOf x == eid) = rows.filter (fun x => eidOf x == eid) := by
  simp [beq_false_of_ne h]

theorem filter_event_cons_eq {α : Type} (eidOf : α → EventId) (row : α) (rows : List α)
    (eid : EventId) (h : eidOf row = eid)
    (hold : ∀ x ∈ rows, eidOf x ≠ eid) :
    (row :: rows).filter (fun x => eidOf x == eid) = [row] := by
  have hbeq : (eidOf row == eid) = true := by simp [h]
  have hrest : rows.filter (fun x => eidOf x == eid) = [] := filter_event_none eidOf eid rows hold
  simp [hbeq, hrest]

theorem changesAt_addKind (g : GraphState) (row : VocabRow) (eid : EventId)
    (hrow : row.eventId = g.lastEventId + 1)
    (hv : ∀ r ∈ g.vocab, r.eventId ≠ g.lastEventId + 1)
    (hn : ∀ r ∈ g.nodes, r.eventId ≠ g.lastEventId + 1)
    (he : ∀ r ∈ g.edges, r.eventId ≠ g.lastEventId + 1)
    (hc : ∀ r ∈ g.claims, r.eventId ≠ g.lastEventId + 1) :
    ({ g with vocab := row :: g.vocab }).changesAt eid =
      if eid = g.lastEventId + 1 then [Change.vocab row] else g.changesAt eid := by
  unfold GraphState.changesAt
  by_cases hid : eid = g.lastEventId + 1
  · subst hid
    have hvf := filter_event_cons_eq (fun r : VocabRow => r.eventId) row g.vocab
      (g.lastEventId + 1) hrow hv
    have hnf : g.nodes.filter (fun r => r.eventId == g.lastEventId + 1) = [] :=
      filter_event_none _ _ _ hn
    have hef : g.edges.filter (fun r => r.eventId == g.lastEventId + 1) = [] :=
      filter_event_none _ _ _ he
    have hcf : g.claims.filter (fun r => r.eventId == g.lastEventId + 1) = [] :=
      filter_event_none _ _ _ hc
    simp [hvf, hnf, hef, hcf]
  · have hne : row.eventId ≠ eid := by
      intro heq
      exact hid (heq.symm.trans hrow)
    have hvf := filter_event_cons_ne (fun r : VocabRow => r.eventId) row g.vocab eid hne
    simp [hid, hvf]

theorem old_core_event_ne (s : RecState) (h : Reachable (toCore s)) :
    (∀ r ∈ (toCore s).vocab, r.eventId ≠ (toCore s).lastEventId + 1) ∧
      (∀ r ∈ (toCore s).nodes, r.eventId ≠ (toCore s).lastEventId + 1) ∧
        (∀ r ∈ (toCore s).edges, r.eventId ≠ (toCore s).lastEventId + 1) ∧
          (∀ r ∈ (toCore s).claims, r.eventId ≠ (toCore s).lastEventId + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    have := reachable_vocab_event_le s h r ((vocabWire_mem s.vocab r).mp (by simpa [toCore] using hr))
    exact old_rows_event_ne (fun r : VocabRow => r.eventId) (toCore s).vocab
      (toCore s).lastEventId
      (fun x hx => reachable_vocab_event_le s h x ((vocabWire_mem s.vocab x).mp (by simpa [toCore] using hx)))
      r hr
  · intro r hr
    exact old_rows_event_ne (fun r : NodeRow => r.eventId) (toCore s).nodes
      (toCore s).lastEventId
      (fun x hx => (reachable_noDuplicateRows (toCore s) h).bounded (Change.node x) hx) r hr
  · intro r hr
    exact old_rows_event_ne (fun r : EdgeRow => r.eventId) (toCore s).edges
      (toCore s).lastEventId
      (fun x hx => (reachable_noDuplicateRows (toCore s) h).bounded (Change.edge x) hx) r hr
  · intro r hr
    exact old_rows_event_ne (fun r : ClaimRow => r.eventId) (toCore s).claims
      (toCore s).lastEventId
      (fun x hx => (reachable_noDuplicateRows (toCore s) h).bounded (Change.claim x) hx) r hr

theorem checkOp_addKind_guards (s : RecState) (now : Timestamp) (k : Kind)
    (hk : KindsRepresent s.index (toCore s)) :
    (checkOp s now (.addKind k)).isOk = (step (toCore s) now (.addKind k)).isOk := by
  have hret : kindRetiredQ s k = (toCore s).kindRetired k := (hk k).2
  have hex : kindExistsQ s k = (toCore s).kindExists k := by
    simpa [kindExistsQ] using (hk k).1
  simp [checkOp, step, nextEvent, nextEventRec_eq, hret, hex, Except.isOk]
  cases isReserved k <;> cases (toCore s).kindRetired k <;> cases (toCore s).kindExists k <;> rfl

theorem applyChecked_addKind_toCore (s : RecState) (now : Timestamp) (k : Kind)
    (h : Reachable (toCore s))
    (hev : checkOp s now (.addKind k) = .ok (nextEventRec s now)) :
    toCore (applyChecked s (nextEventRec s now) (.addKind k)) =
      { toCore s with
        events := nextEvent (toCore s) now :: (toCore s).events
        vocab :=
          { eventId := (nextEvent (toCore s) now).eventId, kind := k, action := .add,
            version := (toCore s).vocabVersion + 1 } :: (toCore s).vocab } := by
  let ev := nextEventRec s now
  let row : VocabRow :=
    { eventId := ev.eventId, kind := k, action := .add, version := vocabVersionRec s + 1 }
  have hne : row.eventId ≠ 1 := by
    have hpos := reachable_lastEventId_pos (toCore s) h
    have : ev.eventId = (toCore s).lastEventId + 1 := by
      simp [ev, nextEventRec, lastEventId_toCore]
    have hge : row.eventId ≥ 2 := by
      have hid : row.eventId = (toCore s).lastEventId + 1 := by
        simpa [row] using this
      rw [hid]
      exact Nat.succ_le_succ hpos
    intro hid
    rw [hid] at hge
    exact Nat.not_succ_le_self 1 hge
  have hver : vocabVersionRec s = (toCore s).vocabVersion := vocabVersion_toCore s h
  have hev' : ev = nextEvent (toCore s) now := nextEventRec_eq s now
  let sEv : RecState := { s with events := s.events ++ [ev], index := noteEvent s.index ev }
  have hrowVer : row.version = (toCore s).vocabVersion + 1 := by
    simp [row, hver]
  have htoEv : toCore sEv = { toCore s with events := ev :: (toCore s).events } :=
    toCore_push_event s ev
  let sVoc : RecState := { sEv with vocab := sEv.vocab ++ [row], index := noteVocab sEv.index row }
  have htoVoc : toCore sVoc = { toCore sEv with vocab := row :: (toCore sEv).vocab } :=
    toCore_push_vocab sEv row hne
  have happ : applyChecked s ev (.addKind k) = { sVoc with index := sealChanges sVoc } := by
    simp [applyChecked, ev, row, sEv, sVoc, vocabVersionRec]
  have hidx : toCore { sVoc with index := sealChanges sVoc } = toCore sVoc := by
    simp [toCore]
  rw [happ, hidx, htoVoc, htoEv]
  simp [hev', row, hrowVer, hver, nextEvent]

theorem addKind_kinds_represent (s : RecState) (k : Kind) (row : VocabRow)
    (hk : KindsRepresent s.index (toCore s))
    (hact : row.action = .add) (hkind : row.kind = k)
    (hfresh : (toCore s).kindExists k = false) :
    KindsRepresent (noteVocab s.index row)
      { toCore s with vocab := row :: (toCore s).vocab } := by
  intro k'
  have hnote : noteVocab s.index row = { s.index with kinds := mapInsert s.index.kinds row.kind false } := by
    simp [noteVocab, hact]
  rw [hnote]
  by_cases heq : k' = k
  · subst heq
    constructor
    · simp [mapLookup_insert_eq, hkind, kindExists_cons]
    · have : (mapLookup (mapInsert s.index.kinds row.kind false) k').getD false = false := by
        simp [mapLookup_insert_eq, hkind]
      have hr : ({ toCore s with vocab := row :: (toCore s).vocab }).kindRetired k' =
          (toCore s).kindRetired k' :=
        kindRetired_cons_add (toCore s) row k' hact
      have hex : (toCore s).kindExists k' = false := hfresh
      have hold : (toCore s).kindRetired k' = false := by
        cases hrk : (toCore s).kindRetired k' with
        | false =>
          rfl
        | true =>
          have hany : ((toCore s).vocab.any fun v => v.kind == k' && v.action == .retire) = true := by
            simpa [GraphState.kindRetired] using hrk
          rw [List.any_eq_true] at hany
          rcases hany with ⟨v, hv, hp⟩
          have hknd : v.kind = k' := by
            simp at hp
            exact hp.1
          have hexists : (toCore s).kindExists k' = true := by
            simp [GraphState.kindExists, List.any_eq_true]
            exact ⟨v, hv, by simp [hknd]⟩
          simp [hex] at hexists
      simp [this, hr, hold]
  · have hne : row.kind ≠ k' := by
      intro h
      exact heq (h.symm.trans hkind)
    constructor
    · have hl := mapLookup_insert_ne s.index.kinds row.kind k' false (Ne.symm hne)
      have hold := (hk k').1
      simp [hl, hold, kindExists_cons, beq_false_of_ne hne]
    · have hl := mapLookup_insert_ne s.index.kinds row.kind k' false (Ne.symm hne)
      have hold := (hk k').2
      have hr := kindRetired_cons_add (toCore s) row k' hact
      simp [hl, hold, hr]

theorem noteEvent_changes_other (idx : GraphIndex) (ev : EventRow) (eid : EventId)
    (h : eid ≠ ev.eventId) :
    mapLookup (noteEvent idx ev).changesAt eid = mapLookup idx.changesAt eid := by
  unfold noteEvent
  cases hl : mapLookup idx.changesAt ev.eventId with
  | none =>
    simp [mapLookup_insert_ne idx.changesAt ev.eventId eid [] h]
  | some xs =>
    simp

theorem sealChanges_changes_other (s : RecState) (ev : EventRow) (eid : EventId)
    (hlast : s.events.getLast? = some ev) (h : eid ≠ ev.eventId) :
    mapLookup (sealChanges s).changesAt eid = mapLookup s.index.changesAt eid := by
  unfold sealChanges
  simp [hlast, mapLookup_insert_ne s.index.changesAt ev.eventId eid _ h]

theorem vocabVersionRec_events (s : RecState) (events : List EventRow) (idx : GraphIndex) :
    vocabVersionRec { s with events := events, index := idx } = vocabVersionRec s := by
  simp [vocabVersionRec]

def addKindRow (s : RecState) (ev : EventRow) (k : Kind) : VocabRow :=
  { eventId := ev.eventId, kind := k, action := .add, version := vocabVersionRec s + 1 }

theorem applyChecked_addKind_eq (s : RecState) (ev : EventRow) (k : Kind) :
    applyChecked s ev (.addKind k) =
      { s with
        events := s.events ++ [ev]
        vocab := s.vocab ++ [addKindRow s ev k]
        index :=
          sealChanges
            { s with
              events := s.events ++ [ev]
              vocab := s.vocab ++ [addKindRow s ev k]
              index := noteVocab (noteEvent s.index ev) (addKindRow s ev k) } } := by
  unfold applyChecked
  have hv :
      vocabVersionRec
          { s with events := s.events ++ [ev], index := noteEvent s.index ev } =
        vocabVersionRec s :=
    vocabVersionRec_events s (s.events ++ [ev]) (noteEvent s.index ev)
  simp [addKindRow, hv]

theorem addKind_events (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.addKind k)).events = s.events ++ [ev] := by
  simp [applyChecked_addKind_eq]

theorem addKind_vocab (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.addKind k)).vocab = s.vocab ++ [addKindRow s ev k] := by
  simp [applyChecked_addKind_eq]

theorem addKind_nodes (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.addKind k)).nodes = s.nodes := by
  simp [applyChecked]

theorem addKind_edges (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.addKind k)).edges = s.edges := by
  simp [applyChecked]

theorem addKind_claims (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.addKind k)).claims = s.claims := by
  simp [applyChecked]

theorem noteEvent_kinds (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).kinds = idx.kinds := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> rfl

theorem sealChanges_kinds_eq (s : RecState) :
    (sealChanges s).kinds = s.index.kinds := by
  unfold sealChanges
  cases s.events.getLast? <;> rfl

theorem addKind_kinds (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.addKind k)).index.kinds = mapInsert s.index.kinds k false := by
  have hseal := sealChanges_kinds_eq
    { s with
      events := s.events ++ [ev]
      vocab := s.vocab ++ [addKindRow s ev k]
      index := noteVocab (noteEvent s.index ev) (addKindRow s ev k) }
  rw [applyChecked_addKind_eq]
  have hnote : (noteVocab (noteEvent s.index ev) (addKindRow s ev k)).kinds =
      mapInsert s.index.kinds k false := by
    simp [noteVocab, addKindRow, noteEvent_kinds]
  simpa [hseal] using hnote

theorem noteEvent_activeNodes (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).activeNodes = idx.activeNodes := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> rfl

theorem sealChanges_activeNodes (s : RecState) :
    (sealChanges s).activeNodes = s.index.activeNodes := by
  unfold sealChanges
  cases s.events.getLast? <;> rfl

theorem addKind_activeNodes (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.addKind k)).index.activeNodes = s.index.activeNodes := by
  rw [applyChecked_addKind_eq]
  simp [sealChanges_activeNodes, noteVocab, addKindRow, noteEvent_activeNodes]

theorem noteEvent_field_activeEdges (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).activeEdges = idx.activeEdges := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> rfl

theorem sealChanges_activeEdges (s : RecState) :
    (sealChanges s).activeEdges = s.index.activeEdges := by
  unfold sealChanges
  cases s.events.getLast? <;> rfl

theorem addKind_activeEdges (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.addKind k)).index.activeEdges = s.index.activeEdges := by
  rw [applyChecked_addKind_eq]
  simp [sealChanges_activeEdges, noteVocab, addKindRow, noteEvent_field_activeEdges]

theorem noteEvent_liveLeases (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).liveLeases = idx.liveLeases := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> rfl

theorem sealChanges_liveLeases (s : RecState) :
    (sealChanges s).liveLeases = s.index.liveLeases := by
  unfold sealChanges
  cases s.events.getLast? <;> rfl

theorem noteEvent_leasesByNode (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).leasesByNode = idx.leasesByNode := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> rfl

theorem sealChanges_leasesByNode (s : RecState) :
    (sealChanges s).leasesByNode = s.index.leasesByNode := by
  unfold sealChanges
  cases s.events.getLast? <;> rfl

theorem addKind_leasesByNode (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.addKind k)).index.leasesByNode = s.index.leasesByNode := by
  rw [applyChecked_addKind_eq]
  simp [sealChanges_leasesByNode, noteVocab, addKindRow, noteEvent_leasesByNode]

theorem addKind_liveLeases (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.addKind k)).index.liveLeases = s.index.liveLeases := by
  rw [applyChecked_addKind_eq]
  simp [sealChanges_liveLeases, noteVocab, addKindRow, noteEvent_liveLeases]

theorem sealChanges_claimLease (s : RecState) :
    (sealChanges s).claimLease = s.index.claimLease := by
  unfold sealChanges
  cases s.events.getLast? <;> rfl

theorem noteEvent_claimLease (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).claimLease = idx.claimLease := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> rfl

theorem sealChanges_claimHistory (s : RecState) :
    (sealChanges s).claimHistory = s.index.claimHistory := by
  unfold sealChanges
  cases s.events.getLast? <;> rfl

theorem noteEvent_claimHistory (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).claimHistory = idx.claimHistory := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> rfl

theorem addKind_claimLease (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.addKind k)).index.claimLease = s.index.claimLease := by
  rw [applyChecked_addKind_eq]
  simp [sealChanges_claimLease, noteVocab, addKindRow, noteEvent_claimLease]

theorem addKind_claimHistory (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.addKind k)).index.claimHistory = s.index.claimHistory := by
  rw [applyChecked_addKind_eq]
  simp [sealChanges_claimHistory, noteVocab, addKindRow, noteEvent_claimHistory]

theorem noteEvent_nodeExists (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).nodeExists = idx.nodeExists := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> rfl

theorem sealChanges_nodeExists (s : RecState) :
    (sealChanges s).nodeExists = s.index.nodeExists := by
  unfold sealChanges
  cases s.events.getLast? <;> rfl

theorem addKind_nodeExists (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.addKind k)).index.nodeExists = s.index.nodeExists := by
  rw [applyChecked_addKind_eq]
  simp [sealChanges_nodeExists, noteVocab, addKindRow, noteEvent_nodeExists]

theorem noteEvent_retiredNodes (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).retiredNodes = idx.retiredNodes := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> rfl

theorem sealChanges_retiredNodes (s : RecState) :
    (sealChanges s).retiredNodes = s.index.retiredNodes := by
  unfold sealChanges
  cases s.events.getLast? <;> rfl

theorem addKind_retiredNodes (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.addKind k)).index.retiredNodes = s.index.retiredNodes := by
  rw [applyChecked_addKind_eq]
  simp [sealChanges_retiredNodes, noteVocab, addKindRow, noteEvent_retiredNodes]

theorem noteEvent_edgeExists (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).edgeExists = idx.edgeExists := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> rfl

theorem sealChanges_edgeExists (s : RecState) :
    (sealChanges s).edgeExists = s.index.edgeExists := by
  unfold sealChanges
  cases s.events.getLast? <;> rfl

theorem addKind_edgeExists (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.addKind k)).index.edgeExists = s.index.edgeExists := by
  rw [applyChecked_addKind_eq]
  simp [sealChanges_edgeExists, noteVocab, addKindRow, noteEvent_edgeExists]

theorem noteEvent_retiredEdges (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).retiredEdges = idx.retiredEdges := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> rfl

theorem sealChanges_retiredEdges (s : RecState) :
    (sealChanges s).retiredEdges = s.index.retiredEdges := by
  unfold sealChanges
  cases s.events.getLast? <;> rfl

theorem addKind_retiredEdges (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.addKind k)).index.retiredEdges = s.index.retiredEdges := by
  rw [applyChecked_addKind_eq]
  simp [sealChanges_retiredEdges, noteVocab, addKindRow, noteEvent_retiredEdges]

theorem noteEvent_claimExists (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).claimExists = idx.claimExists := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> rfl

theorem sealChanges_claimExists (s : RecState) :
    (sealChanges s).claimExists = s.index.claimExists := by
  unfold sealChanges
  cases s.events.getLast? <;> rfl

theorem addKind_claimExists (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.addKind k)).index.claimExists = s.index.claimExists := by
  rw [applyChecked_addKind_eq]
  simp [sealChanges_claimExists, noteVocab, addKindRow, noteEvent_claimExists]

theorem noteEvent_retiredClaims (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).retiredClaims = idx.retiredClaims := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> rfl

theorem sealChanges_retiredClaims (s : RecState) :
    (sealChanges s).retiredClaims = s.index.retiredClaims := by
  unfold sealChanges
  cases s.events.getLast? <;> rfl

theorem addKind_retiredClaims (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.addKind k)).index.retiredClaims = s.index.retiredClaims := by
  rw [applyChecked_addKind_eq]
  simp [sealChanges_retiredClaims, noteVocab, addKindRow, noteEvent_retiredClaims]

theorem noteEvent_edgesFrom (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).edgesFrom = idx.edgesFrom := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> rfl

theorem sealChanges_edgesFrom (s : RecState) :
    (sealChanges s).edgesFrom = s.index.edgesFrom := by
  unfold sealChanges
  cases s.events.getLast? <;> rfl

theorem addKind_edgesFrom (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.addKind k)).index.edgesFrom = s.index.edgesFrom := by
  rw [applyChecked_addKind_eq]
  simp [sealChanges_edgesFrom, noteVocab, addKindRow, noteEvent_edgesFrom]

theorem noteEvent_edgesTo (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).edgesTo = idx.edgesTo := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> rfl

theorem sealChanges_edgesTo (s : RecState) :
    (sealChanges s).edgesTo = s.index.edgesTo := by
  unfold sealChanges
  cases s.events.getLast? <;> rfl

theorem addKind_edgesTo (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.addKind k)).index.edgesTo = s.index.edgesTo := by
  rw [applyChecked_addKind_eq]
  simp [sealChanges_edgesTo, noteVocab, addKindRow, noteEvent_edgesTo]

theorem addKind_preserves (s : RecState) (now : Timestamp) (k : Kind)
    (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s)
    (hok : (checkOp s now (.addKind k)).isOk = true) :
    IndexRepresents (applyChecked s (nextEventRec s now) (.addKind k)) ∧
      ∃ eid g',
        step (toCore s) now (.addKind k) = .ok (eid, g') ∧
          toCore (applyChecked s (nextEventRec s now) (.addKind k)) = g' := by
  have hcheck : checkOp s now (.addKind k) = .ok (nextEventRec s now) := by
    cases hc : checkOp s now (.addKind k) with
    | error err =>
      have : (Except.error err : Except CheckErr EventRow).isOk = false := rfl
      simp [hc, this] at hok
    | ok ev =>
      have hev : ev = nextEventRec s now := by
        simp [checkOp] at hc
        cases hr : isReserved k
        · simp [hr] at hc
          cases hrt : kindRetiredQ s k
          · simp [hrt] at hc
            cases hx : kindExistsQ s k
            · simp [hx] at hc
              exact hc.symm
            · simp [hx] at hc
          · simp [hrt] at hc
        · simp [hr] at hc
      simp [hev]
  have hfreshQ : kindExistsQ s k = false := by
    simp [checkOp] at hcheck
    cases hr : isReserved k
    · simp [hr] at hcheck
      cases hrt : kindRetiredQ s k
      · simp [hrt] at hcheck
        cases hx : kindExistsQ s k
        · rfl
        · simp [hx] at hcheck
      · simp [hrt] at hcheck
    · simp [hr] at hcheck
  have hfresh : (toCore s).kindExists k = false := by
    have hex : kindExistsQ s k = (toCore s).kindExists k := by
      simpa [kindExistsQ] using (hrep.1 k).1
    simpa [hex] using hfreshQ
  let ev := nextEventRec s now
  let row := addKindRow s ev k
  let s' := applyChecked s ev (.addKind k)
  have hto := applyChecked_addKind_toCore s now k hreach hcheck
  have hrowEq : row =
      { eventId := (nextEvent (toCore s) now).eventId, kind := k, action := .add,
        version := (toCore s).vocabVersion + 1 } := by
    have hver := vocabVersion_toCore s hreach
    have hev := nextEventRec_eq s now
    simp [row, addKindRow, ev, hev, hver]
  have hcore :
      step (toCore s) now (.addKind k) =
        .ok ((nextEvent (toCore s) now).eventId, toCore s') := by
    have hres : isReserved k = false := by
      simp [checkOp] at hcheck
      cases hr : isReserved k
      · rfl
      · simp [hr] at hcheck
    have hret : (toCore s).kindRetired k = false := by
      have hretQ : kindRetiredQ s k = false := by
        simp [checkOp, hres] at hcheck
        cases hrt : kindRetiredQ s k
        · rfl
        · simp [hrt] at hcheck
      have : kindRetiredQ s k = (toCore s).kindRetired k := (hrep.1 k).2
      simpa [this] using hretQ
    simp [step, hres, hret, hfresh]
    simpa [s', ev, hrowEq] using hto.symm
  refine ⟨?_, ⟨(nextEvent (toCore s) now).eventId, toCore s', hcore, rfl⟩⟩
  have hne : row.eventId ≠ 1 := by
    have hpos := reachable_lastEventId_pos (toCore s) hreach
    have hid : row.eventId = (toCore s).lastEventId + 1 := by
      simp [row, addKindRow, ev, nextEventRec, lastEventId_toCore]
    have hge : row.eventId ≥ 2 := by
      rw [hid]
      exact Nat.succ_le_succ hpos
    intro h1
    rw [h1] at hge
    exact Nat.not_succ_le_self 1 hge
  have hidEv : ev.eventId = (toCore s).lastEventId + 1 := by
    simp [ev, nextEventRec, lastEventId_toCore]
  have holdV : ∀ r ∈ s.vocab, r.eventId ≠ ev.eventId := by
    intro r hr
    rw [hidEv]
    exact old_rows_event_ne (fun r : VocabRow => r.eventId) s.vocab (toCore s).lastEventId
      (reachable_vocab_event_le s hreach) r hr
  have holdN : ∀ r ∈ s.nodes, r.eventId ≠ ev.eventId := by
    intro r hr
    rw [hidEv]
    exact old_rows_event_ne (fun r : NodeRow => r.eventId) s.nodes (toCore s).lastEventId
      (reachable_node_event_le s hreach) r hr
  have holdE : ∀ r ∈ s.edges, r.eventId ≠ ev.eventId := by
    intro r hr
    rw [hidEv]
    exact old_rows_event_ne (fun r : EdgeRow => r.eventId) s.edges (toCore s).lastEventId
      (reachable_edge_event_le s hreach) r hr
  have holdC : ∀ r ∈ s.claims, r.eventId ≠ ev.eventId := by
    intro r hr
    rw [hidEv]
    exact old_rows_event_ne (fun r : ClaimRow => r.eventId) s.claims (toCore s).lastEventId
      (reachable_claim_event_le s hreach) r hr
  let sVoc : RecState :=
    { s with
      events := s.events ++ [ev]
      vocab := s.vocab ++ [row]
      index := noteVocab (noteEvent s.index ev) row }
  have hlast : sVoc.events.getLast? = some ev := by
    simp [sVoc, List.getLast?_concat]
  have hnewV : ∀ r ∈ [row], r.eventId = ev.eventId := by
    intro r hr
    simp at hr
    simp [hr, row, addKindRow]
  have hgenV : ∀ r ∈ [row], r.eventId ≠ 1 := by
    intro r hr
    simp at hr
    simpa [hr] using hne
  have hseal :=
    sealChanges_eq_core sVoc ev hlast s.vocab [row] s.nodes [] s.edges [] s.claims []
      (by simp [sVoc]) (by simp [sVoc]) (by simp [sVoc]) (by simp [sVoc])
      holdV hnewV hgenV holdN (by intro r hr; cases hr) holdE (by intro r hr; cases hr)
      holdC (by intro r hr; cases hr)
  have hs' : s' = { sVoc with index := sealChanges sVoc } := by
    simp [s', sVoc, row, applyChecked_addKind_eq]
  have hto' : toCore s' =
      { toCore s with events := ev :: (toCore s).events, vocab := row :: (toCore s).vocab } := by
    simpa [s', ev, nextEventRec_eq, hrowEq] using hto
  have hkinds : KindsRepresent s'.index (toCore s') := by
    have hnote := addKind_kinds_represent s k row hrep.1 rfl rfl hfresh
    have hidx : s'.index.kinds = (noteVocab s.index row).kinds := by
      have hk := addKind_kinds s ev k
      simp [s', hk, noteVocab, row, addKindRow]
    intro k'
    have hk := hnote k'
    constructor
    · have hk1 := hk.1
      have hv : (toCore s').vocab = row :: (toCore s).vocab := by
        simp [hto']
      simp [GraphState.kindExists, hidx, hv] at hk1 ⊢
      exact hk1
    · have hk2 := hk.2
      have hv : (toCore s').vocab = row :: (toCore s).vocab := by
        simp [hto']
      simp [GraphState.kindRetired, hidx, hv] at hk2 ⊢
      exact hk2
  have hslots : SlotsRepresentIndex s'.index s' := by
    rcases hrep.2.1 with ⟨hn, he⟩
    refine ⟨?_, ?_⟩
    · simpa [SlotsRepresentIndex, addKind_activeNodes, addKind_nodes, s', ev] using hn
    · have hnodes' : s'.nodes = s.nodes := addKind_nodes s ev k
      simpa [addKind_activeEdges, addKind_edges, hnodes', s', ev] using he
  have hsets : SetsRepresent s'.index (toCore s') := by
    rcases hrep.2.2.2.1 with ⟨h1, h2, h3, h4, h5, h6⟩
    have hnodes : (toCore s').nodes = (toCore s).nodes := by simp [hto']
    have hedges : (toCore s').edges = (toCore s).edges := by simp [hto']
    have hclaims : (toCore s').claims = (toCore s).claims := by simp [hto']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro nid
      simpa [addKind_nodeExists, s', ev, hnodes, GraphState.nodeExists] using h1 nid
    · intro nid
      simpa [addKind_retiredNodes, s', ev, hnodes, GraphState.nodeRetired] using h2 nid
    · intro eid
      simpa [addKind_edgeExists, s', ev, hedges, GraphState.edgeExists] using h3 eid
    · intro eid
      simpa [addKind_retiredEdges, s', ev, hedges, GraphState.edgeRetired] using h4 eid
    · intro cid
      simpa [addKind_claimExists, s', ev, hclaims, GraphState.claimExists] using h5 cid
    · intro cid
      simpa [addKind_retiredClaims, s', ev, hclaims, GraphState.claimRetired] using h6 cid
  have hclaimsRep : ClaimsRepresent s'.index s' := by
    have hc := hrep.2.2.2.2.1
    have hidx :
        s'.index.claimExists = s.index.claimExists ∧
          s'.index.retiredClaims = s.index.retiredClaims ∧
            s'.index.claimLease = s.index.claimLease ∧
              s'.index.claimHistory = s.index.claimHistory ∧
                s'.index.liveLeases = s.index.liveLeases ∧
                  s'.index.leasesByNode = s.index.leasesByNode := by
      simp [addKind_claimExists, addKind_retiredClaims, addKind_claimLease, addKind_claimHistory,
        addKind_liveLeases, addKind_leasesByNode, s', ev]
    have hclaims' : s'.claims = s.claims := addKind_claims s ev k
    have hnodes' : (toCore s').nodes = (toCore s).nodes := by simp [hto']
    have hclaimsCore : (toCore s').claims = (toCore s).claims := by simp [hto']
    rcases hc with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro cid
      simpa [hidx, hclaimsCore, GraphState.claimExists] using h1 cid
    · intro cid
      simpa [hidx, hclaimsCore, GraphState.claimRetired] using h2 cid
    · intro cid
      have := h3 cid
      simp [claimLeaseRow, hidx, hclaims', GraphState.claimLease, hclaimsCore] at this ⊢
      exact this
    · intro nid
      simpa [hidx, hclaims'] using h4 nid
    · have hnr : (toCore s').nodeRetired = (toCore s).nodeRetired := by
        funext nid
        simp [GraphState.nodeRetired, hnodes']
      simpa [LeasesCanonical, hidx, hclaims', hnr] using h5
    · intro cid i hlook
      have := h6 cid i (by simpa [hidx] using hlook)
      simpa [hclaims'] using this
    · intro nid
      have hnr : (toCore s').nodeRetired = (toCore s).nodeRetired := by
        funext n
        simp [GraphState.nodeRetired, hnodes']
      simpa [hidx, hclaims', hnr] using h7 nid
  have hfrom : EdgesFromRepresent s'.index s' := by
    intro nid
    have hold := hrep.2.2.2.2.2.1 nid
    have hedges : s'.edges = s.edges := addKind_edges s ev k
    have hnodes : s'.nodes = s.nodes := addKind_nodes s ev k
    have hmap : s'.index.edgesFrom = s.index.edgesFrom := addKind_edgesFrom s ev k
    simpa [EdgesFromRepresent, edgeFromRows, hmap, hedges, hnodes] using hold
  have htoE : EdgesToRepresent s'.index s' := by
    intro nid
    have hold := hrep.2.2.2.2.2.2.1 nid
    have hedges : s'.edges = s.edges := addKind_edges s ev k
    have hnodes : s'.nodes = s.nodes := addKind_nodes s ev k
    have hmap : s'.index.edgesTo = s.index.edgesTo := addKind_edgesTo s ev k
    simpa [EdgesToRepresent, edgeToRows, hmap, hedges, hnodes] using hold
  have hchanges : ChangesRepresent s'.index (toCore s') := by
    intro eid
    by_cases hid : eid = ev.eventId
    · subst hid
      have hlook :
          mapLookup s'.index.changesAt ev.eventId = some ((toCore sVoc).changesAt ev.eventId) := by
        simpa [hs'] using hseal
      have hsame : toCore sVoc = toCore s' := by
        simp [hs', toCore]
      simp [ChangesRepresent, hlook, hsame]
    · have hnoteCh : (noteVocab (noteEvent s.index ev) row).changesAt =
          (noteEvent s.index ev).changesAt := by
        simp [noteVocab, row, addKindRow]
      have holdLook : mapLookup s'.index.changesAt eid = mapLookup s.index.changesAt eid := by
        have h3 : mapLookup (sealChanges sVoc).changesAt eid = mapLookup sVoc.index.changesAt eid :=
          sealChanges_changes_other sVoc ev eid hlast hid
        have h1 := noteEvent_changes_other s.index ev eid hid
        simp [hs', h3, sVoc, hnoteCh, h1]
      have holdRep := hrep.2.2.1 eid
      have hbound := old_core_event_ne s hreach
      have hrowId : row.eventId = (toCore s).lastEventId + 1 := by
        simp [row, addKindRow, hidEv]
      have hframe :=
        changesAt_addKind (toCore s) row eid hrowId hbound.1 hbound.2.1 hbound.2.2.1 hbound.2.2.2
      have hneId : eid ≠ (toCore s).lastEventId + 1 := by
        intro heq
        exact hid (by simp [hidEv, heq])
      have hcoreCh : (toCore s').changesAt eid = (toCore s).changesAt eid := by
        have hf := hframe
        simp [hneId] at hf
        simpa [hto', GraphState.changesAt] using hf
      simp [holdLook, holdRep, hcoreCh]
  have hby : ActiveNodesByIdRepresent s'.index s' := by
    refine activeNodesById_frame s s' (addKind_nodes s ev k) ?_ hrep.2.2.2.2.2.2.2
    simp [s', applyChecked_addKind_eq, sealChanges_activeNodesById, noteVocab_activeNodesById,
      noteEvent_activeNodesById]
  exact ⟨hkinds, hslots, hchanges, hsets, hclaimsRep, hfrom, htoE, hby⟩

theorem checkOp_retireKind_guards (s : RecState) (now : Timestamp) (k : Kind)
    (hk : KindsRepresent s.index (toCore s)) :
    (checkOp s now (.retireKind k)).isOk = (step (toCore s) now (.retireKind k)).isOk := by
  have hret : kindRetiredQ s k = (toCore s).kindRetired k := (hk k).2
  have hex : kindExistsQ s k = (toCore s).kindExists k := by
    simpa [kindExistsQ] using (hk k).1
  simp [checkOp, step, nextEvent, nextEventRec_eq, hret, hex, Except.isOk]
  cases isSeedKind k <;> cases (toCore s).kindExists k <;> cases (toCore s).kindRetired k <;> rfl

def retireKindRow (s : RecState) (ev : EventRow) (k : Kind) : VocabRow :=
  { eventId := ev.eventId, kind := k, action := .retire, version := vocabVersionRec s + 1 }

theorem applyChecked_retireKind_eq (s : RecState) (ev : EventRow) (k : Kind) :
    applyChecked s ev (.retireKind k) =
      { s with
        events := s.events ++ [ev]
        vocab := s.vocab ++ [retireKindRow s ev k]
        index :=
          sealChanges
            { s with
              events := s.events ++ [ev]
              vocab := s.vocab ++ [retireKindRow s ev k]
              index := noteVocab (noteEvent s.index ev) (retireKindRow s ev k) } } := by
  unfold applyChecked
  have hv :
      vocabVersionRec
          { s with events := s.events ++ [ev], index := noteEvent s.index ev } =
        vocabVersionRec s :=
    vocabVersionRec_events s (s.events ++ [ev]) (noteEvent s.index ev)
  simp [retireKindRow, hv]

theorem retireKind_nodes (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.retireKind k)).nodes = s.nodes := by
  simp [applyChecked_retireKind_eq]

theorem retireKind_edges (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.retireKind k)).edges = s.edges := by
  simp [applyChecked_retireKind_eq]

theorem retireKind_claims (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.retireKind k)).claims = s.claims := by
  simp [applyChecked_retireKind_eq]

theorem retireKind_kinds (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.retireKind k)).index.kinds = mapInsert s.index.kinds k true := by
  have hseal := sealChanges_kinds_eq
    { s with
      events := s.events ++ [ev]
      vocab := s.vocab ++ [retireKindRow s ev k]
      index := noteVocab (noteEvent s.index ev) (retireKindRow s ev k) }
  rw [applyChecked_retireKind_eq]
  have hnote : (noteVocab (noteEvent s.index ev) (retireKindRow s ev k)).kinds =
      mapInsert s.index.kinds k true := by
    simp [noteVocab, retireKindRow, noteEvent_kinds]
  simpa [hseal] using hnote

theorem retireKind_activeNodes (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.retireKind k)).index.activeNodes = s.index.activeNodes := by
  rw [applyChecked_retireKind_eq]
  simp [sealChanges_activeNodes, noteVocab, retireKindRow, noteEvent_activeNodes]

theorem retireKind_activeEdges (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.retireKind k)).index.activeEdges = s.index.activeEdges := by
  rw [applyChecked_retireKind_eq]
  simp [sealChanges_activeEdges, noteVocab, retireKindRow, noteEvent_field_activeEdges]

theorem retireKind_liveLeases (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.retireKind k)).index.liveLeases = s.index.liveLeases := by
  rw [applyChecked_retireKind_eq]
  simp [sealChanges_liveLeases, noteVocab, retireKindRow, noteEvent_liveLeases]

theorem retireKind_leasesByNode (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.retireKind k)).index.leasesByNode = s.index.leasesByNode := by
  rw [applyChecked_retireKind_eq]
  simp [sealChanges_leasesByNode, noteVocab, retireKindRow, noteEvent_leasesByNode]

theorem retireKind_claimLease (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.retireKind k)).index.claimLease = s.index.claimLease := by
  rw [applyChecked_retireKind_eq]
  simp [sealChanges_claimLease, noteVocab, retireKindRow, noteEvent_claimLease]

theorem retireKind_claimHistory (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.retireKind k)).index.claimHistory = s.index.claimHistory := by
  rw [applyChecked_retireKind_eq]
  simp [sealChanges_claimHistory, noteVocab, retireKindRow, noteEvent_claimHistory]

theorem retireKind_nodeExists (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.retireKind k)).index.nodeExists = s.index.nodeExists := by
  rw [applyChecked_retireKind_eq]
  simp [sealChanges_nodeExists, noteVocab, retireKindRow, noteEvent_nodeExists]

theorem retireKind_retiredNodes (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.retireKind k)).index.retiredNodes = s.index.retiredNodes := by
  rw [applyChecked_retireKind_eq]
  simp [sealChanges_retiredNodes, noteVocab, retireKindRow, noteEvent_retiredNodes]

theorem retireKind_edgeExists (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.retireKind k)).index.edgeExists = s.index.edgeExists := by
  rw [applyChecked_retireKind_eq]
  simp [sealChanges_edgeExists, noteVocab, retireKindRow, noteEvent_edgeExists]

theorem retireKind_retiredEdges (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.retireKind k)).index.retiredEdges = s.index.retiredEdges := by
  rw [applyChecked_retireKind_eq]
  simp [sealChanges_retiredEdges, noteVocab, retireKindRow, noteEvent_retiredEdges]

theorem retireKind_claimExists (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.retireKind k)).index.claimExists = s.index.claimExists := by
  rw [applyChecked_retireKind_eq]
  simp [sealChanges_claimExists, noteVocab, retireKindRow, noteEvent_claimExists]

theorem retireKind_retiredClaims (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.retireKind k)).index.retiredClaims = s.index.retiredClaims := by
  rw [applyChecked_retireKind_eq]
  simp [sealChanges_retiredClaims, noteVocab, retireKindRow, noteEvent_retiredClaims]

theorem retireKind_edgesFrom (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.retireKind k)).index.edgesFrom = s.index.edgesFrom := by
  rw [applyChecked_retireKind_eq]
  simp [sealChanges_edgesFrom, noteVocab, retireKindRow, noteEvent_edgesFrom]

theorem retireKind_edgesTo (s : RecState) (ev : EventRow) (k : Kind) :
    (applyChecked s ev (.retireKind k)).index.edgesTo = s.index.edgesTo := by
  rw [applyChecked_retireKind_eq]
  simp [sealChanges_edgesTo, noteVocab, retireKindRow, noteEvent_edgesTo]

theorem applyChecked_retireKind_toCore (s : RecState) (now : Timestamp) (k : Kind)
    (h : Reachable (toCore s))
    (hev : checkOp s now (.retireKind k) = .ok (nextEventRec s now)) :
    toCore (applyChecked s (nextEventRec s now) (.retireKind k)) =
      { toCore s with
        events := nextEvent (toCore s) now :: (toCore s).events
        vocab :=
          { eventId := (nextEvent (toCore s) now).eventId, kind := k, action := .retire,
            version := (toCore s).vocabVersion + 1 } :: (toCore s).vocab } := by
  let ev := nextEventRec s now
  let row := retireKindRow s ev k
  have hne : row.eventId ≠ 1 := by
    have hpos := reachable_lastEventId_pos (toCore s) h
    have hid : row.eventId = (toCore s).lastEventId + 1 := by
      simp [row, retireKindRow, ev, nextEventRec, lastEventId_toCore]
    have hge : row.eventId ≥ 2 := by
      rw [hid]
      exact Nat.succ_le_succ hpos
    intro h1
    rw [h1] at hge
    exact Nat.not_succ_le_self 1 hge
  have hver : vocabVersionRec s = (toCore s).vocabVersion := vocabVersion_toCore s h
  have hev' : ev = nextEvent (toCore s) now := nextEventRec_eq s now
  have happ := applyChecked_retireKind_eq s ev k
  let sEv : RecState := { s with events := s.events ++ [ev], index := noteEvent s.index ev }
  have htoEv : toCore sEv = { toCore s with events := ev :: (toCore s).events } := by
    simp [sEv, toCore]
  let sVoc : RecState := { sEv with vocab := sEv.vocab ++ [row], index := noteVocab sEv.index row }
  have htoVoc : toCore sVoc = { toCore sEv with vocab := row :: (toCore sEv).vocab } :=
    toCore_push_vocab sEv row hne
  have hsame : toCore (applyChecked s ev (.retireKind k)) = toCore sVoc := by
    simp [happ, sVoc, sEv, toCore, row]
  rw [hsame, htoVoc, htoEv]
  simp [hev', row, retireKindRow, hver, nextEvent]

theorem retireKind_kinds_represent (s : RecState) (k : Kind) (row : VocabRow)
    (hk : KindsRepresent s.index (toCore s))
    (hact : row.action = .retire) (hkind : row.kind = k)
    (hexists : (toCore s).kindExists k = true) :
    KindsRepresent (noteVocab s.index row)
      { toCore s with vocab := row :: (toCore s).vocab } := by
  intro k'
  have hnote : noteVocab s.index row = { s.index with kinds := mapInsert s.index.kinds row.kind true } := by
    simp [noteVocab, hact]
  rw [hnote]
  by_cases heq : k' = k
  · subst heq
    constructor
    · simp [mapLookup_insert_eq, hkind, kindExists_cons, hexists]
    · simp [mapLookup_insert_eq, hkind, kindRetired_cons_retire (toCore s) row k' hact]
  · have hne : row.kind ≠ k' := by
      intro h
      exact heq (h.symm.trans hkind)
    constructor
    · have hl := mapLookup_insert_ne s.index.kinds row.kind k' true (Ne.symm hne)
      have hold := (hk k').1
      simp [hl, hold, kindExists_cons, beq_false_of_ne hne]
    · have hl := mapLookup_insert_ne s.index.kinds row.kind k' true (Ne.symm hne)
      have hold := (hk k').2
      have hr := kindRetired_cons_retire (toCore s) row k' hact
      simp [hl, hold, hr, beq_false_of_ne hne]

theorem retireKind_preserves (s : RecState) (now : Timestamp) (k : Kind)
    (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s)
    (hok : (checkOp s now (.retireKind k)).isOk = true) :
    IndexRepresents (applyChecked s (nextEventRec s now) (.retireKind k)) ∧
      ∃ eid g',
        step (toCore s) now (.retireKind k) = .ok (eid, g') ∧
          toCore (applyChecked s (nextEventRec s now) (.retireKind k)) = g' := by
  have hcheck : checkOp s now (.retireKind k) = .ok (nextEventRec s now) := by
    cases hc : checkOp s now (.retireKind k) with
    | error err =>
      have : (Except.error err : Except CheckErr EventRow).isOk = false := rfl
      simp [hc, this] at hok
    | ok ev =>
      have hev : ev = nextEventRec s now := by
        simp [checkOp] at hc
        cases hs : isSeedKind k
        · simp [hs] at hc
          cases hx : kindExistsQ s k
          · simp [hx] at hc
          · simp [hx] at hc
            cases hrt : kindRetiredQ s k
            · simp [hrt] at hc
              exact hc.symm
            · simp [hrt] at hc
        · simp [hs] at hc
      simp [hev]
  have hexistsQ : kindExistsQ s k = true := by
    simp [checkOp] at hcheck
    cases hs : isSeedKind k
    · simp [hs] at hcheck
      cases hx : kindExistsQ s k
      · simp [hx] at hcheck
      · rfl
    · simp [hs] at hcheck
  have hretQ : kindRetiredQ s k = false := by
    simp [checkOp] at hcheck
    cases hs : isSeedKind k
    · simp [hs] at hcheck
      cases hx : kindExistsQ s k
      · simp [hx] at hcheck
      · simp [hx] at hcheck
        cases hrt : kindRetiredQ s k
        · rfl
        · simp [hrt] at hcheck
    · simp [hs] at hcheck
  have hexists : (toCore s).kindExists k = true := by
    have hex : kindExistsQ s k = (toCore s).kindExists k := by
      simpa [kindExistsQ] using (hrep.1 k).1
    simpa [hex] using hexistsQ
  have hret : (toCore s).kindRetired k = false := by
    have : kindRetiredQ s k = (toCore s).kindRetired k := (hrep.1 k).2
    simpa [this] using hretQ
  let ev := nextEventRec s now
  let row := retireKindRow s ev k
  let s' := applyChecked s ev (.retireKind k)
  have hto := applyChecked_retireKind_toCore s now k hreach hcheck
  have hrowEq : row =
      { eventId := (nextEvent (toCore s) now).eventId, kind := k, action := .retire,
        version := (toCore s).vocabVersion + 1 } := by
    have hver := vocabVersion_toCore s hreach
    have hev := nextEventRec_eq s now
    simp [row, retireKindRow, ev, hev, hver]
  have hcore :
      step (toCore s) now (.retireKind k) =
        .ok ((nextEvent (toCore s) now).eventId, toCore s') := by
    have hseed : isSeedKind k = false := by
      simp [checkOp] at hcheck
      cases hs : isSeedKind k
      · rfl
      · simp [hs] at hcheck
    simp [step, hseed, hexists, hret]
    simpa [s', ev, hrowEq] using hto.symm
  refine ⟨?_, ⟨(nextEvent (toCore s) now).eventId, toCore s', hcore, rfl⟩⟩
  have hne : row.eventId ≠ 1 := by
    have hpos := reachable_lastEventId_pos (toCore s) hreach
    have hid : row.eventId = (toCore s).lastEventId + 1 := by
      simp [row, retireKindRow, ev, nextEventRec, lastEventId_toCore]
    have hge : row.eventId ≥ 2 := by
      rw [hid]
      exact Nat.succ_le_succ hpos
    intro h1
    rw [h1] at hge
    exact Nat.not_succ_le_self 1 hge
  have hidEv : ev.eventId = (toCore s).lastEventId + 1 := by
    simp [ev, nextEventRec, lastEventId_toCore]
  have holdV : ∀ r ∈ s.vocab, r.eventId ≠ ev.eventId := by
    intro r hr
    rw [hidEv]
    exact old_rows_event_ne (fun r : VocabRow => r.eventId) s.vocab (toCore s).lastEventId
      (reachable_vocab_event_le s hreach) r hr
  have holdN : ∀ r ∈ s.nodes, r.eventId ≠ ev.eventId := by
    intro r hr
    rw [hidEv]
    exact old_rows_event_ne (fun r : NodeRow => r.eventId) s.nodes (toCore s).lastEventId
      (reachable_node_event_le s hreach) r hr
  have holdE : ∀ r ∈ s.edges, r.eventId ≠ ev.eventId := by
    intro r hr
    rw [hidEv]
    exact old_rows_event_ne (fun r : EdgeRow => r.eventId) s.edges (toCore s).lastEventId
      (reachable_edge_event_le s hreach) r hr
  have holdC : ∀ r ∈ s.claims, r.eventId ≠ ev.eventId := by
    intro r hr
    rw [hidEv]
    exact old_rows_event_ne (fun r : ClaimRow => r.eventId) s.claims (toCore s).lastEventId
      (reachable_claim_event_le s hreach) r hr
  let sVoc : RecState :=
    { s with
      events := s.events ++ [ev]
      vocab := s.vocab ++ [row]
      index := noteVocab (noteEvent s.index ev) row }
  have hlast : sVoc.events.getLast? = some ev := by
    simp [sVoc, List.getLast?_concat]
  have hnewV : ∀ r ∈ [row], r.eventId = ev.eventId := by
    intro r hr
    simp at hr
    simp [hr, row, retireKindRow]
  have hgenV : ∀ r ∈ [row], r.eventId ≠ 1 := by
    intro r hr
    simp at hr
    simpa [hr] using hne
  have hseal :=
    sealChanges_eq_core sVoc ev hlast s.vocab [row] s.nodes [] s.edges [] s.claims []
      (by simp [sVoc]) (by simp [sVoc]) (by simp [sVoc]) (by simp [sVoc])
      holdV hnewV hgenV holdN (by intro r hr; cases hr) holdE (by intro r hr; cases hr)
      holdC (by intro r hr; cases hr)
  have hs' : s' = { sVoc with index := sealChanges sVoc } := by
    simp [s', sVoc, row, applyChecked_retireKind_eq]
  have hto' : toCore s' =
      { toCore s with events := ev :: (toCore s).events, vocab := row :: (toCore s).vocab } := by
    simpa [s', ev, nextEventRec_eq, hrowEq] using hto
  have hkinds : KindsRepresent s'.index (toCore s') := by
    have hnote := retireKind_kinds_represent s k row hrep.1 rfl rfl hexists
    have hidx : s'.index.kinds = (noteVocab s.index row).kinds := by
      have hk := retireKind_kinds s ev k
      simp [s', hk, noteVocab, row, retireKindRow]
    intro k'
    have hk := hnote k'
    constructor
    · have hk1 := hk.1
      have hv : (toCore s').vocab = row :: (toCore s).vocab := by
        simp [hto']
      simp [GraphState.kindExists, hidx, hv] at hk1 ⊢
      exact hk1
    · have hk2 := hk.2
      have hv : (toCore s').vocab = row :: (toCore s).vocab := by
        simp [hto']
      simp [GraphState.kindRetired, hidx, hv] at hk2 ⊢
      exact hk2
  have hslots : SlotsRepresentIndex s'.index s' := by
    rcases hrep.2.1 with ⟨hn, he⟩
    refine ⟨?_, ?_⟩
    · simpa [SlotsRepresentIndex, retireKind_activeNodes, retireKind_nodes, s', ev] using hn
    · have hnodes' : s'.nodes = s.nodes := retireKind_nodes s ev k
      simpa [retireKind_activeEdges, retireKind_edges, hnodes', s', ev] using he
  have hsets : SetsRepresent s'.index (toCore s') := by
    rcases hrep.2.2.2.1 with ⟨h1, h2, h3, h4, h5, h6⟩
    have hnodes : (toCore s').nodes = (toCore s).nodes := by simp [hto']
    have hedges : (toCore s').edges = (toCore s).edges := by simp [hto']
    have hclaims : (toCore s').claims = (toCore s).claims := by simp [hto']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro nid
      simpa [retireKind_nodeExists, s', ev, hnodes, GraphState.nodeExists] using h1 nid
    · intro nid
      simpa [retireKind_retiredNodes, s', ev, hnodes, GraphState.nodeRetired] using h2 nid
    · intro eid
      simpa [retireKind_edgeExists, s', ev, hedges, GraphState.edgeExists] using h3 eid
    · intro eid
      simpa [retireKind_retiredEdges, s', ev, hedges, GraphState.edgeRetired] using h4 eid
    · intro cid
      simpa [retireKind_claimExists, s', ev, hclaims, GraphState.claimExists] using h5 cid
    · intro cid
      simpa [retireKind_retiredClaims, s', ev, hclaims, GraphState.claimRetired] using h6 cid
  have hclaimsRep : ClaimsRepresent s'.index s' := by
    have hc := hrep.2.2.2.2.1
    have hidx :
        s'.index.claimExists = s.index.claimExists ∧
          s'.index.retiredClaims = s.index.retiredClaims ∧
            s'.index.claimLease = s.index.claimLease ∧
              s'.index.claimHistory = s.index.claimHistory ∧
                s'.index.liveLeases = s.index.liveLeases ∧
                  s'.index.leasesByNode = s.index.leasesByNode := by
      simp [retireKind_claimExists, retireKind_retiredClaims, retireKind_claimLease,
        retireKind_claimHistory, retireKind_liveLeases, retireKind_leasesByNode, s', ev]
    have hclaims' : s'.claims = s.claims := retireKind_claims s ev k
    have hnodes' : (toCore s').nodes = (toCore s).nodes := by simp [hto']
    have hclaimsCore : (toCore s').claims = (toCore s).claims := by simp [hto']
    rcases hc with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro cid
      simpa [hidx, hclaimsCore, GraphState.claimExists] using h1 cid
    · intro cid
      simpa [hidx, hclaimsCore, GraphState.claimRetired] using h2 cid
    · intro cid
      have := h3 cid
      simp [claimLeaseRow, hidx, hclaims', GraphState.claimLease, hclaimsCore] at this ⊢
      exact this
    · intro nid
      simpa [hidx, hclaims'] using h4 nid
    · have hnr : (toCore s').nodeRetired = (toCore s).nodeRetired := by
        funext nid
        simp [GraphState.nodeRetired, hnodes']
      simpa [LeasesCanonical, hidx, hclaims', hnr] using h5
    · intro cid i hlook
      have := h6 cid i (by simpa [hidx] using hlook)
      simpa [hclaims'] using this
    · intro nid
      have hnr : (toCore s').nodeRetired = (toCore s).nodeRetired := by
        funext n
        simp [GraphState.nodeRetired, hnodes']
      simpa [hidx, hclaims', hnr] using h7 nid
  have hfrom : EdgesFromRepresent s'.index s' := by
    intro nid
    have hold := hrep.2.2.2.2.2.1 nid
    have hedges : s'.edges = s.edges := retireKind_edges s ev k
    have hnodes : s'.nodes = s.nodes := retireKind_nodes s ev k
    have hmap : s'.index.edgesFrom = s.index.edgesFrom := retireKind_edgesFrom s ev k
    simpa [EdgesFromRepresent, edgeFromRows, hmap, hedges, hnodes] using hold
  have htoE : EdgesToRepresent s'.index s' := by
    intro nid
    have hold := hrep.2.2.2.2.2.2.1 nid
    have hedges : s'.edges = s.edges := retireKind_edges s ev k
    have hnodes : s'.nodes = s.nodes := retireKind_nodes s ev k
    have hmap : s'.index.edgesTo = s.index.edgesTo := retireKind_edgesTo s ev k
    simpa [EdgesToRepresent, edgeToRows, hmap, hedges, hnodes] using hold
  have hchanges : ChangesRepresent s'.index (toCore s') := by
    intro eid
    by_cases hid : eid = ev.eventId
    · subst hid
      have hlook :
          mapLookup s'.index.changesAt ev.eventId = some ((toCore sVoc).changesAt ev.eventId) := by
        simpa [hs'] using hseal
      have hsame : toCore sVoc = toCore s' := by
        simp [hs', toCore]
      simp [ChangesRepresent, hlook, hsame]
    · have hnoteCh : (noteVocab (noteEvent s.index ev) row).changesAt =
          (noteEvent s.index ev).changesAt := by
        simp [noteVocab, row, retireKindRow]
      have holdLook : mapLookup s'.index.changesAt eid = mapLookup s.index.changesAt eid := by
        have h3 : mapLookup (sealChanges sVoc).changesAt eid = mapLookup sVoc.index.changesAt eid :=
          sealChanges_changes_other sVoc ev eid hlast hid
        have h1 := noteEvent_changes_other s.index ev eid hid
        simp [hs', h3, sVoc, hnoteCh, h1]
      have holdRep := hrep.2.2.1 eid
      have hbound := old_core_event_ne s hreach
      have hrowId : row.eventId = (toCore s).lastEventId + 1 := by
        simp [row, retireKindRow, hidEv]
      have hframe :=
        changesAt_addKind (toCore s) row eid hrowId hbound.1 hbound.2.1 hbound.2.2.1 hbound.2.2.2
      have hneId : eid ≠ (toCore s).lastEventId + 1 := by
        intro heq
        exact hid (by simp [hidEv, heq])
      have hcoreCh : (toCore s').changesAt eid = (toCore s).changesAt eid := by
        have hf := hframe
        simp [hneId] at hf
        simpa [hto', GraphState.changesAt] using hf
      simp [holdLook, holdRep, hcoreCh]
  have hby : ActiveNodesByIdRepresent s'.index s' := by
    refine activeNodesById_frame s s' (retireKind_nodes s ev k) ?_ hrep.2.2.2.2.2.2.2
    simp [s', applyChecked_retireKind_eq, sealChanges_activeNodesById, noteVocab_activeNodesById,
      noteEvent_activeNodesById]
  exact ⟨hkinds, hslots, hchanges, hsets, hclaimsRep, hfrom, htoE, hby⟩

theorem listGet?_append_lt {α : Type} (xs : List α) (row : α) (i : Nat) (h : i < xs.length) :
    listGet? (xs ++ [row]) i = listGet? xs i := by
  simp [listGet?, List.getElem?_append, h]

theorem leaseSlotKey_append_lt (claims : List ClaimRow) (row : ClaimRow) (i : Nat)
    (h : i < claims.length) :
    leaseSlotKey (claims ++ [row]) i = leaseSlotKey claims i := by
  simp [leaseSlotKey, listGet?_append_lt claims row i h]

theorem leaseSlotKey_append_last (claims : List ClaimRow) (row : ClaimRow) :
    leaseSlotKey (claims ++ [row]) claims.length = some row.claimId := by
  simp [leaseSlotKey, listGet?, List.getElem?_append]

theorem findKeyOffset_congr [BEq K] (keyOf keyOf' : Nat → Option K) (xs : List Nat) (k : K)
    (h : ∀ r ∈ xs, keyOf r = keyOf' r) :
    findKeyOffset keyOf xs k = findKeyOffset keyOf' xs k := by
  induction xs with
  | nil =>
    simp [findKeyOffset]
  | cons r rs ih =>
    have hr := h r (by simp)
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem r hx))
    simp [findKeyOffset, hr, ih']

theorem represents_lease_append (slots : LiveSlots ClaimId) (claims : List ClaimRow)
    (row : ClaimRow) (expected : List Nat)
    (hrep : RepresentsSlots slots (leaseSlotKey claims) expected)
    (hbelow : ∀ r ∈ slots.rows, r < claims.length) :
    RepresentsSlots slots (leaseSlotKey (claims ++ [row])) expected := by
  have hkey : ∀ r ∈ slots.rows, leaseSlotKey (claims ++ [row]) r = leaseSlotKey claims r := by
    intro r hr
    exact leaseSlotKey_append_lt claims row r (hbelow r hr)
  refine ⟨?_, hrep.liveRows, ?_⟩
  · rcases hrep.wf with ⟨hlen, hkeys, hvals, hsound, hmapped⟩
    refine ⟨hlen, hkeys, hvals, ?_, ?_⟩
    · intro k i hlook
      have hs := hsound k i hlook
      have hi : i < slots.rows.length := hs.1
      have hget : listGet? slots.rows i = some slots.rows[i] := List.getElem?_eq_getElem hi
      have hmem : slots.rows[i] ∈ slots.rows := List.getElem_mem hi
      have hslot : (listGet? slots.rows i).getD 0 = slots.rows[i] := by
        simp [hget]
      refine ⟨hs.1, hs.2.1, ?_⟩
      have hold := hs.2.2
      have hkeq := hkey _ hmem
      simpa [hslot, hkeq] using hold
    · intro i hi hlive
      have hm := hmapped i hi hlive
      rcases hm with ⟨k, hlook, hk⟩
      have hget : listGet? slots.rows i = some slots.rows[i] := List.getElem?_eq_getElem hi
      have hmem : slots.rows[i] ∈ slots.rows := List.getElem_mem hi
      have hslot : (listGet? slots.rows i).getD 0 = slots.rows[i] := by
        simp [hget]
      refine ⟨k, hlook, ?_⟩
      have hkeq := hkey _ hmem
      simpa [hslot, hkeq] using hk
  · intro k
    have hold := hrep.lookup k
    have hmemExp : ∀ r ∈ expected, r ∈ slots.rows := by
      intro r hr
      have hin : r ∈ slots.liveRows := by
        simpa [hrep.liveRows] using hr
      exact mem_liveRowsOf slots.rows slots.live r hin
    have hfind :=
      findKeyOffset_congr (leaseSlotKey (claims ++ [row])) (leaseSlotKey claims) expected k
        (fun r hr => hkey r (hmemExp r hr))
    simpa [hfind] using hold

theorem claimExists_cons (g : GraphState) (row : ClaimRow) (cid : ClaimId) :
    ({ g with claims := row :: g.claims }).claimExists cid =
      (row.claimId == cid || g.claimExists cid) := by
  simp [GraphState.claimExists, List.any_cons]

theorem claimRetired_cons (g : GraphState) (row : ClaimRow) (cid : ClaimId) :
    ({ g with claims := row :: g.claims }).claimRetired cid =
      ((row.claimId == cid && row.kind == kRetired) || g.claimRetired cid) := by
  simp [GraphState.claimRetired, List.any_cons]

theorem claimRetired_of_not_exists (g : GraphState) (cid : ClaimId)
    (h : g.claimExists cid = false) : g.claimRetired cid = false := by
  cases hr : g.claimRetired cid with
  | false =>
    rfl
  | true =>
    have hany : (g.claims.any fun c => c.claimId == cid && c.kind == kRetired) = true := by
      simpa [GraphState.claimRetired] using hr
    rw [List.any_eq_true] at hany
    rcases hany with ⟨c, hc, hp⟩
    have hid : c.claimId = cid := by
      simp at hp
      exact hp.1
    have hex : g.claimExists cid = true := by
      simp [GraphState.claimExists, List.any_eq_true]
      exact ⟨c, hc, by simp [hid]⟩
    simp [h] at hex

theorem claimLease_cons_lease (g : GraphState) (row : ClaimRow) (cid : ClaimId)
    (hkind : row.kind = kLease) :
    ({ g with claims := row :: g.claims }).claimLease cid =
      if row.claimId == cid then some row else g.claimLease cid := by
  unfold GraphState.claimLease
  by_cases hid : row.claimId = cid
  · simp [hid, hkind]
  · have hbeq : (row.claimId == cid) = false := beq_false_of_ne hid
    simp [List.find?_cons, hkind, hbeq]

theorem claimLease_cons_retired (g : GraphState) (row : ClaimRow) (cid : ClaimId)
    (hkind : row.kind = kRetired) :
    ({ g with claims := row :: g.claims }).claimLease cid = g.claimLease cid := by
  unfold GraphState.claimLease
  have hne : (kRetired == kLease) = false := by
    decide
  simp [List.find?_cons, hkind, hne]

theorem claimHistoryOffsets_append (claims : List ClaimRow) (row : ClaimRow) (nid : NodeId) :
    claimHistoryOffsets (claims ++ [row]) nid =
      if row.nodeId == nid then claimHistoryOffsets claims nid ++ [claims.length]
      else claimHistoryOffsets claims nid := by
  unfold claimHistoryOffsets
  have hz : (claims ++ [row]).zipIdx = claims.zipIdx ++ [(row, claims.length)] := by
    simp [List.zipIdx_append]
  rw [hz, List.filterMap_append]
  by_cases hn : row.nodeId = nid
  · simp [hn]
  · simp [hn]

theorem noteClaim_lease_fields (idx : GraphIndex) (claims : List ClaimRow) (row : ClaimRow)
    (hkind : row.kind = kLease) :
    (noteClaim idx (claims ++ [row]) claims.length).claimExists =
        setInsert idx.claimExists row.claimId ∧
      (noteClaim idx (claims ++ [row]) claims.length).claimHistory =
        pushListMap idx.claimHistory row.nodeId claims.length ∧
        (noteClaim idx (claims ++ [row]) claims.length).claimLease =
          mapInsert idx.claimLease row.claimId claims.length ∧
          (noteClaim idx (claims ++ [row]) claims.length).retiredClaims =
            idx.retiredClaims := by
  have hget : listGet? (claims ++ [row]) claims.length = some row := by
    simp [listGet?, List.getElem?_append]
  have hk : (row.kind == kRetired) = false := by
    simp [hkind, kLease, kRetired]
  have hl : (row.kind == kLease) = true := by
    simp [hkind]
  unfold noteClaim
  simp [hget, hk, hl]
  cases hlive : leaseLiveIdx
      { idx with
        claimExists := setInsert idx.claimExists row.claimId
        claimHistory := pushListMap idx.claimHistory row.nodeId claims.length
        claimLease := mapInsert idx.claimLease row.claimId claims.length }
      row <;> simp [hlive]

theorem noteClaim_retired_fields (idx : GraphIndex) (claims : List ClaimRow) (row : ClaimRow)
    (hkind : row.kind = kRetired) :
    (noteClaim idx (claims ++ [row]) claims.length).claimExists =
        setInsert idx.claimExists row.claimId ∧
      (noteClaim idx (claims ++ [row]) claims.length).claimHistory =
        pushListMap idx.claimHistory row.nodeId claims.length ∧
        (noteClaim idx (claims ++ [row]) claims.length).claimLease = idx.claimLease ∧
          (noteClaim idx (claims ++ [row]) claims.length).retiredClaims =
            setInsert idx.retiredClaims row.claimId := by
  have hget : listGet? (claims ++ [row]) claims.length = some row := by
    simp [listGet?, List.getElem?_append]
  have hk : (row.kind == kRetired) = true := by
    simp [hkind]
  have hl : (row.kind == kLease) = false := by
    have hne : (kRetired == kLease) = false := by decide
    simp [hkind, hne]
  unfold noteClaim dropLiveLease
  simp [hget, hk, hl]

theorem claimRetiredIn_append (claims : List ClaimRow) (row : ClaimRow) (cid : ClaimId) :
    claimRetiredIn (claims ++ [row]) cid =
      (claimRetiredIn claims cid || (row.claimId == cid && row.kind == kRetired)) := by
  simp [claimRetiredIn, List.any_append]

theorem claimRetiredIn_toCore (s : RecState) (cid : ClaimId) :
    (toCore s).claimRetired cid = claimRetiredIn s.claims cid := by
  simp [toCore, GraphState.claimRetired, claimRetiredIn, List.any_reverse]

theorem liveLeaseRows_append_lease (claims : List ClaimRow) (row : ClaimRow)
    (nr : NodeId → Bool) (hkind : row.kind = kLease)
    (hfresh : claimRetiredIn claims row.claimId = false) (hnode : nr row.nodeId = false) :
    liveLeaseRows (claims ++ [row]) nr = liveLeaseRows claims nr ++ [claims.length] := by
  have hne : (kLease == kRetired) = false := by decide
  unfold liveLeaseRows
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
  congr 1
  · apply List.filter_congr
    intro r hr
    have hlt : r < claims.length := List.mem_range.mp hr
    simp [leaseRowLive, listGet?_append_lt claims row r hlt, claimRetiredIn_append, hkind, hne]
  · simp [leaseRowLive, listGet?, claimRetiredIn_append, hkind, hne, hfresh, hnode]

theorem liveLeaseRows_append_retired (claims : List ClaimRow) (row : ClaimRow)
    (nr : NodeId → Bool) (hkind : row.kind = kRetired) :
    liveLeaseRows (claims ++ [row]) nr =
      (liveLeaseRows claims nr).filter fun r => leaseSlotKey claims r != some row.claimId := by
  have hne : (kRetired == kLease) = false := by decide
  unfold liveLeaseRows
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
    List.filter_filter]
  have hlast : List.filter (leaseRowLive (claims ++ [row]) nr) [claims.length] = [] := by
    simp [leaseRowLive, listGet?, hkind, hne]
  rw [hlast, List.append_nil]
  apply List.filter_congr
  intro r hr
  have hlt : r < claims.length := List.mem_range.mp hr
  have hg : listGet? claims r = some claims[r] := List.getElem?_eq_getElem hlt
  simp only [leaseRowLive, leaseSlotKey, listGet?_append_lt claims row r hlt, hg,
    claimRetiredIn_append, hkind, beq_self_eq_true, Bool.and_true]
  by_cases hc : claims[r].claimId = row.claimId
  · simp [hc]
  · have h1 : (row.claimId == claims[r].claimId) = false := beq_false_of_ne (Ne.symm hc)
    have h2 : (some claims[r].claimId != some row.claimId) = true := by simp [hc]
    simp [h1, h2]

theorem live_key_unique [BEq K] [LawfulBEq K] (slots : LiveSlots K) (keyOf : Nat → Option K)
    (hwf : LiveSlotsWF slots keyOf) (key : K) (r : Nat) (hr : r ∈ slots.liveRows)
    (hk : keyOf r = some key) : slots.offset key = some r := by
  rcases live_index_of_mem_liveRows slots.rows slots.live r hwf.lenEq hr with ⟨i, hi, hget, hlive⟩
  rcases hwf.liveMapped i hi hlive with ⟨k, hlook, hkey⟩
  simp [hget] at hkey
  have : k = key := by simpa [hk] using hkey.symm
  subst this
  simp [LiveSlots.offset, hlook, hget]

theorem offset_key [BEq K] [LawfulBEq K] (slots : LiveSlots K) (keyOf : Nat → Option K)
    (hwf : LiveSlotsWF slots keyOf) (key : K) (r : Nat) (h : slots.offset key = some r) :
    keyOf r = some key := by
  unfold LiveSlots.offset at h
  cases hl : mapLookup slots.pos key with
  | none => simp [hl] at h
  | some i =>
    have hs := hwf.posSound key i hl
    simp [hl] at h
    simpa [h] using hs.2.2

theorem represents_retire_filter [BEq K] [LawfulBEq K] (slots : LiveSlots K)
    (keyOf : Nat → Option K) (expected : List Nat) (key : K)
    (hrep : RepresentsSlots slots keyOf expected) :
    RepresentsSlots ((slots.tombstone key).compact keyOf) keyOf
      (expected.filter fun r => keyOf r != some key) := by
  have h := represents_retire slots keyOf expected key hrep
  cases ho : slots.offset key with
  | none =>
    simp only [ho] at h
    have heq : (expected.filter fun r => keyOf r != some key) = expected := by
      apply List.filter_eq_self.mpr
      intro r hr
      have hr' : r ∈ slots.liveRows := by simpa [hrep.liveRows] using hr
      by_cases hk : keyOf r = some key
      · have := live_key_unique slots keyOf hrep.wf key r hr' hk
        simp [ho] at this
      · exact bne_iff_ne.mpr hk
    rwa [heq]
  | some row =>
    simp only [ho] at h
    have heq : (expected.filter fun r => keyOf r != some key) =
        expected.filter fun r => r != row := by
      apply List.filter_congr
      intro r hr
      have hr' : r ∈ slots.liveRows := by simpa [hrep.liveRows] using hr
      by_cases hk : keyOf r = some key
      · have := live_key_unique slots keyOf hrep.wf key r hr' hk
        have hrow : row = r := by simpa [ho] using this
        simp [hrow, hk]
      · have hrow : r ≠ row := by
          intro e
          subst e
          exact hk (offset_key slots keyOf hrep.wf key r ho)
        rw [bne_iff_ne.mpr hk, bne_iff_ne.mpr hrow]
    rwa [heq]

theorem tombstone_compact_rows_subset [BEq K] (slots : LiveSlots K) (keyOf : Nat → Option K)
    (r : Nat) (h : r ∈ (slots.compact keyOf).rows) : r ∈ slots.rows := by
  unfold LiveSlots.compact at h
  split at h
  · exact h
  · exact mem_liveRowsOf slots.rows slots.live r (by simpa [LiveSlots.reindex] using h)

theorem noteClaim_lease_canonical (idx : GraphIndex) (claims : List ClaimRow) (row : ClaimRow)
    (nr : NodeId → Bool) (hrep : LeasesCanonical idx claims nr)
    (hkind : row.kind = kLease)
    (hretC : ∀ cid, listContains idx.retiredClaims cid = claimRetiredIn claims cid)
    (hretN : ∀ nid, listContains idx.retiredNodes nid = nr nid)
    (hfresh : ∀ c ∈ claims, c.claimId ≠ row.claimId) (hnode : nr row.nodeId = false) :
    LeasesCanonical (noteClaim idx (claims ++ [row]) claims.length) (claims ++ [row]) nr := by
  have hne : (kLease == kRetired) = false := by decide
  have hcr : claimRetiredIn claims row.claimId = false := by
    simp only [claimRetiredIn, List.any_eq_false]
    intro c hc
    simp [hfresh c hc]
  have hget : listGet? (claims ++ [row]) claims.length = some row := by simp [listGet?]
  have hslots : (noteClaim idx (claims ++ [row]) claims.length).liveLeases =
      (idx.liveLeases.insert row.claimId claims.length).compact (leaseSlotKey (claims ++ [row])) := by
    simp [noteClaim, hget, hkind, hne, leaseLiveIdx, hretC, hretN, hcr, hnode]
  have happ := represents_lease_append idx.liveLeases claims row _ hrep.1 hrep.2
  have hoff : idx.liveLeases.offset row.claimId = none := by
    cases ho : idx.liveLeases.offset row.claimId with
    | none => rfl
    | some r =>
      have hk := offset_key idx.liveLeases (leaseSlotKey claims) hrep.1.wf row.claimId r ho
      unfold leaseSlotKey at hk
      cases hg : listGet? claims r with
      | none => simp [hg] at hk
      | some c =>
        simp [hg] at hk
        exact absurd hk (hfresh c (List.mem_of_getElem? hg))
  refine ⟨?_, ?_⟩
  · rw [hslots, liveLeaseRows_append_lease claims row nr hkind hcr hnode]
    exact represents_insert _ _ _ _ _ happ hoff (leaseSlotKey_append_last claims row)
  · rw [hslots]
    intro r hr
    have hm := tombstone_compact_rows_subset _ _ r hr
    simp [LiveSlots.insert] at hm
    simp
    rcases hm with hm | hm
    · exact Nat.lt_succ_of_lt (hrep.2 r hm)
    · omega

theorem noteClaim_retired_canonical (idx : GraphIndex) (claims : List ClaimRow) (row : ClaimRow)
    (nr : NodeId → Bool) (hrep : LeasesCanonical idx claims nr)
    (hkind : row.kind = kRetired) :
    LeasesCanonical (noteClaim idx (claims ++ [row]) claims.length) (claims ++ [row]) nr := by
  have hget : listGet? (claims ++ [row]) claims.length = some row := by simp [listGet?]
  have hslots : (noteClaim idx (claims ++ [row]) claims.length).liveLeases =
      (idx.liveLeases.tombstone row.claimId).compact (leaseSlotKey (claims ++ [row])) := by
    simp [noteClaim, hget, hkind, dropLiveLease]
  have happ := represents_lease_append idx.liveLeases claims row _ hrep.1 hrep.2
  refine ⟨?_, ?_⟩
  · rw [hslots, liveLeaseRows_append_retired claims row nr hkind]
    have h := represents_retire_filter _ _ _ row.claimId happ
    have hf : (liveLeaseRows claims nr).filter
          (fun r => leaseSlotKey (claims ++ [row]) r != some row.claimId) =
        (liveLeaseRows claims nr).filter fun r => leaseSlotKey claims r != some row.claimId := by
      apply List.filter_congr
      intro r hr
      have hlt : r < claims.length := by
        simp [liveLeaseRows] at hr
        exact hr.1
      rw [leaseSlotKey_append_lt claims row r hlt]
    rwa [hf] at h
  · rw [hslots]
    intro r hr
    have hm := tombstone_compact_rows_subset _ _ r hr
    rw [tombstone_rows] at hm
    simp
    exact Nat.lt_succ_of_lt (hrep.2 r hm)

theorem claim_fresh_of_not_exists (s : RecState) (cid : ClaimId)
    (h : (toCore s).claimExists cid = false) :
    ∀ c ∈ s.claims, c.claimId ≠ cid := by
  intro c hc heq
  have hmem : c ∈ (toCore s).claims := by
    simpa [toCore] using (List.mem_reverse.mpr hc)
  have : (toCore s).claimExists cid = true := by
    simp [GraphState.claimExists, List.any_eq_true]
    exact ⟨c, hmem, by simp [heq]⟩
  simp [h] at this

theorem noteClaim_lease_bound (idx : GraphIndex) (claims : List ClaimRow) (row : ClaimRow)
    (hkind : row.kind = kLease)
    (hbound : ∀ cid i, mapLookup idx.claimLease cid = some i → i < claims.length) :
    ∀ cid i, mapLookup (noteClaim idx (claims ++ [row]) claims.length).claimLease cid = some i →
      i < (claims ++ [row]).length := by
  intro cid i hlook
  have hfields := noteClaim_lease_fields idx claims row hkind
  rw [hfields.2.2.1] at hlook
  by_cases hid : row.claimId = cid
  · have : i = claims.length := by
      have hins := mapLookup_insert_eq idx.claimLease cid claims.length
      rw [hid] at hlook
      rw [hins] at hlook
      exact (Option.some.inj hlook).symm
    simp [this]
  · have hne : cid ≠ row.claimId := Ne.symm hid
    have : mapLookup idx.claimLease cid = some i := by
      simpa [mapLookup_insert_ne idx.claimLease row.claimId cid claims.length hne] using hlook
    simpa using Nat.lt_succ_of_lt (hbound cid i this)

theorem noteClaim_retired_bound (idx : GraphIndex) (claims : List ClaimRow) (row : ClaimRow)
    (hkind : row.kind = kRetired)
    (hbound : ∀ cid i, mapLookup idx.claimLease cid = some i → i < claims.length) :
    ∀ cid i, mapLookup (noteClaim idx (claims ++ [row]) claims.length).claimLease cid = some i →
      i < (claims ++ [row]).length := by
  intro cid i hlook
  have hfields := noteClaim_retired_fields idx claims row hkind
  rw [hfields.2.2.1] at hlook
  simpa using Nat.lt_succ_of_lt (hbound cid i hlook)

theorem noteClaim_lease_claims (idx : GraphIndex) (s : RecState) (row : ClaimRow)
    (hrep : ClaimsRepresent idx s)
    (hsets : SetsRepresent idx (toCore s))
    (hkind : row.kind = kLease)
    (hfresh : (toCore s).claimExists row.claimId = false)
    (hnode : (toCore s).nodeRetired row.nodeId = false) :
    ClaimsRepresent (noteClaim idx (s.claims ++ [row]) s.claims.length)
      { s with claims := s.claims ++ [row] } := by
  rcases hrep with ⟨h1, h2, h3, h4, h5, hbound, hleases⟩
  have hfields := noteClaim_lease_fields idx s.claims row hkind
  have hto : toCore { s with claims := s.claims ++ [row] } =
      { toCore s with claims := row :: (toCore s).claims } :=
    toCore_push_claim s row
  have hnr : (toCore { s with claims := s.claims ++ [row] }).nodeRetired =
      (toCore s).nodeRetired := by
    funext nid
    simp [hto, GraphState.nodeRetired]
  have hretC : ∀ cid, listContains idx.retiredClaims cid = claimRetiredIn s.claims cid := by
    intro cid
    have := h2 cid
    simpa [claimRetiredIn_toCore] using this
  have hretN : ∀ nid, listContains idx.retiredNodes nid = (toCore s).nodeRetired nid :=
    hsets.2.1
  have hcan := noteClaim_lease_canonical idx s.claims row (toCore s).nodeRetired h5 hkind
    hretC hretN (claim_fresh_of_not_exists s row.claimId hfresh) hnode
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cid
    have hex := h1 cid
    have hset := setInsert_contains idx.claimExists row.claimId cid
    simp [hfields.1, hto, claimExists_cons, hex, hset]
    exact Bool.or_comm _ _
  · intro cid
    have hret := h2 cid
    have hne : (row.kind == kRetired) = false := by
      have : (kLease == kRetired) = false := by decide
      simp [hkind, this]
    simp [hfields.2.2.2, hto, claimRetired_cons, hret, hne]
  · intro cid
    have hold := h3 cid
    by_cases hid : row.claimId = cid
    · have hget : listGet? (s.claims ++ [row]) s.claims.length = some row := by
        simp [listGet?]
      simp [claimLeaseRow, hfields.2.2.1, hid, mapLookup_insert_eq, hget, hto,
        claimLease_cons_lease _ _ _ hkind]
    · have hne : cid ≠ row.claimId := Ne.symm hid
      have hbeq : (row.claimId == cid) = false := beq_false_of_ne hid
      simp [claimLeaseRow, hfields.2.2.1, hne, mapLookup_insert_ne, hto,
        claimLease_cons_lease _ _ _ hkind, hbeq]
      cases hl : mapLookup idx.claimLease cid with
      | none =>
        simp [claimLeaseRow, hl] at hold
        simpa [hl] using hold
      | some i =>
        have hg : listGet? s.claims i = (toCore s).claimLease cid := by
          simpa [claimLeaseRow, hl] using hold
        cases hcore : (toCore s).claimLease cid with
        | none =>
          simp [hcore] at hg
          have hi : i < s.claims.length := hbound cid i hl
          have : listGet? s.claims i = none := hg
          have hnone : listGet? (s.claims ++ [row]) i = none := by
            rw [listGet?_append_lt s.claims row i hi, this]
          simp [hl, hnone, hcore]
        | some old =>
          simp [hcore] at hg
          have hi : i < s.claims.length := by
            cases Nat.lt_or_ge i s.claims.length with
            | inl hlt => exact hlt
            | inr hge =>
              have : listGet? s.claims i = none := by
                simp [listGet?, List.getElem?_eq_none hge]
              simp [this] at hg
          simp [hl, listGet?_append_lt s.claims row i hi, hg, hcore]
  · intro nid
    have hold := h4 nid
    by_cases hn : row.nodeId = nid
    · have hpush := pushListMap_lookup_self idx.claimHistory row.nodeId s.claims.length
      have hold' : (mapLookup idx.claimHistory row.nodeId).getD [] =
          claimHistoryOffsets s.claims row.nodeId := by
        simpa [hn] using hold
      rw [← hn, hfields.2.1, hpush, claimHistoryOffsets_append]
      simp [hold']
    · have hne : nid ≠ row.nodeId := Ne.symm hn
      have hpush := pushListMap_lookup_ne idx.claimHistory row.nodeId nid s.claims.length hne
      simp [hfields.2.1, claimHistoryOffsets_append, hn, hpush, hold]
  · simpa [LeasesCanonical, hnr] using hcan
  · intro cid i hlook
    have hfields' := noteClaim_lease_fields idx s.claims row hkind
    have hpres := noteClaim_lease_bound idx s.claims row hkind hbound cid i (by
      simpa [hfields'] using hlook)
    simpa using hpres
  · intro nid
    have hcr : claimRetiredIn s.claims row.claimId = false := by
      have := claim_fresh_of_not_exists s row.claimId hfresh
      simp only [claimRetiredIn, List.any_eq_false]
      intro c hc
      simp [this c hc]
    have hlive : leaseLiveIdx
        { idx with
          claimExists := setInsert idx.claimExists row.claimId
          claimHistory := pushListMap idx.claimHistory row.nodeId s.claims.length
          claimLease := mapInsert idx.claimLease row.claimId s.claims.length }
        row = true := by
      have hretC' : listContains idx.retiredClaims row.claimId = false := by
        have := h2 row.claimId
        simpa [claimRetiredIn_toCore, hcr] using this
      have hretN' : listContains idx.retiredNodes row.nodeId = false := by
        simpa [hsets.2.1] using hnode
      simp [leaseLiveIdx, hkind, hretC', hretN']
    have hget : listGet? (s.claims ++ [row]) s.claims.length = some row := by simp [listGet?]
    have hne : (row.kind == kRetired) = false := by
      have : (kLease == kRetired) = false := by decide
      simp [hkind, this]
    have hby : (noteClaim idx (s.claims ++ [row]) s.claims.length).leasesByNode =
        pushListMap idx.leasesByNode row.nodeId s.claims.length := by
      unfold noteClaim
      rw [hget]
      simp [hkind]
      have hneKR : ¬ kLease = kRetired := by decide
      simp [hneKR]
      have hlive' : leaseLiveIdx
          { idx with
            claimExists := setInsert idx.claimExists row.claimId
            claimHistory := pushListMap idx.claimHistory row.nodeId s.claims.length
            claimLease := mapInsert idx.claimLease row.claimId s.claims.length }
          row = true := by
        have hretC' : listContains idx.retiredClaims row.claimId = false := by
          have := h2 row.claimId
          simpa [claimRetiredIn_toCore, hcr] using this
        have hretN' : listContains idx.retiredNodes row.nodeId = false := by
          simpa [hsets.2.1] using hnode
        unfold leaseLiveIdx
        simp [hkind, hretC', hretN']
      rw [hlive']
      rfl
    have hrows := liveLeaseRows_append_lease s.claims row (toCore s).nodeRetired hkind hcr hnode
    have hcanon :
        leaseNodeRows (s.claims ++ [row]) (toCore s).nodeRetired nid =
          if row.nodeId == nid then leaseNodeRows s.claims (toCore s).nodeRetired nid ++ [s.claims.length]
          else leaseNodeRows s.claims (toCore s).nodeRetired nid := by
      unfold leaseNodeRows
      rw [hrows, List.filter_append]
      by_cases hn : row.nodeId = nid
      · have hkeep : ∀ r ∈ liveLeaseRows s.claims (toCore s).nodeRetired,
            (match listGet? (s.claims ++ [row]) r with
              | some got => got.nodeId == nid
              | none => false) =
            (match listGet? s.claims r with
              | some got => got.nodeId == nid
              | none => false) := by
          intro r hr
          have hlt : r < s.claims.length := by
            simp [liveLeaseRows] at hr
            exact hr.1
          simp [listGet?_append_lt s.claims row r hlt]
        rw [List.filter_congr hkeep]
        simp [hn, listGet?, hkind]
      · have hkeep : ∀ r ∈ liveLeaseRows s.claims (toCore s).nodeRetired,
            (match listGet? (s.claims ++ [row]) r with
              | some got => got.nodeId == nid
              | none => false) =
            (match listGet? s.claims r with
              | some got => got.nodeId == nid
              | none => false) := by
          intro r hr
          have hlt : r < s.claims.length := by
            simp [liveLeaseRows] at hr
            exact hr.1
          simp [listGet?_append_lt s.claims row r hlt]
        rw [List.filter_congr hkeep]
        simp [hn, listGet?]
    have hgoal :
        (mapLookup (noteClaim idx (s.claims ++ [row]) s.claims.length).leasesByNode nid).getD [] =
          leaseNodeRows (s.claims ++ [row]) (toCore s).nodeRetired nid := by
      rw [hby, hcanon]
      by_cases hn : row.nodeId = nid
      · have hpush := pushListMap_lookup_self idx.leasesByNode row.nodeId s.claims.length
        have hold : (mapLookup idx.leasesByNode row.nodeId).getD [] =
            leaseNodeRows s.claims (toCore s).nodeRetired row.nodeId := hleases row.nodeId
        subst hn
        simp [hpush, hold]
      · have hneN : nid ≠ row.nodeId := Ne.symm hn
        have hpush := pushListMap_lookup_ne idx.leasesByNode row.nodeId nid s.claims.length hneN
        have hbeq : (row.nodeId == nid) = false := beq_false_of_ne (Ne.symm hneN)
        simp [hpush, hleases nid, hbeq]
    change (mapLookup (noteClaim idx (s.claims ++ [row]) s.claims.length).leasesByNode nid).getD [] =
      leaseNodeRows (s.claims ++ [row])
        (toCore { s with claims := s.claims ++ [row] }).nodeRetired nid
    rw [hnr]
    exact hgoal

theorem noteClaim_retired_claims (idx : GraphIndex) (s : RecState) (row : ClaimRow)
    (hrep : ClaimsRepresent idx s)
    (hkind : row.kind = kRetired)
    (hnodeOfClaim : ∀ r c, listGet? s.claims r = some c → c.kind = kLease →
      c.claimId = row.claimId → c.nodeId = row.nodeId) :
    ClaimsRepresent (noteClaim idx (s.claims ++ [row]) s.claims.length)
      { s with claims := s.claims ++ [row] } := by
  rcases hrep with ⟨h1, h2, h3, h4, h5, hbound, hleases⟩
  have hfields := noteClaim_retired_fields idx s.claims row hkind
  have hto : toCore { s with claims := s.claims ++ [row] } =
      { toCore s with claims := row :: (toCore s).claims } :=
    toCore_push_claim s row
  have hnr : (toCore { s with claims := s.claims ++ [row] }).nodeRetired =
      (toCore s).nodeRetired := by
    funext nid
    simp [hto, GraphState.nodeRetired]
  have hcan := noteClaim_retired_canonical idx s.claims row (toCore s).nodeRetired h5 hkind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cid
    have hex := h1 cid
    have hset := setInsert_contains idx.claimExists row.claimId cid
    simp [hfields.1, hto, claimExists_cons, hex, hset]
    exact Bool.or_comm _ _
  · intro cid
    have hret := h2 cid
    have hset := setInsert_contains idx.retiredClaims row.claimId cid
    simp [hfields.2.2.2, hto, claimRetired_cons, hret, hset, hkind]
    exact Bool.or_comm _ _
  · intro cid
    have hold := h3 cid
    simp [claimLeaseRow, hfields.2.2.1, hto, claimLease_cons_retired _ _ _ hkind]
    cases hl : mapLookup idx.claimLease cid with
    | none =>
      simp [claimLeaseRow, hl] at hold
      simpa [hl] using hold
    | some i =>
      have hi : i < s.claims.length := hbound cid i hl
      have hg : listGet? s.claims i = (toCore s).claimLease cid := by
        simpa [claimLeaseRow, hl] using hold
      simp [hl, listGet?_append_lt s.claims row i hi, hg]
  · intro nid
    have hold := h4 nid
    by_cases hn : row.nodeId = nid
    · have hpush := pushListMap_lookup_self idx.claimHistory row.nodeId s.claims.length
      have hold' : (mapLookup idx.claimHistory row.nodeId).getD [] =
          claimHistoryOffsets s.claims row.nodeId := by
        simpa [hn] using hold
      rw [← hn, hfields.2.1, hpush, claimHistoryOffsets_append]
      simp [hold']
    · have hne : nid ≠ row.nodeId := Ne.symm hn
      have hpush := pushListMap_lookup_ne idx.claimHistory row.nodeId nid s.claims.length hne
      simp [hfields.2.1, claimHistoryOffsets_append, hn, hpush, hold]
  · simpa [LeasesCanonical, hnr] using hcan
  · intro cid i hlook
    have hfields' := noteClaim_retired_fields idx s.claims row hkind
    have hpres := noteClaim_retired_bound idx s.claims row hkind hbound cid i (by
      simpa [hfields'] using hlook)
    simpa using hpres
  · intro nid
    have hget : listGet? (s.claims ++ [row]) s.claims.length = some row := by simp [listGet?]
    have hk : (row.kind == kRetired) = true := by simp [hkind]
    have hl : (row.kind == kLease) = false := by
      have : (kRetired == kLease) = false := by decide
      simp [hkind, this]
    have hby : (noteClaim idx (s.claims ++ [row]) s.claims.length).leasesByNode =
        (dropLiveLease
          { idx with
            claimExists := setInsert idx.claimExists row.claimId
            claimHistory := pushListMap idx.claimHistory row.nodeId s.claims.length
            retiredClaims := setInsert idx.retiredClaims row.claimId }
          (s.claims ++ [row]) row.claimId row.nodeId).leasesByNode := by
      unfold noteClaim
      simp [hget, hk, hl]
    have hrows := liveLeaseRows_append_retired s.claims row (toCore s).nodeRetired hkind
    have hkeep : ∀ r ∈ liveLeaseRows s.claims (toCore s).nodeRetired,
        r < s.claims.length := by
      intro r hr
      simp [liveLeaseRows] at hr
      exact hr.1
    have hnodeOf : ∀ r, r < s.claims.length →
        listGet? (s.claims ++ [row]) r = listGet? s.claims r :=
      fun r hr => listGet?_append_lt s.claims row r hr
    have hother : row.nodeId ≠ nid →
        leaseNodeRows (s.claims ++ [row]) (toCore s).nodeRetired nid =
          leaseNodeRows s.claims (toCore s).nodeRetired nid := by
      intro hne
      unfold leaseNodeRows
      rw [hrows]
      have hcongr : ∀ r ∈ (liveLeaseRows s.claims (toCore s).nodeRetired).filter
            (fun r => leaseSlotKey s.claims r != some row.claimId),
          (match listGet? (s.claims ++ [row]) r with
            | some got => got.nodeId == nid
            | none => false) =
          (match listGet? s.claims r with
            | some got => got.nodeId == nid
            | none => false) := by
        intro r hr
        have hr' : r ∈ liveLeaseRows s.claims (toCore s).nodeRetired := (List.mem_filter.mp hr).1
        simp [hnodeOf r (hkeep r hr')]
      rw [List.filter_congr hcongr, List.filter_filter]
      apply List.filter_congr
      intro r hr
      by_cases hnid : (match listGet? s.claims r with
          | some got => got.nodeId == nid
          | none => false) = true
      · have hlt := hkeep r hr
        have hg : listGet? s.claims r = some s.claims[r] := List.getElem?_eq_getElem hlt
        simp [hg] at hnid
        have hlive : leaseRowLive s.claims (toCore s).nodeRetired r = true := by
          have := (List.mem_filter.mp hr).2
          simpa using this
        simp [leaseRowLive, hg] at hlive
        have hlease : (s.claims[r]'hlt).kind = kLease := by
          rcases hlive with ⟨⟨hkindLease, _⟩, _⟩
          simpa [hg] using hkindLease
        have hkey : (leaseSlotKey s.claims r != some row.claimId) = true := by
          simp [leaseSlotKey, hg]
          intro hcid
          have hnodeEq := hnodeOfClaim r (s.claims[r]'hlt) hg hlease hcid
          exact hne (hnodeEq.symm.trans hnid)
        simp [hg, hnid, hkey]
      · simp [hnid]
    have hsame : row.nodeId = nid →
        leaseNodeRows (s.claims ++ [row]) (toCore s).nodeRetired nid =
          (leaseNodeRows s.claims (toCore s).nodeRetired nid).filter
            (retainClaimId (s.claims ++ [row]) row.claimId) := by
      intro heq
      unfold leaseNodeRows
      rw [hrows, List.filter_filter, List.filter_filter]
      apply List.filter_congr
      intro r hr
      have hlt := hkeep r hr
      have hg : listGet? s.claims r = some s.claims[r] := List.getElem?_eq_getElem hlt
      have hget' := hnodeOf r hlt
      simp [retainClaimId, hget', hg, leaseSlotKey]
      by_cases hcid : s.claims[r].claimId = row.claimId
      · simp [hcid]
      · have hb : (s.claims[r].claimId != row.claimId) = true := by simp [hcid]
        have hkne : (some s.claims[r].claimId != some row.claimId) = true := by simp [hcid]
        by_cases hnid : s.claims[r].nodeId = nid
        · simp [hb, hkne, hnid, heq]
        · simp [hb, hkne, hnid]
    change (mapLookup (noteClaim idx (s.claims ++ [row]) s.claims.length).leasesByNode nid).getD [] =
      leaseNodeRows (s.claims ++ [row])
        (toCore { s with claims := s.claims ++ [row] }).nodeRetired nid
    rw [hnr, hby]
    unfold dropLiveLease
    cases hl : mapLookup idx.leasesByNode row.nodeId with
    | none =>
      have hempty : leaseNodeRows s.claims (toCore s).nodeRetired row.nodeId = [] := by
        simpa [hl] using (hleases row.nodeId).symm
      by_cases hn : row.nodeId = nid
      · have hempty' : leaseNodeRows (s.claims ++ [row]) (toCore s).nodeRetired nid = [] := by
          rw [hsame hn, ← hn, hempty]
          simp
        subst hn
        simpa [hl, hempty] 
      · have hne : row.nodeId ≠ nid := hn
        simp [hl]
        simpa [hother hne] using hleases nid
    | some xs =>
      have hxs : xs = leaseNodeRows s.claims (toCore s).nodeRetired row.nodeId := by
        simpa [hl] using hleases row.nodeId
      by_cases hn : row.nodeId = nid
      · have hmap := mapLookup_insert_eq idx.leasesByNode nid
          (xs.filter (retainClaimId (s.claims ++ [row]) row.claimId))
        have hmap' : mapLookup
            (mapInsert idx.leasesByNode row.nodeId
              (xs.filter (retainClaimId (s.claims ++ [row]) row.claimId))) nid =
            some (xs.filter (retainClaimId (s.claims ++ [row]) row.claimId)) := by
          rw [← hn]
          exact mapLookup_insert_eq _ _ _
        have hlist := hsame hn
        subst hn
        rw [hmap']
        simp [hlist, hxs]
      · have hne : nid ≠ row.nodeId := Ne.symm hn
        have hmap := mapLookup_insert_ne idx.leasesByNode row.nodeId nid
          (xs.filter (retainClaimId (s.claims ++ [row]) row.claimId)) hne
        have := hother hn
        simpa [hmap, this] using hleases nid

theorem zipIdx_snd_lt {α : Type} (xs : List α) (p : α × Nat) (hp : p ∈ xs.zipIdx) :
    p.2 < xs.length := by
  have h := List.mem_zipIdx hp
  simpa using h.2.1

theorem claimLeaseFold_bound (claims : List ClaimRow) (xs : List (ClaimRow × Nat))
    (acc : List (ClaimId × Nat))
    (hacc : ∀ cid i, mapLookup acc cid = some i → i < claims.length)
    (hxs : ∀ p ∈ xs, p.2 < claims.length) :
    ∀ cid i,
      mapLookup
          (xs.foldl
            (fun acc p => if p.1.kind == kLease then mapInsert acc p.1.claimId p.2 else acc) acc)
          cid =
        some i →
      i < claims.length := by
  induction xs generalizing acc with
  | nil =>
    intro cid i hlook
    exact hacc cid i hlook
  | cons p rest ih =>
    intro cid i hlook
    have hrest : ∀ q ∈ rest, q.2 < claims.length :=
      fun q hq => hxs q (List.mem_cons_of_mem p hq)
    have hp : p.2 < claims.length := hxs p (by simp)
    by_cases hk : p.1.kind = kLease
    · have hacc' : ∀ cid i, mapLookup (mapInsert acc p.1.claimId p.2) cid = some i →
          i < claims.length := by
        intro cid i hl
        by_cases hid : p.1.claimId = cid
        · have hins := mapLookup_insert_eq acc cid p.2
          rw [hid] at hl
          rw [hins] at hl
          have : i = p.2 := (Option.some.inj hl).symm
          simpa [this] using hp
        · have hne : cid ≠ p.1.claimId := Ne.symm hid
          have : mapLookup acc cid = some i := by
            simpa [mapLookup_insert_ne acc p.1.claimId cid p.2 hne] using hl
          exact hacc cid i this
      have hfold :
          (p :: rest).foldl
              (fun acc p => if p.1.kind == kLease then mapInsert acc p.1.claimId p.2 else acc) acc =
            rest.foldl
              (fun acc p => if p.1.kind == kLease then mapInsert acc p.1.claimId p.2 else acc)
              (mapInsert acc p.1.claimId p.2) := by
        simp [List.foldl_cons, hk]
      rw [hfold] at hlook
      exact ih _ hacc' hrest cid i hlook
    · have hfold :
          (p :: rest).foldl
              (fun acc p => if p.1.kind == kLease then mapInsert acc p.1.claimId p.2 else acc) acc =
            rest.foldl
              (fun acc p => if p.1.kind == kLease then mapInsert acc p.1.claimId p.2 else acc) acc := by
        simp [List.foldl_cons, hk]
      rw [hfold] at hlook
      exact ih acc hacc hrest cid i hlook

theorem rebuild_claimLease_bound (s : RecState) :
    ∀ cid i, mapLookup (rebuildIndex s).claimLease cid = some i → i < s.claims.length := by
  intro cid i hlook
  have hmap : (rebuildIndex s).claimLease =
      s.claims.zipIdx.foldl
        (fun acc p => if p.1.kind == kLease then mapInsert acc p.1.claimId p.2 else acc) [] := by
    simp [rebuildIndex]
  rw [hmap] at hlook
  exact claimLeaseFold_bound s.claims s.claims.zipIdx []
    (by intro cid i h; simp [mapLookup] at h) (fun p hp => zipIdx_snd_lt s.claims p hp) cid i hlook

theorem genesis_claimLease_bound (t0 : Timestamp) :
    ∀ cid i, mapLookup (genesisRec t0).index.claimLease cid = some i →
      i < (genesisRec t0).claims.length := by
  intro cid i hlook
  simp [genesisRec, GraphIndex.empty, mapLookup] at hlook

theorem leaseNodeRows_mem (claims : List ClaimRow) (nr : NodeId → Bool) (nid : NodeId) (r : Nat) :
    r ∈ leaseNodeRows claims nr nid ↔
      r < claims.length ∧ leaseRowLive claims nr r = true ∧
        (match listGet? claims r with
          | some row => row.nodeId = nid
          | none => False) := by
  unfold leaseNodeRows liveLeaseRows
  constructor
  · intro h
    have hf := List.mem_filter.mp h
    have hr := List.mem_filter.mp hf.1
    have hlt : r < claims.length := List.mem_range.mp hr.1
    refine ⟨hlt, hr.2, ?_⟩
    cases hg : listGet? claims r with
    | none =>
      simp [hg] at hf
    | some row =>
      simp [hg] at hf
      exact hf.2
  · intro ⟨hlt, hlive, hnid⟩
    apply List.mem_filter.mpr
    constructor
    · exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hlive⟩
    · cases hg : listGet? claims r with
      | none =>
        simp [hg] at hnid
      | some row =>
        simp [hg] at hnid ⊢
        exact hnid

theorem noteClaim_stable (idx : GraphIndex) (claims : List ClaimRow) (i : Nat) :
    (noteClaim idx claims i).kinds = idx.kinds ∧
      (noteClaim idx claims i).nodeExists = idx.nodeExists ∧
        (noteClaim idx claims i).retiredNodes = idx.retiredNodes ∧
          (noteClaim idx claims i).activeNodes = idx.activeNodes ∧
            (noteClaim idx claims i).edgeExists = idx.edgeExists ∧
              (noteClaim idx claims i).retiredEdges = idx.retiredEdges ∧
                (noteClaim idx claims i).activeEdges = idx.activeEdges ∧
                  (noteClaim idx claims i).edgesFrom = idx.edgesFrom ∧
                    (noteClaim idx claims i).edgesTo = idx.edgesTo ∧
                      (noteClaim idx claims i).changesAt = idx.changesAt := by
  unfold noteClaim
  cases hg : listGet? claims i with
  | none =>
    simp
  | some row =>
    simp
    by_cases hr : row.kind = kRetired
    · simp [hr, dropLiveLease]
    · simp [hr]
      by_cases hl : leaseLiveIdx
          { idx with
            claimExists := setInsert idx.claimExists row.claimId
            claimHistory := pushListMap idx.claimHistory row.nodeId i
            claimLease :=
              if row.kind = kLease then mapInsert idx.claimLease row.claimId i
              else idx.claimLease }
          row = true
      · simp [hl]
      · simp [hl]

theorem noteEvent_stable (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).kinds = idx.kinds ∧
      (noteEvent idx ev).nodeExists = idx.nodeExists ∧
        (noteEvent idx ev).retiredNodes = idx.retiredNodes ∧
          (noteEvent idx ev).activeNodes = idx.activeNodes ∧
            (noteEvent idx ev).edgeExists = idx.edgeExists ∧
              (noteEvent idx ev).retiredEdges = idx.retiredEdges ∧
                (noteEvent idx ev).activeEdges = idx.activeEdges ∧
                  (noteEvent idx ev).edgesFrom = idx.edgesFrom ∧
                    (noteEvent idx ev).edgesTo = idx.edgesTo ∧
                      (noteEvent idx ev).claimExists = idx.claimExists ∧
                        (noteEvent idx ev).retiredClaims = idx.retiredClaims ∧
                          (noteEvent idx ev).claimLease = idx.claimLease ∧
                            (noteEvent idx ev).claimHistory = idx.claimHistory ∧
                              (noteEvent idx ev).liveLeases = idx.liveLeases ∧
                                (noteEvent idx ev).leasesByNode = idx.leasesByNode := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> simp

theorem sealChanges_stable (s : RecState) :
    (sealChanges s).kinds = s.index.kinds ∧
      (sealChanges s).nodeExists = s.index.nodeExists ∧
        (sealChanges s).retiredNodes = s.index.retiredNodes ∧
          (sealChanges s).activeNodes = s.index.activeNodes ∧
            (sealChanges s).edgeExists = s.index.edgeExists ∧
              (sealChanges s).retiredEdges = s.index.retiredEdges ∧
                (sealChanges s).activeEdges = s.index.activeEdges ∧
                  (sealChanges s).edgesFrom = s.index.edgesFrom ∧
                    (sealChanges s).edgesTo = s.index.edgesTo ∧
                      (sealChanges s).claimExists = s.index.claimExists ∧
                        (sealChanges s).retiredClaims = s.index.retiredClaims ∧
                          (sealChanges s).claimLease = s.index.claimLease ∧
                            (sealChanges s).claimHistory = s.index.claimHistory ∧
                              (sealChanges s).liveLeases = s.index.liveLeases ∧
                                (sealChanges s).leasesByNode = s.index.leasesByNode := by
  unfold sealChanges
  cases s.events.getLast? <;> simp

theorem lease_rows_eq_of_same_id (s : RecState) (h : Reachable (toCore s))
    (c1 c2 : ClaimRow) (h1 : c1 ∈ s.claims) (h2 : c2 ∈ s.claims)
    (hk1 : c1.kind = kLease) (hk2 : c2.kind = kLease) (hid : c1.claimId = c2.claimId) :
    c1 = c2 := by
  have hu := reachable_leaseIdsUnique (toCore s) h
  have hm1 : c1 ∈ (toCore s).claims := by
    simpa [toCore] using List.mem_reverse.mpr h1
  have hm2 : c2 ∈ (toCore s).claims := by
    simpa [toCore] using List.mem_reverse.mpr h2
  have e1 := hu c1 hm1 hk1
  have e2 := hu c2 hm2 hk2
  rw [hid] at e1
  exact Option.some.inj (e1.symm.trans e2)

theorem lease_row_node_of_claim (s : RecState) (h : Reachable (toCore s))
    (row : ClaimRow) (hold : (toCore s).claimLease row.claimId = some row)
    (r : Nat) (c : ClaimRow) (hg : listGet? s.claims r = some c)
    (hk : c.kind = kLease) (hid : c.claimId = row.claimId) :
    c.nodeId = row.nodeId := by
  have hc : c ∈ s.claims := List.mem_of_getElem? hg
  have hpred : ((fun c => c.claimId == row.claimId && c.kind == kLease) row) = true := by
    have := List.find?_some hold
    simpa [GraphState.claimLease] using this
  have hkrow : row.kind = kLease := by
    simpa using hpred
  have hrow : row ∈ s.claims := by
    have hmem : row ∈ (toCore s).claims := List.mem_of_find?_eq_some hold
    simpa [toCore] using List.mem_reverse.mp hmem
  have := lease_rows_eq_of_same_id s h c row hc hrow hk hkrow hid
  simp [this]

theorem changesAt_push_claim (g : GraphState) (row : ClaimRow) (eid : EventId)
    (hrow : row.eventId = g.lastEventId + 1)
    (hv : ∀ r ∈ g.vocab, r.eventId ≠ g.lastEventId + 1)
    (hn : ∀ r ∈ g.nodes, r.eventId ≠ g.lastEventId + 1)
    (he : ∀ r ∈ g.edges, r.eventId ≠ g.lastEventId + 1)
    (hc : ∀ r ∈ g.claims, r.eventId ≠ g.lastEventId + 1) :
    ({ g with claims := row :: g.claims }).changesAt eid =
      if eid = g.lastEventId + 1 then [Change.claim row] else g.changesAt eid := by
  unfold GraphState.changesAt
  by_cases hid : eid = g.lastEventId + 1
  · subst hid
    have hvf : g.vocab.filter (fun r => r.eventId == g.lastEventId + 1) = [] :=
      filter_event_none _ _ _ hv
    have hnf : g.nodes.filter (fun r => r.eventId == g.lastEventId + 1) = [] :=
      filter_event_none _ _ _ hn
    have hef : g.edges.filter (fun r => r.eventId == g.lastEventId + 1) = [] :=
      filter_event_none _ _ _ he
    have hcf := filter_event_cons_eq (fun r : ClaimRow => r.eventId) row g.claims
      (g.lastEventId + 1) hrow hc
    simp [hvf, hnf, hef, hcf]
  · have hne : row.eventId ≠ eid := by
      intro heq
      exact hid (heq.symm.trans hrow)
    have hcf := filter_event_cons_ne (fun r : ClaimRow => r.eventId) row g.claims eid hne
    simp [hid, hcf]

def acquireClaimRow (ev : EventRow) (nid : NodeId) (holder : String) (exp : Timestamp)
    (cid : ClaimId) : ClaimRow :=
  { eventId := ev.eventId, claimId := cid, nodeId := nid, holder := holder, kind := kLease,
    expiresAt := exp }

theorem applyChecked_acquire_eq (s : RecState) (ev : EventRow) (nid : NodeId) (holder : String)
    (exp : Timestamp) (cid : ClaimId) :
    applyChecked s ev (.acquireClaim nid holder exp cid) =
      { s with
        events := s.events ++ [ev]
        claims := s.claims ++ [acquireClaimRow ev nid holder exp cid]
        index :=
          sealChanges
            { s with
              events := s.events ++ [ev]
              claims := s.claims ++ [acquireClaimRow ev nid holder exp cid]
              index :=
                noteClaim (noteEvent s.index ev)
                  (s.claims ++ [acquireClaimRow ev nid holder exp cid]) s.claims.length } } := by
  unfold applyChecked acquireClaimRow
  simp

theorem acquire_step_guards (s : GraphState) (now : Timestamp) (nid : NodeId) (holder : String)
    (exp : Timestamp) (cid : ClaimId) (eid : EventId) (g' : GraphState)
    (hstep : step s now (.acquireClaim nid holder exp cid) = .ok (eid, g')) :
    s.nodeExists nid = true ∧ s.nodeRetired nid = false ∧ s.claimExists cid = false ∧
      g' = { s with
        events := nextEvent s now :: s.events
        claims :=
          { eventId := (nextEvent s now).eventId, claimId := cid, nodeId := nid,
            holder := holder, kind := kLease, expiresAt := exp } :: s.claims } := by
  unfold step at hstep
  dsimp only at hstep
  split at hstep
  · contradiction
  · next hex =>
    split at hstep
    · contradiction
    · next hret =>
      split at hstep
      · contradiction
      · next hcl =>
        split at hstep
        · contradiction
        · next hle =>
          split at hstep
          · contradiction
          · next _ =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            have hex' : s.nodeExists nid = true := by
              cases hb : s.nodeExists nid
              · simp [hb] at hex
              · rfl
            have hret' : s.nodeRetired nid = false := by
              cases hb : s.nodeRetired nid
              · rfl
              · simp [hb] at hret
            have hcl' : s.claimExists cid = false := by
              cases hb : s.claimExists cid
              · rfl
              · simp [hb] at hcl
            exact ⟨hex', hret', hcl', rfl⟩

theorem acquire_index_fields (s : RecState) (ev : EventRow) (nid : NodeId) (holder : String)
    (exp : Timestamp) (cid : ClaimId) :
    let s' := applyChecked s ev (.acquireClaim nid holder exp cid)
    s'.index.kinds = s.index.kinds ∧
      s'.index.nodeExists = s.index.nodeExists ∧
        s'.index.retiredNodes = s.index.retiredNodes ∧
          s'.index.activeNodes = s.index.activeNodes ∧
            s'.index.edgeExists = s.index.edgeExists ∧
              s'.index.retiredEdges = s.index.retiredEdges ∧
                s'.index.activeEdges = s.index.activeEdges ∧
                  s'.index.edgesFrom = s.index.edgesFrom ∧
                    s'.index.edgesTo = s.index.edgesTo ∧
                      s'.nodes = s.nodes ∧
                        s'.edges = s.edges := by
  let row := acquireClaimRow ev nid holder exp cid
  let sNote : RecState :=
    { s with
      events := s.events ++ [ev]
      claims := s.claims ++ [row]
      index := noteClaim (noteEvent s.index ev) (s.claims ++ [row]) s.claims.length }
  have hs' := applyChecked_acquire_eq s ev nid holder exp cid
  have hse := sealChanges_stable sNote
  have hnc := noteClaim_stable (noteEvent s.index ev) (s.claims ++ [row]) s.claims.length
  have hne := noteEvent_stable s.index ev
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hs', sNote, row, hse.1, hnc.1, hne.1]
  · simp [hs', sNote, row, hse.2.1, hnc.2.1, hne.2.1]
  · simp [hs', sNote, row, hse.2.2.1, hnc.2.2.1, hne.2.2.1]
  · simp [hs', sNote, row, hse.2.2.2.1, hnc.2.2.2.1, hne.2.2.2.1]
  · simp [hs', sNote, row, hse.2.2.2.2.1, hnc.2.2.2.2.1, hne.2.2.2.2.1]
  · simp [hs', sNote, row, hse.2.2.2.2.2.1, hnc.2.2.2.2.2.1, hne.2.2.2.2.2.1]
  · simp [hs', sNote, row, hse.2.2.2.2.2.2.1, hnc.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.1]
  · simp [hs', sNote, row, hse.2.2.2.2.2.2.2.1, hnc.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1]
  · simp [hs', sNote, row, hse.2.2.2.2.2.2.2.2.1, hnc.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1]
  · simp [hs']
  · simp [hs']

theorem acquireClaim_preserves (s : RecState) (now : Timestamp) (nid : NodeId) (holder : String)
    (exp : Timestamp) (cid : ClaimId) (eid : EventId) (g' : GraphState)
    (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s)
    (hstep : step (toCore s) now (.acquireClaim nid holder exp cid) = .ok (eid, g')) :
    IndexRepresents (applyChecked s (nextEventRec s now) (.acquireClaim nid holder exp cid)) ∧
      toCore (applyChecked s (nextEventRec s now) (.acquireClaim nid holder exp cid)) = g' := by
  let ev := nextEventRec s now
  let row := acquireClaimRow ev nid holder exp cid
  let s' := applyChecked s ev (.acquireClaim nid holder exp cid)
  have hg := acquire_step_guards (toCore s) now nid holder exp cid eid g' hstep
  have hev : ev = nextEvent (toCore s) now := nextEventRec_eq s now
  have hcore : toCore s' = g' := by
    have hs' : s' =
        { s with
          events := s.events ++ [ev]
          claims := s.claims ++ [row]
          index :=
            sealChanges
              { s with
                events := s.events ++ [ev]
                claims := s.claims ++ [row]
                index := noteClaim (noteEvent s.index ev) (s.claims ++ [row]) s.claims.length } } :=
      applyChecked_acquire_eq s ev nid holder exp cid
    rw [hs', hg.2.2.2]
    simp [toCore, reverse_append_row, hev, row, acquireClaimRow, ev]
  have hfresh : (toCore s).claimExists row.claimId = false := by
    simpa [row, acquireClaimRow] using hg.2.2.1
  have hnode : (toCore s).nodeRetired row.nodeId = false := by
    simpa [row, acquireClaimRow] using hg.2.1
  have hkind : row.kind = kLease := by simp [row, acquireClaimRow]
  let sNote : RecState :=
    { s with
      events := s.events ++ [ev]
      claims := s.claims ++ [row]
      index := noteClaim (noteEvent s.index ev) (s.claims ++ [row]) s.claims.length }
  have hclaims : ClaimsRepresent sNote.index sNote := by
    have hnote : (noteEvent s.index ev).claimExists = s.index.claimExists :=
      (noteEvent_stable s.index ev).2.2.2.2.2.2.2.2.2.1
    have hsets : SetsRepresent (noteEvent s.index ev) (toCore s) := by
      have hs := hrep.2.2.2.1
      rcases hs with ⟨h1, h2, h3, h4, h5, h6⟩
      have hn := noteEvent_stable s.index ev
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro nid'
        simpa [hn.2.1] using h1 nid'
      · intro nid'
        simpa [hn.2.2.1] using h2 nid'
      · intro eid'
        simpa [hn.2.2.2.2.1] using h3 eid'
      · intro eid'
        simpa [hn.2.2.2.2.2.1] using h4 eid'
      · intro cid'
        simpa [hn.2.2.2.2.2.2.2.2.2.1] using h5 cid'
      · intro cid'
        simpa [hn.2.2.2.2.2.2.2.2.2.2.1] using h6 cid'
    have hcrep : ClaimsRepresent (noteEvent s.index ev) s := by
      have hc := hrep.2.2.2.2.1
      rcases hc with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      have hn := noteEvent_stable s.index ev
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro cid'
        simpa [hn.2.2.2.2.2.2.2.2.2.1] using h1 cid'
      · intro cid'
        simpa [hn.2.2.2.2.2.2.2.2.2.2.1] using h2 cid'
      · intro cid'
        have : claimLeaseRow s.claims (noteEvent s.index ev) cid' = claimLeaseRow s.claims s.index cid' := by
          simp [claimLeaseRow, hn.2.2.2.2.2.2.2.2.2.2.2.1]
        simpa [this] using h3 cid'
      · intro nid'
        simpa [hn.2.2.2.2.2.2.2.2.2.2.2.2.1] using h4 nid'
      · simpa [LeasesCanonical, hn.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using h5
      · intro cid' i hlook
        have : mapLookup s.index.claimLease cid' = some i := by
          simpa [hn.2.2.2.2.2.2.2.2.2.2.2.1] using hlook
        exact h6 cid' i this
      · intro nid'
        simpa [hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2] using h7 nid'
    have hnote := noteClaim_lease_claims (noteEvent s.index ev) s row hcrep hsets hkind hfresh hnode
    have hclN : (toCore sNote).claims = (toCore { s with claims := s.claims ++ [row] }).claims := by
      simp [sNote, toCore]
    have hnrN : (toCore sNote).nodeRetired = (toCore { s with claims := s.claims ++ [row] }).nodeRetired := by
      funext nid'
      simp [sNote, toCore, GraphState.nodeRetired]
    rcases hnote with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro cid'
      have := h1 cid'
      simpa [sNote, GraphState.claimExists, hclN] using this
    · intro cid'
      have := h2 cid'
      simpa [sNote, GraphState.claimRetired, hclN] using this
    · intro cid'
      have := h3 cid'
      simpa [sNote, GraphState.claimLease, hclN] using this
    · intro nid'
      simpa [sNote] using h4 nid'
    · have h5' := h5
      simpa [sNote, LeasesCanonical, hnrN] using h5'
    · intro cid' i hlook
      have : mapLookup (noteClaim (noteEvent s.index ev) (s.claims ++ [row]) s.claims.length).claimLease cid' =
          some i := by
        simpa [sNote] using hlook
      simpa [sNote] using h6 cid' i this
    · intro nid'
      have := h7 nid'
      simpa [sNote, hnrN] using this
  have hseal := sealChanges_stable sNote
  have hclaims' : ClaimsRepresent s'.index s' := by
    have hs' : s' = { sNote with index := sealChanges sNote } := by
      have := applyChecked_acquire_eq s ev nid holder exp cid
      simp [s', sNote, row, acquireClaimRow, this]
    rw [hs']
    have hnrS :
        (toCore { sNote with index := sealChanges sNote }).nodeRetired = (toCore sNote).nodeRetired := by
      funext nid'
      simp [toCore, GraphState.nodeRetired]
    rcases hclaims with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro cid'
      have := h1 cid'
      simpa [GraphState.claimExists, toCore, hseal.2.2.2.2.2.2.2.2.2.1] using this
    · intro cid'
      have := h2 cid'
      simpa [GraphState.claimRetired, toCore, hseal.2.2.2.2.2.2.2.2.2.2.1] using this
    · intro cid'
      have hrowEq : claimLeaseRow sNote.claims (sealChanges sNote) cid' =
          claimLeaseRow sNote.claims sNote.index cid' := by
        simp [claimLeaseRow, hseal.2.2.2.2.2.2.2.2.2.2.2.1]
      have := h3 cid'
      simpa [GraphState.claimLease, toCore, hrowEq] using this
    · intro nid'
      simpa [hseal.2.2.2.2.2.2.2.2.2.2.2.2.1] using h4 nid'
    · have h5' := h5
      simpa [hnrS, LeasesCanonical, hseal.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using h5'
    · intro cid' i hlook
      have : mapLookup sNote.index.claimLease cid' = some i := by
        simpa [hseal.2.2.2.2.2.2.2.2.2.2.2.1] using hlook
      exact h6 cid' i this
    · intro nid'
      have := h7 nid'
      simpa [hnrS, hseal.2.2.2.2.2.2.2.2.2.2.2.2.2.2] using this
  have hfld := acquire_index_fields s ev nid holder exp cid
  rcases hfld with ⟨hkEq, hnEx, hnRet, haN, heEx, heRet, haE, heFrom, heTo, hnEq, heEq⟩
  have hkinds : KindsRepresent s'.index (toCore s') := by
    have hto : (toCore s').vocab = (toCore s).vocab := by
      simp [hcore, hg.2.2.2]
    intro k
    have hold := hrep.1 k
    have hex : (toCore s').kindExists k = (toCore s).kindExists k := by
      simp [GraphState.kindExists, hto]
    have hret : (toCore s').kindRetired k = (toCore s).kindRetired k := by
      simp [GraphState.kindRetired, hto]
    have hkEq' : s'.index.kinds = s.index.kinds := hkEq
    simp [hkEq', hex, hret, hold]
  have hslots : SlotsRepresentIndex s'.index s' := by
    have hold := hrep.2.1
    rcases hold with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [haN, hnEq]
      exact h1
    · rw [haE, heEq, hnEq]
      exact h2
  have hsets : SetsRepresent s'.index (toCore s') := by
    have hnodes : (toCore s').nodes = (toCore s).nodes := by simp [hcore, hg.2.2.2]
    have hedges : (toCore s').edges = (toCore s).edges := by simp [hcore, hg.2.2.2]
    have hold := hrep.2.2.2.1
    rcases hold with ⟨h1, h2, h3, h4, h5, h6⟩
    rcases hclaims' with ⟨c1, c2, _⟩
    refine ⟨?_, ?_, ?_, ?_, c1, c2⟩
    · intro nid'
      have hx : (toCore s').nodeExists nid' = (toCore s).nodeExists nid' := by
        simp [GraphState.nodeExists, hnodes]
      rw [hnEx, hx]
      exact h1 nid'
    · intro nid'
      have hx : (toCore s').nodeRetired nid' = (toCore s).nodeRetired nid' := by
        simp [GraphState.nodeRetired, hnodes]
      rw [hnRet, hx]
      exact h2 nid'
    · intro eid'
      have hx : (toCore s').edgeExists eid' = (toCore s).edgeExists eid' := by
        simp [GraphState.edgeExists, hedges]
      rw [heEx, hx]
      exact h3 eid'
    · intro eid'
      have hx : (toCore s').edgeRetired eid' = (toCore s).edgeRetired eid' := by
        simp [GraphState.edgeRetired, hedges]
      rw [heRet, hx]
      exact h4 eid'
  have hedgesF : EdgesFromRepresent s'.index s' := by
    intro nid'
    have hold := hrep.2.2.2.2.2.1 nid'
    rw [heFrom, hnEq, heEq]
    exact hold
  have hedgesT : EdgesToRepresent s'.index s' := by
    intro nid'
    have hold := hrep.2.2.2.2.2.2.1 nid'
    rw [heTo, hnEq, heEq]
    exact hold
  have hchanges : ChangesRepresent s'.index (toCore s') := by
    intro eid'
    have hs' := applyChecked_acquire_eq s ev nid holder exp cid
    have hlast : sNote.events.getLast? = some ev := by
      simp [sNote, List.getLast?_concat]
    have hidEv : ev.eventId = (toCore s).lastEventId + 1 := by
      simp [ev, nextEventRec, lastEventId_toCore]
    have holdC : ∀ r ∈ s.claims, r.eventId ≠ ev.eventId := by
      intro r hr
      rw [hidEv]
      exact old_rows_event_ne (fun r : ClaimRow => r.eventId) s.claims (toCore s).lastEventId
        (reachable_claim_event_le s hreach) r hr
    have hnewC : ∀ r ∈ [row], r.eventId = ev.eventId := by
      intro r hr
      simp at hr
      simp [hr, row, acquireClaimRow]
    by_cases hid : eid' = ev.eventId
    · have hsealEq :=
        sealChanges_eq_core sNote ev hlast s.vocab [] s.nodes [] s.edges [] s.claims [row]
          (by simp [sNote]) (by simp [sNote]) (by simp [sNote]) (by simp [sNote])
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : VocabRow => r.eventId) s.vocab (toCore s).lastEventId
              (reachable_vocab_event_le s hreach) r hr)
          (by intro r hr; cases hr)
          (by intro r hr; cases hr)
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : NodeRow => r.eventId) s.nodes (toCore s).lastEventId
              (reachable_node_event_le s hreach) r hr)
          (by intro r hr; cases hr)
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : EdgeRow => r.eventId) s.edges (toCore s).lastEventId
              (reachable_edge_event_le s hreach) r hr)
          (by intro r hr; cases hr)
          holdC hnewC
      have hsidx : s'.index = sealChanges sNote := by
        simp [s', hs', sNote, row]
      rw [hsidx, hid]
      have hch : (toCore s').changesAt ev.eventId = (toCore sNote).changesAt ev.eventId := by
        have hsEq : s' = { sNote with index := sealChanges sNote } := by
          simp [s', hs', sNote, row]
        simp [hsEq, toCore]
      rw [hch]
      simp [hsealEq]
    · have hnoteCh : (noteClaim (noteEvent s.index ev) (s.claims ++ [row]) s.claims.length).changesAt =
          (noteEvent s.index ev).changesAt :=
        (noteClaim_stable (noteEvent s.index ev) (s.claims ++ [row]) s.claims.length).2.2.2.2.2.2.2.2.2
      have holdLook : mapLookup s'.index.changesAt eid' = mapLookup s.index.changesAt eid' := by
        have h3 : mapLookup (sealChanges sNote).changesAt eid' = mapLookup sNote.index.changesAt eid' :=
          sealChanges_changes_other sNote ev eid' hlast hid
        have h1 := noteEvent_changes_other s.index ev eid' hid
        simp [s', hs', sNote, row, h3, hnoteCh, h1]
      have holdRep := hrep.2.2.1 eid'
      have hbound := old_core_event_ne s hreach
      have hrowId : row.eventId = (toCore s).lastEventId + 1 := by
        simp [row, acquireClaimRow, hidEv]
      have hframe :=
        changesAt_push_claim (toCore s) row eid' hrowId hbound.1 hbound.2.1 hbound.2.2.1 hbound.2.2.2
      have hneId : eid' ≠ (toCore s).lastEventId + 1 := by
        intro heq
        exact hid (by simp [hidEv, heq])
      have hcoreCh : (toCore s').changesAt eid' = (toCore s).changesAt eid' := by
        have hf := hframe
        simp [hneId] at hf
        have : toCore s' = { toCore s with events := ev :: (toCore s).events, claims := row :: (toCore s).claims } := by
          have hs'' := applyChecked_acquire_eq s ev nid holder exp cid
          simp [s', hs'', toCore, reverse_append_row, row]
        have hch : ({ toCore s with events := ev :: (toCore s).events, claims := row :: (toCore s).claims }).changesAt eid' =
            ({ toCore s with claims := row :: (toCore s).claims }).changesAt eid' := by
          simp [GraphState.changesAt]
        simp [this, hch, hf]
      simp [holdLook, holdRep, hcoreCh]
  have hby : ActiveNodesByIdRepresent s'.index s' := by
    refine activeNodesById_frame s s' ?_ ?_ hrep.2.2.2.2.2.2.2
    · have hs' := applyChecked_acquire_eq s ev nid holder exp cid
      simp [s', hs']
    · have hs' := applyChecked_acquire_eq s ev nid holder exp cid
      simp [s', hs', sealChanges_activeNodesById, noteClaim_activeNodesById, noteEvent_activeNodesById]
  exact ⟨⟨hkinds, hslots, hchanges, hsets, hclaims', hedgesF, hedgesT, hby⟩, hcore⟩

theorem claimLeaseQ_noteEvent (s : RecState) (ev : EventRow) (cid : ClaimId) :
    claimLeaseQ { s with events := s.events ++ [ev], index := noteEvent s.index ev } cid =
      claimLeaseQ s cid := by
  have hne := noteEvent_stable s.index ev
  simp [claimLeaseQ, hne.2.2.2.2.2.2.2.2.2.2.2.1]

theorem retire_step_guards (s : GraphState) (now : Timestamp) (cid : ClaimId)
    (eid : EventId) (g' : GraphState)
    (hstep : step s now (.retireClaim cid) = .ok (eid, g')) :
    ∃ old, s.claimLease cid = some old ∧ s.claimRetired cid = false ∧
      g' = { s with
        events := nextEvent s now :: s.events
        claims :=
          { eventId := (nextEvent s now).eventId, claimId := cid, nodeId := old.nodeId,
            holder := old.holder, kind := kRetired, expiresAt := old.expiresAt } :: s.claims } := by
  unfold step at hstep
  dsimp only at hstep
  cases hlook : s.claimLease cid with
  | none =>
    simp [hlook] at hstep
  | some old =>
    simp [hlook] at hstep
    split at hstep
    · contradiction
    · next hret =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      have hret' : s.claimRetired cid = false := by
        cases hb : s.claimRetired cid
        · rfl
        · simp [hb] at hret
      exact ⟨old, rfl, hret', rfl⟩

theorem applyChecked_retire_eq (s : RecState) (ev : EventRow) (cid : ClaimId) (old : ClaimRow)
    (hold : claimLeaseQ s cid = some old) :
    applyChecked s ev (.retireClaim cid) =
      { s with
        events := s.events ++ [ev]
        claims := s.claims ++ [retiredClaimRow ev cid old]
        index :=
          sealChanges
            { s with
              events := s.events ++ [ev]
              claims := s.claims ++ [retiredClaimRow ev cid old]
              index :=
                noteClaim (noteEvent s.index ev)
                  (s.claims ++ [retiredClaimRow ev cid old]) s.claims.length } } := by
  have hlook :
      claimLeaseQ { s with events := s.events ++ [ev], index := noteEvent s.index ev } cid =
        some old := by
    rw [claimLeaseQ_noteEvent, hold]
  unfold applyChecked
  simp [hlook]

theorem retire_index_fields (s : RecState) (ev : EventRow) (cid : ClaimId) (old : ClaimRow)
    (hold : claimLeaseQ s cid = some old) :
    let s' := applyChecked s ev (.retireClaim cid)
    s'.index.kinds = s.index.kinds ∧
      s'.index.nodeExists = s.index.nodeExists ∧
        s'.index.retiredNodes = s.index.retiredNodes ∧
          s'.index.activeNodes = s.index.activeNodes ∧
            s'.index.edgeExists = s.index.edgeExists ∧
              s'.index.retiredEdges = s.index.retiredEdges ∧
                s'.index.activeEdges = s.index.activeEdges ∧
                  s'.index.edgesFrom = s.index.edgesFrom ∧
                    s'.index.edgesTo = s.index.edgesTo ∧
                      s'.nodes = s.nodes ∧
                        s'.edges = s.edges := by
  let row := retiredClaimRow ev cid old
  let sNote : RecState :=
    { s with
      events := s.events ++ [ev]
      claims := s.claims ++ [row]
      index := noteClaim (noteEvent s.index ev) (s.claims ++ [row]) s.claims.length }
  have hs' := applyChecked_retire_eq s ev cid old hold
  have hse := sealChanges_stable sNote
  have hnc := noteClaim_stable (noteEvent s.index ev) (s.claims ++ [row]) s.claims.length
  have hne := noteEvent_stable s.index ev
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hs', sNote, row, hse.1, hnc.1, hne.1]
  · simp [hs', sNote, row, hse.2.1, hnc.2.1, hne.2.1]
  · simp [hs', sNote, row, hse.2.2.1, hnc.2.2.1, hne.2.2.1]
  · simp [hs', sNote, row, hse.2.2.2.1, hnc.2.2.2.1, hne.2.2.2.1]
  · simp [hs', sNote, row, hse.2.2.2.2.1, hnc.2.2.2.2.1, hne.2.2.2.2.1]
  · simp [hs', sNote, row, hse.2.2.2.2.2.1, hnc.2.2.2.2.2.1, hne.2.2.2.2.2.1]
  · simp [hs', sNote, row, hse.2.2.2.2.2.2.1, hnc.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.1]
  · simp [hs', sNote, row, hse.2.2.2.2.2.2.2.1, hnc.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1]
  · simp [hs', sNote, row, hse.2.2.2.2.2.2.2.2.1, hnc.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1]
  · simp [hs']
  · simp [hs']

theorem retireClaim_preserves (s : RecState) (now : Timestamp) (cid : ClaimId)
    (eid : EventId) (g' : GraphState)
    (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s)
    (hstep : step (toCore s) now (.retireClaim cid) = .ok (eid, g')) :
    IndexRepresents (applyChecked s (nextEventRec s now) (.retireClaim cid)) ∧
      toCore (applyChecked s (nextEventRec s now) (.retireClaim cid)) = g' := by
  let ev := nextEventRec s now
  have hg := retire_step_guards (toCore s) now cid eid g' hstep
  rcases hg with ⟨old, hlook, hret, hg'⟩
  have hQ : claimLeaseQ s cid = some old := by
    have hrepC := hrep.2.2.2.2.1.2.2.1 cid
    simpa [claimLeaseQ, claimLeaseRow, hlook] using hrepC
  let row := retiredClaimRow ev cid old
  let s' := applyChecked s ev (.retireClaim cid)
  have hev : ev = nextEvent (toCore s) now := nextEventRec_eq s now
  have hcore : toCore s' = g' := by
    have hs' := applyChecked_retire_eq s ev cid old hQ
    simp [s', hs', hg', toCore, reverse_append_row, hev, row, retiredClaimRow, ev]
  have hkind : row.kind = kRetired := by simp [row, retiredClaimRow]
  have hnodeOfClaim : ∀ r c, listGet? s.claims r = some c → c.kind = kLease →
      c.claimId = row.claimId → c.nodeId = row.nodeId := by
    intro r c hget hk hid
    have hlease : (toCore s).claimLease old.claimId = some old := by
      have hp := List.find?_some hlook
      have hidOld : old.claimId = cid := by
        simp at hp
        exact hp.1
      simpa [hidOld] using hlook
    have hidOld : old.claimId = cid := by
      have hp := List.find?_some hlook
      simp at hp
      exact hp.1
    have hnode := lease_row_node_of_claim s hreach old hlease r c hget hk (by
      have : c.claimId = cid := by simpa [row, retiredClaimRow] using hid
      simpa [hidOld] using this)
    simpa [row, retiredClaimRow] using hnode
  let sNote : RecState :=
    { s with
      events := s.events ++ [ev]
      claims := s.claims ++ [row]
      index := noteClaim (noteEvent s.index ev) (s.claims ++ [row]) s.claims.length }
  have hclaims : ClaimsRepresent sNote.index sNote := by
    have hn := noteEvent_stable s.index ev
    have hcrep : ClaimsRepresent (noteEvent s.index ev) s := by
      have hc := hrep.2.2.2.2.1
      rcases hc with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro cid'
        simpa [hn.2.2.2.2.2.2.2.2.2.1] using h1 cid'
      · intro cid'
        simpa [hn.2.2.2.2.2.2.2.2.2.2.1] using h2 cid'
      · intro cid'
        have : claimLeaseRow s.claims (noteEvent s.index ev) cid' = claimLeaseRow s.claims s.index cid' := by
          simp [claimLeaseRow, hn.2.2.2.2.2.2.2.2.2.2.2.1]
        simpa [this] using h3 cid'
      · intro nid'
        simpa [hn.2.2.2.2.2.2.2.2.2.2.2.2.1] using h4 nid'
      · simpa [LeasesCanonical, hn.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using h5
      · intro cid' i hlook'
        have : mapLookup s.index.claimLease cid' = some i := by
          simpa [hn.2.2.2.2.2.2.2.2.2.2.2.1] using hlook'
        exact h6 cid' i this
      · intro nid'
        simpa [hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2] using h7 nid'
    have hnote := noteClaim_retired_claims (noteEvent s.index ev) s row hcrep hkind hnodeOfClaim
    have hclN : (toCore sNote).claims = (toCore { s with claims := s.claims ++ [row] }).claims := by
      simp [sNote, toCore]
    have hnrN : (toCore sNote).nodeRetired = (toCore { s with claims := s.claims ++ [row] }).nodeRetired := by
      funext nid'
      simp [sNote, toCore, GraphState.nodeRetired]
    rcases hnote with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro cid'
      have := h1 cid'
      simpa [sNote, GraphState.claimExists, hclN] using this
    · intro cid'
      have := h2 cid'
      simpa [sNote, GraphState.claimRetired, hclN] using this
    · intro cid'
      have := h3 cid'
      simpa [sNote, GraphState.claimLease, hclN] using this
    · intro nid'
      simpa [sNote] using h4 nid'
    · have h5' := h5
      simpa [sNote, LeasesCanonical, hnrN] using h5'
    · intro cid' i hlook'
      have : mapLookup (noteClaim (noteEvent s.index ev) (s.claims ++ [row]) s.claims.length).claimLease cid' =
          some i := by
        simpa [sNote] using hlook'
      simpa [sNote] using h6 cid' i this
    · intro nid'
      have := h7 nid'
      simpa [sNote, hnrN] using this
  have hseal := sealChanges_stable sNote
  have hclaims' : ClaimsRepresent s'.index s' := by
    have hs' : s' = { sNote with index := sealChanges sNote } := by
      have := applyChecked_retire_eq s ev cid old hQ
      simp [s', sNote, row, this]
    rw [hs']
    have hnrS :
        (toCore { sNote with index := sealChanges sNote }).nodeRetired = (toCore sNote).nodeRetired := by
      funext nid'
      simp [toCore, GraphState.nodeRetired]
    rcases hclaims with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro cid'
      have := h1 cid'
      simpa [GraphState.claimExists, toCore, hseal.2.2.2.2.2.2.2.2.2.1] using this
    · intro cid'
      have := h2 cid'
      simpa [GraphState.claimRetired, toCore, hseal.2.2.2.2.2.2.2.2.2.2.1] using this
    · intro cid'
      have hrowEq : claimLeaseRow sNote.claims (sealChanges sNote) cid' =
          claimLeaseRow sNote.claims sNote.index cid' := by
        simp [claimLeaseRow, hseal.2.2.2.2.2.2.2.2.2.2.2.1]
      have := h3 cid'
      simpa [GraphState.claimLease, toCore, hrowEq] using this
    · intro nid'
      simpa [hseal.2.2.2.2.2.2.2.2.2.2.2.2.1] using h4 nid'
    · have h5' := h5
      simpa [hnrS, LeasesCanonical, hseal.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using h5'
    · intro cid' i hlook'
      have : mapLookup sNote.index.claimLease cid' = some i := by
        simpa [hseal.2.2.2.2.2.2.2.2.2.2.2.1] using hlook'
      exact h6 cid' i this
    · intro nid'
      have := h7 nid'
      simpa [hnrS, hseal.2.2.2.2.2.2.2.2.2.2.2.2.2.2] using this
  have hfld := retire_index_fields s ev cid old hQ
  rcases hfld with ⟨hkEq, hnEx, hnRet, haN, heEx, heRet, haE, heFrom, heTo, hnEq, heEq⟩
  have hkinds : KindsRepresent s'.index (toCore s') := by
    have hto : (toCore s').vocab = (toCore s).vocab := by
      simp [hcore, hg']
    intro k
    have holdK := hrep.1 k
    have hex : (toCore s').kindExists k = (toCore s).kindExists k := by
      simp [GraphState.kindExists, hto]
    have hretK : (toCore s').kindRetired k = (toCore s).kindRetired k := by
      simp [GraphState.kindRetired, hto]
    have hkEq' : s'.index.kinds = s.index.kinds := hkEq
    simp [hkEq', hex, hretK, holdK]
  have hslots : SlotsRepresentIndex s'.index s' := by
    have holdS := hrep.2.1
    rcases holdS with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [haN, hnEq]
      exact h1
    · rw [haE, heEq, hnEq]
      exact h2
  have hsets : SetsRepresent s'.index (toCore s') := by
    have hnodes : (toCore s').nodes = (toCore s).nodes := by simp [hcore, hg']
    have hedges : (toCore s').edges = (toCore s).edges := by simp [hcore, hg']
    have holdS := hrep.2.2.2.1
    rcases holdS with ⟨h1, h2, h3, h4, h5, h6⟩
    rcases hclaims' with ⟨c1, c2, _⟩
    refine ⟨?_, ?_, ?_, ?_, c1, c2⟩
    · intro nid'
      have hx : (toCore s').nodeExists nid' = (toCore s).nodeExists nid' := by
        simp [GraphState.nodeExists, hnodes]
      rw [hnEx, hx]
      exact h1 nid'
    · intro nid'
      have hx : (toCore s').nodeRetired nid' = (toCore s).nodeRetired nid' := by
        simp [GraphState.nodeRetired, hnodes]
      rw [hnRet, hx]
      exact h2 nid'
    · intro eid'
      have hx : (toCore s').edgeExists eid' = (toCore s).edgeExists eid' := by
        simp [GraphState.edgeExists, hedges]
      rw [heEx, hx]
      exact h3 eid'
    · intro eid'
      have hx : (toCore s').edgeRetired eid' = (toCore s).edgeRetired eid' := by
        simp [GraphState.edgeRetired, hedges]
      rw [heRet, hx]
      exact h4 eid'
  have hedgesF : EdgesFromRepresent s'.index s' := by
    intro nid'
    have hold := hrep.2.2.2.2.2.1 nid'
    rw [heFrom, hnEq, heEq]
    exact hold
  have hedgesT : EdgesToRepresent s'.index s' := by
    intro nid'
    have hold := hrep.2.2.2.2.2.2.1 nid'
    rw [heTo, hnEq, heEq]
    exact hold
  have hchanges : ChangesRepresent s'.index (toCore s') := by
    intro eid'
    have hs' := applyChecked_retire_eq s ev cid old hQ
    have hlast : sNote.events.getLast? = some ev := by
      simp [sNote, List.getLast?_concat]
    have hidEv : ev.eventId = (toCore s).lastEventId + 1 := by
      simp [ev, nextEventRec, lastEventId_toCore]
    have holdC : ∀ r ∈ s.claims, r.eventId ≠ ev.eventId := by
      intro r hr
      rw [hidEv]
      exact old_rows_event_ne (fun r : ClaimRow => r.eventId) s.claims (toCore s).lastEventId
        (reachable_claim_event_le s hreach) r hr
    have hnewC : ∀ r ∈ [row], r.eventId = ev.eventId := by
      intro r hr
      simp at hr
      simp [hr, row, retiredClaimRow]
    by_cases hid : eid' = ev.eventId
    · have hsealEq :=
        sealChanges_eq_core sNote ev hlast s.vocab [] s.nodes [] s.edges [] s.claims [row]
          (by simp [sNote]) (by simp [sNote]) (by simp [sNote]) (by simp [sNote])
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : VocabRow => r.eventId) s.vocab (toCore s).lastEventId
              (reachable_vocab_event_le s hreach) r hr)
          (by intro r hr; cases hr)
          (by intro r hr; cases hr)
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : NodeRow => r.eventId) s.nodes (toCore s).lastEventId
              (reachable_node_event_le s hreach) r hr)
          (by intro r hr; cases hr)
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : EdgeRow => r.eventId) s.edges (toCore s).lastEventId
              (reachable_edge_event_le s hreach) r hr)
          (by intro r hr; cases hr)
          holdC hnewC
      have hsidx : s'.index = sealChanges sNote := by
        simp [s', hs', sNote, row]
      rw [hsidx, hid]
      have hch : (toCore s').changesAt ev.eventId = (toCore sNote).changesAt ev.eventId := by
        have hsEq : s' = { sNote with index := sealChanges sNote } := by
          simp [s', hs', sNote, row]
        simp [hsEq, toCore]
      rw [hch]
      simp [hsealEq]
    · have hnoteCh : (noteClaim (noteEvent s.index ev) (s.claims ++ [row]) s.claims.length).changesAt =
          (noteEvent s.index ev).changesAt :=
        (noteClaim_stable (noteEvent s.index ev) (s.claims ++ [row]) s.claims.length).2.2.2.2.2.2.2.2.2
      have holdLook : mapLookup s'.index.changesAt eid' = mapLookup s.index.changesAt eid' := by
        have h3 : mapLookup (sealChanges sNote).changesAt eid' = mapLookup sNote.index.changesAt eid' :=
          sealChanges_changes_other sNote ev eid' hlast hid
        have h1 := noteEvent_changes_other s.index ev eid' hid
        simp [s', hs', sNote, row, h3, hnoteCh, h1]
      have holdRep := hrep.2.2.1 eid'
      have hbound := old_core_event_ne s hreach
      have hrowId : row.eventId = (toCore s).lastEventId + 1 := by
        simp [row, retiredClaimRow, hidEv]
      have hframe :=
        changesAt_push_claim (toCore s) row eid' hrowId hbound.1 hbound.2.1 hbound.2.2.1 hbound.2.2.2
      have hneId : eid' ≠ (toCore s).lastEventId + 1 := by
        intro heq
        exact hid (by simp [hidEv, heq])
      have hcoreCh : (toCore s').changesAt eid' = (toCore s).changesAt eid' := by
        have hf := hframe
        simp [hneId] at hf
        have : toCore s' = { toCore s with events := ev :: (toCore s).events, claims := row :: (toCore s).claims } := by
          have hs'' := applyChecked_retire_eq s ev cid old hQ
          simp [s', hs'', toCore, reverse_append_row, row]
        have hch : ({ toCore s with events := ev :: (toCore s).events, claims := row :: (toCore s).claims }).changesAt eid' =
            ({ toCore s with claims := row :: (toCore s).claims }).changesAt eid' := by
          simp [GraphState.changesAt]
        simp [this, hch, hf]
      simp [holdLook, holdRep, hcoreCh]
  have hby : ActiveNodesByIdRepresent s'.index s' := by
    refine activeNodesById_frame s s' ?_ ?_ hrep.2.2.2.2.2.2.2
    · have hs' := applyChecked_retire_eq s ev cid old hQ
      simp [s', hs']
    · have hs' := applyChecked_retire_eq s ev cid old hQ
      simp [s', hs', sealChanges_activeNodesById, noteClaim_activeNodesById, noteEvent_activeNodesById]
  exact ⟨⟨hkinds, hslots, hchanges, hsets, hclaims', hedgesF, hedgesT, hby⟩, hcore⟩

theorem claimExists_push_ne (g : GraphState) (row : ClaimRow) (cid : ClaimId)
    (hne : row.claimId ≠ cid) :
    ({ g with claims := row :: g.claims }).claimExists cid = g.claimExists cid := by
  have hbeq : (row.claimId == cid) = false := beq_false_of_ne hne
  simp [GraphState.claimExists, List.any_cons, hbeq]

theorem transfer_step_guards (s : GraphState) (now : Timestamp) (oldCid : ClaimId)
    (newHolder : String) (newExp : Timestamp) (newCid : ClaimId) (eid : EventId) (g' : GraphState)
    (hstep : step s now (.transferClaim oldCid newHolder newExp newCid) = .ok (eid, g')) :
    ∃ old, s.claimLease oldCid = some old ∧ s.claimRetired oldCid = false ∧
      s.nodeRetired old.nodeId = false ∧ s.claimExists newCid = false ∧ newCid ≠ oldCid ∧
        g' = { s with
          events := nextEvent s now :: s.events
          claims :=
            { eventId := (nextEvent s now).eventId, claimId := newCid, nodeId := old.nodeId,
              holder := newHolder, kind := kLease, expiresAt := newExp } ::
              { eventId := (nextEvent s now).eventId, claimId := oldCid, nodeId := old.nodeId,
                holder := old.holder, kind := kRetired, expiresAt := old.expiresAt } ::
                s.claims } := by
  unfold step at hstep
  dsimp only at hstep
  cases hlook : s.claimLease oldCid with
  | none =>
    simp [hlook] at hstep
  | some old =>
    simp [hlook] at hstep
    split at hstep
    · contradiction
    · next hret =>
      split at hstep
      · contradiction
      · next hnode =>
        split at hstep
        · contradiction
        · next hexp =>
          split at hstep
          · contradiction
          · next hfresh =>
            split at hstep
            · contradiction
            · next hnewExp =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl⟩
              have hret' : s.claimRetired oldCid = false := by
                cases hb : s.claimRetired oldCid
                · rfl
                · simp [hb] at hret
              have hnode' : s.nodeRetired old.nodeId = false := by
                cases hb : s.nodeRetired old.nodeId
                · rfl
                · simp [hb] at hnode
              have hfresh' : s.claimExists newCid = false ∧ newCid ≠ oldCid := by
                cases hc : s.claimExists newCid
                · cases he : newCid == oldCid
                  · exact ⟨rfl, by
                      intro heq
                      simp [heq] at he⟩
                  · have heq : newCid = oldCid := by
                      simpa using he
                    exact (hfresh (Or.inr heq)).elim
                · simp [hc] at hfresh
              exact ⟨old, rfl, hret', hnode', hfresh'.1, hfresh'.2, rfl⟩

theorem applyChecked_transfer_eq (s : RecState) (ev : EventRow) (oldCid : ClaimId)
    (newHolder : String) (newExp : Timestamp) (newCid : ClaimId) (old : ClaimRow)
    (hold : claimLeaseQ s oldCid = some old) :
    applyChecked s ev (.transferClaim oldCid newHolder newExp newCid) =
      { s with
        events := s.events ++ [ev]
        claims := s.claims ++ [retiredClaimRow ev oldCid old] ++
          [acquireClaimRow ev old.nodeId newHolder newExp newCid]
        index :=
          sealChanges
            { s with
              events := s.events ++ [ev]
              claims := s.claims ++ [retiredClaimRow ev oldCid old] ++
                [acquireClaimRow ev old.nodeId newHolder newExp newCid]
              index :=
                noteClaim
                  (noteClaim (noteEvent s.index ev)
                    (s.claims ++ [retiredClaimRow ev oldCid old]) s.claims.length)
                  (s.claims ++ [retiredClaimRow ev oldCid old] ++
                    [acquireClaimRow ev old.nodeId newHolder newExp newCid])
                  (s.claims.length + 1) } } := by
  have hlook :
      claimLeaseQ { s with events := s.events ++ [ev], index := noteEvent s.index ev } oldCid =
        some old := by
    rw [claimLeaseQ_noteEvent, hold]
  unfold applyChecked
  simp [hlook, retiredClaimRow, acquireClaimRow]

theorem changesAt_push_two_claims (g : GraphState) (r1 r2 : ClaimRow) (eid : EventId)
    (h1 : r1.eventId = g.lastEventId + 1) (h2 : r2.eventId = g.lastEventId + 1)
    (hv : ∀ r ∈ g.vocab, r.eventId ≠ g.lastEventId + 1)
    (hn : ∀ r ∈ g.nodes, r.eventId ≠ g.lastEventId + 1)
    (he : ∀ r ∈ g.edges, r.eventId ≠ g.lastEventId + 1)
    (hc : ∀ r ∈ g.claims, r.eventId ≠ g.lastEventId + 1) :
    ({ g with claims := r2 :: r1 :: g.claims }).changesAt eid =
      if eid = g.lastEventId + 1 then [Change.claim r1, Change.claim r2] else g.changesAt eid := by
  have hmid := changesAt_push_claim g r1 eid h1 hv hn he hc
  have hc1 : ∀ r ∈ r1 :: g.claims, r.eventId ≠ g.lastEventId + 1 ∨ r = r1 := by
    intro r hr
    cases hr with
    | head => exact Or.inr rfl
    | tail _ ht => exact Or.inl (hc r ht)
  unfold GraphState.changesAt at hmid ⊢
  by_cases hid : eid = g.lastEventId + 1
  · subst hid
    have hvf : g.vocab.filter (fun r => r.eventId == g.lastEventId + 1) = [] :=
      filter_event_none _ _ _ hv
    have hnf : g.nodes.filter (fun r => r.eventId == g.lastEventId + 1) = [] :=
      filter_event_none _ _ _ hn
    have hef : g.edges.filter (fun r => r.eventId == g.lastEventId + 1) = [] :=
      filter_event_none _ _ _ he
    have hcf1 := filter_event_cons_eq (fun r : ClaimRow => r.eventId) r1 g.claims
      (g.lastEventId + 1) h1 hc
    have hcf2 : (r2 :: r1 :: g.claims).filter (fun r => r.eventId == g.lastEventId + 1) = [r2, r1] := by
      have hbeq : (r2.eventId == g.lastEventId + 1) = true := by simp [h2]
      simp [hbeq, hcf1]
    simp [hvf, hnf, hef, hcf2]
  · have hne1 : r1.eventId ≠ eid := by
      intro heq
      exact hid (heq.symm.trans h1)
    have hne2 : r2.eventId ≠ eid := by
      intro heq
      exact hid (heq.symm.trans h2)
    have hcf1 := filter_event_cons_ne (fun r : ClaimRow => r.eventId) r1 g.claims eid hne1
    have hcf2 := filter_event_cons_ne (fun r : ClaimRow => r.eventId) r2 (r1 :: g.claims) eid hne2
    simp [hid, hcf2, hcf1]

theorem transfer_index_fields (s : RecState) (ev : EventRow) (oldCid : ClaimId)
    (newHolder : String) (newExp : Timestamp) (newCid : ClaimId) (old : ClaimRow)
    (hold : claimLeaseQ s oldCid = some old) :
    (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).index.kinds = s.index.kinds ∧
      (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).index.nodeExists =
        s.index.nodeExists ∧
        (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).index.retiredNodes =
          s.index.retiredNodes ∧
          (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).index.activeNodes =
            s.index.activeNodes ∧
            (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).index.edgeExists =
              s.index.edgeExists ∧
              (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).index.retiredEdges =
                s.index.retiredEdges ∧
                (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).index.activeEdges =
                  s.index.activeEdges ∧
                  (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).index.edgesFrom =
                    s.index.edgesFrom ∧
                    (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).index.edgesTo =
                      s.index.edgesTo ∧
                      (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).nodes = s.nodes ∧
                        (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).edges =
                          s.edges := by
  let r1 := retiredClaimRow ev oldCid old
  let r2 := acquireClaimRow ev old.nodeId newHolder newExp newCid
  let idx1 := noteClaim (noteEvent s.index ev) (s.claims ++ [r1]) s.claims.length
  let sNote : RecState :=
    { s with
      events := s.events ++ [ev]
      claims := s.claims ++ [r1] ++ [r2]
      index := noteClaim idx1 (s.claims ++ [r1] ++ [r2]) (s.claims.length + 1) }
  have hs' := applyChecked_transfer_eq s ev oldCid newHolder newExp newCid old hold
  have hse := sealChanges_stable sNote
  have hnc2 := noteClaim_stable idx1 (s.claims ++ [r1] ++ [r2]) (s.claims.length + 1)
  have hnc1 := noteClaim_stable (noteEvent s.index ev) (s.claims ++ [r1]) s.claims.length
  have hne := noteEvent_stable s.index ev
  have hsEq : applyChecked s ev (.transferClaim oldCid newHolder newExp newCid) =
      { sNote with index := sealChanges sNote } := by
    simp [hs', sNote, idx1, r1, r2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs']
    have h1 := hse.1
    have h2 := hnc2.1
    have h3 := hnc1.1
    have h4 := hne.1
    simp [sNote, idx1, r1, r2] at h1 h2 h3
    simp [h1, h2, h3, h4]
  · rw [hs']
    have h1 := hse.2.1
    have h2 := hnc2.2.1
    have h3 := hnc1.2.1
    have h4 := hne.2.1
    simp [sNote, idx1, r1, r2] at h1 h2 h3
    simp [h1, h2, h3, h4]
  · rw [hs']
    have h1 := hse.2.2.1
    have h2 := hnc2.2.2.1
    have h3 := hnc1.2.2.1
    have h4 := hne.2.2.1
    simp [sNote, idx1, r1, r2] at h1 h2 h3
    simp [h1, h2, h3, h4]
  · rw [hs']
    have h1 := hse.2.2.2.1
    have h2 := hnc2.2.2.2.1
    have h3 := hnc1.2.2.2.1
    have h4 := hne.2.2.2.1
    simp [sNote, idx1, r1, r2] at h1 h2 h3
    simp [h1, h2, h3, h4]
  · rw [hs']
    have h1 := hse.2.2.2.2.1
    have h2 := hnc2.2.2.2.2.1
    have h3 := hnc1.2.2.2.2.1
    have h4 := hne.2.2.2.2.1
    simp [sNote, idx1, r1, r2] at h1 h2 h3
    simp [h1, h2, h3, h4]
  · rw [hs']
    have h1 := hse.2.2.2.2.2.1
    have h2 := hnc2.2.2.2.2.2.1
    have h3 := hnc1.2.2.2.2.2.1
    have h4 := hne.2.2.2.2.2.1
    simp [sNote, idx1, r1, r2] at h1 h2 h3
    simp [h1, h2, h3, h4]
  · rw [hs']
    have h1 := hse.2.2.2.2.2.2.1
    have h2 := hnc2.2.2.2.2.2.2.1
    have h3 := hnc1.2.2.2.2.2.2.1
    have h4 := hne.2.2.2.2.2.2.1
    simp [sNote, idx1, r1, r2] at h1 h2 h3
    simp [h1, h2, h3, h4]
  · rw [hs']
    have h1 := hse.2.2.2.2.2.2.2.1
    have h2 := hnc2.2.2.2.2.2.2.2.1
    have h3 := hnc1.2.2.2.2.2.2.2.1
    have h4 := hne.2.2.2.2.2.2.2.1
    simp [sNote, idx1, r1, r2] at h1 h2 h3
    simp [h1, h2, h3, h4]
  · rw [hs']
    have h1 := hse.2.2.2.2.2.2.2.2.1
    have h2 := hnc2.2.2.2.2.2.2.2.2.1
    have h3 := hnc1.2.2.2.2.2.2.2.2.1
    have h4 := hne.2.2.2.2.2.2.2.2.1
    simp [sNote, idx1, r1, r2] at h1 h2 h3
    simp [h1, h2, h3, h4]
  · rw [hs']
  · rw [hs']

theorem transferClaim_preserves (s : RecState) (now : Timestamp) (oldCid : ClaimId)
    (newHolder : String) (newExp : Timestamp) (newCid : ClaimId) (eid : EventId) (g' : GraphState)
    (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s)
    (hstep : step (toCore s) now (.transferClaim oldCid newHolder newExp newCid) = .ok (eid, g')) :
    IndexRepresents (applyChecked s (nextEventRec s now) (.transferClaim oldCid newHolder newExp newCid)) ∧
      toCore (applyChecked s (nextEventRec s now) (.transferClaim oldCid newHolder newExp newCid)) =
        g' := by
  let ev := nextEventRec s now
  have hg := transfer_step_guards (toCore s) now oldCid newHolder newExp newCid eid g' hstep
  rcases hg with ⟨old, hlook, hret, hnode, hfresh, hne, hg'⟩
  have hQ : claimLeaseQ s oldCid = some old := by
    have hrepC := hrep.2.2.2.2.1.2.2.1 oldCid
    simpa [claimLeaseQ, claimLeaseRow, hlook] using hrepC
  let r1 := retiredClaimRow ev oldCid old
  let r2 := acquireClaimRow ev old.nodeId newHolder newExp newCid
  let s' := applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)
  have hev : ev = nextEvent (toCore s) now := nextEventRec_eq s now
  have hcore : toCore s' = g' := by
    have hs' := applyChecked_transfer_eq s ev oldCid newHolder newExp newCid old hQ
    simp [s', hs', hg', toCore, reverse_append_row, hev, r1, r2, retiredClaimRow, acquireClaimRow, ev]
  have hkind1 : r1.kind = kRetired := by simp [r1, retiredClaimRow]
  have hkind2 : r2.kind = kLease := by simp [r2, acquireClaimRow]
  have hnodeOfClaim : ∀ r c, listGet? s.claims r = some c → c.kind = kLease →
      c.claimId = r1.claimId → c.nodeId = r1.nodeId := by
    intro r c hget hk hid
    have hidOld : old.claimId = oldCid := by
      have hp := List.find?_some hlook
      simp at hp
      exact hp.1
    have hlease : (toCore s).claimLease old.claimId = some old := by
      simpa [hidOld] using hlook
    have hnodeEq := lease_row_node_of_claim s hreach old hlease r c hget hk (by
      have : c.claimId = oldCid := by simpa [r1, retiredClaimRow] using hid
      simpa [hidOld] using this)
    simpa [r1, retiredClaimRow] using hnodeEq
  let idx0 := noteEvent s.index ev
  let sMid : RecState :=
    { s with
      events := s.events ++ [ev]
      claims := s.claims ++ [r1]
      index := noteClaim idx0 (s.claims ++ [r1]) s.claims.length }
  have hclaimsMid : ClaimsRepresent sMid.index sMid := by
    have hn := noteEvent_stable s.index ev
    have hcrep : ClaimsRepresent idx0 s := by
      have hc := hrep.2.2.2.2.1
      rcases hc with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro cid'
        simpa [idx0, hn.2.2.2.2.2.2.2.2.2.1] using h1 cid'
      · intro cid'
        simpa [idx0, hn.2.2.2.2.2.2.2.2.2.2.1] using h2 cid'
      · intro cid'
        have : claimLeaseRow s.claims idx0 cid' = claimLeaseRow s.claims s.index cid' := by
          simp [claimLeaseRow, idx0, hn.2.2.2.2.2.2.2.2.2.2.2.1]
        simpa [this] using h3 cid'
      · intro nid'
        simpa [idx0, hn.2.2.2.2.2.2.2.2.2.2.2.2.1] using h4 nid'
      · simpa [idx0, LeasesCanonical, hn.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using h5
      · intro cid' i hlook'
        have : mapLookup s.index.claimLease cid' = some i := by
          simpa [idx0, hn.2.2.2.2.2.2.2.2.2.2.2.1] using hlook'
        exact h6 cid' i this
      · intro nid'
        simpa [idx0, hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2] using h7 nid'
    have hnote := noteClaim_retired_claims idx0 s r1 hcrep hkind1 hnodeOfClaim
    have hclN : (toCore sMid).claims = (toCore { s with claims := s.claims ++ [r1] }).claims := by
      simp [sMid, toCore]
    have hnrN : (toCore sMid).nodeRetired = (toCore { s with claims := s.claims ++ [r1] }).nodeRetired := by
      funext nid'
      simp [sMid, toCore, GraphState.nodeRetired]
    rcases hnote with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro cid'
      have := h1 cid'
      simpa [sMid, GraphState.claimExists, hclN] using this
    · intro cid'
      have := h2 cid'
      simpa [sMid, GraphState.claimRetired, hclN] using this
    · intro cid'
      have := h3 cid'
      simpa [sMid, GraphState.claimLease, hclN] using this
    · intro nid'
      simpa [sMid] using h4 nid'
    · have h5' := h5
      simpa [sMid, LeasesCanonical, hnrN] using h5'
    · intro cid' i hlook'
      have : mapLookup (noteClaim idx0 (s.claims ++ [r1]) s.claims.length).claimLease cid' = some i := by
        simpa [sMid] using hlook'
      simpa [sMid] using h6 cid' i this
    · intro nid'
      have := h7 nid'
      simpa [sMid, hnrN] using this
  have hfreshMid : (toCore sMid).claimExists r2.claimId = false := by
    have hpush : (toCore sMid).claims = r1 :: (toCore s).claims := by
      simp [sMid, toCore, reverse_append_row]
    have hne' : r1.claimId ≠ r2.claimId := by
      simp [r1, r2, retiredClaimRow, acquireClaimRow]
      exact Ne.symm hne
    have hcid : r2.claimId = newCid := by simp [r2, acquireClaimRow]
    have hpushEx := claimExists_push_ne (toCore s) r1 newCid (by
      simpa [hcid] using hne')
    have hmidEx : (toCore sMid).claimExists newCid = (toCore s).claimExists newCid := by
      simpa [GraphState.claimExists, hpush] using hpushEx
    simp [hcid, hmidEx, hfresh]
  have hnodeMid : (toCore sMid).nodeRetired r2.nodeId = false := by
    have : (toCore sMid).nodes = (toCore s).nodes := by simp [sMid, toCore]
    have hnid : r2.nodeId = old.nodeId := by simp [r2, acquireClaimRow]
    simpa [GraphState.nodeRetired, this, hnid] using hnode
  have hsetsMid : SetsRepresent sMid.index (toCore sMid) := by
    have hnc := noteClaim_stable idx0 (s.claims ++ [r1]) s.claims.length
    have hn := noteEvent_stable s.index ev
    have holdS := hrep.2.2.2.1
    rcases holdS with ⟨h1, h2, h3, h4, h5, h6⟩
    rcases hclaimsMid with ⟨c1, c2, _⟩
    have hnodes : (toCore sMid).nodes = (toCore s).nodes := by simp [sMid, toCore]
    have hedges : (toCore sMid).edges = (toCore s).edges := by simp [sMid, toCore]
    refine ⟨?_, ?_, ?_, ?_, c1, c2⟩
    · intro nid'
      have hx : (toCore sMid).nodeExists nid' = (toCore s).nodeExists nid' := by
        simp [GraphState.nodeExists, hnodes]
      have hf : sMid.index.nodeExists = s.index.nodeExists := by
        simp [sMid, idx0, hnc.2.1, hn.2.1]
      rw [hf, hx]
      exact h1 nid'
    · intro nid'
      have hx : (toCore sMid).nodeRetired nid' = (toCore s).nodeRetired nid' := by
        simp [GraphState.nodeRetired, hnodes]
      have hf : sMid.index.retiredNodes = s.index.retiredNodes := by
        simp [sMid, idx0, hnc.2.2.1, hn.2.2.1]
      rw [hf, hx]
      exact h2 nid'
    · intro eid'
      have hx : (toCore sMid).edgeExists eid' = (toCore s).edgeExists eid' := by
        simp [GraphState.edgeExists, hedges]
      have hf : sMid.index.edgeExists = s.index.edgeExists := by
        simp [sMid, idx0, hnc.2.2.2.2.1, hn.2.2.2.2.1]
      rw [hf, hx]
      exact h3 eid'
    · intro eid'
      have hx : (toCore sMid).edgeRetired eid' = (toCore s).edgeRetired eid' := by
        simp [GraphState.edgeRetired, hedges]
      have hf : sMid.index.retiredEdges = s.index.retiredEdges := by
        simp [sMid, idx0, hnc.2.2.2.2.2.1, hn.2.2.2.2.2.1]
      rw [hf, hx]
      exact h4 eid'
  let sNote : RecState :=
    { sMid with
      claims := sMid.claims ++ [r2]
      index := noteClaim sMid.index (sMid.claims ++ [r2]) sMid.claims.length }
  have hclaimsNote : ClaimsRepresent sNote.index sNote := by
    have hlen : sMid.claims.length = s.claims.length + 1 := by simp [sMid]
    have hnote := noteClaim_lease_claims sMid.index sMid r2 hclaimsMid hsetsMid hkind2 hfreshMid hnodeMid
    have hclN : (toCore sNote).claims = (toCore { sMid with claims := sMid.claims ++ [r2] }).claims := by
      simp [sNote, toCore]
    have hnrN :
        (toCore sNote).nodeRetired = (toCore { sMid with claims := sMid.claims ++ [r2] }).nodeRetired := by
      funext nid'
      simp [sNote, toCore, GraphState.nodeRetired]
    rcases hnote with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro cid'
      have := h1 cid'
      simpa [sNote, GraphState.claimExists, hclN] using this
    · intro cid'
      have := h2 cid'
      simpa [sNote, GraphState.claimRetired, hclN] using this
    · intro cid'
      have := h3 cid'
      simpa [sNote, GraphState.claimLease, hclN] using this
    · intro nid'
      simpa [sNote] using h4 nid'
    · have h5' := h5
      simpa [sNote, LeasesCanonical, hnrN] using h5'
    · intro cid' i hlook'
      have : mapLookup (noteClaim sMid.index (sMid.claims ++ [r2]) sMid.claims.length).claimLease cid' =
          some i := by
        simpa [sNote] using hlook'
      simpa [sNote] using h6 cid' i this
    · intro nid'
      have := h7 nid'
      simpa [sNote, hnrN] using this
  have hseal := sealChanges_stable sNote
  have hsNoteEq : sNote =
      { s with
        events := s.events ++ [ev]
        claims := s.claims ++ [r1] ++ [r2]
        index :=
          noteClaim (noteClaim idx0 (s.claims ++ [r1]) s.claims.length)
            (s.claims ++ [r1] ++ [r2]) (s.claims.length + 1) } := by
    simp [sNote, sMid, List.append_assoc]
  have hclaims' : ClaimsRepresent s'.index s' := by
    have hs' : s' = { sNote with index := sealChanges sNote } := by
      have := applyChecked_transfer_eq s ev oldCid newHolder newExp newCid old hQ
      simp [s', this, hsNoteEq, idx0, r1, r2]
    rw [hs']
    have hnrS :
        (toCore { sNote with index := sealChanges sNote }).nodeRetired = (toCore sNote).nodeRetired := by
      funext nid'
      simp [toCore, GraphState.nodeRetired]
    rcases hclaimsNote with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro cid'
      have := h1 cid'
      simpa [GraphState.claimExists, toCore, hseal.2.2.2.2.2.2.2.2.2.1] using this
    · intro cid'
      have := h2 cid'
      simpa [GraphState.claimRetired, toCore, hseal.2.2.2.2.2.2.2.2.2.2.1] using this
    · intro cid'
      have hrowEq : claimLeaseRow sNote.claims (sealChanges sNote) cid' =
          claimLeaseRow sNote.claims sNote.index cid' := by
        simp [claimLeaseRow, hseal.2.2.2.2.2.2.2.2.2.2.2.1]
      have := h3 cid'
      simpa [GraphState.claimLease, toCore, hrowEq] using this
    · intro nid'
      simpa [hseal.2.2.2.2.2.2.2.2.2.2.2.2.1] using h4 nid'
    · have h5' := h5
      simpa [hnrS, LeasesCanonical, hseal.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using h5'
    · intro cid' i hlook'
      have : mapLookup sNote.index.claimLease cid' = some i := by
        simpa [hseal.2.2.2.2.2.2.2.2.2.2.2.1] using hlook'
      exact h6 cid' i this
    · intro nid'
      have := h7 nid'
      simpa [hnrS, hseal.2.2.2.2.2.2.2.2.2.2.2.2.2.2] using this
  have hfld := transfer_index_fields s ev oldCid newHolder newExp newCid old hQ
  rcases hfld with ⟨hkEq, hnEx, hnRet, haN, heEx, heRet, haE, heFrom, heTo, hnEq, heEq⟩
  have hkinds : KindsRepresent s'.index (toCore s') := by
    have hto : (toCore s').vocab = (toCore s).vocab := by
      simp [hcore, hg']
    intro k
    have holdK := hrep.1 k
    have hex : (toCore s').kindExists k = (toCore s).kindExists k := by
      simp [GraphState.kindExists, hto]
    have hretK : (toCore s').kindRetired k = (toCore s).kindRetired k := by
      simp [GraphState.kindRetired, hto]
    have hkEq' : s'.index.kinds = s.index.kinds := hkEq
    simp [hkEq', hex, hretK, holdK]
  have hslots : SlotsRepresentIndex s'.index s' := by
    have holdS := hrep.2.1
    rcases holdS with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [haN, hnEq]
      exact h1
    · rw [haE, heEq, hnEq]
      exact h2
  have hsets : SetsRepresent s'.index (toCore s') := by
    have hnodes : (toCore s').nodes = (toCore s).nodes := by simp [hcore, hg']
    have hedges : (toCore s').edges = (toCore s).edges := by simp [hcore, hg']
    have holdS := hrep.2.2.2.1
    rcases holdS with ⟨h1, h2, h3, h4, h5, h6⟩
    rcases hclaims' with ⟨c1, c2, _⟩
    refine ⟨?_, ?_, ?_, ?_, c1, c2⟩
    · intro nid'
      have hx : (toCore s').nodeExists nid' = (toCore s).nodeExists nid' := by
        simp [GraphState.nodeExists, hnodes]
      rw [hnEx, hx]
      exact h1 nid'
    · intro nid'
      have hx : (toCore s').nodeRetired nid' = (toCore s).nodeRetired nid' := by
        simp [GraphState.nodeRetired, hnodes]
      rw [hnRet, hx]
      exact h2 nid'
    · intro eid'
      have hx : (toCore s').edgeExists eid' = (toCore s).edgeExists eid' := by
        simp [GraphState.edgeExists, hedges]
      rw [heEx, hx]
      exact h3 eid'
    · intro eid'
      have hx : (toCore s').edgeRetired eid' = (toCore s).edgeRetired eid' := by
        simp [GraphState.edgeRetired, hedges]
      rw [heRet, hx]
      exact h4 eid'
  have hedgesF : EdgesFromRepresent s'.index s' := by
    intro nid'
    have hold := hrep.2.2.2.2.2.1 nid'
    rw [heFrom, hnEq, heEq]
    exact hold
  have hedgesT : EdgesToRepresent s'.index s' := by
    intro nid'
    have hold := hrep.2.2.2.2.2.2.1 nid'
    rw [heTo, hnEq, heEq]
    exact hold
  have hchanges : ChangesRepresent s'.index (toCore s') := by
    intro eid'
    have hs' := applyChecked_transfer_eq s ev oldCid newHolder newExp newCid old hQ
    have hlast : sNote.events.getLast? = some ev := by
      simp [sNote, sMid, List.getLast?_concat]
    have hidEv : ev.eventId = (toCore s).lastEventId + 1 := by
      simp [ev, nextEventRec, lastEventId_toCore]
    have holdC : ∀ r ∈ s.claims, r.eventId ≠ ev.eventId := by
      intro r hr
      rw [hidEv]
      exact old_rows_event_ne (fun r : ClaimRow => r.eventId) s.claims (toCore s).lastEventId
        (reachable_claim_event_le s hreach) r hr
    have hnewC : ∀ r ∈ [r1, r2], r.eventId = ev.eventId := by
      intro r hr
      simp at hr
      cases hr with
      | inl h => simp [h, r1, retiredClaimRow]
      | inr h => simp [h, r2, acquireClaimRow]
    by_cases hid : eid' = ev.eventId
    · have hsealEq :=
        sealChanges_eq_core sNote ev hlast s.vocab [] s.nodes [] s.edges [] s.claims [r1, r2]
          (by simp [sNote, sMid]) (by simp [sNote, sMid]) (by simp [sNote, sMid])
          (by simp [sNote, sMid, List.append_assoc])
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : VocabRow => r.eventId) s.vocab (toCore s).lastEventId
              (reachable_vocab_event_le s hreach) r hr)
          (by intro r hr; cases hr)
          (by intro r hr; cases hr)
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : NodeRow => r.eventId) s.nodes (toCore s).lastEventId
              (reachable_node_event_le s hreach) r hr)
          (by intro r hr; cases hr)
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : EdgeRow => r.eventId) s.edges (toCore s).lastEventId
              (reachable_edge_event_le s hreach) r hr)
          (by intro r hr; cases hr)
          holdC hnewC
      have hsidx : s'.index = sealChanges sNote := by
        simp [s', hs', hsNoteEq, idx0, r1, r2]
      rw [hsidx, hid]
      have hch : (toCore s').changesAt ev.eventId = (toCore sNote).changesAt ev.eventId := by
        have hsEq : s' = { sNote with index := sealChanges sNote } := by
          simp [s', hs', hsNoteEq, idx0, r1, r2]
        simp [hsEq, toCore]
      rw [hch]
      simp [hsealEq]
    · have holdLook : mapLookup s'.index.changesAt eid' = mapLookup s.index.changesAt eid' := by
        have h3 : mapLookup (sealChanges sNote).changesAt eid' = mapLookup sNote.index.changesAt eid' :=
          sealChanges_changes_other sNote ev eid' hlast hid
        have hnc2 :=
          (noteClaim_stable sMid.index (sMid.claims ++ [r2]) sMid.claims.length).2.2.2.2.2.2.2.2.2
        have hnc1 := (noteClaim_stable idx0 (s.claims ++ [r1]) s.claims.length).2.2.2.2.2.2.2.2.2
        have h1 := noteEvent_changes_other s.index ev eid' hid
        have hsidx : s'.index = sealChanges sNote := by
          simp [s', hs', hsNoteEq, idx0, r1, r2]
        rw [hsidx, h3]
        have hch2 : sNote.index.changesAt = sMid.index.changesAt := by
          simpa [sNote] using hnc2
        have hch1 : sMid.index.changesAt = idx0.changesAt := by
          simpa [sMid] using hnc1
        have hch0 : idx0.changesAt = (noteEvent s.index ev).changesAt := by
          simp [idx0]
        rw [hch2, hch1, hch0, h1]
      have holdRep := hrep.2.2.1 eid'
      have hbound := old_core_event_ne s hreach
      have hrow1 : r1.eventId = (toCore s).lastEventId + 1 := by
        simp [r1, retiredClaimRow, hidEv]
      have hrow2 : r2.eventId = (toCore s).lastEventId + 1 := by
        simp [r2, acquireClaimRow, hidEv]
      have hframe :=
        changesAt_push_two_claims (toCore s) r1 r2 eid' hrow1 hrow2 hbound.1 hbound.2.1 hbound.2.2.1
          hbound.2.2.2
      have hneId : eid' ≠ (toCore s).lastEventId + 1 := by
        intro heq
        exact hid (by simp [hidEv, heq])
      have hcoreCh : (toCore s').changesAt eid' = (toCore s).changesAt eid' := by
        have hf := hframe
        simp [hneId] at hf
        have : toCore s' =
            { toCore s with events := ev :: (toCore s).events, claims := r2 :: r1 :: (toCore s).claims } := by
          have hs'' := applyChecked_transfer_eq s ev oldCid newHolder newExp newCid old hQ
          simp [s', hs'', toCore, reverse_append_row, r1, r2]
        have hch :
            ({ toCore s with events := ev :: (toCore s).events, claims := r2 :: r1 :: (toCore s).claims }).changesAt
                eid' =
              ({ toCore s with claims := r2 :: r1 :: (toCore s).claims }).changesAt eid' := by
          simp [GraphState.changesAt]
        simp [this, hch, hf]
      simp [holdLook, holdRep, hcoreCh]
  have hby : ActiveNodesByIdRepresent s'.index s' := by
    refine activeNodesById_frame s s' ?_ ?_ hrep.2.2.2.2.2.2.2
    · have hs' := applyChecked_transfer_eq s ev oldCid newHolder newExp newCid old hQ
      simp [s', hs']
    · have hs' := applyChecked_transfer_eq s ev oldCid newHolder newExp newCid old hQ
      simp [s', hs', sealChanges_activeNodesById, noteClaim_activeNodesById, noteEvent_activeNodesById]
  exact ⟨⟨hkinds, hslots, hchanges, hsets, hclaims', hedgesF, hedgesT, hby⟩, hcore⟩

theorem nodeHasActiveClaimQ_eq_core (s : RecState) (nid : NodeId) (now : Timestamp)
    (hrep : IndexRepresents s) :
    nodeHasActiveClaimQ s nid now = (toCore s).nodeHasActiveClaim nid now := by
  have hleases := hrep.2.2.2.2.1.2.2.2.2.2.2 nid
  have hclock : maxTs (lastRecordedAtRec s) now = maxTs (toCore s).lastRecordedAt now := by
    simp [lastRecordedAt_toCore]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hany
    have ⟨c, hc, hexp⟩ := List.any_eq_true.mp hany
    have ⟨i, hi, hget⟩ := List.mem_filterMap.mp hc
    have hi' : i ∈ leaseNodeRows s.claims (toCore s).nodeRetired nid := by
      simpa [hleases] using hi
    have hmem := (leaseNodeRows_mem s.claims (toCore s).nodeRetired nid i).mp hi'
    have hlive := hmem.2.1
    have hnid : c.nodeId = nid := by
      simpa [hget] using hmem.2.2
    have hrow : listGet? s.claims i = some c := hget
    simp [leaseRowLive, hrow] at hlive
    have hkind : c.kind = kLease := by
      simpa using hlive.1.1
    have hret : claimRetiredIn s.claims c.claimId = false := by
      simpa using hlive.1.2
    have hnr : (toCore s).nodeRetired c.nodeId = false := by
      simpa using hlive.2
    have hin : c ∈ (toCore s).claims := by
      have : c ∈ s.claims := List.mem_of_getElem? hrow
      simpa [toCore] using List.mem_reverse.mpr this
    have hact : c ∈ (toCore s).activeClaims now := by
      apply List.mem_filter.mpr
      refine ⟨hin, ?_⟩
      have hretC : (toCore s).claimRetired c.claimId = false := by
        simpa [claimRetiredIn_toCore] using hret
      have hexp' : maxTs (toCore s).lastRecordedAt now < c.expiresAt := by
        have : decide (maxTs (lastRecordedAtRec s) now < c.expiresAt) = true := hexp
        have := of_decide_eq_true this
        simpa [hclock] using this
      simp [hkind, hretC, hnr, hexp']
    exact List.any_eq_true.mpr ⟨c, hact, by simp [hnid]⟩
  · intro hany
    have ⟨c, hc, hnid⟩ := List.any_eq_true.mp hany
    have hfilt := List.mem_filter.mp hc
    have hin : c ∈ s.claims := by
      have : c ∈ (toCore s).claims := hfilt.1
      simpa [toCore] using List.mem_reverse.mp this
    have ⟨i, hi, hgetEq⟩ := List.mem_iff_getElem.mp hin
    have hget : listGet? s.claims i = some c := by
      simp [listGet?, hi, hgetEq]
    have hp := hfilt.2
    simp at hp
    have hkind : c.kind = kLease := hp.1.1.1
    have hretC : (toCore s).claimRetired c.claimId = false := hp.1.1.2
    have hnr : (toCore s).nodeRetired c.nodeId = false := hp.1.2
    have hexp : maxTs (toCore s).lastRecordedAt now < c.expiresAt := hp.2
    have hnid' : c.nodeId = nid := by
      simpa using hnid
    have hlive : leaseRowLive s.claims (toCore s).nodeRetired i = true := by
      have hret : claimRetiredIn s.claims c.claimId = false := by
        simpa [claimRetiredIn_toCore] using hretC
      simp [leaseRowLive, hget, hkind, hret, hnr]
    have hiMem : i ∈ leaseNodeRows s.claims (toCore s).nodeRetired nid :=
      (leaseNodeRows_mem s.claims (toCore s).nodeRetired nid i).mpr ⟨hi, hlive, by simp [hget, hnid']⟩
    have hiRows : i ∈ (mapLookup s.index.leasesByNode nid).getD [] := by
      simpa [hleases] using hiMem
    have hcRows : c ∈ leaseRowsQ s nid :=
      List.mem_filterMap.mpr ⟨i, hiRows, hget⟩
    have hexp' : decide (maxTs (lastRecordedAtRec s) now < c.expiresAt) = true := by
      simp [hclock, hexp]
    exact List.any_eq_true.mpr ⟨c, hcRows, hexp'⟩

theorem activeNodeRows_get (nodes : List NodeRow) (r : Nat) (h : r ∈ activeNodeRows nodes) :
    ∃ row, listGet? nodes r = some row := by
  have hf := List.mem_filter.mp h
  have hlt : r < nodes.length := List.mem_range.mp hf.1
  exact ⟨nodes[r], by simp [listGet?, hlt]⟩

def activeNodeList (nodes : List NodeRow) : List NodeRow :=
  (activeNodeRows nodes).reverse.filterMap fun i => listGet? nodes i

def activeEdgeList (nodes : List NodeRow) (edges : List EdgeRow) : List EdgeRow :=
  (activeEdgeRows nodes edges).reverse.filterMap fun i => listGet? edges i

theorem nodeRetiredIn_append (nodes : List NodeRow) (row : NodeRow) (nid : NodeId) :
    nodeRetiredIn (nodes ++ [row]) nid =
      (nodeRetiredIn nodes nid || (row.nodeId == nid && row.kind == kRetired)) := by
  simp [nodeRetiredIn, List.any_append]

theorem laterSameNodeKey_false_iff (nodes : List NodeRow) (r : Nat) (row : NodeRow)
    (hget : listGet? nodes r = some row) :
    laterSameNodeKey nodes r = false ↔
      ∀ i, r < i → ∀ later, listGet? nodes i = some later →
        (later.nodeId == row.nodeId && later.kind == row.kind) = false := by
  constructor
  · intro h i hlt later hlater
    have hi : i < nodes.length := (List.getElem?_eq_some_iff.mp hlater).1
    have hany : (List.range nodes.length).any (fun j =>
        decide (r < j) &&
          match listGet? nodes j with
          | some x => x.nodeId == row.nodeId && x.kind == row.kind
          | none => false) = false := by
      simpa [laterSameNodeKey, hget] using h
    have := List.any_eq_false.mp hany i (List.mem_range.mpr hi)
    simp [hlt, hlater] at this
    cases hb : later.nodeId == row.nodeId
    · simp [hb]
    · cases hk : later.kind == row.kind
      · simp [hk]
      · have hid : later.nodeId = row.nodeId := beq_iff_eq.mp hb
        have hkeq : later.kind = row.kind := beq_iff_eq.mp hk
        exact (this hid hkeq).elim
  · intro h
    have hany : (List.range nodes.length).any (fun j =>
        decide (r < j) &&
          match listGet? nodes j with
          | some x => x.nodeId == row.nodeId && x.kind == row.kind
          | none => false) = false := by
      apply Bool.eq_false_iff.mpr
      intro hany
      have ⟨i, hi, hp⟩ := List.any_eq_true.mp hany
      have hlt : r < i := by
        simp at hp
        exact hp.1
      cases hl : listGet? nodes i with
      | none =>
        simp [hl] at hp
      | some later =>
        have := h i hlt later hl
        simp [hl, this] at hp
    simpa [laterSameNodeKey, hget] using hany

theorem find?_append_some {α : Type} (xs ys : List α) (p : α → Bool) (x : α)
    (h : xs.find? p = some x) :
    (xs ++ ys).find? p = some x := by
  induction xs with
  | nil =>
    simp at h
  | cons a as ih =>
    cases hp : p a
    · have h' : as.find? p = some x := by
        simpa [List.find?_cons, hp] using h
      simpa [List.find?_cons, hp] using ih h'
    · have hx : a = x := by
        simpa [List.find?_cons, hp] using h
      subst hx
      simp [List.append_eq, List.find?_cons, hp]

theorem find?_reverse_last_node (nodes : List NodeRow) (r : Nat) (row : NodeRow)
    (hget : listGet? nodes r = some row)
    (hlast : laterSameNodeKey nodes r = false) :
    nodes.reverse.find? (fun x => x.nodeId == row.nodeId && x.kind == row.kind) = some row := by
  induction nodes generalizing r with
  | nil =>
    simp [listGet?] at hget
  | cons x xs ih =>
    cases r with
    | zero =>
      have hx : x = row := by
        simpa [listGet?] using hget
      subst hx
      have hnone : xs.reverse.find? (fun y => y.nodeId == x.nodeId && y.kind == x.kind) = none := by
        apply List.find?_eq_none.mpr
        intro y hy
        have hy' : y ∈ xs := List.mem_reverse.mp hy
        have ⟨i, hi, hgeti⟩ := List.mem_iff_getElem.mp hy'
        have hlater : listGet? (x :: xs) (i + 1) = some y := by
          simp [listGet?, hi, hgeti]
        have := (laterSameNodeKey_false_iff (x :: xs) 0 x (by simp [listGet?])).mp hlast
          (i + 1) (Nat.succ_pos i) y hlater
        simpa using this
      have hp : (x.nodeId == x.nodeId && x.kind == x.kind) = true := by simp
      simp [List.reverse_cons, List.find?_append, hnone, hp]
    | succ r' =>
      have hget' : listGet? xs r' = some row := by
        simpa [listGet?] using hget
      have hlast' : laterSameNodeKey xs r' = false := by
        have hiff := (laterSameNodeKey_false_iff (x :: xs) (r' + 1) row hget).mp hlast
        apply (laterSameNodeKey_false_iff xs r' row hget').mpr
        intro i hlt later hlater
        have := hiff (i + 1) (Nat.succ_lt_succ hlt) later (by simpa [listGet?] using hlater)
        exact this
      have hfind := ih r' hget' hlast'
      have happ := find?_append_some xs.reverse [x]
        (fun y => y.nodeId == row.nodeId && y.kind == row.kind) row hfind
      simpa [List.reverse_cons] using happ

theorem activeNodeRows_mem (nodes : List NodeRow) (r : Nat) :
    r ∈ activeNodeRows nodes ↔ r < nodes.length ∧ nodeRowActive nodes r = true := by
  simp [activeNodeRows, List.mem_filter, List.mem_range]

theorem nodeRowActive_get (nodes : List NodeRow) (r : Nat) (row : NodeRow)
    (hget : listGet? nodes r = some row) (hact : nodeRowActive nodes r = true) :
    nodeRetiredIn nodes row.nodeId = false ∧ laterSameNodeKey nodes r = false := by
  simp [nodeRowActive, hget] at hact
  exact hact

theorem activeNodeList_mem (nodes : List NodeRow) (row : NodeRow) :
    row ∈ activeNodeList nodes ↔
      ∃ r, listGet? nodes r = some row ∧ nodeRowActive nodes r = true := by
  constructor
  · intro h
    have ⟨i, hi, hget⟩ := List.mem_filterMap.mp h
    have hi' : i ∈ activeNodeRows nodes := List.mem_reverse.mp hi
    have := (activeNodeRows_mem nodes i).mp hi'
    exact ⟨i, hget, this.2⟩
  · intro ⟨r, hget, hact⟩
    have hlt : r < nodes.length := (List.getElem?_eq_some_iff.mp hget).1
    have hr : r ∈ activeNodeRows nodes := (activeNodeRows_mem nodes r).mpr ⟨hlt, hact⟩
    exact List.mem_filterMap.mpr ⟨r, List.mem_reverse.mpr hr, hget⟩

theorem nodeRetiredIn_toCore_nodes (s : RecState) (nid : NodeId) :
    nodeRetiredIn s.nodes nid = (toCore s).nodeRetired nid :=
  (nodeRetiredIn_toCore s nid).symm

theorem find?_reverse_last_node_index (nodes : List NodeRow) (row : NodeRow)
    (hfind : nodes.reverse.find? (fun x => x.nodeId == row.nodeId && x.kind == row.kind) =
      some row) :
    ∃ r, listGet? nodes r = some row ∧ laterSameNodeKey nodes r = false := by
  have hchar := (List.find?_eq_some_iff_append).mp hfind
  rcases hchar with ⟨hp, as, bs, hrev, hpref⟩
  have hnodes : nodes = bs.reverse ++ row :: as.reverse := by
    have := congrArg List.reverse hrev
    simpa [List.reverse_append, List.reverse_cons, List.reverse_reverse] using this
  let r := bs.reverse.length
  have hget : listGet? nodes r = some row := by
    simp [hnodes, r, listGet?]
  refine ⟨r, hget, ?_⟩
  apply (laterSameNodeKey_false_iff nodes r row hget).mpr
  intro i hlt later hlater
  have hi : i < nodes.length := (List.getElem?_eq_some_iff.mp hlater).1
  have hlen : nodes.length = bs.length + 1 + as.length := by
    simp [hnodes]
    omega
  have hiAs : i - (r + 1) < as.length := by
    simp [r] at hlt hi hlen ⊢
    omega
  have hlaterAs : listGet? as.reverse (i - (r + 1)) = some later := by
    have hidx : i = bs.reverse.length + 1 + (i - (r + 1)) := by
      have : r = bs.reverse.length := rfl
      omega
    have hr : r = bs.length := List.length_reverse
    have hge : ¬ i < bs.reverse.length := Nat.not_lt_of_ge (Nat.le_of_lt hlt)
    have hsub : i - bs.reverse.length = 1 + (i - (r + 1)) := by
      omega
    rw [← hlater, hnodes]
    have hltbs : ¬ i < bs.length := by
      simpa [hr] using hge
    simp [listGet?, List.getElem?_append, hltbs]
    have : i - bs.length = (i - (r + 1)) + 1 := by
      omega
    simp [this]
  have hmem : later ∈ as := by
    have : later ∈ as.reverse := List.mem_of_getElem? hlaterAs
    simpa using List.mem_reverse.mp this
  have := hpref later hmem
  cases hb : later.nodeId == row.nodeId && later.kind == row.kind
  · rfl
  · simp [hb] at this

theorem activeNodeList_mem_core (s : RecState) (row : NodeRow) :
    row ∈ activeNodeList s.nodes ↔ row ∈ (toCore s).activeNodes := by
  constructor
  · intro h
    have ⟨r, hget, hact⟩ := (activeNodeList_mem s.nodes row).mp h
    have ⟨hret, hlast⟩ := nodeRowActive_get s.nodes r row hget hact
    have hfind := find?_reverse_last_node s.nodes r row hget hlast
    have hretC : (toCore s).nodeRetired row.nodeId = false := by
      simpa [nodeRetiredIn_toCore] using hret
    exact (activeNodes_exact (toCore s) row).mpr ⟨by simpa [toCore] using hfind, hretC⟩
  · intro h
    have ⟨hfind, hret⟩ := (activeNodes_exact (toCore s) row).mp h
    have hfind' : s.nodes.reverse.find? (fun x => x.nodeId == row.nodeId && x.kind == row.kind) =
        some row := by
      simpa [toCore] using hfind
    have ⟨r, hget, hlast⟩ := find?_reverse_last_node_index s.nodes row hfind'
    have hretIn : nodeRetiredIn s.nodes row.nodeId = false := by
      simpa [nodeRetiredIn_toCore] using hret
    have hact : nodeRowActive s.nodes r = true := by
      simp [nodeRowActive, hget, hretIn, hlast]
    exact (activeNodeList_mem s.nodes row).mpr ⟨r, hget, hact⟩

def nodesOnlyState (nodes : List NodeRow) : GraphState :=
  { events := [], vocab := [], nodes := nodes.reverse, edges := [], claims := [] }

theorem nodesOnly_retired (nodes : List NodeRow) (nid : NodeId) :
    (nodesOnlyState nodes).nodeRetired nid = nodeRetiredIn nodes nid := by
  simp [nodesOnlyState, GraphState.nodeRetired, nodeRetiredIn, List.any_reverse]

theorem activeNodeRows_nodup (nodes : List NodeRow) : (activeNodeRows nodes).Nodup :=
  (List.nodup_range).sublist (List.filter_sublist)

theorem activeNodeList_nodup (nodes : List NodeRow) (hnd : nodes.Nodup) :
    (activeNodeList nodes).Nodup := by
  have hrev : (activeNodeRows nodes).reverse.Nodup :=
    nodup_reverse (activeNodeRows nodes) (activeNodeRows_nodup nodes)
  have hf : (activeNodeList nodes).Pairwise (· ≠ ·) := by
    refine (List.pairwise_filterMap).mpr ?_
    refine ((List.nodup_iff_pairwise_ne).mp hrev).imp ?_
    intro i j hij row hrow row' hrow'
    have hi : i < nodes.length := (List.getElem?_eq_some_iff.mp hrow).1
    intro heq
    have hsome : nodes[i]? = nodes[j]? := by
      simp [listGet?] at hrow hrow'
      simp [hrow, hrow', heq]
    have : i = j := (List.Nodup.getElem?_inj hi hnd).mp hsome
    exact hij this
  exact (List.nodup_iff_pairwise_ne).mpr hf

theorem range_filterMap_get (nodes : List NodeRow) :
    (List.range nodes.length).filterMap (fun i => listGet? nodes i) = nodes := by
  induction nodes with
  | nil =>
    simp
  | cons x xs ih =>
    have hlen : (x :: xs).length = xs.length + 1 := rfl
    rw [hlen, List.range_succ_eq_map]
    simp [listGet?, List.filterMap_cons]
    have hmap : List.filterMap ((fun i => (x :: xs)[i]?) ∘ Nat.succ) (List.range xs.length) =
        List.filterMap (fun i => xs[i]?) (List.range xs.length) := by
      have : ((fun i => (x :: xs)[i]?) ∘ Nat.succ) = fun i => xs[i]? := by
        funext i
        simp [Function.comp, List.getElem?_cons_succ]
      simp [this]
    have ih' : List.filterMap (fun i => xs[i]?) (List.range xs.length) = xs := by
      simpa [listGet?] using ih
    simpa [hmap] using ih'

theorem activeNodeList_sublist (nodes : List NodeRow) :
    (activeNodeList nodes).Sublist nodes.reverse := by
  have hsub : (activeNodeRows nodes).Sublist (List.range nodes.length) := List.filter_sublist
  have hrev : (activeNodeRows nodes).reverse.Sublist (List.range nodes.length).reverse :=
    List.Sublist.reverse hsub
  have hmap := List.Sublist.filterMap (fun i => listGet? nodes i) hrev
  have hfull : ((List.range nodes.length).reverse.filterMap fun i => listGet? nodes i) =
      nodes.reverse := by
    simpa [List.filterMap_reverse] using congrArg List.reverse (range_filterMap_get nodes)
  simpa [activeNodeList, hfull] using hmap

theorem activeNodes_go_sublist (s : GraphState) (seen : List (NodeId × Kind)) (rows : List NodeRow) :
    (GraphState.activeNodes.go s seen rows).Sublist rows := by
  induction rows generalizing seen with
  | nil =>
    simp [GraphState.activeNodes.go]
  | cons r rs ih =>
    unfold GraphState.activeNodes.go
    split
    · exact List.Sublist.cons _ (ih seen)
    · exact List.Sublist.cons_cons _ (ih _)

theorem activeNodes_sublist (s : GraphState) : s.activeNodes.Sublist s.nodes :=
  activeNodes_go_sublist s [] s.nodes

theorem activeNodes_nodup (s : GraphState) (h : s.nodes.Nodup) : s.activeNodes.Nodup :=
  h.sublist (activeNodes_sublist s)

theorem nodup_sublist_eq {α : Type} (xs ys zs : List α)
    (hz : zs.Nodup)
    (hx : xs.Sublist zs) (hy : ys.Sublist zs)
    (hnx : xs.Nodup) (hny : ys.Nodup)
    (hm : ∀ a, a ∈ xs ↔ a ∈ ys) : xs = ys := by
  induction zs generalizing xs ys with
  | nil =>
    have hxs : xs = [] := List.sublist_nil.mp hx
    have hys : ys = [] := List.sublist_nil.mp hy
    simp [hxs, hys]
  | cons z zs ih =>
    have hz' : zs.Nodup := (List.nodup_cons.mp hz).2
    have hzNot : z ∉ zs := (List.nodup_cons.mp hz).1
    have hx' := List.sublist_cons_iff.mp hx
    have hy' := List.sublist_cons_iff.mp hy
    rcases hx' with hxTail | ⟨xs', hxsEq, hxSub⟩
    · rcases hy' with hyTail | ⟨ys', hysEq, hySub⟩
      · exact ih xs ys hz' hxTail hyTail hnx hny hm
      · have hzY : z ∈ ys := by simp [hysEq]
        have hzX : z ∈ xs := (hm z).mpr hzY
        have : z ∈ zs := hxTail.subset hzX
        exact (hzNot this).elim
    · rcases hy' with hyTail | ⟨ys', hysEq, hySub⟩
      · have hzX : z ∈ xs := by simp [hxsEq]
        have hzY : z ∈ ys := (hm z).mp hzX
        have : z ∈ zs := hyTail.subset hzY
        exact (hzNot this).elim
      · have hnx' : xs'.Nodup := (List.nodup_cons.mp (hxsEq ▸ hnx)).2
        have hny' : ys'.Nodup := (List.nodup_cons.mp (hysEq ▸ hny)).2
        have hm' : ∀ a, a ∈ xs' ↔ a ∈ ys' := by
          intro a
          constructor
          · intro ha
            have haY : a ∈ ys := (hm a).mp (by simp [hxsEq, ha])
            have : a ∈ z :: ys' := by simpa [hysEq] using haY
            rcases List.mem_cons.mp this with heq | ht
            · have : z ∈ xs' := heq ▸ ha
              exact absurd this (List.nodup_cons.mp (hxsEq ▸ hnx)).1
            · exact ht
          · intro ha
            have haX : a ∈ xs := (hm a).mpr (by simp [hysEq, ha])
            have : a ∈ z :: xs' := by simpa [hxsEq] using haX
            rcases List.mem_cons.mp this with heq | ht
            · have : z ∈ ys' := heq ▸ ha
              exact absurd this (List.nodup_cons.mp (hysEq ▸ hny)).1
            · exact ht
        have := ih xs' ys' hz' hxSub hySub hnx' hny' hm'
        simp [hxsEq, hysEq, this]

theorem activeNodeList_eq_core (s : RecState) (hreach : Reachable (toCore s)) :
    activeNodeList s.nodes = (toCore s).activeNodes := by
  have hnd : (toCore s).nodes.Nodup := (reachable_noDuplicateRows (toCore s) hreach).nodes
  have hndRec : s.nodes.Nodup := by
    simpa [toCore] using nodup_reverse (toCore s).nodes hnd
  refine nodup_sublist_eq (activeNodeList s.nodes) (toCore s).activeNodes (toCore s).nodes hnd
    ?_ (activeNodes_sublist (toCore s)) (activeNodeList_nodup s.nodes hndRec)
    (activeNodes_nodup (toCore s) hnd) (activeNodeList_mem_core s)
  simpa [toCore] using activeNodeList_sublist s.nodes

theorem nodeExistsIn_toCore (s : RecState) (nid : NodeId) :
    nodeExistsIn s.nodes nid = (toCore s).nodeExists nid := by
  simp [nodeExistsIn, toCore, GraphState.nodeExists, List.any_reverse]

theorem nodeActiveIn_toCore (s : RecState) (nid : NodeId) :
    nodeActiveIn s.nodes nid = (toCore s).nodeActive nid := by
  simp [nodeActiveIn, GraphState.nodeActive, nodeExistsIn_toCore, nodeRetiredIn_toCore]

theorem edgeRetiredIn_toCore (s : RecState) (eid : EdgeId) :
    edgeRetiredIn s.edges eid = (toCore s).edgeRetired eid := by
  simp [edgeRetiredIn, toCore, GraphState.edgeRetired, List.any_reverse]

theorem laterSameEdge_false_iff (edges : List EdgeRow) (r : Nat) (row : EdgeRow)
    (hget : listGet? edges r = some row) :
    laterSameEdge edges r = false ↔
      ∀ i, r < i → ∀ later, listGet? edges i = some later → (later.edgeId == row.edgeId) = false := by
  constructor
  · intro h i hlt later hlater
    have hi : i < edges.length := (List.getElem?_eq_some_iff.mp hlater).1
    have hany : (List.range edges.length).any (fun j =>
        decide (r < j) &&
          match listGet? edges j with
          | some x => x.edgeId == row.edgeId
          | none => false) = false := by
      simpa [laterSameEdge, hget] using h
    have := List.any_eq_false.mp hany i (List.mem_range.mpr hi)
    simp [hlt, hlater] at this
    cases hb : later.edgeId == row.edgeId
    · rfl
    · have hid : later.edgeId = row.edgeId := beq_iff_eq.mp hb
      exact (this hid).elim
  · intro h
    have hany : (List.range edges.length).any (fun j =>
        decide (r < j) &&
          match listGet? edges j with
          | some x => x.edgeId == row.edgeId
          | none => false) = false := by
      apply Bool.eq_false_iff.mpr
      intro hany
      have ⟨i, hi, hp⟩ := List.any_eq_true.mp hany
      have hlt : r < i := by
        simp at hp
        exact hp.1
      cases hl : listGet? edges i with
      | none =>
        simp [hl] at hp
      | some later =>
        have := h i hlt later hl
        simp [hl, this] at hp
    simpa [laterSameEdge, hget] using hany

theorem find?_reverse_last_edge (edges : List EdgeRow) (r : Nat) (row : EdgeRow)
    (hget : listGet? edges r = some row)
    (hlast : laterSameEdge edges r = false) :
    edges.reverse.find? (fun e => e.edgeId == row.edgeId) = some row := by
  induction edges generalizing r with
  | nil =>
    simp [listGet?] at hget
  | cons x xs ih =>
    cases r with
    | zero =>
      have hx : x = row := by
        simpa [listGet?] using hget
      subst hx
      have hnone : xs.reverse.find? (fun e => e.edgeId == x.edgeId) = none := by
        apply List.find?_eq_none.mpr
        intro y hy
        have hy' : y ∈ xs := List.mem_reverse.mp hy
        have ⟨i, hi, hgeti⟩ := List.mem_iff_getElem.mp hy'
        have hlater : listGet? (x :: xs) (i + 1) = some y := by
          simp [listGet?, hi, hgeti]
        have := (laterSameEdge_false_iff (x :: xs) 0 x (by simp [listGet?])).mp hlast
          (i + 1) (Nat.succ_pos i) y hlater
        simpa using this
      have hp : (x.edgeId == x.edgeId) = true := by simp
      simp [List.reverse_cons, List.find?_append, hnone, hp]
    | succ r' =>
      have hget' : listGet? xs r' = some row := by
        simpa [listGet?] using hget
      have hlast' : laterSameEdge xs r' = false := by
        have hiff := (laterSameEdge_false_iff (x :: xs) (r' + 1) row hget).mp hlast
        apply (laterSameEdge_false_iff xs r' row hget').mpr
        intro i hlt later hlater
        exact hiff (i + 1) (Nat.succ_lt_succ hlt) later (by simpa [listGet?] using hlater)
      have hfind := ih r' hget' hlast'
      have happ := find?_append_some xs.reverse [x] (fun e => e.edgeId == row.edgeId) row hfind
      simpa [List.reverse_cons] using happ

theorem find?_reverse_last_edge_index (edges : List EdgeRow) (row : EdgeRow)
    (hfind : edges.reverse.find? (fun e => e.edgeId == row.edgeId) = some row) :
    ∃ r, listGet? edges r = some row ∧ laterSameEdge edges r = false := by
  have hchar := (List.find?_eq_some_iff_append).mp hfind
  rcases hchar with ⟨hp, as, bs, hrev, hpref⟩
  have hedges : edges = bs.reverse ++ row :: as.reverse := by
    have := congrArg List.reverse hrev
    simpa [List.reverse_append, List.reverse_cons, List.reverse_reverse] using this
  let r := bs.reverse.length
  have hget : listGet? edges r = some row := by
    simp [hedges, r, listGet?]
  refine ⟨r, hget, ?_⟩
  apply (laterSameEdge_false_iff edges r row hget).mpr
  intro i hlt later hlater
  have hi : i < edges.length := (List.getElem?_eq_some_iff.mp hlater).1
  have hlen : edges.length = bs.length + 1 + as.length := by
    simp [hedges]
    omega
  have hiAs : i - (r + 1) < as.length := by
    simp [r] at hlt hi hlen ⊢
    omega
  have hlaterAs : listGet? as.reverse (i - (r + 1)) = some later := by
    have hr : r = bs.length := List.length_reverse
    have hge : ¬ i < bs.reverse.length := Nat.not_lt_of_ge (Nat.le_of_lt hlt)
    have hltbs : ¬ i < bs.length := by
      simpa [hr] using hge
    rw [← hlater, hedges]
    simp [listGet?, List.getElem?_append, hltbs]
    have : i - bs.length = (i - (r + 1)) + 1 := by
      omega
    simp [this]
  have hmem : later ∈ as := by
    have : later ∈ as.reverse := List.mem_of_getElem? hlaterAs
    simpa using List.mem_reverse.mp this
  have := hpref later hmem
  cases hb : later.edgeId == row.edgeId
  · rfl
  · simp [hb] at this

theorem activeEdgeRows_mem (nodes : List NodeRow) (edges : List EdgeRow) (r : Nat) :
    r ∈ activeEdgeRows nodes edges ↔ r < edges.length ∧ edgeRowActive nodes edges r = true := by
  simp [activeEdgeRows, List.mem_filter, List.mem_range]

theorem activeEdgeRows_get (nodes : List NodeRow) (edges : List EdgeRow) (r : Nat)
    (h : r ∈ activeEdgeRows nodes edges) :
    ∃ row, listGet? edges r = some row := by
  have hf := (activeEdgeRows_mem nodes edges r).mp h
  exact ⟨edges[r], by simp [listGet?, hf.1]⟩

theorem edgeRowActive_get (nodes : List NodeRow) (edges : List EdgeRow) (r : Nat) (row : EdgeRow)
    (hget : listGet? edges r = some row) (hact : edgeRowActive nodes edges r = true) :
    edgeRetiredIn edges row.edgeId = false ∧ laterSameEdge edges r = false ∧
      nodeActiveIn nodes row.srcNodeId = true ∧ nodeActiveIn nodes row.dstNodeId = true := by
  simp [edgeRowActive, hget] at hact
  exact ⟨hact.1.1.1, hact.1.1.2, hact.1.2, hact.2⟩

theorem activeEdgeList_mem (nodes : List NodeRow) (edges : List EdgeRow) (row : EdgeRow) :
    row ∈ activeEdgeList nodes edges ↔
      ∃ r, listGet? edges r = some row ∧ edgeRowActive nodes edges r = true := by
  constructor
  · intro h
    have ⟨i, hi, hget⟩ := List.mem_filterMap.mp h
    have hi' : i ∈ activeEdgeRows nodes edges := List.mem_reverse.mp hi
    have := (activeEdgeRows_mem nodes edges i).mp hi'
    exact ⟨i, hget, this.2⟩
  · intro ⟨r, hget, hact⟩
    have hlt : r < edges.length := (List.getElem?_eq_some_iff.mp hget).1
    have hr : r ∈ activeEdgeRows nodes edges := (activeEdgeRows_mem nodes edges r).mpr ⟨hlt, hact⟩
    exact List.mem_filterMap.mpr ⟨r, List.mem_reverse.mpr hr, hget⟩

theorem activeEdgeList_mem_core (s : RecState) (row : EdgeRow) :
    row ∈ activeEdgeList s.nodes s.edges ↔ row ∈ (toCore s).activeEdges := by
  constructor
  · intro h
    have ⟨r, hget, hact⟩ := (activeEdgeList_mem s.nodes s.edges row).mp h
    have ⟨hret, hlast, hsrc, hdst⟩ := edgeRowActive_get s.nodes s.edges r row hget hact
    have hfind := find?_reverse_last_edge s.edges r row hget hlast
    have hretC : (toCore s).edgeRetired row.edgeId = false := by
      simpa [edgeRetiredIn_toCore] using hret
    have hsrcC : (toCore s).nodeActive row.srcNodeId = true := by
      simpa [nodeActiveIn_toCore] using hsrc
    have hdstC : (toCore s).nodeActive row.dstNodeId = true := by
      simpa [nodeActiveIn_toCore] using hdst
    exact (activeEdges_exact (toCore s) row).mpr
      ⟨by simpa [toCore] using hfind, hretC, hsrcC, hdstC⟩
  · intro h
    have ⟨hfind, hret, hsrc, hdst⟩ := (activeEdges_exact (toCore s) row).mp h
    have hfind' : s.edges.reverse.find? (fun e => e.edgeId == row.edgeId) = some row := by
      simpa [toCore] using hfind
    have ⟨r, hget, hlast⟩ := find?_reverse_last_edge_index s.edges row hfind'
    have hretIn : edgeRetiredIn s.edges row.edgeId = false := by
      simpa [edgeRetiredIn_toCore] using hret
    have hsrcIn : nodeActiveIn s.nodes row.srcNodeId = true := by
      simpa [nodeActiveIn_toCore] using hsrc
    have hdstIn : nodeActiveIn s.nodes row.dstNodeId = true := by
      simpa [nodeActiveIn_toCore] using hdst
    have hact : edgeRowActive s.nodes s.edges r = true := by
      simp [edgeRowActive, hget, hretIn, hlast, hsrcIn, hdstIn]
    exact (activeEdgeList_mem s.nodes s.edges row).mpr ⟨r, hget, hact⟩

theorem activeEdgeRows_nodup (nodes : List NodeRow) (edges : List EdgeRow) :
    (activeEdgeRows nodes edges).Nodup :=
  (List.nodup_range).sublist (List.filter_sublist)

theorem activeEdgeList_nodup (nodes : List NodeRow) (edges : List EdgeRow) (hnd : edges.Nodup) :
    (activeEdgeList nodes edges).Nodup := by
  have hrev : (activeEdgeRows nodes edges).reverse.Nodup :=
    nodup_reverse (activeEdgeRows nodes edges) (activeEdgeRows_nodup nodes edges)
  have hf : (activeEdgeList nodes edges).Pairwise (· ≠ ·) := by
    refine (List.pairwise_filterMap).mpr ?_
    refine ((List.nodup_iff_pairwise_ne).mp hrev).imp ?_
    intro i j hij row hrow row' hrow'
    have hi : i < edges.length := (List.getElem?_eq_some_iff.mp hrow).1
    intro heq
    have hsome : edges[i]? = edges[j]? := by
      simp [listGet?] at hrow hrow'
      simp [hrow, hrow', heq]
    have : i = j := (List.Nodup.getElem?_inj hi hnd).mp hsome
    exact hij this
  exact (List.nodup_iff_pairwise_ne).mpr hf

theorem range_filterMap_get_edges (edges : List EdgeRow) :
    (List.range edges.length).filterMap (fun i => listGet? edges i) = edges := by
  induction edges with
  | nil =>
    simp
  | cons x xs ih =>
    have hlen : (x :: xs).length = xs.length + 1 := rfl
    rw [hlen, List.range_succ_eq_map]
    simp [listGet?, List.filterMap_cons]
    have hmap : List.filterMap ((fun i => (x :: xs)[i]?) ∘ Nat.succ) (List.range xs.length) =
        List.filterMap (fun i => xs[i]?) (List.range xs.length) := by
      have : ((fun i => (x :: xs)[i]?) ∘ Nat.succ) = fun i => xs[i]? := by
        funext i
        simp [Function.comp, List.getElem?_cons_succ]
      simp [this]
    have ih' : List.filterMap (fun i => xs[i]?) (List.range xs.length) = xs := by
      simpa [listGet?] using ih
    simpa [hmap] using ih'

theorem activeEdgeList_sublist (nodes : List NodeRow) (edges : List EdgeRow) :
    (activeEdgeList nodes edges).Sublist edges.reverse := by
  have hsub : (activeEdgeRows nodes edges).Sublist (List.range edges.length) := List.filter_sublist
  have hrev : (activeEdgeRows nodes edges).reverse.Sublist (List.range edges.length).reverse :=
    List.Sublist.reverse hsub
  have hmap := List.Sublist.filterMap (fun i => listGet? edges i) hrev
  have hfull : ((List.range edges.length).reverse.filterMap fun i => listGet? edges i) =
      edges.reverse := by
    simpa [List.filterMap_reverse] using congrArg List.reverse (range_filterMap_get_edges edges)
  simpa [activeEdgeList, hfull] using hmap

theorem activeEdges_go_sublist (s : GraphState) (seen : List EdgeId) (rows : List EdgeRow) :
    (GraphState.activeEdges.go s seen rows).Sublist rows := by
  induction rows generalizing seen with
  | nil =>
    simp [GraphState.activeEdges.go]
  | cons r rs ih =>
    unfold GraphState.activeEdges.go
    split
    · exact List.Sublist.cons _ (ih seen)
    · split
      · exact List.Sublist.cons_cons _ (ih _)
      · exact List.Sublist.cons _ (ih _)

theorem activeEdges_sublist (s : GraphState) : s.activeEdges.Sublist s.edges :=
  activeEdges_go_sublist s [] s.edges

theorem activeEdges_nodup (s : GraphState) (h : s.edges.Nodup) : s.activeEdges.Nodup :=
  h.sublist (activeEdges_sublist s)

theorem activeEdgeList_eq_core (s : RecState) (hreach : Reachable (toCore s)) :
    activeEdgeList s.nodes s.edges = (toCore s).activeEdges := by
  have hnd : (toCore s).edges.Nodup := (reachable_noDuplicateRows (toCore s) hreach).edges
  have hndRec : s.edges.Nodup := by
    simpa [toCore] using nodup_reverse (toCore s).edges hnd
  refine nodup_sublist_eq (activeEdgeList s.nodes s.edges) (toCore s).activeEdges (toCore s).edges hnd
    ?_ (activeEdges_sublist (toCore s)) (activeEdgeList_nodup s.nodes s.edges hndRec)
    (activeEdges_nodup (toCore s) hnd) (activeEdgeList_mem_core s)
  simpa [toCore] using activeEdgeList_sublist s.nodes s.edges

theorem liveRev_eq_reverse_liveRows {K : Type} (slots : LiveSlots K) :
    slots.liveRev = slots.liveRows.reverse := by
  simp [LiveSlots.liveRev, liveRevOf, LiveSlots.liveRows]

theorem activeNodesQ_eq_core (s : RecState) (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s) :
    activeNodesQ s = (toCore s).activeNodes := by
  have hslots := hrep.2.1.1
  have hlive : s.index.activeNodes.liveRows = activeNodeRows s.nodes := hslots.liveRows
  have hrev : s.index.activeNodes.liveRev = (activeNodeRows s.nodes).reverse := by
    simp [liveRev_eq_reverse_liveRows, hlive]
  have : activeNodesQ s = activeNodeList s.nodes := by
    simp [activeNodesQ, liveNodesRevQ, activeNodeList, hrev]
  rw [this]
  exact activeNodeList_eq_core s hreach

theorem activeEdgesQ_eq_core (s : RecState) (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s) :
    activeEdgesQ s = (toCore s).activeEdges := by
  have hslots := hrep.2.1.2
  have hlive : s.index.activeEdges.liveRows = activeEdgeRows s.nodes s.edges := hslots.liveRows
  have hrev : s.index.activeEdges.liveRev = (activeEdgeRows s.nodes s.edges).reverse := by
    simp [liveRev_eq_reverse_liveRows, hlive]
  have : activeEdgesQ s = activeEdgeList s.nodes s.edges := by
    simp [activeEdgesQ, liveEdgesRevQ, activeEdgeList, hrev]
  rw [this]
  exact activeEdgeList_eq_core s hreach

theorem edgeFromRows_mem (nodes : List NodeRow) (edges : List EdgeRow) (nid : NodeId) (off : Nat) :
    off ∈ edgeFromRows nodes edges nid ↔
      off ∈ activeEdgeRows nodes edges ∧
        ∃ row, listGet? edges off = some row ∧ row.srcNodeId = nid := by
  constructor
  · intro h
    have hf := List.mem_filter.mp h
    cases hg : listGet? edges off with
    | none =>
      simp [hg] at hf
    | some row =>
      simp [hg] at hf
      refine ⟨hf.1, row, ?_, hf.2⟩
      simp [listGet?]
  · intro ⟨hmem, row, hget, hsrc⟩
    apply List.mem_filter.mpr
    refine ⟨hmem, ?_⟩
    simp [hget, hsrc]

theorem findKeyOffset_cons_ne [BEq K] [LawfulBEq K] (keyOf : Nat → Option K)
    (r : Nat) (rs : List Nat) (key : K)
    (h : (keyOf r == some key) = false) :
    findKeyOffset keyOf (r :: rs) key = findKeyOffset keyOf rs key := by
  simp [findKeyOffset, h]

theorem findKeyOffset_active_edge_list (nodes : List NodeRow) (edges : List EdgeRow)
    (xs : List Nat)
    (hsub : ∀ x ∈ xs, x ∈ activeEdgeRows nodes edges)
    (hpw : xs.Pairwise (· < ·))
    (off : Nat) (row : EdgeRow)
    (hmem : off ∈ xs)
    (hget : listGet? edges off = some row) :
    findKeyOffset (edgeSlotKey edges) xs row.edgeId = some off := by
  induction xs generalizing off row with
  | nil =>
    simp at hmem
  | cons r rs ih =>
    cases hmem with
    | head =>
      have hkey : edgeSlotKey edges r = some row.edgeId := by
        simp [edgeSlotKey, hget]
      simp [findKeyOffset, hkey]
    | tail _ ht =>
      have hlt : r < off := (List.pairwise_cons.mp hpw).1 off ht
      have hrMem : r ∈ activeEdgeRows nodes edges := hsub r List.mem_cons_self
      have ⟨other, hg⟩ := activeEdgeRows_get nodes edges r hrMem
      have hrAct := ((activeEdgeRows_mem nodes edges r).mp hrMem).2
      have hrLast := (edgeRowActive_get nodes edges r other hg hrAct).2.1
      have hneKey : other.edgeId ≠ row.edgeId := by
        intro hid
        have := (laterSameEdge_false_iff edges r other hg).mp hrLast off hlt row hget
        simp [hid] at this
      have hbeq : (edgeSlotKey edges r == some row.edgeId) = false := by
        simp [edgeSlotKey, hg, hneKey]
      rw [findKeyOffset_cons_ne (edgeSlotKey edges) r rs row.edgeId hbeq]
      exact ih (fun x hx => hsub x (List.mem_cons_of_mem r hx))
        (List.pairwise_cons.mp hpw).2 off row ht hget

theorem findKeyOffset_active_edge (nodes : List NodeRow) (edges : List EdgeRow)
    (off : Nat) (row : EdgeRow)
    (hmem : off ∈ activeEdgeRows nodes edges)
    (hget : listGet? edges off = some row) :
    findKeyOffset (edgeSlotKey edges) (activeEdgeRows nodes edges) row.edgeId = some off :=
  findKeyOffset_active_edge_list nodes edges (activeEdgeRows nodes edges)
    (fun _ hx => hx) (List.Pairwise.filter _ List.pairwise_lt_range) off row hmem hget

theorem edgesFromRepresent_sound (s : RecState)
    (hslots : SlotsRepresentIndex s.index s)
    (hfrom : EdgesFromRepresent s.index s) :
    EdgeFromSound s.index s.edges := by
  intro nid off hmem
  have hlist : off ∈ edgeFromRows s.nodes s.edges nid := by
    simpa [hfrom nid] using hmem
  have ⟨hact, row, hget, hsrc⟩ := (edgeFromRows_mem s.nodes s.edges nid off).mp hlist
  have hlook := hslots.2.lookup row.edgeId
  have hfind := findKeyOffset_active_edge s.nodes s.edges off row hact hget
  refine ⟨row, hget, hsrc, ?_⟩
  simpa [hlook] using hfind

theorem edgeToRows_mem (nodes : List NodeRow) (edges : List EdgeRow) (nid : NodeId) (off : Nat) :
    off ∈ edgeToRows nodes edges nid ↔
      off ∈ activeEdgeRows nodes edges ∧
        ∃ row, listGet? edges off = some row ∧ row.dstNodeId = nid := by
  constructor
  · intro h
    have hf := List.mem_filter.mp h
    cases hg : listGet? edges off with
    | none =>
      simp [hg] at hf
    | some row =>
      simp [hg] at hf
      refine ⟨hf.1, row, ?_, hf.2⟩
      simp [listGet?]
  · intro ⟨hmem, row, hget, hdst⟩
    apply List.mem_filter.mpr
    refine ⟨hmem, ?_⟩
    simp [hget, hdst]

theorem edgesToRepresent_sound (s : RecState)
    (hslots : SlotsRepresentIndex s.index s)
    (hto : EdgesToRepresent s.index s) :
    EdgeToSound s.index s.edges := by
  intro nid off hmem
  have hlist : off ∈ edgeToRows s.nodes s.edges nid := by
    simpa [hto nid] using hmem
  have ⟨hact, row, hget, hdst⟩ := (edgeToRows_mem s.nodes s.edges nid off).mp hlist
  have hlook := hslots.2.lookup row.edgeId
  have hfind := findKeyOffset_active_edge s.nodes s.edges off row hact hget
  refine ⟨row, hget, hdst, ?_⟩
  simpa [hlook] using hfind

theorem edgesFromQ_eq_core (s : RecState) (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s) (nid : NodeId) :
    edgesFromQ s nid = (toCore s).edgesFrom nid := by
  have hlist : (mapLookup s.index.edgesFrom nid).getD [] = edgeFromRows s.nodes s.edges nid :=
    hrep.2.2.2.2.2.1 nid
  have hrows : edgesFromQ s nid =
      (edgeFromRows s.nodes s.edges nid).reverse.filterMap fun i => listGet? s.edges i := by
    simp [edgesFromQ, hlist]
  have hcore : (toCore s).edgesFrom nid =
      (toCore s).activeEdges.filter fun e => e.srcNodeId == nid := rfl
  have hactive := activeEdgeList_eq_core s hreach
  rw [hrows, hcore, ← hactive]
  simp [activeEdgeList, edgeFromRows, List.filter_reverse]
  induction activeEdgeRows s.nodes s.edges with
  | nil =>
    simp
  | cons off rest ih =>
    cases hg : listGet? s.edges off with
    | none =>
      simp [hg, ih]
    | some row =>
      by_cases hsrc : row.srcNodeId = nid
      · simp [hg, hsrc, ih]
      · simp [hg, hsrc, ih]

theorem edgesToQ_eq_core (s : RecState) (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s) (nid : NodeId) :
    edgesToQ s nid = (toCore s).edgesTo nid := by
  have hlist : (mapLookup s.index.edgesTo nid).getD [] = edgeToRows s.nodes s.edges nid :=
    hrep.2.2.2.2.2.2.1 nid
  have hrows : edgesToQ s nid =
      (edgeToRows s.nodes s.edges nid).reverse.filterMap fun i => listGet? s.edges i := by
    simp [edgesToQ, hlist]
  have hcore : (toCore s).edgesTo nid =
      (toCore s).activeEdges.filter fun e => e.dstNodeId == nid := rfl
  have hactive := activeEdgeList_eq_core s hreach
  rw [hrows, hcore, ← hactive]
  simp [activeEdgeList, edgeToRows, List.filter_reverse]
  induction activeEdgeRows s.nodes s.edges with
  | nil =>
    simp
  | cons off rest ih =>
    cases hg : listGet? s.edges off with
    | none =>
      simp [hg, ih]
    | some row =>
      by_cases hdst : row.dstNodeId = nid
      · simp [hg, hdst, ih]
      · simp [hg, hdst, ih]

theorem any_congr {α : Type} (xs : List α) (p q : α → Bool) (h : ∀ x ∈ xs, p x = q x) :
    xs.any p = xs.any q := by
  induction xs with
  | nil =>
    simp
  | cons x rest ih =>
    have hx : p x = q x := h x (by simp)
    have hrest : ∀ y ∈ rest, p y = q y := fun y hy => h y (List.mem_cons_of_mem x hy)
    simp [hx, ih hrest]

theorem edgeRetiredIn_append (edges : List EdgeRow) (row : EdgeRow) (eid : EdgeId) :
    edgeRetiredIn (edges ++ [row]) eid =
      (edgeRetiredIn edges eid || ((row.edgeId == eid) && (row.kind == kRetired))) := by
  simp [edgeRetiredIn, List.any_append]

theorem edgeRetiredIn_append_unretired (edges : List EdgeRow) (row : EdgeRow) (eid : EdgeId)
    (hkind : (row.kind == kRetired) = false) :
    edgeRetiredIn (edges ++ [row]) eid = edgeRetiredIn edges eid := by
  simp [edgeRetiredIn_append, hkind]

theorem laterSameEdge_append_lt (edges : List EdgeRow) (added : EdgeRow) (r : Nat)
    (row : EdgeRow) (hlt : r < edges.length) (hg : listGet? edges r = some row) :
    laterSameEdge (edges ++ [added]) r =
      (laterSameEdge edges r || (row.edgeId == added.edgeId)) := by
  have hg' : listGet? (edges ++ [added]) r = some row := by
    rw [listGet?_append_lt edges added r hlt, hg]
  have hlen : (edges ++ [added]).length = edges.length + 1 := by simp
  have hany :
      (List.range edges.length).any (fun i =>
          decide (r < i) &&
            match listGet? (edges ++ [added]) i with
            | some later => later.edgeId == row.edgeId
            | none => false) =
        (List.range edges.length).any (fun i =>
          decide (r < i) &&
            match listGet? edges i with
            | some later => later.edgeId == row.edgeId
            | none => false) := by
    apply any_congr
    intro i hi
    have hi' : i < edges.length := List.mem_range.mp hi
    simp [listGet?_append_lt edges added i hi']
  have hgetLast : listGet? (edges ++ [added]) edges.length = some added :=
    listGet?_append_last edges added
  have hlast :
      (decide (r < edges.length) &&
          (match listGet? (edges ++ [added]) edges.length with
            | some later => later.edgeId == row.edgeId
            | none => false)) =
        (added.edgeId == row.edgeId) := by
    rw [hgetLast]
    simp [hlt]
  have hbeq : (added.edgeId == row.edgeId) = (row.edgeId == added.edgeId) := by
    cases h1 : added.edgeId == row.edgeId
    · cases h2 : row.edgeId == added.edgeId
      · rfl
      · have : row.edgeId = added.edgeId := beq_iff_eq.mp h2
        have : added.edgeId = row.edgeId := this.symm
        simp [this] at h1
    · have : added.edgeId = row.edgeId := beq_iff_eq.mp h1
      simp [this]
  have hnew :
      laterSameEdge (edges ++ [added]) r =
        ((List.range edges.length).any (fun i =>
            decide (r < i) &&
              match listGet? (edges ++ [added]) i with
              | some later => later.edgeId == row.edgeId
              | none => false) ||
          (decide (r < edges.length) &&
            match listGet? (edges ++ [added]) edges.length with
            | some later => later.edgeId == row.edgeId
            | none => false)) := by
    unfold laterSameEdge
    simp [hg', hlen, List.range_succ, List.any_append]
  have hold :
      laterSameEdge edges r =
        (List.range edges.length).any (fun i =>
          decide (r < i) &&
            match listGet? edges i with
            | some later => later.edgeId == row.edgeId
            | none => false) := by
    simp [laterSameEdge, hg]
  rw [hnew, hany, hlast, hbeq, hold]

theorem laterSameEdge_append_last (edges : List EdgeRow) (added : EdgeRow) :
    laterSameEdge (edges ++ [added]) edges.length = false := by
  have hget : listGet? (edges ++ [added]) edges.length = some added :=
    listGet?_append_last edges added
  have hlen : (edges ++ [added]).length = edges.length + 1 := by simp
  have hany :
      (List.range (edges.length + 1)).any (fun i =>
          decide (edges.length < i) &&
            match listGet? (edges ++ [added]) i with
            | some later => later.edgeId == added.edgeId
            | none => false) = false := by
    apply Bool.eq_false_iff.mpr
    intro hany
    have ⟨i, hi, hp⟩ := List.any_eq_true.mp hany
    have hi' : i < edges.length + 1 := List.mem_range.mp hi
    have hlt : edges.length < i := by
      simp at hp
      exact hp.1
    omega
  simpa [laterSameEdge, hget, hlen] using hany

theorem edgeRowActive_append_unretired_lt (nodes : List NodeRow) (edges : List EdgeRow)
    (added : EdgeRow) (r : Nat) (hkind : (added.kind == kRetired) = false)
    (hlt : r < edges.length) :
    edgeRowActive nodes (edges ++ [added]) r =
      (edgeRowActive nodes edges r &&
        match listGet? edges r with
        | some row => row.edgeId != added.edgeId
        | none => false) := by
  cases hg : listGet? edges r with
  | none =>
    have : listGet? (edges ++ [added]) r = none := by
      rw [listGet?_append_lt edges added r hlt, hg]
    simp [edgeRowActive, this, hg]
  | some row =>
    have hg' : listGet? (edges ++ [added]) r = some row := by
      rw [listGet?_append_lt edges added r hlt, hg]
    have hret := edgeRetiredIn_append_unretired edges added row.edgeId hkind
    have hlat := laterSameEdge_append_lt edges added r row hlt hg
    simp [edgeRowActive, hg, hg', hret, hlat]
    cases edgeRetiredIn edges row.edgeId <;> cases laterSameEdge edges r <;>
      cases nodeActiveIn nodes row.srcNodeId <;> cases nodeActiveIn nodes row.dstNodeId <;>
        cases hbeq : row.edgeId == added.edgeId <;>
          simp [bne, hbeq]

theorem edgeRowActive_append_unretired_last (nodes : List NodeRow) (edges : List EdgeRow)
    (added : EdgeRow) (hkind : (added.kind == kRetired) = false)
    (hret : edgeRetiredIn edges added.edgeId = false)
    (hsrc : nodeActiveIn nodes added.srcNodeId = true)
    (hdst : nodeActiveIn nodes added.dstNodeId = true) :
    edgeRowActive nodes (edges ++ [added]) edges.length = true := by
  have hget : listGet? (edges ++ [added]) edges.length = some added :=
    listGet?_append_last edges added
  have hret' : edgeRetiredIn (edges ++ [added]) added.edgeId = false := by
    simp [edgeRetiredIn_append_unretired edges added added.edgeId hkind, hret]
  have hlat := laterSameEdge_append_last edges added
  simp [edgeRowActive, hget, hret', hlat, hsrc, hdst]

theorem filter_range_append_last (n : Nat) (pNew pOld : Nat → Bool)
    (h : ∀ r, r < n → pNew r = pOld r) :
    (List.range n).filter pNew = (List.range n).filter pOld := by
  apply List.filter_congr
  intro r hr
  exact h r (List.mem_range.mp hr)

theorem activeEdgeRows_append_normal (nodes : List NodeRow) (edges : List EdgeRow)
    (row : EdgeRow) (hkind : (row.kind == kRetired) = false)
    (hret : edgeRetiredIn edges row.edgeId = false)
    (hsrc : nodeActiveIn nodes row.srcNodeId = true)
    (hdst : nodeActiveIn nodes row.dstNodeId = true) :
    activeEdgeRows nodes (edges ++ [row]) =
      (activeEdgeRows nodes edges).filter (fun off =>
          match listGet? edges off with
          | some r => r.edgeId != row.edgeId
          | none => false) ++
        [edges.length] := by
  have hlen : (edges ++ [row]).length = edges.length + 1 := by simp
  have hlast := edgeRowActive_append_unretired_last nodes edges row hkind hret hsrc hdst
  unfold activeEdgeRows
  rw [hlen, List.range_succ, List.filter_append]
  have hpref :
      (List.range edges.length).filter (edgeRowActive nodes (edges ++ [row])) =
        ((List.range edges.length).filter (edgeRowActive nodes edges)).filter (fun off =>
            match listGet? edges off with
            | some r => r.edgeId != row.edgeId
            | none => false) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro r hr
    have hlt : r < edges.length := List.mem_range.mp hr
    have := edgeRowActive_append_unretired_lt nodes edges row r hkind hlt
    simp [this, Bool.and_comm]
  have hlastF : List.filter (edgeRowActive nodes (edges ++ [row])) [edges.length] =
      [edges.length] := by
    simp [hlast]
  simp [hpref, hlastF]

theorem edgeRowActive_append_retired_lt (nodes : List NodeRow) (edges : List EdgeRow)
    (added : EdgeRow) (r : Nat) (hkind : added.kind = kRetired) (hlt : r < edges.length) :
    edgeRowActive nodes (edges ++ [added]) r =
      (edgeRowActive nodes edges r &&
        match listGet? edges r with
        | some row => row.edgeId != added.edgeId
        | none => false) := by
  cases hg : listGet? edges r with
  | none =>
    have : listGet? (edges ++ [added]) r = none := by
      rw [listGet?_append_lt edges added r hlt, hg]
    simp [edgeRowActive, this, hg]
  | some row =>
    have hg' : listGet? (edges ++ [added]) r = some row := by
      rw [listGet?_append_lt edges added r hlt, hg]
    have hret : edgeRetiredIn (edges ++ [added]) row.edgeId =
        (edgeRetiredIn edges row.edgeId || (row.edgeId == added.edgeId)) := by
      have hk : (added.kind == kRetired) = true := by simp [hkind]
      have hcomm : (added.edgeId == row.edgeId) = (row.edgeId == added.edgeId) := by
        cases h1 : added.edgeId == row.edgeId
        · cases h2 : row.edgeId == added.edgeId
          · rfl
          · have : row.edgeId = added.edgeId := beq_iff_eq.mp h2
            simp [this] at h1
        · have : added.edgeId = row.edgeId := beq_iff_eq.mp h1
          simp [this]
      simp [edgeRetiredIn_append, hk, hcomm]
    have hlat := laterSameEdge_append_lt edges added r row hlt hg
    simp [edgeRowActive, hg, hg', hret, hlat]
    cases edgeRetiredIn edges row.edgeId <;> cases laterSameEdge edges r <;>
      cases nodeActiveIn nodes row.srcNodeId <;> cases nodeActiveIn nodes row.dstNodeId <;>
        cases hbeq : row.edgeId == added.edgeId <;>
          simp [bne, hbeq]

theorem edgeRowActive_append_retired_last (nodes : List NodeRow) (edges : List EdgeRow)
    (added : EdgeRow) (hkind : added.kind = kRetired) :
    edgeRowActive nodes (edges ++ [added]) edges.length = false := by
  have hget : listGet? (edges ++ [added]) edges.length = some added :=
    listGet?_append_last edges added
  have hret : edgeRetiredIn (edges ++ [added]) added.edgeId = true := by
    have hk : (added.kind == kRetired) = true := by simp [hkind]
    simp [edgeRetiredIn_append, hk]
  simp [edgeRowActive, hget, hret]

theorem activeEdgeRows_append_retired (nodes : List NodeRow) (edges : List EdgeRow)
    (row : EdgeRow) (hkind : row.kind = kRetired) :
    activeEdgeRows nodes (edges ++ [row]) =
      (activeEdgeRows nodes edges).filter (fun off =>
          match listGet? edges off with
          | some r => r.edgeId != row.edgeId
          | none => false) := by
  have hlen : (edges ++ [row]).length = edges.length + 1 := by simp
  have hlast := edgeRowActive_append_retired_last nodes edges row hkind
  unfold activeEdgeRows
  rw [hlen, List.range_succ, List.filter_append]
  have hpref :
      (List.range edges.length).filter (edgeRowActive nodes (edges ++ [row])) =
        ((List.range edges.length).filter (edgeRowActive nodes edges)).filter (fun off =>
            match listGet? edges off with
            | some r => r.edgeId != row.edgeId
            | none => false) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro r hr
    have hlt : r < edges.length := List.mem_range.mp hr
    have := edgeRowActive_append_retired_lt nodes edges row r hkind hlt
    simp [this, Bool.and_comm]
  have hlastF : List.filter (edgeRowActive nodes (edges ++ [row])) [edges.length] = [] := by
    simp [hlast]
  simp [hpref, hlastF]

theorem filter_src_append_lt (edges : List EdgeRow) (row : EdgeRow) (nid : NodeId)
    (xs : List Nat) (hxs : ∀ off ∈ xs, off < edges.length) :
    (xs.filter fun off =>
        match listGet? (edges ++ [row]) off with
        | some r => r.srcNodeId == nid
        | none => false) =
      xs.filter fun off =>
        match listGet? edges off with
        | some r => r.srcNodeId == nid
        | none => false := by
  apply List.filter_congr
  intro off hoff
  simp [listGet?_append_lt edges row off (hxs off hoff)]

theorem filter_dst_append_lt (edges : List EdgeRow) (row : EdgeRow) (nid : NodeId)
    (xs : List Nat) (hxs : ∀ off ∈ xs, off < edges.length) :
    (xs.filter fun off =>
        match listGet? (edges ++ [row]) off with
        | some r => r.dstNodeId == nid
        | none => false) =
      xs.filter fun off =>
        match listGet? edges off with
        | some r => r.dstNodeId == nid
        | none => false := by
  apply List.filter_congr
  intro off hoff
  simp [listGet?_append_lt edges row off (hxs off hoff)]

theorem activeEdgeRows_lt (nodes : List NodeRow) (edges : List EdgeRow) (off : Nat)
    (h : off ∈ activeEdgeRows nodes edges) : off < edges.length :=
  ((activeEdgeRows_mem nodes edges off).mp h).1

theorem edgeFromRows_append_normal (nodes : List NodeRow) (edges : List EdgeRow)
    (row : EdgeRow) (nid : NodeId) (hkind : (row.kind == kRetired) = false)
    (hret : edgeRetiredIn edges row.edgeId = false)
    (hsrc : nodeActiveIn nodes row.srcNodeId = true)
    (hdst : nodeActiveIn nodes row.dstNodeId = true) :
    edgeFromRows nodes (edges ++ [row]) nid =
      (edgeFromRows nodes edges nid).filter (fun off =>
          match listGet? edges off with
          | some r => r.edgeId != row.edgeId
          | none => false) ++
        (if row.srcNodeId == nid then [edges.length] else []) := by
  have hrows := activeEdgeRows_append_normal nodes edges row hkind hret hsrc hdst
  have hlt : ∀ off ∈ activeEdgeRows nodes edges, off < edges.length :=
    fun off h => activeEdgeRows_lt nodes edges off h
  have hltF :
      ∀ off ∈ (activeEdgeRows nodes edges).filter (fun off =>
          match listGet? edges off with
          | some r => r.edgeId != row.edgeId
          | none => false),
        off < edges.length :=
    fun off h => hlt off (List.mem_filter.mp h).1
  unfold edgeFromRows
  rw [hrows, List.filter_append]
  have hpref := filter_src_append_lt edges row nid
    ((activeEdgeRows nodes edges).filter fun off =>
      match listGet? edges off with
      | some r => r.edgeId != row.edgeId
      | none => false) hltF
  rw [hpref]
  have hswap :
      (((activeEdgeRows nodes edges).filter fun off =>
            match listGet? edges off with
            | some r => r.edgeId != row.edgeId
            | none => false).filter fun off =>
          match listGet? edges off with
          | some r => r.srcNodeId == nid
          | none => false) =
        ((edgeFromRows nodes edges nid).filter fun off =>
            match listGet? edges off with
            | some r => r.edgeId != row.edgeId
            | none => false) := by
    simp [edgeFromRows, List.filter_filter]
    apply List.filter_congr
    intro off _
    cases listGet? edges off <;> simp [Bool.and_comm]
  rw [hswap]
  have hget : listGet? (edges ++ [row]) edges.length = some row :=
    listGet?_append_last edges row
  have hprefEq :
      (edgeFromRows nodes edges nid).filter (fun off =>
          match listGet? edges off with
          | some r => r.edgeId != row.edgeId
          | none => false) =
        ((activeEdgeRows nodes edges).filter fun off =>
            match listGet? edges off with
            | some r => r.edgeId != row.edgeId
            | none => false).filter fun off =>
          match listGet? edges off with
          | some r => r.srcNodeId == nid
          | none => false :=
    hswap.symm
  rw [hprefEq]
  have hcomm :
      ((activeEdgeRows nodes edges).filter fun off =>
          match listGet? edges off with
          | some r => r.srcNodeId == nid
          | none => false).filter (fun off =>
            match listGet? edges off with
            | some r => r.edgeId != row.edgeId
            | none => false) =
        ((activeEdgeRows nodes edges).filter fun off =>
            match listGet? edges off with
            | some r => r.edgeId != row.edgeId
            | none => false).filter fun off =>
          match listGet? edges off with
          | some r => r.srcNodeId == nid
          | none => false := by
    rw [List.filter_filter, List.filter_filter]
    apply List.filter_congr
    intro off _
    cases listGet? edges off <;> simp [Bool.and_comm]
  rw [hcomm]
  by_cases hs : row.srcNodeId = nid
  · simp [hget, hs]
  · have hbeq : (row.srcNodeId == nid) = false := beq_false_of_ne hs
    simp [hget, hbeq]

theorem edgeToRows_append_normal (nodes : List NodeRow) (edges : List EdgeRow)
    (row : EdgeRow) (nid : NodeId) (hkind : (row.kind == kRetired) = false)
    (hret : edgeRetiredIn edges row.edgeId = false)
    (hsrc : nodeActiveIn nodes row.srcNodeId = true)
    (hdst : nodeActiveIn nodes row.dstNodeId = true) :
    edgeToRows nodes (edges ++ [row]) nid =
      (edgeToRows nodes edges nid).filter (fun off =>
          match listGet? edges off with
          | some r => r.edgeId != row.edgeId
          | none => false) ++
        (if row.dstNodeId == nid then [edges.length] else []) := by
  have hrows := activeEdgeRows_append_normal nodes edges row hkind hret hsrc hdst
  have hlt : ∀ off ∈ activeEdgeRows nodes edges, off < edges.length :=
    fun off h => activeEdgeRows_lt nodes edges off h
  have hltF :
      ∀ off ∈ (activeEdgeRows nodes edges).filter (fun off =>
          match listGet? edges off with
          | some r => r.edgeId != row.edgeId
          | none => false),
        off < edges.length :=
    fun off h => hlt off (List.mem_filter.mp h).1
  unfold edgeToRows
  rw [hrows, List.filter_append]
  have hpref := filter_dst_append_lt edges row nid
    ((activeEdgeRows nodes edges).filter fun off =>
      match listGet? edges off with
      | some r => r.edgeId != row.edgeId
      | none => false) hltF
  rw [hpref]
  have hswap :
      (((activeEdgeRows nodes edges).filter fun off =>
            match listGet? edges off with
            | some r => r.edgeId != row.edgeId
            | none => false).filter fun off =>
          match listGet? edges off with
          | some r => r.dstNodeId == nid
          | none => false) =
        ((edgeToRows nodes edges nid).filter fun off =>
            match listGet? edges off with
            | some r => r.edgeId != row.edgeId
            | none => false) := by
    simp [edgeToRows, List.filter_filter]
    apply List.filter_congr
    intro off _
    cases listGet? edges off <;> simp [Bool.and_comm]
  rw [hswap]
  have hget : listGet? (edges ++ [row]) edges.length = some row :=
    listGet?_append_last edges row
  have hprefEq :
      (edgeToRows nodes edges nid).filter (fun off =>
          match listGet? edges off with
          | some r => r.edgeId != row.edgeId
          | none => false) =
        ((activeEdgeRows nodes edges).filter fun off =>
            match listGet? edges off with
            | some r => r.edgeId != row.edgeId
            | none => false).filter fun off =>
          match listGet? edges off with
          | some r => r.dstNodeId == nid
          | none => false :=
    hswap.symm
  rw [hprefEq]
  have hcomm :
      ((activeEdgeRows nodes edges).filter fun off =>
          match listGet? edges off with
          | some r => r.dstNodeId == nid
          | none => false).filter (fun off =>
            match listGet? edges off with
            | some r => r.edgeId != row.edgeId
            | none => false) =
        ((activeEdgeRows nodes edges).filter fun off =>
            match listGet? edges off with
            | some r => r.edgeId != row.edgeId
            | none => false).filter fun off =>
          match listGet? edges off with
          | some r => r.dstNodeId == nid
          | none => false := by
    rw [List.filter_filter, List.filter_filter]
    apply List.filter_congr
    intro off _
    cases listGet? edges off <;> simp [Bool.and_comm]
  rw [hcomm]
  by_cases hs : row.dstNodeId = nid
  · simp [hget, hs]
  · have hbeq : (row.dstNodeId == nid) = false := beq_false_of_ne hs
    simp [hget, hbeq]

theorem edgeFromRows_append_retired (nodes : List NodeRow) (edges : List EdgeRow)
    (row : EdgeRow) (nid : NodeId) (hkind : row.kind = kRetired) :
    edgeFromRows nodes (edges ++ [row]) nid =
      (edgeFromRows nodes edges nid).filter (fun off =>
          match listGet? edges off with
          | some r => r.edgeId != row.edgeId
          | none => false) := by
  have hrows := activeEdgeRows_append_retired nodes edges row hkind
  have hltF :
      ∀ off ∈ (activeEdgeRows nodes edges).filter (fun off =>
          match listGet? edges off with
          | some r => r.edgeId != row.edgeId
          | none => false),
        off < edges.length :=
    fun off h => activeEdgeRows_lt nodes edges off (List.mem_filter.mp h).1
  unfold edgeFromRows
  rw [hrows]
  have hpref := filter_src_append_lt edges row nid
    ((activeEdgeRows nodes edges).filter fun off =>
      match listGet? edges off with
      | some r => r.edgeId != row.edgeId
      | none => false) hltF
  rw [hpref]
  simp [edgeFromRows, List.filter_filter]
  apply List.filter_congr
  intro off _
  cases listGet? edges off <;> simp [Bool.and_comm]

theorem edgeToRows_append_retired (nodes : List NodeRow) (edges : List EdgeRow)
    (row : EdgeRow) (nid : NodeId) (hkind : row.kind = kRetired) :
    edgeToRows nodes (edges ++ [row]) nid =
      (edgeToRows nodes edges nid).filter (fun off =>
          match listGet? edges off with
          | some r => r.edgeId != row.edgeId
          | none => false) := by
  have hrows := activeEdgeRows_append_retired nodes edges row hkind
  have hltF :
      ∀ off ∈ (activeEdgeRows nodes edges).filter (fun off =>
          match listGet? edges off with
          | some r => r.edgeId != row.edgeId
          | none => false),
        off < edges.length :=
    fun off h => activeEdgeRows_lt nodes edges off (List.mem_filter.mp h).1
  unfold edgeToRows
  rw [hrows]
  have hpref := filter_dst_append_lt edges row nid
    ((activeEdgeRows nodes edges).filter fun off =>
      match listGet? edges off with
      | some r => r.edgeId != row.edgeId
      | none => false) hltF
  rw [hpref]
  simp [edgeToRows, List.filter_filter]
  apply List.filter_congr
  intro off _
  cases listGet? edges off <;> simp [Bool.and_comm]

theorem mem_of_listGet? {α : Type} (xs : List α) (i : Nat) (a : α)
    (h : listGet? xs i = some a) : a ∈ xs := by
  have hi : i < xs.length := (List.getElem?_eq_some_iff.mp h).1
  have : xs[i] = a := (List.getElem?_eq_some_iff.mp h).2
  simpa [this] using List.getElem_mem hi

theorem edgeSlotKey_append_lt (edges : List EdgeRow) (row : EdgeRow) (i : Nat)
    (h : i < edges.length) :
    edgeSlotKey (edges ++ [row]) i = edgeSlotKey edges i := by
  simp [edgeSlotKey, listGet?_append_lt edges row i h]

theorem liveRows_below_active_edges (slots : LiveSlots EdgeId) (nodes : List NodeRow)
    (edges : List EdgeRow)
    (hrep : RepresentsSlots slots (edgeSlotKey edges) (activeEdgeRows nodes edges)) :
    ∀ r ∈ slots.liveRows, r < edges.length := by
  intro r hr
  have : r ∈ activeEdgeRows nodes edges := by
    simpa [hrep.liveRows] using hr
  exact activeEdgeRows_lt nodes edges r this

theorem represents_edge_append (slots : LiveSlots EdgeId) (nodes : List NodeRow)
    (edges : List EdgeRow) (row : EdgeRow)
    (hrep : RepresentsSlots slots (edgeSlotKey edges) (activeEdgeRows nodes edges)) :
    RepresentsSlots slots (edgeSlotKey (edges ++ [row])) (activeEdgeRows nodes edges) := by
  have hkeyLive : ∀ i, i < slots.rows.length → slotLive slots i = true →
      edgeSlotKey (edges ++ [row]) ((listGet? slots.rows i).getD 0) =
        edgeSlotKey edges ((listGet? slots.rows i).getD 0) := by
    intro i hi hlive
    have hget : listGet? slots.rows i = some slots.rows[i] := List.getElem?_eq_getElem hi
    rcases hrep.wf.liveMapped i hi hlive with ⟨k, _, hk⟩
    have hkey : edgeSlotKey edges slots.rows[i] = some k := by
      simpa [hget] using hk
    have hlt : slots.rows[i] < edges.length := by
      cases hg : listGet? edges slots.rows[i] with
      | none =>
        simp [edgeSlotKey, hg] at hkey
      | some _ =>
        exact (List.getElem?_eq_some_iff.mp hg).1
    simpa [hget] using edgeSlotKey_append_lt edges row slots.rows[i] hlt
  refine ⟨?_, hrep.liveRows, ?_⟩
  · rcases hrep.wf with ⟨hlen, hkeys, hvals, hsound, hmapped⟩
    refine ⟨hlen, hkeys, hvals, ?_, ?_⟩
    · intro k i hlook
      have hs := hsound k i hlook
      refine ⟨hs.1, hs.2.1, ?_⟩
      have hkeq := hkeyLive i hs.1 hs.2.1
      simpa [hkeq] using hs.2.2
    · intro i hi hlive
      rcases hmapped i hi hlive with ⟨k, hlook, hk⟩
      refine ⟨k, hlook, ?_⟩
      have hkeq := hkeyLive i hi hlive
      simpa [hkeq] using hk
  · intro k
    have hold := hrep.lookup k
    have hfind :=
      findKeyOffset_congr (edgeSlotKey (edges ++ [row])) (edgeSlotKey edges)
        (activeEdgeRows nodes edges) k
        (fun r hr => edgeSlotKey_append_lt edges row r (activeEdgeRows_lt nodes edges r hr))
    simpa [hfind] using hold

def edgeIdPred (edges : List EdgeRow) (eid : EdgeId) (off : Nat) : Bool :=
  match listGet? edges off with
  | some r => r.edgeId != eid
  | none => false

theorem retain_eq_edgeIdPred (edges : List EdgeRow) (eid : EdgeId) (off : Nat)
    (h : ∃ row, listGet? edges off = some row) :
    retainEdgeId edges eid off = edgeIdPred edges eid off := by
  rcases h with ⟨row, hget⟩
  simp [retainEdgeId, edgeIdPred, hget]

theorem filter_retain_eq_pred (edges : List EdgeRow) (eid : EdgeId) (xs : List Nat)
    (h : ∀ off ∈ xs, ∃ row, listGet? edges off = some row) :
    xs.filter (retainEdgeId edges eid) = xs.filter (edgeIdPred edges eid) := by
  apply List.filter_congr
  intro off hoff
  exact retain_eq_edgeIdPred edges eid off (h off hoff)

theorem activeEdgeRows_get_row (nodes : List NodeRow) (edges : List EdgeRow) (off : Nat)
    (h : off ∈ activeEdgeRows nodes edges) :
    ∃ row, listGet? edges off = some row :=
  activeEdgeRows_get nodes edges off h

theorem endpoints_eq_of_same_edge (edges : List EdgeRow)
    (himm : ∀ e1 ∈ edges, ∀ e2 ∈ edges, e1.edgeId = e2.edgeId →
      e1.srcNodeId = e2.srcNodeId ∧ e1.dstNodeId = e2.dstNodeId)
    (off1 off2 : Nat) (r1 r2 : EdgeRow)
    (h1 : listGet? edges off1 = some r1) (h2 : listGet? edges off2 = some r2)
    (hid : r1.edgeId = r2.edgeId) :
    r1.srcNodeId = r2.srcNodeId ∧ r1.dstNodeId = r2.dstNodeId :=
  himm r1 (mem_of_listGet? edges off1 r1 h1) r2 (mem_of_listGet? edges off2 r2 h2) hid

theorem reachable_edge_endpoints (s : RecState) (h : Reachable (toCore s)) :
    ∀ e1 ∈ s.edges, ∀ e2 ∈ s.edges, e1.edgeId = e2.edgeId →
      e1.srcNodeId = e2.srcNodeId ∧ e1.dstNodeId = e2.dstNodeId := by
  intro e1 h1 e2 h2 hid
  have h1' : e1 ∈ (toCore s).edges := by
    simpa [toCore] using List.mem_reverse.mpr h1
  have h2' : e2 ∈ (toCore s).edges := by
    simpa [toCore] using List.mem_reverse.mpr h2
  exact reachable_edge_endpoints_immutable (toCore s) h e1 h1' e2 h2' hid

theorem dropActiveEdge_no_live (idx : GraphIndex) (nodes : List NodeRow) (edges : List EdgeRow)
    (eid : EdgeId)
    (hrep : RepresentsSlots idx.activeEdges (edgeSlotKey edges) (activeEdgeRows nodes edges))
    (hnone : idx.activeEdges.offset eid = none) :
    (activeEdgeRows nodes edges).filter (edgeIdPred edges eid) = activeEdgeRows nodes edges := by
  apply List.filter_eq_self.mpr
  intro off hoff
  have ⟨row, hget⟩ := activeEdgeRows_get nodes edges off hoff
  by_cases hid : row.edgeId = eid
  · have hkey : edgeSlotKey edges off = some eid := by
      simp [edgeSlotKey, hget, hid]
    have hfind := findKeyOffset_active_edge nodes edges off row hoff hget
    have : idx.activeEdges.offset eid = some off := by
      simpa [hrep.lookup, hid] using hfind
    simp [hnone] at this
  · have hne : (row.edgeId != eid) = true := by
      simp [hid]
    simp [edgeIdPred, hget, hne]

theorem dropActiveEdge_slots (idx : GraphIndex) (nodes : List NodeRow) (edges : List EdgeRow)
    (eid : EdgeId)
    (hrep : RepresentsSlots idx.activeEdges (edgeSlotKey edges) (activeEdgeRows nodes edges)) :
    RepresentsSlots (dropActiveEdge idx edges eid).activeEdges (edgeSlotKey edges)
      ((activeEdgeRows nodes edges).filter (edgeIdPred edges eid)) := by
  cases h : idx.activeEdges.offset eid with
  | none =>
    have hdrop := dropActiveEdge_absent idx edges eid h
    have hsame := dropActiveEdge_no_live idx nodes edges eid hrep h
    simpa [hdrop, hsame] using hrep
  | some off =>
    have hret := represents_retire_filter idx.activeEdges (edgeSlotKey edges)
      (activeEdgeRows nodes edges) eid hrep
    have hoffMem : off ∈ activeEdgeRows nodes edges := by
      have hfind : findKeyOffset (edgeSlotKey edges) (activeEdgeRows nodes edges) eid = some off := by
        simpa [hrep.lookup] using h
      exact (findKeyOffset_mem (edgeSlotKey edges) (activeEdgeRows nodes edges) eid off hfind).1
    have hlt : off < edges.length := activeEdgeRows_lt nodes edges off hoffMem
    have hrow : listGet? edges off = some edges[off] := List.getElem?_eq_getElem hlt
    have hdrop :
        (dropActiveEdge idx edges eid).activeEdges =
          (idx.activeEdges.tombstone eid).compact (edgeSlotKey edges) := by
      simp [dropActiveEdge, h, hrow]
    have hfilter :
        (activeEdgeRows nodes edges).filter (fun r => edgeSlotKey edges r != some eid) =
          (activeEdgeRows nodes edges).filter (edgeIdPred edges eid) := by
      apply List.filter_congr
      intro r hr
      have ⟨row, hget⟩ := activeEdgeRows_get nodes edges r hr
      have hopt : (some row.edgeId != some eid) = (row.edgeId != eid) := by
        cases h1 : row.edgeId == eid
        · have h2 : (some row.edgeId == some eid) = false := by
            simp [h1]
          simp [bne, h1, h2]
        · have heq : row.edgeId = eid := beq_iff_eq.mp h1
          simp [bne, heq]
      simpa [edgeSlotKey, edgeIdPred, hget] using hopt
    simpa [hdrop, hfilter] using hret

theorem dropActiveEdge_from_other (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (eid : EdgeId) (nid : NodeId) (dropped : Nat) (row : EdgeRow)
    (hfrom : ∀ n, (mapLookup idx.edgesFrom n).getD [] = edgeFromRows nodes edges n)
    (himm : ∀ e1 ∈ edges, ∀ e2 ∈ edges, e1.edgeId = e2.edgeId →
      e1.srcNodeId = e2.srcNodeId ∧ e1.dstNodeId = e2.dstNodeId)
    (hget : listGet? edges dropped = some row) (hid : row.edgeId = eid)
    (hnid : nid ≠ row.srcNodeId) :
    ((mapLookup idx.edgesFrom nid).getD []).filter (retainEdgeId edges eid) =
      (mapLookup idx.edgesFrom nid).getD [] := by
  apply List.filter_eq_self.mpr
  intro off hoff
  have hlist : off ∈ edgeFromRows nodes edges nid := by
    simpa [hfrom nid] using hoff
  have ⟨_, r, hg, hsrc⟩ := (edgeFromRows_mem nodes edges nid off).mp hlist
  by_cases he : r.edgeId = eid
  · have hends := endpoints_eq_of_same_edge edges himm off dropped r row hg hget (by simp [he, hid])
    exact (hnid (hsrc.symm.trans hends.1)).elim
  · simp [retainEdgeId, hg, he]

theorem dropActiveEdge_to_other (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (eid : EdgeId) (nid : NodeId) (dropped : Nat) (row : EdgeRow)
    (hto : ∀ n, (mapLookup idx.edgesTo n).getD [] = edgeToRows nodes edges n)
    (himm : ∀ e1 ∈ edges, ∀ e2 ∈ edges, e1.edgeId = e2.edgeId →
      e1.srcNodeId = e2.srcNodeId ∧ e1.dstNodeId = e2.dstNodeId)
    (hget : listGet? edges dropped = some row) (hid : row.edgeId = eid)
    (hnid : nid ≠ row.dstNodeId) :
    ((mapLookup idx.edgesTo nid).getD []).filter (retainEdgeId edges eid) =
      (mapLookup idx.edgesTo nid).getD [] := by
  apply List.filter_eq_self.mpr
  intro off hoff
  have hlist : off ∈ edgeToRows nodes edges nid := by
    simpa [hto nid] using hoff
  have ⟨_, r, hg, hdst⟩ := (edgeToRows_mem nodes edges nid off).mp hlist
  by_cases he : r.edgeId = eid
  · have hends := endpoints_eq_of_same_edge edges himm off dropped r row hg hget (by simp [he, hid])
    exact (hnid (hdst.symm.trans hends.2)).elim
  · simp [retainEdgeId, hg, he]

theorem dropActiveEdge_from (idx : GraphIndex) (nodes : List NodeRow) (edges : List EdgeRow)
    (eid : EdgeId) (nid : NodeId)
    (hrep : RepresentsSlots idx.activeEdges (edgeSlotKey edges) (activeEdgeRows nodes edges))
    (hfrom : ∀ n, (mapLookup idx.edgesFrom n).getD [] = edgeFromRows nodes edges n)
    (himm : ∀ e1 ∈ edges, ∀ e2 ∈ edges, e1.edgeId = e2.edgeId →
      e1.srcNodeId = e2.srcNodeId ∧ e1.dstNodeId = e2.dstNodeId) :
    (mapLookup (dropActiveEdge idx edges eid).edgesFrom nid).getD [] =
      ((mapLookup idx.edgesFrom nid).getD []).filter (retainEdgeId edges eid) := by
  cases h : idx.activeEdges.offset eid with
  | none =>
    have hdrop := dropActiveEdge_absent idx edges eid h
    rw [hdrop]
    symm
    apply List.filter_eq_self.mpr
    intro off hoff
    have hlist : off ∈ edgeFromRows nodes edges nid := by
      simpa [hfrom nid] using hoff
    have ⟨hact, row, hget, _⟩ := (edgeFromRows_mem nodes edges nid off).mp hlist
    by_cases hid : row.edgeId = eid
    · have hfind := findKeyOffset_active_edge nodes edges off row hact hget
      have : idx.activeEdges.offset eid = some off := by
        simpa [hrep.lookup, hid] using hfind
      simp [h] at this
    · simp [retainEdgeId, hget, hid]
  | some dropped =>
    have hoffMem : dropped ∈ activeEdgeRows nodes edges := by
      have hfind :
          findKeyOffset (edgeSlotKey edges) (activeEdgeRows nodes edges) eid = some dropped := by
        simpa [hrep.lookup] using h
      exact (findKeyOffset_mem (edgeSlotKey edges) (activeEdgeRows nodes edges) eid dropped hfind).1
    have hlt : dropped < edges.length := activeEdgeRows_lt nodes edges dropped hoffMem
    have hrow : listGet? edges dropped = some edges[dropped] := List.getElem?_eq_getElem hlt
    have hid : (edges[dropped]).edgeId = eid := by
      have := (findKeyOffset_mem (edgeSlotKey edges) (activeEdgeRows nodes edges) eid dropped
        (by simpa [hrep.lookup] using h)).2
      simpa [edgeSlotKey, hrow] using this
    by_cases hsrc : nid = (edges[dropped]).srcNodeId
    · cases hlook : mapLookup idx.edgesFrom nid with
      | none =>
        have hlookSrc : mapLookup idx.edgesFrom (edges[dropped]).srcNodeId = none := by
          simpa [hsrc] using hlook
        have hfromDrop : (dropActiveEdge idx edges eid).edgesFrom = idx.edgesFrom := by
          simp [dropActiveEdge, h, hrow, hlookSrc]
        have hempty : edgeFromRows nodes edges nid = [] := by
          simpa [hlook] using (hfrom nid).symm
        have hnone :
            ((mapLookup idx.edgesFrom nid).getD []).filter (retainEdgeId edges eid) = [] := by
          simp [hlook]
        simp [hfromDrop, hlook, hnone]
      | some xs =>
        have hlookSrc : mapLookup idx.edgesFrom (edges[dropped]).srcNodeId = some xs := by
          simpa [hsrc] using hlook
        have hfromDrop :
            mapLookup (dropActiveEdge idx edges eid).edgesFrom nid =
              some (xs.filter (retainEdgeId edges eid)) := by
          simp [dropActiveEdge, h, hrow, hlookSrc, hsrc, mapLookup_insert_eq]
        simp [hfromDrop, hlook]
    · have hother :=
        dropActiveEdge_from_other idx nodes edges eid nid dropped edges[dropped] hfrom himm hrow
          hid hsrc
      cases hlook : mapLookup idx.edgesFrom nid with
      | none =>
        have hsrcNe : (edges[dropped]).srcNodeId ≠ nid := fun heq => hsrc heq.symm
        have hfromDrop :
            mapLookup (dropActiveEdge idx edges eid).edgesFrom nid = none := by
          cases hsrcLook : mapLookup idx.edgesFrom (edges[dropped]).srcNodeId with
          | none =>
            simp [dropActiveEdge, h, hrow, hsrcLook, hlook]
          | some ys =>
            simp [dropActiveEdge, h, hrow, hsrcLook]
            rw [mapLookup_insert_ne _ _ _ _ (Ne.symm hsrcNe), hlook]
        simp [hfromDrop, hlook]
      | some xs =>
        have hsrcNe : (edges[dropped]).srcNodeId ≠ nid := fun heq => hsrc heq.symm
        have hfromDrop :
            mapLookup (dropActiveEdge idx edges eid).edgesFrom nid = some xs := by
          cases hsrcLook : mapLookup idx.edgesFrom (edges[dropped]).srcNodeId with
          | none =>
            simp [dropActiveEdge, h, hrow, hsrcLook, hlook]
          | some ys =>
            simp [dropActiveEdge, h, hrow, hsrcLook]
            rw [mapLookup_insert_ne _ _ _ _ (Ne.symm hsrcNe), hlook]
        have hkeep : xs.filter (retainEdgeId edges eid) = xs := by
          simpa [hlook] using hother
        simp [hfromDrop, hlook, hkeep]

theorem dropActiveEdge_to (idx : GraphIndex) (nodes : List NodeRow) (edges : List EdgeRow)
    (eid : EdgeId) (nid : NodeId)
    (hrep : RepresentsSlots idx.activeEdges (edgeSlotKey edges) (activeEdgeRows nodes edges))
    (hto : ∀ n, (mapLookup idx.edgesTo n).getD [] = edgeToRows nodes edges n)
    (himm : ∀ e1 ∈ edges, ∀ e2 ∈ edges, e1.edgeId = e2.edgeId →
      e1.srcNodeId = e2.srcNodeId ∧ e1.dstNodeId = e2.dstNodeId) :
    (mapLookup (dropActiveEdge idx edges eid).edgesTo nid).getD [] =
      ((mapLookup idx.edgesTo nid).getD []).filter (retainEdgeId edges eid) := by
  cases h : idx.activeEdges.offset eid with
  | none =>
    have hdrop := dropActiveEdge_absent idx edges eid h
    rw [hdrop]
    symm
    apply List.filter_eq_self.mpr
    intro off hoff
    have hlist : off ∈ edgeToRows nodes edges nid := by
      simpa [hto nid] using hoff
    have ⟨hact, row, hget, _⟩ := (edgeToRows_mem nodes edges nid off).mp hlist
    by_cases hid : row.edgeId = eid
    · have hfind := findKeyOffset_active_edge nodes edges off row hact hget
      have : idx.activeEdges.offset eid = some off := by
        simpa [hrep.lookup, hid] using hfind
      simp [h] at this
    · simp [retainEdgeId, hget, hid]
  | some dropped =>
    have hoffMem : dropped ∈ activeEdgeRows nodes edges := by
      have hfind :
          findKeyOffset (edgeSlotKey edges) (activeEdgeRows nodes edges) eid = some dropped := by
        simpa [hrep.lookup] using h
      exact (findKeyOffset_mem (edgeSlotKey edges) (activeEdgeRows nodes edges) eid dropped hfind).1
    have hlt : dropped < edges.length := activeEdgeRows_lt nodes edges dropped hoffMem
    have hrow : listGet? edges dropped = some edges[dropped] := List.getElem?_eq_getElem hlt
    have hid : (edges[dropped]).edgeId = eid := by
      have := (findKeyOffset_mem (edgeSlotKey edges) (activeEdgeRows nodes edges) eid dropped
        (by simpa [hrep.lookup] using h)).2
      simpa [edgeSlotKey, hrow] using this
    by_cases hdst : nid = (edges[dropped]).dstNodeId
    · cases hlook : mapLookup idx.edgesTo nid with
      | none =>
        have hlookDst : mapLookup idx.edgesTo (edges[dropped]).dstNodeId = none := by
          simpa [hdst] using hlook
        have htoDrop : (dropActiveEdge idx edges eid).edgesTo = idx.edgesTo := by
          simp [dropActiveEdge, h, hrow, hlookDst]
        have hnone :
            ((mapLookup idx.edgesTo nid).getD []).filter (retainEdgeId edges eid) = [] := by
          simp [hlook]
        simp [htoDrop, hlook, hnone]
      | some xs =>
        have hlookDst : mapLookup idx.edgesTo (edges[dropped]).dstNodeId = some xs := by
          simpa [hdst] using hlook
        have htoDrop :
            mapLookup (dropActiveEdge idx edges eid).edgesTo nid =
              some (xs.filter (retainEdgeId edges eid)) := by
          simp [dropActiveEdge, h, hrow, hlookDst, hdst, mapLookup_insert_eq]
        simp [htoDrop, hlook]
    · have hother :=
        dropActiveEdge_to_other idx nodes edges eid nid dropped edges[dropped] hto himm hrow
          hid hdst
      cases hlook : mapLookup idx.edgesTo nid with
      | none =>
        have hdstNe : (edges[dropped]).dstNodeId ≠ nid := fun heq => hdst heq.symm
        have htoDrop :
            mapLookup (dropActiveEdge idx edges eid).edgesTo nid = none := by
          cases hdstLook : mapLookup idx.edgesTo (edges[dropped]).dstNodeId with
          | none =>
            simp [dropActiveEdge, h, hrow, hdstLook, hlook]
          | some ys =>
            simp [dropActiveEdge, h, hrow, hdstLook]
            rw [mapLookup_insert_ne _ _ _ _ (Ne.symm hdstNe), hlook]
        simp [htoDrop, hlook]
      | some xs =>
        have hdstNe : (edges[dropped]).dstNodeId ≠ nid := fun heq => hdst heq.symm
        have htoDrop :
            mapLookup (dropActiveEdge idx edges eid).edgesTo nid = some xs := by
          cases hdstLook : mapLookup idx.edgesTo (edges[dropped]).dstNodeId with
          | none =>
            simp [dropActiveEdge, h, hrow, hdstLook, hlook]
          | some ys =>
            simp [dropActiveEdge, h, hrow, hdstLook]
            rw [mapLookup_insert_ne _ _ _ _ (Ne.symm hdstNe), hlook]
        have hkeep : xs.filter (retainEdgeId edges eid) = xs := by
          simpa [hlook] using hother
        simp [htoDrop, hlook, hkeep]

theorem bumpActiveEdge_slots (idx : GraphIndex) (edges : List EdgeRow) (i : Nat)
    (expected : List Nat) (row : EdgeRow)
    (hrep : RepresentsSlots idx.activeEdges (edgeSlotKey edges) expected)
    (hget : listGet? edges i = some row)
    (hfresh : idx.activeEdges.offset row.edgeId = none) :
    RepresentsSlots (bumpActiveEdge idx edges i).activeEdges (edgeSlotKey edges)
      (expected ++ [i]) := by
  have hkey : edgeSlotKey edges i = some row.edgeId := by
    simp [edgeSlotKey, hget]
  have hins := represents_insert idx.activeEdges (edgeSlotKey edges) expected row.edgeId i
    hrep hfresh hkey
  simpa [bumpActiveEdge, hget] using hins

theorem bumpActiveEdge_from (idx : GraphIndex) (edges : List EdgeRow) (i : Nat)
    (nid : NodeId) (row : EdgeRow) (hget : listGet? edges i = some row) :
    (mapLookup (bumpActiveEdge idx edges i).edgesFrom nid).getD [] =
      if row.srcNodeId == nid then
        (mapLookup idx.edgesFrom nid).getD [] ++ [i]
      else
        (mapLookup idx.edgesFrom nid).getD [] := by
  by_cases hs : row.srcNodeId = nid
  · have hpush := pushListMap_lookup_self idx.edgesFrom nid i
    simp [bumpActiveEdge, hget, hs, hpush]
  · have hne : nid ≠ row.srcNodeId := Ne.symm hs
    have hpush := pushListMap_lookup_ne idx.edgesFrom row.srcNodeId nid i hne
    have hbeq : (row.srcNodeId == nid) = false := beq_false_of_ne hs
    simp [bumpActiveEdge, hget, hpush, hbeq]

theorem bumpActiveEdge_to (idx : GraphIndex) (edges : List EdgeRow) (i : Nat)
    (nid : NodeId) (row : EdgeRow) (hget : listGet? edges i = some row) :
    (mapLookup (bumpActiveEdge idx edges i).edgesTo nid).getD [] =
      if row.dstNodeId == nid then
        (mapLookup idx.edgesTo nid).getD [] ++ [i]
      else
        (mapLookup idx.edgesTo nid).getD [] := by
  by_cases hs : row.dstNodeId = nid
  · have hpush := pushListMap_lookup_self idx.edgesTo nid i
    simp [bumpActiveEdge, hget, hs, hpush]
  · have hne : nid ≠ row.dstNodeId := Ne.symm hs
    have hpush := pushListMap_lookup_ne idx.edgesTo row.dstNodeId nid i hne
    have hbeq : (row.dstNodeId == nid) = false := beq_false_of_ne hs
    simp [bumpActiveEdge, hget, hpush, hbeq]

theorem expected_valid_get (edges : List EdgeRow) (expected : List Nat) (off : Nat)
    (hvalid : ∀ r ∈ expected, r < edges.length) (hoff : off ∈ expected) :
    ∃ row, listGet? edges off = some row := by
  have hlt := hvalid off hoff
  exact ⟨edges[off], List.getElem?_eq_getElem hlt⟩

theorem findKeyOffset_none_of_forall [BEq K] [LawfulBEq K] (keyOf : Nat → Option K)
    (xs : List Nat) (k : K) (h : ∀ r ∈ xs, keyOf r ≠ some k) :
    findKeyOffset keyOf xs k = none :=
  findKeyOffset_none_of_absent keyOf xs k h

theorem dropActiveEdge_slots_of (idx : GraphIndex) (edges : List EdgeRow) (eid : EdgeId)
    (expected : List Nat)
    (hrep : RepresentsSlots idx.activeEdges (edgeSlotKey edges) expected)
    (hvalid : ∀ r ∈ expected, r < edges.length) :
    RepresentsSlots (dropActiveEdge idx edges eid).activeEdges (edgeSlotKey edges)
      (expected.filter (edgeIdPred edges eid)) := by
  cases h : idx.activeEdges.offset eid with
  | none =>
    have hdrop := dropActiveEdge_absent idx edges eid h
    have hsame : expected.filter (edgeIdPred edges eid) = expected := by
      apply List.filter_eq_self.mpr
      intro off hoff
      have ⟨row, hget⟩ := expected_valid_get edges expected off hvalid hoff
      by_cases hid : row.edgeId = eid
      · have hkey : edgeSlotKey edges off = some eid := by
          simp [edgeSlotKey, hget, hid]
        have hoffEq :=
          represents_key_unique idx.activeEdges (edgeSlotKey edges) expected hrep off eid hoff hkey
        simp [h] at hoffEq
      · have hne : (row.edgeId != eid) = true := by
          simp [hid]
        simp [edgeIdPred, hget, hne]
    simpa [hdrop, hsame] using hrep
  | some off =>
    have hret := represents_retire_filter idx.activeEdges (edgeSlotKey edges) expected eid hrep
    have hoffMem : off ∈ expected := by
      have hfind : findKeyOffset (edgeSlotKey edges) expected eid = some off := by
        simpa [hrep.lookup] using h
      exact (findKeyOffset_mem (edgeSlotKey edges) expected eid off hfind).1
    have hlt : off < edges.length := hvalid off hoffMem
    have hrow : listGet? edges off = some edges[off] := List.getElem?_eq_getElem hlt
    have hdrop :
        (dropActiveEdge idx edges eid).activeEdges =
          (idx.activeEdges.tombstone eid).compact (edgeSlotKey edges) := by
      simp [dropActiveEdge, h, hrow]
    have hfilter :
        expected.filter (fun r => edgeSlotKey edges r != some eid) =
          expected.filter (edgeIdPred edges eid) := by
      apply List.filter_congr
      intro r hr
      have ⟨row, hget⟩ := expected_valid_get edges expected r hvalid hr
      have hopt : (some row.edgeId != some eid) = (row.edgeId != eid) := by
        cases h1 : row.edgeId == eid
        · have h2 : (some row.edgeId == some eid) = false := by
            simp [h1]
          simp [bne, h1, h2]
        · have heq : row.edgeId = eid := beq_iff_eq.mp h1
          simp [bne, heq]
      simpa [edgeSlotKey, edgeIdPred, hget] using hopt
    simpa [hdrop, hfilter] using hret

theorem expected_from_mem (edges : List EdgeRow) (expected : List Nat) (nid : NodeId) (off : Nat)
    (h : off ∈ expected.filter fun r =>
      match listGet? edges r with
      | some row => row.srcNodeId == nid
      | none => false) :
    off ∈ expected ∧ ∃ row, listGet? edges off = some row ∧ row.srcNodeId = nid := by
  have hf := List.mem_filter.mp h
  cases hg : listGet? edges off with
  | none =>
    simp [hg] at hf
  | some row =>
    simp [hg] at hf
    exact ⟨hf.1, row, by simp [listGet?], hf.2⟩

theorem expected_to_mem (edges : List EdgeRow) (expected : List Nat) (nid : NodeId) (off : Nat)
    (h : off ∈ expected.filter fun r =>
      match listGet? edges r with
      | some row => row.dstNodeId == nid
      | none => false) :
    off ∈ expected ∧ ∃ row, listGet? edges off = some row ∧ row.dstNodeId = nid := by
  have hf := List.mem_filter.mp h
  cases hg : listGet? edges off with
  | none =>
    simp [hg] at hf
  | some row =>
    simp [hg] at hf
    exact ⟨hf.1, row, by simp [listGet?], hf.2⟩

def expectedFrom (edges : List EdgeRow) (expected : List Nat) (nid : NodeId) : List Nat :=
  expected.filter fun off =>
    match listGet? edges off with
    | some row => row.srcNodeId == nid
    | none => false

def expectedTo (edges : List EdgeRow) (expected : List Nat) (nid : NodeId) : List Nat :=
  expected.filter fun off =>
    match listGet? edges off with
    | some row => row.dstNodeId == nid
    | none => false

theorem dropActiveEdge_from_of (idx : GraphIndex) (edges : List EdgeRow) (eid : EdgeId)
    (expected : List Nat) (nid : NodeId)
    (hrep : RepresentsSlots idx.activeEdges (edgeSlotKey edges) expected)
    (hvalid : ∀ r ∈ expected, r < edges.length)
    (hfrom : ∀ n, (mapLookup idx.edgesFrom n).getD [] = expectedFrom edges expected n)
    (himm : ∀ e1 ∈ edges, ∀ e2 ∈ edges, e1.edgeId = e2.edgeId →
      e1.srcNodeId = e2.srcNodeId ∧ e1.dstNodeId = e2.dstNodeId) :
    (mapLookup (dropActiveEdge idx edges eid).edgesFrom nid).getD [] =
      ((mapLookup idx.edgesFrom nid).getD []).filter (retainEdgeId edges eid) := by
  cases h : idx.activeEdges.offset eid with
  | none =>
    have hdrop := dropActiveEdge_absent idx edges eid h
    rw [hdrop]
    symm
    apply List.filter_eq_self.mpr
    intro off hoff
    have hlist : off ∈ expectedFrom edges expected nid := by
      simpa [hfrom nid] using hoff
    have ⟨hmem, row, hget, _⟩ := expected_from_mem edges expected nid off hlist
    by_cases hid : row.edgeId = eid
    · have hkey : edgeSlotKey edges off = some eid := by
        simp [edgeSlotKey, hget, hid]
      have := represents_key_unique idx.activeEdges (edgeSlotKey edges) expected hrep off eid hmem hkey
      simp [h] at this
    · simp [retainEdgeId, hget, hid]
  | some dropped =>
    have hoffMem : dropped ∈ expected := by
      have hfind : findKeyOffset (edgeSlotKey edges) expected eid = some dropped := by
        simpa [hrep.lookup] using h
      exact (findKeyOffset_mem (edgeSlotKey edges) expected eid dropped hfind).1
    have hlt : dropped < edges.length := hvalid dropped hoffMem
    have hrow : listGet? edges dropped = some edges[dropped] := List.getElem?_eq_getElem hlt
    have hid : (edges[dropped]).edgeId = eid := by
      have := (findKeyOffset_mem (edgeSlotKey edges) expected eid dropped
        (by simpa [hrep.lookup] using h)).2
      simpa [edgeSlotKey, hrow] using this
    by_cases hsrc : nid = (edges[dropped]).srcNodeId
    · cases hlook : mapLookup idx.edgesFrom nid with
      | none =>
        have hlookSrc : mapLookup idx.edgesFrom (edges[dropped]).srcNodeId = none := by
          simpa [hsrc] using hlook
        have hfromDrop : (dropActiveEdge idx edges eid).edgesFrom = idx.edgesFrom := by
          simp [dropActiveEdge, h, hrow, hlookSrc]
        have hnone :
            ((mapLookup idx.edgesFrom nid).getD []).filter (retainEdgeId edges eid) = [] := by
          simp [hlook]
        simp [hfromDrop, hlook, hnone]
      | some xs =>
        have hlookSrc : mapLookup idx.edgesFrom (edges[dropped]).srcNodeId = some xs := by
          simpa [hsrc] using hlook
        have hfromDrop :
            mapLookup (dropActiveEdge idx edges eid).edgesFrom nid =
              some (xs.filter (retainEdgeId edges eid)) := by
          simp [dropActiveEdge, h, hrow, hlookSrc, hsrc, mapLookup_insert_eq]
        simp [hfromDrop, hlook]
    · cases hlook : mapLookup idx.edgesFrom nid with
      | none =>
        have hsrcNe : (edges[dropped]).srcNodeId ≠ nid := fun heq => hsrc heq.symm
        have hfromDrop :
            mapLookup (dropActiveEdge idx edges eid).edgesFrom nid = none := by
          cases hsrcLook : mapLookup idx.edgesFrom (edges[dropped]).srcNodeId with
          | none =>
            simp [dropActiveEdge, h, hrow, hsrcLook, hlook]
          | some ys =>
            simp [dropActiveEdge, h, hrow, hsrcLook]
            rw [mapLookup_insert_ne _ _ _ _ (Ne.symm hsrcNe), hlook]
        simp [hfromDrop, hlook]
      | some xs =>
        have hsrcNe : (edges[dropped]).srcNodeId ≠ nid := fun heq => hsrc heq.symm
        have hfromDrop :
            mapLookup (dropActiveEdge idx edges eid).edgesFrom nid = some xs := by
          cases hsrcLook : mapLookup idx.edgesFrom (edges[dropped]).srcNodeId with
          | none =>
            simp [dropActiveEdge, h, hrow, hsrcLook, hlook]
          | some ys =>
            simp [dropActiveEdge, h, hrow, hsrcLook]
            rw [mapLookup_insert_ne _ _ _ _ (Ne.symm hsrcNe), hlook]
        have hkeep : xs.filter (retainEdgeId edges eid) = xs := by
          apply List.filter_eq_self.mpr
          intro off hoff
          have hlist : off ∈ expectedFrom edges expected nid := by
            have : off ∈ (mapLookup idx.edgesFrom nid).getD [] := by
              simpa [hlook] using hoff
            simpa [hfrom nid] using this
          have ⟨_, r, hg, hsrcR⟩ := expected_from_mem edges expected nid off hlist
          by_cases he : r.edgeId = eid
          · have hends :=
              endpoints_eq_of_same_edge edges himm off dropped r edges[dropped] hg hrow
                (by simp [he, hid])
            exact (hsrc (hsrcR.symm.trans hends.1)).elim
          · simp [retainEdgeId, hg, he]
        simp [hfromDrop, hlook, hkeep]

theorem dropActiveEdge_to_of (idx : GraphIndex) (edges : List EdgeRow) (eid : EdgeId)
    (expected : List Nat) (nid : NodeId)
    (hrep : RepresentsSlots idx.activeEdges (edgeSlotKey edges) expected)
    (hvalid : ∀ r ∈ expected, r < edges.length)
    (hto : ∀ n, (mapLookup idx.edgesTo n).getD [] = expectedTo edges expected n)
    (himm : ∀ e1 ∈ edges, ∀ e2 ∈ edges, e1.edgeId = e2.edgeId →
      e1.srcNodeId = e2.srcNodeId ∧ e1.dstNodeId = e2.dstNodeId) :
    (mapLookup (dropActiveEdge idx edges eid).edgesTo nid).getD [] =
      ((mapLookup idx.edgesTo nid).getD []).filter (retainEdgeId edges eid) := by
  cases h : idx.activeEdges.offset eid with
  | none =>
    have hdrop := dropActiveEdge_absent idx edges eid h
    rw [hdrop]
    symm
    apply List.filter_eq_self.mpr
    intro off hoff
    have hlist : off ∈ expectedTo edges expected nid := by
      simpa [hto nid] using hoff
    have ⟨hmem, row, hget, _⟩ := expected_to_mem edges expected nid off hlist
    by_cases hid : row.edgeId = eid
    · have hkey : edgeSlotKey edges off = some eid := by
        simp [edgeSlotKey, hget, hid]
      have := represents_key_unique idx.activeEdges (edgeSlotKey edges) expected hrep off eid hmem hkey
      simp [h] at this
    · simp [retainEdgeId, hget, hid]
  | some dropped =>
    have hoffMem : dropped ∈ expected := by
      have hfind : findKeyOffset (edgeSlotKey edges) expected eid = some dropped := by
        simpa [hrep.lookup] using h
      exact (findKeyOffset_mem (edgeSlotKey edges) expected eid dropped hfind).1
    have hlt : dropped < edges.length := hvalid dropped hoffMem
    have hrow : listGet? edges dropped = some edges[dropped] := List.getElem?_eq_getElem hlt
    have hid : (edges[dropped]).edgeId = eid := by
      have := (findKeyOffset_mem (edgeSlotKey edges) expected eid dropped
        (by simpa [hrep.lookup] using h)).2
      simpa [edgeSlotKey, hrow] using this
    by_cases hdst : nid = (edges[dropped]).dstNodeId
    · cases hlook : mapLookup idx.edgesTo nid with
      | none =>
        have hlookDst : mapLookup idx.edgesTo (edges[dropped]).dstNodeId = none := by
          simpa [hdst] using hlook
        have htoDrop : (dropActiveEdge idx edges eid).edgesTo = idx.edgesTo := by
          simp [dropActiveEdge, h, hrow, hlookDst]
        have hnone :
            ((mapLookup idx.edgesTo nid).getD []).filter (retainEdgeId edges eid) = [] := by
          simp [hlook]
        simp [htoDrop, hlook, hnone]
      | some xs =>
        have hlookDst : mapLookup idx.edgesTo (edges[dropped]).dstNodeId = some xs := by
          simpa [hdst] using hlook
        have htoDrop :
            mapLookup (dropActiveEdge idx edges eid).edgesTo nid =
              some (xs.filter (retainEdgeId edges eid)) := by
          simp [dropActiveEdge, h, hrow, hlookDst, hdst, mapLookup_insert_eq]
        simp [htoDrop, hlook]
    · cases hlook : mapLookup idx.edgesTo nid with
      | none =>
        have hdstNe : (edges[dropped]).dstNodeId ≠ nid := fun heq => hdst heq.symm
        have htoDrop :
            mapLookup (dropActiveEdge idx edges eid).edgesTo nid = none := by
          cases hdstLook : mapLookup idx.edgesTo (edges[dropped]).dstNodeId with
          | none =>
            simp [dropActiveEdge, h, hrow, hdstLook, hlook]
          | some ys =>
            simp [dropActiveEdge, h, hrow, hdstLook]
            rw [mapLookup_insert_ne _ _ _ _ (Ne.symm hdstNe), hlook]
        simp [htoDrop, hlook]
      | some xs =>
        have hdstNe : (edges[dropped]).dstNodeId ≠ nid := fun heq => hdst heq.symm
        have htoDrop :
            mapLookup (dropActiveEdge idx edges eid).edgesTo nid = some xs := by
          cases hdstLook : mapLookup idx.edgesTo (edges[dropped]).dstNodeId with
          | none =>
            simp [dropActiveEdge, h, hrow, hdstLook, hlook]
          | some ys =>
            simp [dropActiveEdge, h, hrow, hdstLook]
            rw [mapLookup_insert_ne _ _ _ _ (Ne.symm hdstNe), hlook]
        have hkeep : xs.filter (retainEdgeId edges eid) = xs := by
          apply List.filter_eq_self.mpr
          intro off hoff
          have hlist : off ∈ expectedTo edges expected nid := by
            have : off ∈ (mapLookup idx.edgesTo nid).getD [] := by
              simpa [hlook] using hoff
            simpa [hto nid] using this
          have ⟨_, r, hg, hdstR⟩ := expected_to_mem edges expected nid off hlist
          by_cases he : r.edgeId = eid
          · have hends :=
              endpoints_eq_of_same_edge edges himm off dropped r edges[dropped] hg hrow
                (by simp [he, hid])
            exact (hdst (hdstR.symm.trans hends.2)).elim
          · simp [retainEdgeId, hg, he]
        simp [htoDrop, hlook, hkeep]

def recordEdgeRow (ev : EventRow) (eid : EdgeId) (src dst : NodeId) (k : Kind) : EdgeRow :=
  { eventId := ev.eventId, edgeId := eid, srcNodeId := src, dstNodeId := dst, kind := k }

theorem applyChecked_recordEdge_eq (s : RecState) (ev : EventRow) (eid : EdgeId)
    (src dst : NodeId) (k : Kind) :
    applyChecked s ev (.recordEdge eid src dst k) =
      { s with
        events := s.events ++ [ev]
        edges := s.edges ++ [recordEdgeRow ev eid src dst k]
        index :=
          sealChanges
            { s with
              events := s.events ++ [ev]
              edges := s.edges ++ [recordEdgeRow ev eid src dst k]
              index :=
                noteEdge (noteEvent s.index ev)
                  (s.edges ++ [recordEdgeRow ev eid src dst k]) s.edges.length } } := by
  unfold applyChecked recordEdgeRow
  simp

theorem dropActiveEdge_stable (idx : GraphIndex) (edges : List EdgeRow) (eid : EdgeId) :
    (dropActiveEdge idx edges eid).kinds = idx.kinds ∧
      (dropActiveEdge idx edges eid).nodeExists = idx.nodeExists ∧
        (dropActiveEdge idx edges eid).retiredNodes = idx.retiredNodes ∧
          (dropActiveEdge idx edges eid).activeNodes = idx.activeNodes ∧
            (dropActiveEdge idx edges eid).edgeExists = idx.edgeExists ∧
              (dropActiveEdge idx edges eid).retiredEdges = idx.retiredEdges ∧
                (dropActiveEdge idx edges eid).claimExists = idx.claimExists ∧
                  (dropActiveEdge idx edges eid).retiredClaims = idx.retiredClaims ∧
                    (dropActiveEdge idx edges eid).claimLease = idx.claimLease ∧
                      (dropActiveEdge idx edges eid).claimHistory = idx.claimHistory ∧
                        (dropActiveEdge idx edges eid).liveLeases = idx.liveLeases ∧
                          (dropActiveEdge idx edges eid).leasesByNode = idx.leasesByNode ∧
                            (dropActiveEdge idx edges eid).changesAt = idx.changesAt := by
  unfold dropActiveEdge
  cases h : idx.activeEdges.offset eid with
  | none =>
    simp [h]
  | some off =>
    cases hrow : listGet? edges off with
    | none =>
      simp [h, hrow]
    | some row =>
      simp [h, hrow]

theorem bumpActiveEdge_stable (idx : GraphIndex) (edges : List EdgeRow) (i : Nat) :
    (bumpActiveEdge idx edges i).kinds = idx.kinds ∧
      (bumpActiveEdge idx edges i).nodeExists = idx.nodeExists ∧
        (bumpActiveEdge idx edges i).retiredNodes = idx.retiredNodes ∧
          (bumpActiveEdge idx edges i).activeNodes = idx.activeNodes ∧
            (bumpActiveEdge idx edges i).edgeExists = idx.edgeExists ∧
              (bumpActiveEdge idx edges i).retiredEdges = idx.retiredEdges ∧
                (bumpActiveEdge idx edges i).claimExists = idx.claimExists ∧
                  (bumpActiveEdge idx edges i).retiredClaims = idx.retiredClaims ∧
                    (bumpActiveEdge idx edges i).claimLease = idx.claimLease ∧
                      (bumpActiveEdge idx edges i).claimHistory = idx.claimHistory ∧
                        (bumpActiveEdge idx edges i).liveLeases = idx.liveLeases ∧
                          (bumpActiveEdge idx edges i).leasesByNode = idx.leasesByNode ∧
                            (bumpActiveEdge idx edges i).changesAt = idx.changesAt := by
  unfold bumpActiveEdge
  cases h : listGet? edges i with
  | none =>
    simp [h]
  | some row =>
    simp [h]

theorem nodeActiveIdx_eq (idx : GraphIndex) (s : RecState)
    (hsets : SetsRepresent idx (toCore s)) (nid : NodeId) :
    nodeActiveIdx idx nid = nodeActiveIn s.nodes nid := by
  have h1 := hsets.1 nid
  have h2 := hsets.2.1 nid
  simp [nodeActiveIdx, nodeActiveIn_toCore, GraphState.nodeActive, h1, h2]

theorem noteEdge_normal_eq (idx : GraphIndex) (edges : List EdgeRow) (i : Nat) (row : EdgeRow)
    (hget : listGet? edges i = some row)
    (hkind : (row.kind == kRetired) = false)
    (hret : listContains idx.retiredEdges row.edgeId = false)
    (hsrc : nodeActiveIdx idx row.srcNodeId = true)
    (hdst : nodeActiveIdx idx row.dstNodeId = true) :
    noteEdge idx edges i =
      bumpActiveEdge
        (dropActiveEdge
          { idx with
            edgeExists := setInsert idx.edgeExists row.edgeId
            edgeFirst :=
              if mapLookup idx.edgeFirst row.edgeId = none then
                mapInsert idx.edgeFirst row.edgeId i
              else idx.edgeFirst }
          edges row.edgeId)
        edges i := by
  have hsrc' :
      nodeActiveIdx
          { idx with
            edgeExists := setInsert idx.edgeExists row.edgeId
            edgeFirst :=
              if mapLookup idx.edgeFirst row.edgeId = none then
                mapInsert idx.edgeFirst row.edgeId i
              else idx.edgeFirst }
          row.srcNodeId = true := by
    simpa [nodeActiveIdx] using hsrc
  have hdst' :
      nodeActiveIdx
          { idx with
            edgeExists := setInsert idx.edgeExists row.edgeId
            edgeFirst :=
              if mapLookup idx.edgeFirst row.edgeId = none then
                mapInsert idx.edgeFirst row.edgeId i
              else idx.edgeFirst }
          row.dstNodeId = true := by
    simpa [nodeActiveIdx] using hdst
  have hret' :
      listContains
          ({ idx with
              edgeExists := setInsert idx.edgeExists row.edgeId
              edgeFirst :=
                if mapLookup idx.edgeFirst row.edgeId = none then
                  mapInsert idx.edgeFirst row.edgeId i
                else idx.edgeFirst }).retiredEdges
          row.edgeId = false := by
    simpa using hret
  have hk : row.kind ≠ kRetired := by
    intro heq
    simp [heq] at hkind
  have hact :
      (nodeActiveIdx
          { idx with
            edgeExists := setInsert idx.edgeExists row.edgeId
            edgeFirst :=
              if mapLookup idx.edgeFirst row.edgeId = none then
                mapInsert idx.edgeFirst row.edgeId i
              else idx.edgeFirst }
          row.srcNodeId &&
        nodeActiveIdx
          { idx with
            edgeExists := setInsert idx.edgeExists row.edgeId
            edgeFirst :=
              if mapLookup idx.edgeFirst row.edgeId = none then
                mapInsert idx.edgeFirst row.edgeId i
              else idx.edgeFirst }
          row.dstNodeId) = true := by
    simp [hsrc', hdst']
  unfold noteEdge
  simp [hget, hk, hret', hact]

theorem noteEdge_retire_eq (idx : GraphIndex) (edges : List EdgeRow) (i : Nat) (row : EdgeRow)
    (hget : listGet? edges i = some row) (hkind : row.kind = kRetired) :
    noteEdge idx edges i =
      dropActiveEdge
        { idx with
          edgeExists := setInsert idx.edgeExists row.edgeId
          edgeFirst :=
            if mapLookup idx.edgeFirst row.edgeId = none then
              mapInsert idx.edgeFirst row.edgeId i
            else idx.edgeFirst
          retiredEdges := setInsert idx.retiredEdges row.edgeId }
        edges row.edgeId := by
  have hk : (row.kind == kRetired) = true := by
    simp [hkind]
  unfold noteEdge
  simp [hget, hkind]

theorem changesAt_push_edge (g : GraphState) (row : EdgeRow) (eid : EventId)
    (hrow : row.eventId = g.lastEventId + 1)
    (hv : ∀ r ∈ g.vocab, r.eventId ≠ g.lastEventId + 1)
    (hn : ∀ r ∈ g.nodes, r.eventId ≠ g.lastEventId + 1)
    (he : ∀ r ∈ g.edges, r.eventId ≠ g.lastEventId + 1)
    (hc : ∀ r ∈ g.claims, r.eventId ≠ g.lastEventId + 1) :
    ({ g with edges := row :: g.edges }).changesAt eid =
      if eid = g.lastEventId + 1 then [Change.edge row] else g.changesAt eid := by
  unfold GraphState.changesAt
  by_cases hid : eid = g.lastEventId + 1
  · subst hid
    have hvf : g.vocab.filter (fun r => r.eventId == g.lastEventId + 1) = [] :=
      filter_event_none _ _ _ hv
    have hnf : g.nodes.filter (fun r => r.eventId == g.lastEventId + 1) = [] :=
      filter_event_none _ _ _ hn
    have hef := filter_event_cons_eq (fun r : EdgeRow => r.eventId) row g.edges
      (g.lastEventId + 1) hrow he
    have hcf : g.claims.filter (fun r => r.eventId == g.lastEventId + 1) = [] :=
      filter_event_none _ _ _ hc
    simp [hvf, hnf, hef, hcf]
  · have hne : row.eventId ≠ eid := by
      intro heq
      exact hid (heq.symm.trans hrow)
    have hef := filter_event_cons_ne (fun r : EdgeRow => r.eventId) row g.edges eid hne
    simp [hid, hef]

theorem expectedFrom_append (edges : List EdgeRow) (row : EdgeRow) (expected : List Nat)
    (nid : NodeId) (hvalid : ∀ r ∈ expected, r < edges.length) :
    expectedFrom (edges ++ [row]) expected nid = expectedFrom edges expected nid := by
  apply List.filter_congr
  intro off hoff
  simp [listGet?_append_lt edges row off (hvalid off hoff)]

theorem expectedTo_append (edges : List EdgeRow) (row : EdgeRow) (expected : List Nat)
    (nid : NodeId) (hvalid : ∀ r ∈ expected, r < edges.length) :
    expectedTo (edges ++ [row]) expected nid = expectedTo edges expected nid := by
  apply List.filter_congr
  intro off hoff
  simp [listGet?_append_lt edges row off (hvalid off hoff)]

theorem edgeFromRows_eq_expectedFrom (nodes : List NodeRow) (edges : List EdgeRow) (nid : NodeId) :
    edgeFromRows nodes edges nid = expectedFrom edges (activeEdgeRows nodes edges) nid :=
  rfl

theorem edgeToRows_eq_expectedTo (nodes : List NodeRow) (edges : List EdgeRow) (nid : NodeId) :
    edgeToRows nodes edges nid = expectedTo edges (activeEdgeRows nodes edges) nid :=
  rfl

theorem endpoints_append_of_guard (s : RecState) (hreach : Reachable (toCore s))
    (row : EdgeRow)
    (hends : (toCore s).edgeExists row.edgeId = false ∨
      (toCore s).edgeEndpoints row.edgeId = some (row.srcNodeId, row.dstNodeId)) :
    ∀ e1 ∈ s.edges ++ [row], ∀ e2 ∈ s.edges ++ [row], e1.edgeId = e2.edgeId →
      e1.srcNodeId = e2.srcNodeId ∧ e1.dstNodeId = e2.dstNodeId := by
  have himm := reachable_edge_endpoints s hreach
  intro e1 h1 e2 h2 hid
  have hold : ∀ e ∈ s.edges, e.edgeId = row.edgeId →
      e.srcNodeId = row.srcNodeId ∧ e.dstNodeId = row.dstNodeId := by
    intro e he hid'
    rcases hends with hex | hep
    · have : (toCore s).edgeExists row.edgeId = true := by
        have hmem : e ∈ (toCore s).edges := by
          simpa [toCore] using List.mem_reverse.mpr he
        simp [GraphState.edgeExists, List.any_eq_true]
        exact ⟨e, hmem, by simp [hid']⟩
      simp [hex] at this
    · cases hf : (toCore s).edges.find? (fun x => x.edgeId == row.edgeId) with
      | none =>
        simp [GraphState.edgeEndpoints, hf] at hep
      | some latest =>
        have hlatest : latest.srcNodeId = row.srcNodeId ∧ latest.dstNodeId = row.dstNodeId := by
          simp [GraphState.edgeEndpoints, hf] at hep
          exact hep
        have hlatMem : latest ∈ s.edges := by
          have : latest ∈ (toCore s).edges := (List.find?_eq_some_iff_append.mp hf).1 |> fun _ =>
            List.mem_of_find?_eq_some hf
          simpa [toCore] using List.mem_reverse.mp this
        have hidL : latest.edgeId = row.edgeId := by
          have := List.find?_some hf
          simpa using this
        have heL := himm e he latest hlatMem (by simp [hid', hidL])
        exact ⟨heL.1.trans hlatest.1, heL.2.trans hlatest.2⟩
  cases List.mem_append.mp h1 with
  | inl h1o =>
    cases List.mem_append.mp h2 with
    | inl h2o =>
      exact himm e1 h1o e2 h2o hid
    | inr h2n =>
      have he2 : e2 = row := List.mem_singleton.mp h2n
      rw [he2] at hid ⊢
      exact hold e1 h1o hid
  | inr h1n =>
    have he1 : e1 = row := List.mem_singleton.mp h1n
    rw [he1] at hid ⊢
    cases List.mem_append.mp h2 with
    | inl h2o =>
      have := hold e2 h2o hid.symm
      exact ⟨this.1.symm, this.2.symm⟩
    | inr h2n =>
      have he2 : e2 = row := List.mem_singleton.mp h2n
      rw [he2]
      exact ⟨rfl, rfl⟩

theorem filter_retain_active (nodes : List NodeRow) (edges : List EdgeRow) (eid : EdgeId) :
    (activeEdgeRows nodes edges).filter (retainEdgeId edges eid) =
      (activeEdgeRows nodes edges).filter (edgeIdPred edges eid) := by
  apply filter_retain_eq_pred
  intro off hoff
  exact activeEdgeRows_get nodes edges off hoff

theorem edgeExists_cons (g : GraphState) (row : EdgeRow) (eid : EdgeId) :
    ({ g with edges := row :: g.edges }).edgeExists eid =
      (row.edgeId == eid || g.edgeExists eid) := by
  simp [GraphState.edgeExists, List.any_cons]

theorem edgeRetired_cons (g : GraphState) (row : EdgeRow) (eid : EdgeId) :
    ({ g with edges := row :: g.edges }).edgeRetired eid =
      ((row.edgeId == eid && row.kind == kRetired) || g.edgeRetired eid) := by
  simp [GraphState.edgeRetired, List.any_cons]

theorem from_filter_retain_eq_pred (nodes : List NodeRow) (edges : List EdgeRow)
    (nid : NodeId) (eid : EdgeId) :
    (edgeFromRows nodes edges nid).filter (retainEdgeId edges eid) =
      (edgeFromRows nodes edges nid).filter (edgeIdPred edges eid) := by
  apply filter_retain_eq_pred
  intro off hoff
  have ⟨hact, _, _, _⟩ := (edgeFromRows_mem nodes edges nid off).mp hoff
  exact activeEdgeRows_get nodes edges off hact

theorem to_filter_retain_eq_pred (nodes : List NodeRow) (edges : List EdgeRow)
    (nid : NodeId) (eid : EdgeId) :
    (edgeToRows nodes edges nid).filter (retainEdgeId edges eid) =
      (edgeToRows nodes edges nid).filter (edgeIdPred edges eid) := by
  apply filter_retain_eq_pred
  intro off hoff
  have ⟨hact, _, _, _⟩ := (edgeToRows_mem nodes edges nid off).mp hoff
  exact activeEdgeRows_get nodes edges off hact

theorem findKeyOffset_pred_none (edges : List EdgeRow) (expected : List Nat) (eid : EdgeId)
    (hvalid : ∀ r ∈ expected, r < edges.length) :
    findKeyOffset (edgeSlotKey edges) (expected.filter (edgeIdPred edges eid)) eid = none := by
  apply findKeyOffset_none_of_absent
  intro r hr hkey
  have hmem : r ∈ expected := (List.mem_filter.mp hr).1
  have hpred : edgeIdPred edges eid r = true := (List.mem_filter.mp hr).2
  have ⟨row, hget⟩ := expected_valid_get edges expected r hvalid hmem
  have hid : row.edgeId = eid := by
    simpa [edgeSlotKey, hget] using hkey
  have hne : (row.edgeId != eid) = true := by
    simpa [edgeIdPred, hget] using hpred
  simp [hid] at hne

theorem dropActiveEdge_offset_none_of (idx : GraphIndex) (edges : List EdgeRow) (eid : EdgeId)
    (expected : List Nat)
    (hrep : RepresentsSlots idx.activeEdges (edgeSlotKey edges) expected)
    (hvalid : ∀ r ∈ expected, r < edges.length) :
    (dropActiveEdge idx edges eid).activeEdges.offset eid = none := by
  have hslots := dropActiveEdge_slots_of idx edges eid expected hrep hvalid
  have hfind := findKeyOffset_pred_none edges expected eid hvalid
  simpa [hslots.lookup] using hfind

theorem recordEdge_retire_preserves (s : RecState) (now : Timestamp) (eid : EdgeId)
    (src dst : NodeId) (eventId : EventId) (g' : GraphState)
    (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s)
    (hstep : step (toCore s) now (.recordEdge eid src dst kRetired) = .ok (eventId, g')) :
    IndexRepresents (applyChecked s (nextEventRec s now) (.recordEdge eid src dst kRetired)) ∧
      toCore (applyChecked s (nextEventRec s now) (.recordEdge eid src dst kRetired)) = g' := by
  let ev := nextEventRec s now
  let row := recordEdgeRow ev eid src dst kRetired
  let s' := applyChecked s ev (.recordEdge eid src dst kRetired)
  have hg := (recordEdge_retire_ok_iff (toCore s) g' now eid src dst eventId).mp hstep
  have hev : ev = nextEvent (toCore s) now := nextEventRec_eq s now
  have hrowCore :
      row =
        { eventId := (toCore s).lastEventId + 1, edgeId := eid, srcNodeId := src, dstNodeId := dst,
          kind := kRetired } := by
    simp [row, recordEdgeRow, ev, nextEventRec, lastEventId_toCore]
  have hcore : toCore s' = g' := by
    have hs' := applyChecked_recordEdge_eq s ev eid src dst kRetired
    simp [s', hs', hg.2.2.2.2.2.2.2, toCore, reverse_append_row, hev, row, recordEdgeRow, ev,
      nextEvent, hrowCore]
  let edges' := s.edges ++ [row]
  let idx0 := noteEvent s.index ev
  let idx1 : GraphIndex :=
    { idx0 with
      edgeExists := setInsert idx0.edgeExists row.edgeId
      edgeFirst :=
        if mapLookup idx0.edgeFirst row.edgeId = none then
          mapInsert idx0.edgeFirst row.edgeId s.edges.length
        else idx0.edgeFirst
      retiredEdges := setInsert idx0.retiredEdges row.edgeId }
  have hget : listGet? edges' s.edges.length = some row := listGet?_append_last s.edges row
  have hnote : noteEdge idx0 edges' s.edges.length = dropActiveEdge idx1 edges' row.edgeId := by
    have := noteEdge_retire_eq idx0 edges' s.edges.length row hget (by simp [row, recordEdgeRow])
    simpa [idx1] using this
  have hne := noteEvent_stable s.index ev
  have hvalid : ∀ r ∈ activeEdgeRows s.nodes s.edges, r < edges'.length := by
    intro r hr
    have := activeEdgeRows_lt s.nodes s.edges r hr
    simp [edges']
    omega
  have hslots0 :
      RepresentsSlots idx0.activeEdges (edgeSlotKey edges') (activeEdgeRows s.nodes s.edges) := by
    have hold := hrep.2.1.2
    have happ := represents_edge_append s.index.activeEdges s.nodes s.edges row hold
    simpa [idx0, hne.2.2.2.2.2.2.1, edges'] using happ
  have hslots1 :
      RepresentsSlots idx1.activeEdges (edgeSlotKey edges') (activeEdgeRows s.nodes s.edges) := by
    simpa [idx1] using hslots0
  have hfrom0 : ∀ nid, (mapLookup idx0.edgesFrom nid).getD [] =
      expectedFrom edges' (activeEdgeRows s.nodes s.edges) nid := by
    intro nid
    have hold := hrep.2.2.2.2.2.1 nid
    have happ := expectedFrom_append s.edges row (activeEdgeRows s.nodes s.edges) nid
      (fun r hr => activeEdgeRows_lt s.nodes s.edges r hr)
    have : expectedFrom edges' (activeEdgeRows s.nodes s.edges) nid =
        edgeFromRows s.nodes s.edges nid := by
      simpa [edges', edgeFromRows_eq_expectedFrom] using happ
    simpa [idx0, hne.2.2.2.2.2.2.2.1, this] using hold
  have hto0 : ∀ nid, (mapLookup idx0.edgesTo nid).getD [] =
      expectedTo edges' (activeEdgeRows s.nodes s.edges) nid := by
    intro nid
    have hold := hrep.2.2.2.2.2.2.1 nid
    have happ := expectedTo_append s.edges row (activeEdgeRows s.nodes s.edges) nid
      (fun r hr => activeEdgeRows_lt s.nodes s.edges r hr)
    have : expectedTo edges' (activeEdgeRows s.nodes s.edges) nid =
        edgeToRows s.nodes s.edges nid := by
      simpa [edges', edgeToRows_eq_expectedTo] using happ
    simpa [idx0, hne.2.2.2.2.2.2.2.2.1, this] using hold
  have hfrom1 : ∀ nid, (mapLookup idx1.edgesFrom nid).getD [] =
      expectedFrom edges' (activeEdgeRows s.nodes s.edges) nid := by
    intro nid
    simpa [idx1] using hfrom0 nid
  have hto1 : ∀ nid, (mapLookup idx1.edgesTo nid).getD [] =
      expectedTo edges' (activeEdgeRows s.nodes s.edges) nid := by
    intro nid
    simpa [idx1] using hto0 nid
  have hends : (toCore s).edgeExists row.edgeId = false ∨
      (toCore s).edgeEndpoints row.edgeId = some (row.srcNodeId, row.dstNodeId) := by
    right
    simpa [row, recordEdgeRow] using hg.2.2.2.2.2.1
  have himm := endpoints_append_of_guard s hreach row hends
  have hdropSlots :=
    dropActiveEdge_slots_of idx1 edges' row.edgeId (activeEdgeRows s.nodes s.edges) hslots1 hvalid
  have hrowsNew : activeEdgeRows s.nodes edges' =
      (activeEdgeRows s.nodes s.edges).filter (edgeIdPred s.edges row.edgeId) := by
    have := activeEdgeRows_append_retired s.nodes s.edges row (by simp [row, recordEdgeRow])
    have hcongr :
        (activeEdgeRows s.nodes s.edges).filter (fun off =>
            match listGet? s.edges off with
            | some r => r.edgeId != row.edgeId
            | none => false) =
          (activeEdgeRows s.nodes s.edges).filter (edgeIdPred s.edges row.edgeId) := by
      apply List.filter_congr
      intro off _
      rfl
    have hpred :
        (activeEdgeRows s.nodes s.edges).filter (edgeIdPred edges' row.edgeId) =
          (activeEdgeRows s.nodes s.edges).filter (edgeIdPred s.edges row.edgeId) := by
      apply List.filter_congr
      intro off hoff
      have hlt := activeEdgeRows_lt s.nodes s.edges off hoff
      simp [edgeIdPred, listGet?_append_lt s.edges row off hlt, edges']
    simpa [edges', hcongr, hpred] using this
  let sNote : RecState :=
    { s with
      events := s.events ++ [ev]
      edges := edges'
      index := noteEdge idx0 edges' s.edges.length }
  have hseal := sealChanges_stable sNote
  have hs' : s' = { sNote with index := sealChanges sNote } := by
    have := applyChecked_recordEdge_eq s ev eid src dst kRetired
    simp [s', sNote, edges', idx0, row, this]
  have hkinds : KindsRepresent s'.index (toCore s') := by
    have hto : (toCore s').vocab = (toCore s).vocab := by
      simp [hcore, hg.2.2.2.2.2.2.2]
    have hkd : s'.index.kinds = s.index.kinds := by
      have hd := dropActiveEdge_stable idx1 edges' row.edgeId
      rw [hs']
      simp [sealChanges_kinds_eq]
      change sNote.index.kinds = s.index.kinds
      simp [sNote, hnote]
      rw [hd.1]
      simp [idx1, idx0, noteEvent_kinds]
    intro k
    have hold := hrep.1 k
    have hex : (toCore s').kindExists k = (toCore s).kindExists k := by
      simp [GraphState.kindExists, hto]
    have hret : (toCore s').kindRetired k = (toCore s).kindRetired k := by
      simp [GraphState.kindRetired, hto]
    simp [hkd, hex, hret, hold]
  have hslots : SlotsRepresentIndex s'.index s' := by
    have hnodes : s'.nodes = s.nodes := by
      simp [hs', sNote]
    have hedges : s'.edges = edges' := by
      simp [hs', sNote]
    refine ⟨?_, ?_⟩
    · have hold := hrep.2.1.1
      have hd := dropActiveEdge_stable idx1 edges' row.edgeId
      have hact : s'.index.activeNodes = s.index.activeNodes := by
        rw [hs']
        simp [sealChanges_activeNodes]
        change sNote.index.activeNodes = s.index.activeNodes
        simp [sNote, hnote]
        rw [hd.2.2.2.1]
        simp [idx1, idx0, noteEvent_activeNodes]
      simpa [hnodes, hact] using hold
    · have hact : s'.index.activeEdges = (dropActiveEdge idx1 edges' row.edgeId).activeEdges := by
        rw [hs']
        simp [sealChanges_activeEdges, sNote, hnote]
      rw [hact, hedges, hnodes, hrowsNew]
      have hpred :
          (activeEdgeRows s.nodes s.edges).filter (edgeIdPred edges' row.edgeId) =
            (activeEdgeRows s.nodes s.edges).filter (edgeIdPred s.edges row.edgeId) := by
        apply List.filter_congr
        intro off hoff
        have hlt := activeEdgeRows_lt s.nodes s.edges off hoff
        simp [edgeIdPred, listGet?_append_lt s.edges row off hlt, edges']
      simpa [hpred] using hdropSlots
  have hsets : SetsRepresent s'.index (toCore s') := by
    have hnodes : (toCore s').nodes = (toCore s).nodes := by
      simp [hcore, hg.2.2.2.2.2.2.2]
    have hedgesC : (toCore s').edges = row :: (toCore s).edges := by
      simp [hcore, hg.2.2.2.2.2.2.2, hrowCore]
    have hclaimsC : (toCore s').claims = (toCore s).claims := by
      simp [hcore, hg.2.2.2.2.2.2.2]
    have hd := dropActiveEdge_stable idx1 edges' row.edgeId
    have hold := hrep.2.2.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro nid
      have hx : (toCore s').nodeExists nid = (toCore s).nodeExists nid := by
        simp [GraphState.nodeExists, hnodes]
      have hf : s'.index.nodeExists = s.index.nodeExists := by
        rw [hs']
        simp [sealChanges_nodeExists]
        change sNote.index.nodeExists = s.index.nodeExists
        simp [sNote, hnote]
        rw [hd.2.1]
        simp [idx1, idx0, noteEvent_nodeExists]
      rw [hf, hx]
      exact hold.1 nid
    · intro nid
      have hx : (toCore s').nodeRetired nid = (toCore s).nodeRetired nid := by
        simp [GraphState.nodeRetired, hnodes]
      have hf : s'.index.retiredNodes = s.index.retiredNodes := by
        rw [hs']
        simp [sealChanges_retiredNodes]
        change sNote.index.retiredNodes = s.index.retiredNodes
        simp [sNote, hnote]
        rw [hd.2.2.1]
        simp [idx1, idx0, noteEvent_retiredNodes]
      rw [hf, hx]
      exact hold.2.1 nid
    · intro e
      have hx : (toCore s').edgeExists e = (row.edgeId == e || (toCore s).edgeExists e) := by
        simp [GraphState.edgeExists, hedgesC, List.any_cons]
      have hf : s'.index.edgeExists = setInsert s.index.edgeExists row.edgeId := by
        rw [hs']
        simp [sealChanges_edgeExists]
        change sNote.index.edgeExists = setInsert s.index.edgeExists row.edgeId
        simp [sNote, hnote]
        rw [hd.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_edgeExists]
      have hset := setInsert_contains s.index.edgeExists row.edgeId e
      rw [hf, hx, hset, hold.2.2.1 e]
      exact Bool.or_comm _ _
    · intro e
      have hx : (toCore s').edgeRetired e =
          ((row.edgeId == e && row.kind == kRetired) || (toCore s).edgeRetired e) := by
        simp [GraphState.edgeRetired, hedgesC, List.any_cons]
      have hf : s'.index.retiredEdges = setInsert s.index.retiredEdges row.edgeId := by
        rw [hs']
        simp [sealChanges_retiredEdges]
        change sNote.index.retiredEdges = setInsert s.index.retiredEdges row.edgeId
        simp [sNote, hnote]
        rw [hd.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_retiredEdges]
      have hset := setInsert_contains s.index.retiredEdges row.edgeId e
      have hk : (row.kind == kRetired) = true := by
        simp [row, recordEdgeRow]
      rw [hf, hx, hset, hold.2.2.2.1 e, hk]
      simp [Bool.or_comm]
    · intro cid
      have hx : (toCore s').claimExists cid = (toCore s).claimExists cid := by
        simp [GraphState.claimExists, hclaimsC]
      have hf : s'.index.claimExists = s.index.claimExists := by
        rw [hs']
        simp [sealChanges_claimExists]
        change sNote.index.claimExists = s.index.claimExists
        simp [sNote, hnote]
        rw [hd.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_claimExists]
      rw [hf, hx]
      exact hold.2.2.2.2.1 cid
    · intro cid
      have hx : (toCore s').claimRetired cid = (toCore s).claimRetired cid := by
        simp [GraphState.claimRetired, hclaimsC]
      have hf : s'.index.retiredClaims = s.index.retiredClaims := by
        rw [hs']
        simp [sealChanges_retiredClaims]
        change sNote.index.retiredClaims = s.index.retiredClaims
        simp [sNote, hnote]
        rw [hd.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_retiredClaims]
      rw [hf, hx]
      exact hold.2.2.2.2.2 cid
  have hclaims : ClaimsRepresent s'.index s' := by
    have hd := dropActiveEdge_stable idx1 edges' row.edgeId
    have hnr : (toCore s').nodeRetired = (toCore s).nodeRetired := by
      funext nid
      simp [hcore, hg.2.2.2.2.2.2.2, GraphState.nodeRetired]
    have hcl : s'.claims = s.claims := by
      simp [hs', sNote]
    rcases hrep.2.2.2.2.1 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro cid
      have hf : s'.index.claimExists = s.index.claimExists := by
        rw [hs']
        simp [sealChanges_claimExists]
        change sNote.index.claimExists = s.index.claimExists
        simp [sNote, hnote]
        rw [hd.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_claimExists]
      have hx : (toCore s').claimExists cid = (toCore s).claimExists cid := by
        simp [hcore, hg.2.2.2.2.2.2.2, GraphState.claimExists]
      rw [hf, hx]
      exact h1 cid
    · intro cid
      have hf : s'.index.retiredClaims = s.index.retiredClaims := by
        rw [hs']
        simp [sealChanges_retiredClaims]
        change sNote.index.retiredClaims = s.index.retiredClaims
        simp [sNote, hnote]
        rw [hd.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_retiredClaims]
      have hx : (toCore s').claimRetired cid = (toCore s).claimRetired cid := by
        simp [hcore, hg.2.2.2.2.2.2.2, GraphState.claimRetired]
      rw [hf, hx]
      exact h2 cid
    · intro cid
      have hf : s'.index.claimLease = s.index.claimLease := by
        rw [hs']
        simp [sealChanges_claimLease]
        change sNote.index.claimLease = s.index.claimLease
        simp [sNote, hnote]
        rw [hd.2.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_claimLease]
      have hx : (toCore s').claimLease cid = (toCore s).claimLease cid := by
        simp [hcore, hg.2.2.2.2.2.2.2, GraphState.claimLease]
      have hrowEq : claimLeaseRow s'.claims s'.index cid = claimLeaseRow s.claims s.index cid := by
        simp [claimLeaseRow, hf, hcl]
      rw [hrowEq, hx]
      exact h3 cid
    · intro nid
      have hf : s'.index.claimHistory = s.index.claimHistory := by
        rw [hs']
        simp [sealChanges_claimHistory]
        change sNote.index.claimHistory = s.index.claimHistory
        simp [sNote, hnote]
        rw [hd.2.2.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_claimHistory]
      have hx : claimHistoryOffsets s'.claims nid = claimHistoryOffsets s.claims nid := by
        simp [hcl]
      rw [hf, hx]
      exact h4 nid
    · have hf : s'.index.liveLeases = s.index.liveLeases := by
        rw [hs']
        simp [sealChanges_liveLeases]
        change sNote.index.liveLeases = s.index.liveLeases
        simp [sNote, hnote]
        rw [hd.2.2.2.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_liveLeases]
      simpa [LeasesCanonical, hf, hcl, hnr] using h5
    · intro cid i hlook
      have hf : s'.index.claimLease = s.index.claimLease := by
        rw [hs']
        simp [sealChanges_claimLease]
        change sNote.index.claimLease = s.index.claimLease
        simp [sNote, hnote]
        rw [hd.2.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_claimLease]
      have : mapLookup s.index.claimLease cid = some i := by
        simpa [hf] using hlook
      simpa [hcl] using h6 cid i this
    · intro nid
      have hf : s'.index.leasesByNode = s.index.leasesByNode := by
        rw [hs']
        simp [sealChanges_leasesByNode]
        change sNote.index.leasesByNode = s.index.leasesByNode
        simp [sNote, hnote]
        rw [hd.2.2.2.2.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_leasesByNode]
      have hx : leaseNodeRows s'.claims (toCore s').nodeRetired nid =
          leaseNodeRows s.claims (toCore s).nodeRetired nid := by
        simp [hcl, hnr]
      rw [hf, hx]
      exact h7 nid
  have hfrom : EdgesFromRepresent s'.index s' := by
    intro nid
    have hdropF := dropActiveEdge_from_of idx1 edges' row.edgeId (activeEdgeRows s.nodes s.edges) nid
      hslots1 hvalid hfrom1 himm
    have hf : (mapLookup s'.index.edgesFrom nid).getD [] =
        ((mapLookup idx1.edgesFrom nid).getD []).filter (retainEdgeId edges' row.edgeId) := by
      rw [hs']
      simp [sealChanges_edgesFrom, sNote, hnote]
      simpa [idx1] using hdropF
    have hold : (mapLookup idx1.edgesFrom nid).getD [] = edgeFromRows s.nodes s.edges nid := by
      have := hfrom1 nid
      have happ := expectedFrom_append s.edges row (activeEdgeRows s.nodes s.edges) nid
        (fun r hr => activeEdgeRows_lt s.nodes s.edges r hr)
      simp [this, happ, edgeFromRows_eq_expectedFrom, edges']
    have hnew : edgeFromRows s'.nodes s'.edges nid =
        (edgeFromRows s.nodes s.edges nid).filter (edgeIdPred s.edges row.edgeId) := by
      have happ := edgeFromRows_append_retired s.nodes s.edges row nid (by simp [row, recordEdgeRow])
      have hcongr :
          (edgeFromRows s.nodes s.edges nid).filter (fun off =>
              match listGet? s.edges off with
              | some r => r.edgeId != row.edgeId
              | none => false) =
            (edgeFromRows s.nodes s.edges nid).filter (edgeIdPred s.edges row.edgeId) := by
        apply List.filter_congr
        intro off _
        rfl
      have hnodes : s'.nodes = s.nodes := by simp [hs', sNote]
      have hedges : s'.edges = edges' := by simp [hs', sNote]
      simpa [hnodes, hedges, edges', hcongr] using happ
    have hret :
        (edgeFromRows s.nodes s.edges nid).filter (retainEdgeId edges' row.edgeId) =
          (edgeFromRows s.nodes s.edges nid).filter (edgeIdPred s.edges row.edgeId) := by
      have h1 := from_filter_retain_eq_pred s.nodes s.edges nid row.edgeId
      have h2 :
          (edgeFromRows s.nodes s.edges nid).filter (retainEdgeId edges' row.edgeId) =
            (edgeFromRows s.nodes s.edges nid).filter (retainEdgeId s.edges row.edgeId) := by
        apply List.filter_congr
        intro off hoff
        have ⟨hact, _, _, _⟩ := (edgeFromRows_mem s.nodes s.edges nid off).mp hoff
        have hlt := activeEdgeRows_lt s.nodes s.edges off hact
        simp [retainEdgeId, listGet?_append_lt s.edges row off hlt, edges']
      rw [h2, h1]
    rw [hf, hold, hnew, hret]
  have hto : EdgesToRepresent s'.index s' := by
    intro nid
    have hdropT := dropActiveEdge_to_of idx1 edges' row.edgeId (activeEdgeRows s.nodes s.edges) nid
      hslots1 hvalid hto1 himm
    have hf : (mapLookup s'.index.edgesTo nid).getD [] =
        ((mapLookup idx1.edgesTo nid).getD []).filter (retainEdgeId edges' row.edgeId) := by
      rw [hs']
      simp [sealChanges_edgesTo, sNote, hnote]
      simpa [idx1] using hdropT
    have hold : (mapLookup idx1.edgesTo nid).getD [] = edgeToRows s.nodes s.edges nid := by
      have := hto1 nid
      have happ := expectedTo_append s.edges row (activeEdgeRows s.nodes s.edges) nid
        (fun r hr => activeEdgeRows_lt s.nodes s.edges r hr)
      simp [this, happ, edgeToRows_eq_expectedTo, edges']
    have hnew : edgeToRows s'.nodes s'.edges nid =
        (edgeToRows s.nodes s.edges nid).filter (edgeIdPred s.edges row.edgeId) := by
      have happ := edgeToRows_append_retired s.nodes s.edges row nid (by simp [row, recordEdgeRow])
      have hcongr :
          (edgeToRows s.nodes s.edges nid).filter (fun off =>
              match listGet? s.edges off with
              | some r => r.edgeId != row.edgeId
              | none => false) =
            (edgeToRows s.nodes s.edges nid).filter (edgeIdPred s.edges row.edgeId) := by
        apply List.filter_congr
        intro off _
        rfl
      have hnodes : s'.nodes = s.nodes := by simp [hs', sNote]
      have hedges : s'.edges = edges' := by simp [hs', sNote]
      simpa [hnodes, hedges, edges', hcongr] using happ
    have hret :
        (edgeToRows s.nodes s.edges nid).filter (retainEdgeId edges' row.edgeId) =
          (edgeToRows s.nodes s.edges nid).filter (edgeIdPred s.edges row.edgeId) := by
      have h1 := to_filter_retain_eq_pred s.nodes s.edges nid row.edgeId
      have h2 :
          (edgeToRows s.nodes s.edges nid).filter (retainEdgeId edges' row.edgeId) =
            (edgeToRows s.nodes s.edges nid).filter (retainEdgeId s.edges row.edgeId) := by
        apply List.filter_congr
        intro off hoff
        have ⟨hact, _, _, _⟩ := (edgeToRows_mem s.nodes s.edges nid off).mp hoff
        have hlt := activeEdgeRows_lt s.nodes s.edges off hact
        simp [retainEdgeId, listGet?_append_lt s.edges row off hlt, edges']
      rw [h2, h1]
    rw [hf, hold, hnew, hret]
  have hchanges : ChangesRepresent s'.index (toCore s') := by
    intro eid'
    have hlast : sNote.events.getLast? = some ev := by
      simp [sNote, List.getLast?_concat]
    have hidEv : ev.eventId = (toCore s).lastEventId + 1 := by
      simp [ev, nextEventRec, lastEventId_toCore]
    have holdE : ∀ r ∈ s.edges, r.eventId ≠ ev.eventId := by
      intro r hr
      rw [hidEv]
      exact old_rows_event_ne (fun r : EdgeRow => r.eventId) s.edges (toCore s).lastEventId
        (reachable_edge_event_le s hreach) r hr
    have hnewE : ∀ r ∈ [row], r.eventId = ev.eventId := by
      intro r hr
      simp at hr
      simp [hr, row, recordEdgeRow]
    by_cases hid : eid' = ev.eventId
    · have hsealEq :=
        sealChanges_eq_core sNote ev hlast s.vocab [] s.nodes [] s.edges [row] s.claims []
          (by simp [sNote]) (by simp [sNote]) (by simp [sNote, edges']) (by simp [sNote])
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : VocabRow => r.eventId) s.vocab (toCore s).lastEventId
              (reachable_vocab_event_le s hreach) r hr)
          (by intro r hr; cases hr)
          (by intro r hr; cases hr)
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : NodeRow => r.eventId) s.nodes (toCore s).lastEventId
              (reachable_node_event_le s hreach) r hr)
          (by intro r hr; cases hr)
          holdE hnewE
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : ClaimRow => r.eventId) s.claims (toCore s).lastEventId
              (reachable_claim_event_le s hreach) r hr)
          (by intro r hr; cases hr)
      have hsidx : s'.index = sealChanges sNote := by
        simp [hs']
      rw [hsidx, hid]
      have hch : (toCore s').changesAt ev.eventId = (toCore sNote).changesAt ev.eventId := by
        simp [hs', toCore]
      rw [hch]
      simp [hsealEq]
    · have hnoteCh : (noteEdge idx0 edges' s.edges.length).changesAt = idx0.changesAt := by
        have hd := dropActiveEdge_stable idx1 edges' row.edgeId
        simp [hnote, hd.2.2.2.2.2.2.2.2.2.2.2.2, idx1]
      have holdLook : mapLookup s'.index.changesAt eid' = mapLookup s.index.changesAt eid' := by
        have h3 : mapLookup (sealChanges sNote).changesAt eid' = mapLookup sNote.index.changesAt eid' :=
          sealChanges_changes_other sNote ev eid' hlast hid
        have h1 := noteEvent_changes_other s.index ev eid' hid
        simp [hs', sNote, h3, hnoteCh, idx0, h1]
      have holdRep := hrep.2.2.1 eid'
      have hbound := old_core_event_ne s hreach
      have hrowId : row.eventId = (toCore s).lastEventId + 1 := by
        simp [row, recordEdgeRow, hidEv]
      have hframe :=
        changesAt_push_edge (toCore s) row eid' hrowId hbound.1 hbound.2.1 hbound.2.2.1 hbound.2.2.2
      have hneId : eid' ≠ (toCore s).lastEventId + 1 := by
        intro heq
        exact hid (by simp [hidEv, heq])
      have hcoreCh : (toCore s').changesAt eid' = (toCore s).changesAt eid' := by
        have hf := hframe
        simp [hneId] at hf
        have : toCore s' =
            { toCore s with events := ev :: (toCore s).events, edges := row :: (toCore s).edges } := by
          have hs'' := applyChecked_recordEdge_eq s ev eid src dst kRetired
          simp [s', hs'', toCore, reverse_append_row, row]
        have hch :
            ({ toCore s with events := ev :: (toCore s).events, edges := row :: (toCore s).edges }).changesAt
                eid' =
              ({ toCore s with edges := row :: (toCore s).edges }).changesAt eid' := by
          simp [GraphState.changesAt]
        simp [this, hch, hf]
      simp [holdLook, holdRep, hcoreCh]
  have hby : ActiveNodesByIdRepresent s'.index s' := by
    refine activeNodesById_frame s s' ?_ ?_ hrep.2.2.2.2.2.2.2
    · have hs' := applyChecked_recordEdge_eq s ev eid src dst kRetired
      simp [s', hs']
    · have hs' := applyChecked_recordEdge_eq s ev eid src dst kRetired
      simp [s', hs', sealChanges_activeNodesById, noteEdge_activeNodesById, noteEvent_activeNodesById]
  exact ⟨⟨hkinds, hslots, hchanges, hsets, hclaims, hfrom, hto, hby⟩, hcore⟩

theorem recordEdge_normal_preserves (s : RecState) (now : Timestamp) (eid : EdgeId)
    (src dst : NodeId) (k : Kind) (eventId : EventId) (g' : GraphState)
    (hk : k ≠ kRetired)
    (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s)
    (hstep : step (toCore s) now (.recordEdge eid src dst k) = .ok (eventId, g')) :
    IndexRepresents (applyChecked s (nextEventRec s now) (.recordEdge eid src dst k)) ∧
      toCore (applyChecked s (nextEventRec s now) (.recordEdge eid src dst k)) = g' := by
  let ev := nextEventRec s now
  let row := recordEdgeRow ev eid src dst k
  let s' := applyChecked s ev (.recordEdge eid src dst k)
  have hg := (recordEdge_unretired_ok_iff (toCore s) g' now eid src dst k eventId hk).mp hstep
  have hev : ev = nextEvent (toCore s) now := nextEventRec_eq s now
  have hrowCore :
      row =
        { eventId := (toCore s).lastEventId + 1, edgeId := eid, srcNodeId := src, dstNodeId := dst,
          kind := k } := by
    simp [row, recordEdgeRow, ev, nextEventRec, lastEventId_toCore]
  have hcore : toCore s' = g' := by
    have hs' := applyChecked_recordEdge_eq s ev eid src dst k
    simp [s', hs', hg.2.2.2.2.2.2.2, toCore, reverse_append_row, hev, row, recordEdgeRow, ev,
      nextEvent, hrowCore]
  let edges' := s.edges ++ [row]
  let idx0 := noteEvent s.index ev
  let idx1 : GraphIndex :=
    { idx0 with
      edgeExists := setInsert idx0.edgeExists row.edgeId
      edgeFirst :=
        if mapLookup idx0.edgeFirst row.edgeId = none then
          mapInsert idx0.edgeFirst row.edgeId s.edges.length
        else idx0.edgeFirst }
  have hget : listGet? edges' s.edges.length = some row := listGet?_append_last s.edges row
  have hne := noteEvent_stable s.index ev
  have hsets0 : SetsRepresent idx0 (toCore s) := by
    rcases hrep.2.2.2.1 with ⟨a, b, c, d, e, f⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro nid; simpa [idx0, noteEvent_nodeExists] using a nid
    · intro nid; simpa [idx0, noteEvent_retiredNodes] using b nid
    · intro e; simpa [idx0, noteEvent_edgeExists] using c e
    · intro e; simpa [idx0, noteEvent_retiredEdges] using d e
    · intro cid; simpa [idx0, noteEvent_claimExists] using e cid
    · intro cid; simpa [idx0, noteEvent_retiredClaims] using f cid
  have hkindB : (row.kind == kRetired) = false := by
    simp [row, recordEdgeRow, hk]
  have hretB : listContains idx0.retiredEdges row.edgeId = false := by
    have := hsets0.2.2.2.1 row.edgeId
    have hretC : (toCore s).edgeRetired row.edgeId = false := by
      simpa [row, recordEdgeRow] using hg.2.2.1
    simpa [this] using hretC
  have hsrcB : nodeActiveIdx idx0 row.srcNodeId = true := by
    have := nodeActiveIdx_eq idx0 s hsets0 row.srcNodeId
    have hna : nodeActiveIn s.nodes row.srcNodeId = true := by
      have := nodeActiveIn_toCore s row.srcNodeId
      have hsrcC : (toCore s).nodeActive row.srcNodeId = true := by
        simpa [row, recordEdgeRow] using hg.2.2.2.1
      simpa [this] using hsrcC
    simpa [this] using hna
  have hdstB : nodeActiveIdx idx0 row.dstNodeId = true := by
    have := nodeActiveIdx_eq idx0 s hsets0 row.dstNodeId
    have hna : nodeActiveIn s.nodes row.dstNodeId = true := by
      have := nodeActiveIn_toCore s row.dstNodeId
      have hdstC : (toCore s).nodeActive row.dstNodeId = true := by
        simpa [row, recordEdgeRow] using hg.2.2.2.2.1
      simpa [this] using hdstC
    simpa [this] using hna
  have hret1 : listContains idx1.retiredEdges row.edgeId = false := by
    simpa [idx1] using hretB
  have hsrc1 : nodeActiveIdx idx1 row.srcNodeId = true := by
    simpa [nodeActiveIdx, idx1] using hsrcB
  have hdst1 : nodeActiveIdx idx1 row.dstNodeId = true := by
    simpa [nodeActiveIdx, idx1] using hdstB
  have hnote :
      noteEdge idx0 edges' s.edges.length =
        bumpActiveEdge (dropActiveEdge idx1 edges' row.edgeId) edges' s.edges.length := by
    have := noteEdge_normal_eq idx0 edges' s.edges.length row hget hkindB hretB hsrcB hdstB
    simpa [idx1] using this
  have hvalid : ∀ r ∈ activeEdgeRows s.nodes s.edges, r < edges'.length := by
    intro r hr
    have := activeEdgeRows_lt s.nodes s.edges r hr
    simp [edges']
    omega
  have hslots0 :
      RepresentsSlots idx0.activeEdges (edgeSlotKey edges') (activeEdgeRows s.nodes s.edges) := by
    have hold := hrep.2.1.2
    have happ := represents_edge_append s.index.activeEdges s.nodes s.edges row hold
    simpa [idx0, hne.2.2.2.2.2.2.1, edges'] using happ
  have hslots1 :
      RepresentsSlots idx1.activeEdges (edgeSlotKey edges') (activeEdgeRows s.nodes s.edges) := by
    simpa [idx1] using hslots0
  have hfrom0 : ∀ nid, (mapLookup idx0.edgesFrom nid).getD [] =
      expectedFrom edges' (activeEdgeRows s.nodes s.edges) nid := by
    intro nid
    have hold := hrep.2.2.2.2.2.1 nid
    have happ := expectedFrom_append s.edges row (activeEdgeRows s.nodes s.edges) nid
      (fun r hr => activeEdgeRows_lt s.nodes s.edges r hr)
    have : expectedFrom edges' (activeEdgeRows s.nodes s.edges) nid =
        edgeFromRows s.nodes s.edges nid := by
      simpa [edges', edgeFromRows_eq_expectedFrom] using happ
    simpa [idx0, hne.2.2.2.2.2.2.2.1, this] using hold
  have hto0 : ∀ nid, (mapLookup idx0.edgesTo nid).getD [] =
      expectedTo edges' (activeEdgeRows s.nodes s.edges) nid := by
    intro nid
    have hold := hrep.2.2.2.2.2.2.1 nid
    have happ := expectedTo_append s.edges row (activeEdgeRows s.nodes s.edges) nid
      (fun r hr => activeEdgeRows_lt s.nodes s.edges r hr)
    have : expectedTo edges' (activeEdgeRows s.nodes s.edges) nid =
        edgeToRows s.nodes s.edges nid := by
      simpa [edges', edgeToRows_eq_expectedTo] using happ
    simpa [idx0, hne.2.2.2.2.2.2.2.2.1, this] using hold
  have hfrom1 : ∀ nid, (mapLookup idx1.edgesFrom nid).getD [] =
      expectedFrom edges' (activeEdgeRows s.nodes s.edges) nid := by
    intro nid
    simpa [idx1] using hfrom0 nid
  have hto1 : ∀ nid, (mapLookup idx1.edgesTo nid).getD [] =
      expectedTo edges' (activeEdgeRows s.nodes s.edges) nid := by
    intro nid
    simpa [idx1] using hto0 nid
  have hends : (toCore s).edgeExists row.edgeId = false ∨
      (toCore s).edgeEndpoints row.edgeId = some (row.srcNodeId, row.dstNodeId) := by
    simpa [row, recordEdgeRow] using hg.2.2.2.2.2.1
  have himm := endpoints_append_of_guard s hreach row hends
  have hdropSlots :=
    dropActiveEdge_slots_of idx1 edges' row.edgeId (activeEdgeRows s.nodes s.edges) hslots1 hvalid
  have hfresh :=
    dropActiveEdge_offset_none_of idx1 edges' row.edgeId (activeEdgeRows s.nodes s.edges) hslots1
      hvalid
  have hvalidDrop :
      ∀ r ∈ (activeEdgeRows s.nodes s.edges).filter (edgeIdPred edges' row.edgeId),
        r < edges'.length :=
    fun r hr => hvalid r (List.mem_filter.mp hr).1
  have hbumpSlots :=
    bumpActiveEdge_slots (dropActiveEdge idx1 edges' row.edgeId) edges' s.edges.length
      ((activeEdgeRows s.nodes s.edges).filter (edgeIdPred edges' row.edgeId)) row hdropSlots hget
      hfresh
  have hrowsNew : activeEdgeRows s.nodes edges' =
      (activeEdgeRows s.nodes s.edges).filter (edgeIdPred s.edges row.edgeId) ++
        [s.edges.length] := by
    have hretIn : edgeRetiredIn s.edges row.edgeId = false := by
      have : row.edgeId = eid := by simp [row, recordEdgeRow]
      simpa [edgeRetiredIn_toCore, this] using hg.2.2.1
    have hsrcIn : nodeActiveIn s.nodes row.srcNodeId = true := by
      have hcoreA := nodeActiveIn_toCore s row.srcNodeId
      have hsrcC : (toCore s).nodeActive row.srcNodeId = true := by
        simpa [row, recordEdgeRow] using hg.2.2.2.1
      simpa [hcoreA] using hsrcC
    have hdstIn : nodeActiveIn s.nodes row.dstNodeId = true := by
      have hcoreA := nodeActiveIn_toCore s row.dstNodeId
      have hdstC : (toCore s).nodeActive row.dstNodeId = true := by
        simpa [row, recordEdgeRow] using hg.2.2.2.2.1
      simpa [hcoreA] using hdstC
    have := activeEdgeRows_append_normal s.nodes s.edges row hkindB hretIn hsrcIn hdstIn
    have hcongr :
        (activeEdgeRows s.nodes s.edges).filter (fun off =>
            match listGet? s.edges off with
            | some r => r.edgeId != row.edgeId
            | none => false) =
          (activeEdgeRows s.nodes s.edges).filter (edgeIdPred s.edges row.edgeId) := by
      apply List.filter_congr
      intro off _
      rfl
    simpa [edges', hcongr] using this
  have hpredEq :
      (activeEdgeRows s.nodes s.edges).filter (edgeIdPred edges' row.edgeId) =
        (activeEdgeRows s.nodes s.edges).filter (edgeIdPred s.edges row.edgeId) := by
    apply List.filter_congr
    intro off hoff
    have hlt := activeEdgeRows_lt s.nodes s.edges off hoff
    simp [edgeIdPred, listGet?_append_lt s.edges row off hlt, edges']
  let sNote : RecState :=
    { s with
      events := s.events ++ [ev]
      edges := edges'
      index := noteEdge idx0 edges' s.edges.length }
  have hs' : s' = { sNote with index := sealChanges sNote } := by
    have := applyChecked_recordEdge_eq s ev eid src dst k
    simp [s', sNote, edges', idx0, row, this]
  have hd := dropActiveEdge_stable idx1 edges' row.edgeId
  have hb := bumpActiveEdge_stable (dropActiveEdge idx1 edges' row.edgeId) edges' s.edges.length
  have hkinds : KindsRepresent s'.index (toCore s') := by
    have hto : (toCore s').vocab = (toCore s).vocab := by
      simp [hcore, hg.2.2.2.2.2.2.2]
    have hkd : s'.index.kinds = s.index.kinds := by
      rw [hs']
      simp [sealChanges_kinds_eq]
      change sNote.index.kinds = s.index.kinds
      simp [sNote, hnote]
      rw [hb.1, hd.1]
      simp [idx1, idx0, noteEvent_kinds]
    intro kk
    have hold := hrep.1 kk
    have hex : (toCore s').kindExists kk = (toCore s).kindExists kk := by
      simp [GraphState.kindExists, hto]
    have hret : (toCore s').kindRetired kk = (toCore s).kindRetired kk := by
      simp [GraphState.kindRetired, hto]
    simp [hkd, hex, hret, hold]
  have hslots : SlotsRepresentIndex s'.index s' := by
    have hnodes : s'.nodes = s.nodes := by
      simp [hs', sNote]
    have hedges : s'.edges = edges' := by
      simp [hs', sNote]
    refine ⟨?_, ?_⟩
    · have hold := hrep.2.1.1
      have hact : s'.index.activeNodes = s.index.activeNodes := by
        rw [hs']
        simp [sealChanges_activeNodes]
        change sNote.index.activeNodes = s.index.activeNodes
        simp [sNote, hnote]
        rw [hb.2.2.2.1, hd.2.2.2.1]
        simp [idx1, idx0, noteEvent_activeNodes]
      simpa [hnodes, hact] using hold
    · have hact : s'.index.activeEdges =
          (bumpActiveEdge (dropActiveEdge idx1 edges' row.edgeId) edges' s.edges.length).activeEdges := by
        rw [hs']
        simp [sealChanges_activeEdges, sNote, hnote]
      rw [hact, hedges, hnodes, hrowsNew]
      simpa [hpredEq] using hbumpSlots
  have hsets : SetsRepresent s'.index (toCore s') := by
    have hnodes : (toCore s').nodes = (toCore s).nodes := by
      simp [hcore, hg.2.2.2.2.2.2.2]
    have hedgesC : (toCore s').edges = row :: (toCore s).edges := by
      simp [hcore, hg.2.2.2.2.2.2.2, hrowCore]
    have hclaimsC : (toCore s').claims = (toCore s).claims := by
      simp [hcore, hg.2.2.2.2.2.2.2]
    have hold := hrep.2.2.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro nid
      have hx : (toCore s').nodeExists nid = (toCore s).nodeExists nid := by
        simp [GraphState.nodeExists, hnodes]
      have hf : s'.index.nodeExists = s.index.nodeExists := by
        rw [hs']
        simp [sealChanges_nodeExists]
        change sNote.index.nodeExists = s.index.nodeExists
        simp [sNote, hnote]
        rw [hb.2.1, hd.2.1]
        simp [idx1, idx0, noteEvent_nodeExists]
      rw [hf, hx]
      exact hold.1 nid
    · intro nid
      have hx : (toCore s').nodeRetired nid = (toCore s).nodeRetired nid := by
        simp [GraphState.nodeRetired, hnodes]
      have hf : s'.index.retiredNodes = s.index.retiredNodes := by
        rw [hs']
        simp [sealChanges_retiredNodes]
        change sNote.index.retiredNodes = s.index.retiredNodes
        simp [sNote, hnote]
        rw [hb.2.2.1, hd.2.2.1]
        simp [idx1, idx0, noteEvent_retiredNodes]
      rw [hf, hx]
      exact hold.2.1 nid
    · intro e
      have hx : (toCore s').edgeExists e = (row.edgeId == e || (toCore s).edgeExists e) := by
        simp [GraphState.edgeExists, hedgesC, List.any_cons]
      have hf : s'.index.edgeExists = setInsert s.index.edgeExists row.edgeId := by
        rw [hs']
        simp [sealChanges_edgeExists]
        change sNote.index.edgeExists = setInsert s.index.edgeExists row.edgeId
        simp [sNote, hnote]
        rw [hb.2.2.2.2.1, hd.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_edgeExists]
      have hset := setInsert_contains s.index.edgeExists row.edgeId e
      rw [hf, hx, hset, hold.2.2.1 e]
      exact Bool.or_comm _ _
    · intro e
      have hx : (toCore s').edgeRetired e = (toCore s).edgeRetired e := by
        have hkR : (row.kind == kRetired) = false := hkindB
        simp [GraphState.edgeRetired, hedgesC, List.any_cons, hkR]
      have hf : s'.index.retiredEdges = s.index.retiredEdges := by
        rw [hs']
        simp [sealChanges_retiredEdges]
        change sNote.index.retiredEdges = s.index.retiredEdges
        simp [sNote, hnote]
        rw [hb.2.2.2.2.2.1, hd.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_retiredEdges]
      rw [hf, hx]
      exact hold.2.2.2.1 e
    · intro cid
      have hx : (toCore s').claimExists cid = (toCore s).claimExists cid := by
        simp [GraphState.claimExists, hclaimsC]
      have hf : s'.index.claimExists = s.index.claimExists := by
        rw [hs']
        simp [sealChanges_claimExists]
        change sNote.index.claimExists = s.index.claimExists
        simp [sNote, hnote]
        rw [hb.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_claimExists]
      rw [hf, hx]
      exact hold.2.2.2.2.1 cid
    · intro cid
      have hx : (toCore s').claimRetired cid = (toCore s).claimRetired cid := by
        simp [GraphState.claimRetired, hclaimsC]
      have hf : s'.index.retiredClaims = s.index.retiredClaims := by
        rw [hs']
        simp [sealChanges_retiredClaims]
        change sNote.index.retiredClaims = s.index.retiredClaims
        simp [sNote, hnote]
        rw [hb.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_retiredClaims]
      rw [hf, hx]
      exact hold.2.2.2.2.2 cid
  have hclaims : ClaimsRepresent s'.index s' := by
    have hnr : (toCore s').nodeRetired = (toCore s).nodeRetired := by
      funext nid
      simp [hcore, hg.2.2.2.2.2.2.2, GraphState.nodeRetired]
    have hcl : s'.claims = s.claims := by
      simp [hs', sNote]
    rcases hrep.2.2.2.2.1 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro cid
      have hf : s'.index.claimExists = s.index.claimExists := by
        rw [hs']
        simp [sealChanges_claimExists]
        change sNote.index.claimExists = s.index.claimExists
        simp [sNote, hnote]
        rw [hb.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_claimExists]
      have hx : (toCore s').claimExists cid = (toCore s).claimExists cid := by
        simp [hcore, hg.2.2.2.2.2.2.2, GraphState.claimExists]
      rw [hf, hx]
      exact h1 cid
    · intro cid
      have hf : s'.index.retiredClaims = s.index.retiredClaims := by
        rw [hs']
        simp [sealChanges_retiredClaims]
        change sNote.index.retiredClaims = s.index.retiredClaims
        simp [sNote, hnote]
        rw [hb.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_retiredClaims]
      have hx : (toCore s').claimRetired cid = (toCore s).claimRetired cid := by
        simp [hcore, hg.2.2.2.2.2.2.2, GraphState.claimRetired]
      rw [hf, hx]
      exact h2 cid
    · intro cid
      have hf : s'.index.claimLease = s.index.claimLease := by
        rw [hs']
        simp [sealChanges_claimLease]
        change sNote.index.claimLease = s.index.claimLease
        simp [sNote, hnote]
        rw [hb.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_claimLease]
      have hx : (toCore s').claimLease cid = (toCore s).claimLease cid := by
        simp [hcore, hg.2.2.2.2.2.2.2, GraphState.claimLease]
      have hrowEq : claimLeaseRow s'.claims s'.index cid = claimLeaseRow s.claims s.index cid := by
        simp [claimLeaseRow, hf, hcl]
      rw [hrowEq, hx]
      exact h3 cid
    · intro nid
      have hf : s'.index.claimHistory = s.index.claimHistory := by
        rw [hs']
        simp [sealChanges_claimHistory]
        change sNote.index.claimHistory = s.index.claimHistory
        simp [sNote, hnote]
        rw [hb.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_claimHistory]
      have hx : claimHistoryOffsets s'.claims nid = claimHistoryOffsets s.claims nid := by
        simp [hcl]
      rw [hf, hx]
      exact h4 nid
    · have hf : s'.index.liveLeases = s.index.liveLeases := by
        rw [hs']
        simp [sealChanges_liveLeases]
        change sNote.index.liveLeases = s.index.liveLeases
        simp [sNote, hnote]
        rw [hb.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_liveLeases]
      simpa [LeasesCanonical, hf, hcl, hnr] using h5
    · intro cid i hlook
      have hf : s'.index.claimLease = s.index.claimLease := by
        rw [hs']
        simp [sealChanges_claimLease]
        change sNote.index.claimLease = s.index.claimLease
        simp [sNote, hnote]
        rw [hb.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_claimLease]
      have : mapLookup s.index.claimLease cid = some i := by
        simpa [hf] using hlook
      simpa [hcl] using h6 cid i this
    · intro nid
      have hf : s'.index.leasesByNode = s.index.leasesByNode := by
        rw [hs']
        simp [sealChanges_leasesByNode]
        change sNote.index.leasesByNode = s.index.leasesByNode
        simp [sNote, hnote]
        rw [hb.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_leasesByNode]
      have hx : leaseNodeRows s'.claims (toCore s').nodeRetired nid =
          leaseNodeRows s.claims (toCore s).nodeRetired nid := by
        simp [hcl, hnr]
      rw [hf, hx]
      exact h7 nid
  have hsrcEq : ∀ dropped row0, idx1.activeEdges.offset row.edgeId = some dropped →
      listGet? edges' dropped = some row0 → row0.srcNodeId = row.srcNodeId ∧
        row0.dstNodeId = row.dstNodeId := by
    intro dropped row0 hoff hget0
    have hkey := offset_key idx1.activeEdges (edgeSlotKey edges') hslots1.wf row.edgeId dropped hoff
    have hid : row0.edgeId = row.edgeId := by
      simpa [edgeSlotKey, hget0] using hkey
    exact endpoints_eq_of_same_edge edges' himm dropped s.edges.length row0 row hget0 hget hid
  have hfrom : EdgesFromRepresent s'.index s' := by
    intro nid
    have hdropF := dropActiveEdge_from_of idx1 edges' row.edgeId (activeEdgeRows s.nodes s.edges) nid
      hslots1 hvalid hfrom1 himm
    have hbumpF := bumpActiveEdge_from (dropActiveEdge idx1 edges' row.edgeId) edges' s.edges.length
      nid row hget
    have hf : (mapLookup s'.index.edgesFrom nid).getD [] =
        if row.srcNodeId == nid then
          (((mapLookup idx1.edgesFrom nid).getD []).filter (retainEdgeId edges' row.edgeId)) ++
            [s.edges.length]
        else
          ((mapLookup idx1.edgesFrom nid).getD []).filter (retainEdgeId edges' row.edgeId) := by
      rw [hs']
      simp [sealChanges_edgesFrom, sNote, hnote]
      have hdropSrc : (dropActiveEdge idx1 edges' row.edgeId).edgesFrom =
          (dropActiveEdge idx1 edges' row.edgeId).edgesFrom := rfl
      rw [hbumpF, hdropF]
      by_cases hs : row.srcNodeId = nid
      · simp [hs]
      · have hbeq : (row.srcNodeId == nid) = false := beq_false_of_ne hs
        simp [hbeq, hs]
    have hold : (mapLookup idx1.edgesFrom nid).getD [] = edgeFromRows s.nodes s.edges nid := by
      have := hfrom1 nid
      have happ := expectedFrom_append s.edges row (activeEdgeRows s.nodes s.edges) nid
        (fun r hr => activeEdgeRows_lt s.nodes s.edges r hr)
      simp [this, happ, edgeFromRows_eq_expectedFrom, edges']
    have hnew : edgeFromRows s'.nodes s'.edges nid =
        (edgeFromRows s.nodes s.edges nid).filter (edgeIdPred s.edges row.edgeId) ++
          (if row.srcNodeId == nid then [s.edges.length] else []) := by
      have hretIn : edgeRetiredIn s.edges row.edgeId = false := by
        have : row.edgeId = eid := by simp [row, recordEdgeRow]
        simpa [edgeRetiredIn_toCore, this] using hg.2.2.1
      have hsrcIn : nodeActiveIn s.nodes row.srcNodeId = true := by
        have hcoreA := nodeActiveIn_toCore s row.srcNodeId
        have hsrcC : (toCore s).nodeActive row.srcNodeId = true := by
          simpa [row, recordEdgeRow] using hg.2.2.2.1
        simpa [hcoreA] using hsrcC
      have hdstIn : nodeActiveIn s.nodes row.dstNodeId = true := by
        have hcoreA := nodeActiveIn_toCore s row.dstNodeId
        have hdstC : (toCore s).nodeActive row.dstNodeId = true := by
          simpa [row, recordEdgeRow] using hg.2.2.2.2.1
        simpa [hcoreA] using hdstC
      have happ := edgeFromRows_append_normal s.nodes s.edges row nid hkindB hretIn hsrcIn hdstIn
      have hcongr :
          (edgeFromRows s.nodes s.edges nid).filter (fun off =>
              match listGet? s.edges off with
              | some r => r.edgeId != row.edgeId
              | none => false) =
            (edgeFromRows s.nodes s.edges nid).filter (edgeIdPred s.edges row.edgeId) := by
        apply List.filter_congr
        intro off _
        rfl
      have hnodes : s'.nodes = s.nodes := by simp [hs', sNote]
      have hedges : s'.edges = edges' := by simp [hs', sNote]
      simpa [hnodes, hedges, edges', hcongr] using happ
    have hret :
        (edgeFromRows s.nodes s.edges nid).filter (retainEdgeId edges' row.edgeId) =
          (edgeFromRows s.nodes s.edges nid).filter (edgeIdPred s.edges row.edgeId) := by
      have h1 := from_filter_retain_eq_pred s.nodes s.edges nid row.edgeId
      have h2 :
          (edgeFromRows s.nodes s.edges nid).filter (retainEdgeId edges' row.edgeId) =
            (edgeFromRows s.nodes s.edges nid).filter (retainEdgeId s.edges row.edgeId) := by
        apply List.filter_congr
        intro off hoff
        have ⟨hact, _, _, _⟩ := (edgeFromRows_mem s.nodes s.edges nid off).mp hoff
        have hlt := activeEdgeRows_lt s.nodes s.edges off hact
        simp [retainEdgeId, listGet?_append_lt s.edges row off hlt, edges']
      rw [h2, h1]
    rw [hf, hold, hnew, hret]
    by_cases hs : row.srcNodeId = nid
    · simp [hs]
    · have hbeq : (row.srcNodeId == nid) = false := beq_false_of_ne hs
      simp [hbeq]
  have hto : EdgesToRepresent s'.index s' := by
    intro nid
    have hdropT := dropActiveEdge_to_of idx1 edges' row.edgeId (activeEdgeRows s.nodes s.edges) nid
      hslots1 hvalid hto1 himm
    have hbumpT := bumpActiveEdge_to (dropActiveEdge idx1 edges' row.edgeId) edges' s.edges.length
      nid row hget
    have hf : (mapLookup s'.index.edgesTo nid).getD [] =
        if row.dstNodeId == nid then
          (((mapLookup idx1.edgesTo nid).getD []).filter (retainEdgeId edges' row.edgeId)) ++
            [s.edges.length]
        else
          ((mapLookup idx1.edgesTo nid).getD []).filter (retainEdgeId edges' row.edgeId) := by
      rw [hs']
      simp [sealChanges_edgesTo, sNote, hnote]
      rw [hbumpT, hdropT]
      by_cases hs : row.dstNodeId = nid
      · simp [hs]
      · have hbeq : (row.dstNodeId == nid) = false := beq_false_of_ne hs
        simp [hbeq, hs]
    have hold : (mapLookup idx1.edgesTo nid).getD [] = edgeToRows s.nodes s.edges nid := by
      have := hto1 nid
      have happ := expectedTo_append s.edges row (activeEdgeRows s.nodes s.edges) nid
        (fun r hr => activeEdgeRows_lt s.nodes s.edges r hr)
      simp [this, happ, edgeToRows_eq_expectedTo, edges']
    have hnew : edgeToRows s'.nodes s'.edges nid =
        (edgeToRows s.nodes s.edges nid).filter (edgeIdPred s.edges row.edgeId) ++
          (if row.dstNodeId == nid then [s.edges.length] else []) := by
      have hretIn : edgeRetiredIn s.edges row.edgeId = false := by
        have : row.edgeId = eid := by simp [row, recordEdgeRow]
        simpa [edgeRetiredIn_toCore, this] using hg.2.2.1
      have hsrcIn : nodeActiveIn s.nodes row.srcNodeId = true := by
        have hcoreA := nodeActiveIn_toCore s row.srcNodeId
        have hsrcC : (toCore s).nodeActive row.srcNodeId = true := by
          simpa [row, recordEdgeRow] using hg.2.2.2.1
        simpa [hcoreA] using hsrcC
      have hdstIn : nodeActiveIn s.nodes row.dstNodeId = true := by
        have hcoreA := nodeActiveIn_toCore s row.dstNodeId
        have hdstC : (toCore s).nodeActive row.dstNodeId = true := by
          simpa [row, recordEdgeRow] using hg.2.2.2.2.1
        simpa [hcoreA] using hdstC
      have happ := edgeToRows_append_normal s.nodes s.edges row nid hkindB hretIn hsrcIn hdstIn
      have hcongr :
          (edgeToRows s.nodes s.edges nid).filter (fun off =>
              match listGet? s.edges off with
              | some r => r.edgeId != row.edgeId
              | none => false) =
            (edgeToRows s.nodes s.edges nid).filter (edgeIdPred s.edges row.edgeId) := by
        apply List.filter_congr
        intro off _
        rfl
      have hnodes : s'.nodes = s.nodes := by simp [hs', sNote]
      have hedges : s'.edges = edges' := by simp [hs', sNote]
      simpa [hnodes, hedges, edges', hcongr] using happ
    have hret :
        (edgeToRows s.nodes s.edges nid).filter (retainEdgeId edges' row.edgeId) =
          (edgeToRows s.nodes s.edges nid).filter (edgeIdPred s.edges row.edgeId) := by
      have h1 := to_filter_retain_eq_pred s.nodes s.edges nid row.edgeId
      have h2 :
          (edgeToRows s.nodes s.edges nid).filter (retainEdgeId edges' row.edgeId) =
            (edgeToRows s.nodes s.edges nid).filter (retainEdgeId s.edges row.edgeId) := by
        apply List.filter_congr
        intro off hoff
        have ⟨hact, _, _, _⟩ := (edgeToRows_mem s.nodes s.edges nid off).mp hoff
        have hlt := activeEdgeRows_lt s.nodes s.edges off hact
        simp [retainEdgeId, listGet?_append_lt s.edges row off hlt, edges']
      rw [h2, h1]
    rw [hf, hold, hnew, hret]
    by_cases hs : row.dstNodeId = nid
    · simp [hs]
    · have hbeq : (row.dstNodeId == nid) = false := beq_false_of_ne hs
      simp [hbeq]
  have hchanges : ChangesRepresent s'.index (toCore s') := by
    intro eid'
    have hlast : sNote.events.getLast? = some ev := by
      simp [sNote, List.getLast?_concat]
    have hidEv : ev.eventId = (toCore s).lastEventId + 1 := by
      simp [ev, nextEventRec, lastEventId_toCore]
    have holdE : ∀ r ∈ s.edges, r.eventId ≠ ev.eventId := by
      intro r hr
      rw [hidEv]
      exact old_rows_event_ne (fun r : EdgeRow => r.eventId) s.edges (toCore s).lastEventId
        (reachable_edge_event_le s hreach) r hr
    have hnewE : ∀ r ∈ [row], r.eventId = ev.eventId := by
      intro r hr
      simp at hr
      simp [hr, row, recordEdgeRow]
    by_cases hid : eid' = ev.eventId
    · have hsealEq :=
        sealChanges_eq_core sNote ev hlast s.vocab [] s.nodes [] s.edges [row] s.claims []
          (by simp [sNote]) (by simp [sNote]) (by simp [sNote, edges']) (by simp [sNote])
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : VocabRow => r.eventId) s.vocab (toCore s).lastEventId
              (reachable_vocab_event_le s hreach) r hr)
          (by intro r hr; cases hr)
          (by intro r hr; cases hr)
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : NodeRow => r.eventId) s.nodes (toCore s).lastEventId
              (reachable_node_event_le s hreach) r hr)
          (by intro r hr; cases hr)
          holdE hnewE
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : ClaimRow => r.eventId) s.claims (toCore s).lastEventId
              (reachable_claim_event_le s hreach) r hr)
          (by intro r hr; cases hr)
      have hsidx : s'.index = sealChanges sNote := by
        simp [hs']
      rw [hsidx, hid]
      have hch : (toCore s').changesAt ev.eventId = (toCore sNote).changesAt ev.eventId := by
        simp [hs', toCore]
      rw [hch]
      simp [hsealEq]
    · have hnoteCh : (noteEdge idx0 edges' s.edges.length).changesAt = idx0.changesAt := by
        simp [hnote, hb.2.2.2.2.2.2.2.2.2.2.2.2, hd.2.2.2.2.2.2.2.2.2.2.2.2, idx1]
      have holdLook : mapLookup s'.index.changesAt eid' = mapLookup s.index.changesAt eid' := by
        have h3 : mapLookup (sealChanges sNote).changesAt eid' = mapLookup sNote.index.changesAt eid' :=
          sealChanges_changes_other sNote ev eid' hlast hid
        have h1 := noteEvent_changes_other s.index ev eid' hid
        simp [hs', sNote, h3, hnoteCh, idx0, h1]
      have holdRep := hrep.2.2.1 eid'
      have hbound := old_core_event_ne s hreach
      have hrowId : row.eventId = (toCore s).lastEventId + 1 := by
        simp [row, recordEdgeRow, hidEv]
      have hframe :=
        changesAt_push_edge (toCore s) row eid' hrowId hbound.1 hbound.2.1 hbound.2.2.1 hbound.2.2.2
      have hneId : eid' ≠ (toCore s).lastEventId + 1 := by
        intro heq
        exact hid (by simp [hidEv, heq])
      have hcoreCh : (toCore s').changesAt eid' = (toCore s).changesAt eid' := by
        have hf := hframe
        simp [hneId] at hf
        have : toCore s' =
            { toCore s with events := ev :: (toCore s).events, edges := row :: (toCore s).edges } := by
          have hs'' := applyChecked_recordEdge_eq s ev eid src dst k
          simp [s', hs'', toCore, reverse_append_row, row]
        have hch :
            ({ toCore s with events := ev :: (toCore s).events, edges := row :: (toCore s).edges }).changesAt
                eid' =
              ({ toCore s with edges := row :: (toCore s).edges }).changesAt eid' := by
          simp [GraphState.changesAt]
        simp [this, hch, hf]
      simp [holdLook, holdRep, hcoreCh]
  have hby : ActiveNodesByIdRepresent s'.index s' := by
    refine activeNodesById_frame s s' ?_ ?_ hrep.2.2.2.2.2.2.2
    · have hs' := applyChecked_recordEdge_eq s ev eid src dst k
      simp [s', hs']
    · have hs' := applyChecked_recordEdge_eq s ev eid src dst k
      simp [s', hs', sealChanges_activeNodesById, noteEdge_activeNodesById, noteEvent_activeNodesById]
  exact ⟨⟨hkinds, hslots, hchanges, hsets, hclaims, hfrom, hto, hby⟩, hcore⟩

theorem mapLookup_map_reverse [BEq K] [LawfulBEq K] (m : List (K × List Nat)) (k : K) :
    mapLookup (m.map fun p => (p.1, p.2.reverse)) k = (mapLookup m k).map List.reverse := by
  induction m with
  | nil =>
    simp [mapLookup]
  | cons p rest ih =>
    cases p with
    | mk k' xs =>
      by_cases hk : k' = k
      · subst hk
        simp [mapLookup]
      · have hbeq : (k' == k) = false := beq_false_of_ne hk
        simp [mapLookup, hbeq, ih]

theorem edgePickFold_from_inv (edges : List EdgeRow) (retired : List EdgeId)
    (nodeActive : NodeId → Bool) (xs : List (EdgeRow × Nat))
    (seen : List EdgeId) (rows : List Nat)
    (froms tos : List (NodeId × List Nat))
    (hzip : ∀ p ∈ xs, p.2 < edges.length ∧ listGet? edges p.2 = some p.1)
    (hrows : ∀ r ∈ rows, r < edges.length ∧ ∃ row, listGet? edges r = some row)
    (hinv : ∀ nid, ((mapLookup froms nid).getD []).reverse =
      rows.filter fun off =>
        match listGet? edges off with
        | some row => row.srcNodeId == nid
        | none => false) :
    ∀ nid,
      ((mapLookup (edgePickFold edges retired nodeActive xs (seen, rows, froms, tos)).2.2.1 nid).getD
          []).reverse =
        (edgePickFold edges retired nodeActive xs (seen, rows, froms, tos)).2.1.filter fun off =>
          match listGet? edges off with
          | some row => row.srcNodeId == nid
          | none => false := by
  induction xs generalizing seen rows froms tos with
  | nil =>
    intro nid
    simpa [edgePickFold] using hinv nid
  | cons p rest ih =>
    have hrestZip : ∀ q ∈ rest, q.2 < edges.length ∧ listGet? edges q.2 = some q.1 :=
      fun q hq => hzip q (List.mem_cons_of_mem p hq)
    have hp := hzip p (by simp)
    have hfold :
        edgePickFold edges retired nodeActive (p :: rest) (seen, rows, froms, tos) =
          edgePickFold edges retired nodeActive rest
            (edgePickStep edges retired nodeActive (seen, rows, froms, tos) p) :=
      rfl
    rw [hfold]
    by_cases hskip : (listContains retired p.1.edgeId || seen.contains p.1.edgeId) = true
    · have hstep :
          edgePickStep edges retired nodeActive (seen, rows, froms, tos) p =
            (seen, rows, froms, tos) := by
        unfold edgePickStep
        rw [hskip]
      rw [hstep]
      exact ih seen rows froms tos hrestZip hrows hinv
    · have hskip' : (listContains retired p.1.edgeId || seen.contains p.1.edgeId) = false := by
        cases hb : listContains retired p.1.edgeId || seen.contains p.1.edgeId <;> simp_all
      by_cases hact : (nodeActive p.1.srcNodeId && nodeActive p.1.dstNodeId) = true
      · have hstep :
            edgePickStep edges retired nodeActive (seen, rows, froms, tos) p =
              (p.1.edgeId :: seen, p.2 :: rows, pushListMap froms p.1.srcNodeId p.2,
                pushListMap tos p.1.dstNodeId p.2) := by
          unfold edgePickStep
          rw [hskip', hact]
        rw [hstep]
        have hrows' : ∀ r ∈ p.2 :: rows, r < edges.length ∧ ∃ row, listGet? edges r = some row := by
          intro r hr
          cases hr with
          | head =>
            exact ⟨hp.1, p.1, hp.2⟩
          | tail _ hr' =>
            exact hrows r hr'
        have hinv' : ∀ nid,
            ((mapLookup (pushListMap froms p.1.srcNodeId p.2) nid).getD []).reverse =
              (p.2 :: rows).filter fun off =>
                match listGet? edges off with
                | some row => row.srcNodeId == nid
                | none => false := by
          intro nid
          by_cases hs : p.1.srcNodeId = nid
          · have hpush := pushListMap_lookup_self froms nid p.2
            have hold := hinv nid
            simp [hs, hpush, hp.2]
            rw [hold]
          · have hne : nid ≠ p.1.srcNodeId := Ne.symm hs
            have hpush := pushListMap_lookup_ne froms p.1.srcNodeId nid p.2 hne
            have hbeq : (p.1.srcNodeId == nid) = false := beq_false_of_ne hs
            simp [hpush, hp.2, hbeq]
            exact hinv nid
        exact ih _ _ _ _ hrestZip hrows' hinv'
      · have hact' : (nodeActive p.1.srcNodeId && nodeActive p.1.dstNodeId) = false := by
          cases hb : nodeActive p.1.srcNodeId && nodeActive p.1.dstNodeId <;> simp_all
        have hstep :
            edgePickStep edges retired nodeActive (seen, rows, froms, tos) p =
              (p.1.edgeId :: seen, rows, froms, tos) := by
          unfold edgePickStep
          rw [hskip', hact']
        rw [hstep]
        exact ih _ rows froms tos hrestZip hrows hinv

theorem edgePickFold_to_inv (edges : List EdgeRow) (retired : List EdgeId)
    (nodeActive : NodeId → Bool) (xs : List (EdgeRow × Nat))
    (seen : List EdgeId) (rows : List Nat)
    (froms tos : List (NodeId × List Nat))
    (hzip : ∀ p ∈ xs, p.2 < edges.length ∧ listGet? edges p.2 = some p.1)
    (hrows : ∀ r ∈ rows, r < edges.length ∧ ∃ row, listGet? edges r = some row)
    (hinv : ∀ nid, ((mapLookup tos nid).getD []).reverse =
      rows.filter fun off =>
        match listGet? edges off with
        | some row => row.dstNodeId == nid
        | none => false) :
    ∀ nid,
      ((mapLookup (edgePickFold edges retired nodeActive xs (seen, rows, froms, tos)).2.2.2 nid).getD
          []).reverse =
        (edgePickFold edges retired nodeActive xs (seen, rows, froms, tos)).2.1.filter fun off =>
          match listGet? edges off with
          | some row => row.dstNodeId == nid
          | none => false := by
  induction xs generalizing seen rows froms tos with
  | nil =>
    intro nid
    simpa [edgePickFold] using hinv nid
  | cons p rest ih =>
    have hrestZip : ∀ q ∈ rest, q.2 < edges.length ∧ listGet? edges q.2 = some q.1 :=
      fun q hq => hzip q (List.mem_cons_of_mem p hq)
    have hp := hzip p (by simp)
    have hfold :
        edgePickFold edges retired nodeActive (p :: rest) (seen, rows, froms, tos) =
          edgePickFold edges retired nodeActive rest
            (edgePickStep edges retired nodeActive (seen, rows, froms, tos) p) :=
      rfl
    rw [hfold]
    by_cases hskip : (listContains retired p.1.edgeId || seen.contains p.1.edgeId) = true
    · have hstep :
          edgePickStep edges retired nodeActive (seen, rows, froms, tos) p =
            (seen, rows, froms, tos) := by
        unfold edgePickStep
        rw [hskip]
      rw [hstep]
      exact ih seen rows froms tos hrestZip hrows hinv
    · have hskip' : (listContains retired p.1.edgeId || seen.contains p.1.edgeId) = false := by
        cases hb : listContains retired p.1.edgeId || seen.contains p.1.edgeId <;> simp_all
      by_cases hact : (nodeActive p.1.srcNodeId && nodeActive p.1.dstNodeId) = true
      · have hstep :
            edgePickStep edges retired nodeActive (seen, rows, froms, tos) p =
              (p.1.edgeId :: seen, p.2 :: rows, pushListMap froms p.1.srcNodeId p.2,
                pushListMap tos p.1.dstNodeId p.2) := by
          unfold edgePickStep
          rw [hskip', hact]
        rw [hstep]
        have hrows' : ∀ r ∈ p.2 :: rows, r < edges.length ∧ ∃ row, listGet? edges r = some row := by
          intro r hr
          cases hr with
          | head =>
            exact ⟨hp.1, p.1, hp.2⟩
          | tail _ hr' =>
            exact hrows r hr'
        have hinv' : ∀ nid,
            ((mapLookup (pushListMap tos p.1.dstNodeId p.2) nid).getD []).reverse =
              (p.2 :: rows).filter fun off =>
                match listGet? edges off with
                | some row => row.dstNodeId == nid
                | none => false := by
          intro nid
          by_cases hs : p.1.dstNodeId = nid
          · have hpush := pushListMap_lookup_self tos nid p.2
            have hold := hinv nid
            simp [hs, hpush, hp.2]
            rw [hold]
          · have hne : nid ≠ p.1.dstNodeId := Ne.symm hs
            have hpush := pushListMap_lookup_ne tos p.1.dstNodeId nid p.2 hne
            have hbeq : (p.1.dstNodeId == nid) = false := beq_false_of_ne hs
            simp [hpush, hp.2, hbeq]
            exact hinv nid
        exact ih _ _ _ _ hrestZip hrows' hinv'
      · have hact' : (nodeActive p.1.srcNodeId && nodeActive p.1.dstNodeId) = false := by
          cases hb : nodeActive p.1.srcNodeId && nodeActive p.1.dstNodeId <;> simp_all
        have hstep :
            edgePickStep edges retired nodeActive (seen, rows, froms, tos) p =
              (p.1.edgeId :: seen, rows, froms, tos) := by
          unfold edgePickStep
          rw [hskip', hact']
        rw [hstep]
        exact ih _ rows froms tos hrestZip hrows hinv

theorem rebuild_edgesFrom_represent (s : RecState) :
    EdgesFromRepresent (rebuildIndex s) s := by
  intro nid
  let retired :=
    s.edges.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.edgeId else acc) []
  let nodeExists := s.nodes.foldl (fun acc row => setInsert acc row.nodeId) []
  let retiredNodes :=
    s.nodes.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.nodeId else acc) []
  let nodeActive := fun nid => listContains nodeExists nid && !listContains retiredNodes nid
  have hzip : ∀ p ∈ s.edges.zipIdx.reverse,
      p.2 < s.edges.length ∧ listGet? s.edges p.2 = some p.1 := by
    intro p hp
    have hp' : p ∈ s.edges.zipIdx := (List.reverse_perm s.edges.zipIdx).mem_iff.mp hp
    have h := List.mem_zipIdx hp'
    have hi : p.2 < s.edges.length := by simpa using h.2.1
    have hrow : s.edges[p.2] = p.1 := by simpa using h.2.2.symm
    have hget : listGet? s.edges p.2 = some s.edges[p.2] := List.getElem?_eq_getElem hi
    exact ⟨hi, by simp [hget, hrow]⟩
  have hinv0 : ∀ nid, ((mapLookup ([] : List (NodeId × List Nat)) nid).getD []).reverse =
      ([] : List Nat).filter fun off =>
        match listGet? s.edges off with
        | some row => row.srcNodeId == nid
        | none => false := by
    intro nid
    simp [mapLookup]
  have hfold := edgePickFold_from_inv s.edges retired nodeActive s.edges.zipIdx.reverse [] [] [] []
    hzip (by intro r hr; simp at hr) hinv0 nid
  have hrows := rebuild_activeEdge_rows_canonical s
  have hmap : (rebuildIndex s).edgesFrom =
      (edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse ([], [], [], [])).2.2.1.map
        fun p => (p.1, p.2.reverse) := by
    simp [rebuildIndex, edgePickFold, edgePickStep, retired, nodeExists, retiredNodes, nodeActive]
  have hlook := mapLookup_map_reverse
    (edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse ([], [], [], [])).2.2.1 nid
  have hrowsFold :
      (edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse ([], [], [], [])).2.1 =
        activeEdgeRows s.nodes s.edges := by
    have hre : (rebuildIndex s).activeEdges.rows =
        (edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse ([], [], [], [])).2.1 := by
      simp [rebuildIndex, LiveSlots.reindex, edgePickFold, edgePickStep, retired, nodeExists,
        retiredNodes, nodeActive]
    simpa [hre] using hrows
  rw [hmap]
  cases hl : mapLookup
      ((edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse ([], [], [], [])).2.2.1.map
        fun p => (p.1, p.2.reverse)) nid with
  | none =>
    have hnone :
        mapLookup
            (edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse ([], [], [], [])).2.2.1
            nid =
          none := by
      simpa [hlook] using hl
    have hrev := hfold
    simp [hnone] at hrev
    have hempty :
        (activeEdgeRows s.nodes s.edges).filter (fun off =>
            match listGet? s.edges off with
            | some row => row.srcNodeId == nid
            | none => false) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro off hoff
      have := hrev off (by simpa [hrowsFold] using hoff)
      simp [this]
    simp [edgeFromRows, hempty]
  | some xs =>
    have hsome :
        mapLookup
            (edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse ([], [], [], [])).2.2.1
            nid =
          some xs.reverse := by
      have := hlook
      simp [hl] at this
      cases hm : mapLookup
          (edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse ([], [], [], [])).2.2.1
          nid with
      | none =>
        simp [hm] at this
      | some ys =>
        simp [hm] at this
        simp [this]
    have hrev := hfold
    simp [hsome] at hrev
    have hfilter :
        (activeEdgeRows s.nodes s.edges).filter (fun off =>
            match listGet? s.edges off with
            | some row => row.srcNodeId == nid
            | none => false) = xs := by
      simpa [hrowsFold] using Eq.symm hrev
    simp [edgeFromRows, hfilter]

theorem rebuild_edgesTo_represent (s : RecState) :
    EdgesToRepresent (rebuildIndex s) s := by
  intro nid
  let retired :=
    s.edges.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.edgeId else acc) []
  let nodeExists := s.nodes.foldl (fun acc row => setInsert acc row.nodeId) []
  let retiredNodes :=
    s.nodes.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.nodeId else acc) []
  let nodeActive := fun nid => listContains nodeExists nid && !listContains retiredNodes nid
  have hzip : ∀ p ∈ s.edges.zipIdx.reverse,
      p.2 < s.edges.length ∧ listGet? s.edges p.2 = some p.1 := by
    intro p hp
    have hp' : p ∈ s.edges.zipIdx := (List.reverse_perm s.edges.zipIdx).mem_iff.mp hp
    have h := List.mem_zipIdx hp'
    have hi : p.2 < s.edges.length := by simpa using h.2.1
    have hrow : s.edges[p.2] = p.1 := by simpa using h.2.2.symm
    have hget : listGet? s.edges p.2 = some s.edges[p.2] := List.getElem?_eq_getElem hi
    exact ⟨hi, by simp [hget, hrow]⟩
  have hinv0 : ∀ nid, ((mapLookup ([] : List (NodeId × List Nat)) nid).getD []).reverse =
      ([] : List Nat).filter fun off =>
        match listGet? s.edges off with
        | some row => row.dstNodeId == nid
        | none => false := by
    intro nid
    simp [mapLookup]
  have hfold := edgePickFold_to_inv s.edges retired nodeActive s.edges.zipIdx.reverse [] [] [] []
    hzip (by intro r hr; simp at hr) hinv0 nid
  have hrows := rebuild_activeEdge_rows_canonical s
  have hmap : (rebuildIndex s).edgesTo =
      (edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse ([], [], [], [])).2.2.2.map
        fun p => (p.1, p.2.reverse) := by
    simp [rebuildIndex, edgePickFold, edgePickStep, retired, nodeExists, retiredNodes, nodeActive]
  have hlook := mapLookup_map_reverse
    (edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse ([], [], [], [])).2.2.2 nid
  have hrowsFold :
      (edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse ([], [], [], [])).2.1 =
        activeEdgeRows s.nodes s.edges := by
    have hre : (rebuildIndex s).activeEdges.rows =
        (edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse ([], [], [], [])).2.1 := by
      simp [rebuildIndex, LiveSlots.reindex, edgePickFold, edgePickStep, retired, nodeExists,
        retiredNodes, nodeActive]
    simpa [hre] using hrows
  rw [hmap]
  cases hl : mapLookup
      ((edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse ([], [], [], [])).2.2.2.map
        fun p => (p.1, p.2.reverse)) nid with
  | none =>
    have hnone :
        mapLookup
            (edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse ([], [], [], [])).2.2.2
            nid =
          none := by
      simpa [hlook] using hl
    have hrev := hfold
    simp [hnone] at hrev
    have hempty :
        (activeEdgeRows s.nodes s.edges).filter (fun off =>
            match listGet? s.edges off with
            | some row => row.dstNodeId == nid
            | none => false) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro off hoff
      have := hrev off (by simpa [hrowsFold] using hoff)
      simp [this]
    simp [edgeToRows, hempty]
  | some xs =>
    have hsome :
        mapLookup
            (edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse ([], [], [], [])).2.2.2
            nid =
          some xs.reverse := by
      have := hlook
      simp [hl] at this
      cases hm : mapLookup
          (edgePickFold s.edges retired nodeActive s.edges.zipIdx.reverse ([], [], [], [])).2.2.2
          nid with
      | none =>
        simp [hm] at this
      | some ys =>
        simp [hm] at this
        simp [this]
    have hrev := hfold
    simp [hsome] at hrev
    have hfilter :
        (activeEdgeRows s.nodes s.edges).filter (fun off =>
            match listGet? s.edges off with
            | some row => row.dstNodeId == nid
            | none => false) = xs := by
      simpa [hrowsFold] using Eq.symm hrev
    simp [edgeToRows, hfilter]

theorem claimHistoryFold_lookup (claims : List ClaimRow) (xs : List (ClaimRow × Nat))
    (acc : List (NodeId × List Nat)) (nid : NodeId) :
    (mapLookup (xs.foldl (fun acc p => pushListMap acc p.1.nodeId p.2) acc) nid).getD [] =
      (mapLookup acc nid).getD [] ++
        (xs.filter fun p => p.1.nodeId == nid).map (·.2) := by
  induction xs generalizing acc with
  | nil =>
    simp
  | cons p rest ih =>
    have hstep :
        (p :: rest).foldl (fun acc p => pushListMap acc p.1.nodeId p.2) acc =
          rest.foldl (fun acc p => pushListMap acc p.1.nodeId p.2)
            (pushListMap acc p.1.nodeId p.2) :=
      rfl
    rw [hstep, ih]
    by_cases hn : p.1.nodeId = nid
    · have hpush := pushListMap_lookup_self acc nid p.2
      simp [hn, hpush]
    · have hne : nid ≠ p.1.nodeId := Ne.symm hn
      have hpush := pushListMap_lookup_ne acc p.1.nodeId nid p.2 hne
      have hbeq : (p.1.nodeId == nid) = false := beq_false_of_ne hn
      simp [hpush, hbeq]

theorem filterMap_node_eq_filter_map (xs : List (ClaimRow × Nat)) (nid : NodeId) :
    (xs.filterMap fun p => if p.1.nodeId == nid then some p.2 else none) =
      (xs.filter fun p => p.1.nodeId == nid).map (·.2) := by
  induction xs with
  | nil =>
    simp
  | cons p rest ih =>
    have hfun :
        (fun p : ClaimRow × Nat => if p.1.nodeId == nid then some p.2 else none) =
          (fun p => if p.1.nodeId = nid then some p.2 else none) := by
      funext q
      by_cases hq : q.1.nodeId = nid <;> simp [hq]
    by_cases hn : p.1.nodeId = nid
    · have hbeq : (p.1.nodeId == nid) = true := by simp [hn]
      rw [List.filterMap_cons, List.filter_cons, hbeq]
      simp
      rw [← hfun]
      exact ih
    · have hbeq : (p.1.nodeId == nid) = false := beq_false_of_ne hn
      rw [List.filterMap_cons, List.filter_cons, hbeq]
      simp
      rw [← hfun]
      exact ih

theorem claimHistoryOffsets_zip (claims : List ClaimRow) (nid : NodeId) :
    claimHistoryOffsets claims nid =
      (claims.zipIdx.filter fun p => p.1.nodeId == nid).map (·.2) := by
  simpa [claimHistoryOffsets] using filterMap_node_eq_filter_map claims.zipIdx nid

theorem rebuild_claimHistory_eq (s : RecState) (nid : NodeId) :
    (mapLookup (rebuildIndex s).claimHistory nid).getD [] = claimHistoryOffsets s.claims nid := by
  have hmap : (rebuildIndex s).claimHistory =
      s.claims.zipIdx.foldl (fun acc p => pushListMap acc p.1.nodeId p.2) [] := by
    simp [rebuildIndex]
  rw [hmap]
  rw [claimHistoryFold_lookup s.claims s.claims.zipIdx [] nid]
  rw [claimHistoryOffsets_zip]
  simp [mapLookup]

theorem claimLeaseFold_lookup (claims : List ClaimRow) (xs : List (ClaimRow × Nat))
    (acc : List (ClaimId × Nat)) (cid : ClaimId)
    (hxs : ∀ p ∈ xs, listGet? claims p.2 = some p.1) :
    mapLookup (xs.foldl (fun acc p => if p.1.kind == kLease then mapInsert acc p.1.claimId p.2 else acc) acc) cid =
      match (xs.filter fun p => p.1.claimId == cid && p.1.kind == kLease).getLast? with
      | some p => some p.2
      | none => mapLookup acc cid := by
  induction xs generalizing acc with
  | nil =>
    simp
  | cons p rest ih =>
    have hrest : ∀ q ∈ rest, listGet? claims q.2 = some q.1 :=
      fun q hq => hxs q (List.mem_cons_of_mem p hq)
    by_cases hl : p.1.kind = kLease
    · have hlb : (p.1.kind == kLease) = true := by simp [hl]
      have hfold :
          (p :: rest).foldl
              (fun acc p => if p.1.kind == kLease then mapInsert acc p.1.claimId p.2 else acc) acc =
            rest.foldl
              (fun acc p => if p.1.kind == kLease then mapInsert acc p.1.claimId p.2 else acc)
              (mapInsert acc p.1.claimId p.2) := by
        simp [hl]
      rw [hfold, ih _ hrest]
      by_cases hid : p.1.claimId = cid
      · have hfilter :
            ((p :: rest).filter fun q => q.1.claimId == cid && q.1.kind == kLease) =
              p :: rest.filter fun q => q.1.claimId == cid && q.1.kind == kLease := by
          simp [hid, hl]
        rw [hfilter]
        cases hg : (rest.filter fun q => q.1.claimId == cid && q.1.kind == kLease).getLast? with
        | none =>
          have hnil : rest.filter (fun q => q.1.claimId == cid && q.1.kind == kLease) = [] :=
            List.getLast?_eq_none_iff.mp hg
          simp [hnil, hid, mapLookup_insert_eq]
        | some q =>
          have hlast : (p :: rest.filter fun q => q.1.claimId == cid && q.1.kind == kLease).getLast? =
              some q := by
            simp [List.getLast?_cons, hg]
          simp [hlast, hg]
      · have hbeq : (p.1.claimId == cid) = false := beq_false_of_ne hid
        have hfilter :
            ((p :: rest).filter fun q => q.1.claimId == cid && q.1.kind == kLease) =
              rest.filter fun q => q.1.claimId == cid && q.1.kind == kLease := by
          simp [hbeq]
        rw [hfilter]
        cases hg : (rest.filter fun q => q.1.claimId == cid && q.1.kind == kLease).getLast? with
        | none =>
          simp [hg, mapLookup_insert_ne acc p.1.claimId cid p.2 (Ne.symm hid)]
        | some q =>
          simp [hg]
    · have hlb : (p.1.kind == kLease) = false := by
        cases hb : p.1.kind == kLease
        · rfl
        · exact (hl (beq_iff_eq.mp hb)).elim
      have hfold :
          (p :: rest).foldl
              (fun acc p => if p.1.kind == kLease then mapInsert acc p.1.claimId p.2 else acc) acc =
            rest.foldl
              (fun acc p => if p.1.kind == kLease then mapInsert acc p.1.claimId p.2 else acc) acc := by
        simp [hl]
      rw [hfold, ih acc hrest]
      have hfilter :
          ((p :: rest).filter fun q => q.1.claimId == cid && q.1.kind == kLease) =
            rest.filter fun q => q.1.claimId == cid && q.1.kind == kLease := by
        simp [hlb]
      rw [hfilter]

theorem old_slots_invariant_breaks :
    ∃ (slots : LiveSlots Nat) (key : Nat),
      slots.liveRows = slots.rows ∧
        ((slots.tombstone key).compact some).liveRows ≠
          ((slots.tombstone key).compact some).rows := by
  refine ⟨(LiveSlots.empty.insert 0 0), 0, ?_, ?_⟩ <;> decide

theorem nodeRetiredIn_append_unretired (nodes : List NodeRow) (row : NodeRow) (nid : NodeId)
    (hkind : (row.kind == kRetired) = false) :
    nodeRetiredIn (nodes ++ [row]) nid = nodeRetiredIn nodes nid := by
  simp [nodeRetiredIn_append, hkind]

theorem laterSameNodeKey_append_lt (nodes : List NodeRow) (added : NodeRow) (r : Nat)
    (row : NodeRow) (hlt : r < nodes.length) (hg : listGet? nodes r = some row) :
    laterSameNodeKey (nodes ++ [added]) r =
      (laterSameNodeKey nodes r || (row.nodeId == added.nodeId && row.kind == added.kind)) := by
  have hg' : listGet? (nodes ++ [added]) r = some row := by
    rw [listGet?_append_lt nodes added r hlt, hg]
  have hlen : (nodes ++ [added]).length = nodes.length + 1 := by simp
  have hany :
      (List.range nodes.length).any (fun i =>
          decide (r < i) &&
            match listGet? (nodes ++ [added]) i with
            | some later => later.nodeId == row.nodeId && later.kind == row.kind
            | none => false) =
        (List.range nodes.length).any (fun i =>
          decide (r < i) &&
            match listGet? nodes i with
            | some later => later.nodeId == row.nodeId && later.kind == row.kind
            | none => false) := by
    apply any_congr
    intro i hi
    have hi' : i < nodes.length := List.mem_range.mp hi
    simp [listGet?_append_lt nodes added i hi']
  have hgetLast : listGet? (nodes ++ [added]) nodes.length = some added :=
    listGet?_append_last nodes added
  have hlast :
      (decide (r < nodes.length) &&
          (match listGet? (nodes ++ [added]) nodes.length with
            | some later => later.nodeId == row.nodeId && later.kind == row.kind
            | none => false)) =
        (added.nodeId == row.nodeId && added.kind == row.kind) := by
    rw [hgetLast]
    simp [hlt]
  have hbeqId : (added.nodeId == row.nodeId) = (row.nodeId == added.nodeId) := by
    cases h1 : added.nodeId == row.nodeId
    · cases h2 : row.nodeId == added.nodeId
      · rfl
      · have : row.nodeId = added.nodeId := beq_iff_eq.mp h2
        simp [this] at h1
    · have : added.nodeId = row.nodeId := beq_iff_eq.mp h1
      simp [this]
  have hbeqK : (added.kind == row.kind) = (row.kind == added.kind) := by
    cases h1 : added.kind == row.kind
    · cases h2 : row.kind == added.kind
      · rfl
      · have : row.kind = added.kind := beq_iff_eq.mp h2
        simp [this] at h1
    · have : added.kind = row.kind := beq_iff_eq.mp h1
      simp [this]
  have hnew :
      laterSameNodeKey (nodes ++ [added]) r =
        ((List.range nodes.length).any (fun i =>
            decide (r < i) &&
              match listGet? (nodes ++ [added]) i with
              | some later => later.nodeId == row.nodeId && later.kind == row.kind
              | none => false) ||
          (decide (r < nodes.length) &&
            match listGet? (nodes ++ [added]) nodes.length with
            | some later => later.nodeId == row.nodeId && later.kind == row.kind
            | none => false)) := by
    simp [laterSameNodeKey, hg', hlen, List.range_succ, List.any_append]
  have hold :
      laterSameNodeKey nodes r =
        (List.range nodes.length).any (fun i =>
          decide (r < i) &&
            match listGet? nodes i with
            | some later => later.nodeId == row.nodeId && later.kind == row.kind
            | none => false) := by
    simp [laterSameNodeKey, hg]
  rw [hnew, hany, hlast, hbeqId, hbeqK, hold]

theorem laterSameNodeKey_append_last (nodes : List NodeRow) (added : NodeRow) :
    laterSameNodeKey (nodes ++ [added]) nodes.length = false := by
  have hget : listGet? (nodes ++ [added]) nodes.length = some added :=
    listGet?_append_last nodes added
  have hlen : (nodes ++ [added]).length = nodes.length + 1 := by simp
  have hany :
      (List.range (nodes.length + 1)).any (fun i =>
          decide (nodes.length < i) &&
            match listGet? (nodes ++ [added]) i with
            | some later => later.nodeId == added.nodeId && later.kind == added.kind
            | none => false) = false := by
    apply Bool.eq_false_iff.mpr
    intro hany
    have ⟨i, hi, hp⟩ := List.any_eq_true.mp hany
    have hi' : i < nodes.length + 1 := List.mem_range.mp hi
    have hlt : nodes.length < i := by
      simp at hp
      exact hp.1
    omega
  simpa [laterSameNodeKey, hget, hlen] using hany

theorem nodeRowActive_append_normal_lt (nodes : List NodeRow) (added : NodeRow) (r : Nat)
    (hkind : (added.kind == kRetired) = false) (hlt : r < nodes.length) :
    nodeRowActive (nodes ++ [added]) r =
      (nodeRowActive nodes r &&
        match listGet? nodes r with
        | some row => !(row.nodeId == added.nodeId && row.kind == added.kind)
        | none => false) := by
  cases hg : listGet? nodes r with
  | none =>
    have : listGet? (nodes ++ [added]) r = none := by
      rw [listGet?_append_lt nodes added r hlt, hg]
    simp [nodeRowActive, this, hg]
  | some row =>
    have hg' : listGet? (nodes ++ [added]) r = some row := by
      rw [listGet?_append_lt nodes added r hlt, hg]
    have hret := nodeRetiredIn_append_unretired nodes added row.nodeId hkind
    have hlat := laterSameNodeKey_append_lt nodes added r row hlt hg
    simp [nodeRowActive, hg, hg', hret, hlat]
    cases nodeRetiredIn nodes row.nodeId <;> cases laterSameNodeKey nodes r <;>
      cases hbeq : (row.nodeId == added.nodeId && row.kind == added.kind) <;>
        simp [hbeq]

theorem nodeRowActive_append_normal_last (nodes : List NodeRow) (added : NodeRow)
    (hkind : (added.kind == kRetired) = false)
    (hret : nodeRetiredIn nodes added.nodeId = false) :
    nodeRowActive (nodes ++ [added]) nodes.length = true := by
  have hget : listGet? (nodes ++ [added]) nodes.length = some added :=
    listGet?_append_last nodes added
  have hret' : nodeRetiredIn (nodes ++ [added]) added.nodeId = false := by
    simp [nodeRetiredIn_append_unretired nodes added added.nodeId hkind, hret]
  have hlat := laterSameNodeKey_append_last nodes added
  simp [nodeRowActive, hget, hret', hlat]

theorem activeNodeRows_append_normal (nodes : List NodeRow) (row : NodeRow)
    (hkind : (row.kind == kRetired) = false)
    (hret : nodeRetiredIn nodes row.nodeId = false) :
    activeNodeRows (nodes ++ [row]) =
      (activeNodeRows nodes).filter (fun off =>
          match listGet? nodes off with
          | some r => !(r.nodeId == row.nodeId && r.kind == row.kind)
          | none => false) ++
        [nodes.length] := by
  have hlen : (nodes ++ [row]).length = nodes.length + 1 := by simp
  have hlast := nodeRowActive_append_normal_last nodes row hkind hret
  unfold activeNodeRows
  rw [hlen, List.range_succ, List.filter_append]
  have hpref :
      (List.range nodes.length).filter (nodeRowActive (nodes ++ [row])) =
        ((List.range nodes.length).filter (nodeRowActive nodes)).filter (fun off =>
            match listGet? nodes off with
            | some r => !(r.nodeId == row.nodeId && r.kind == row.kind)
            | none => false) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro r hr
    have hlt : r < nodes.length := List.mem_range.mp hr
    have := nodeRowActive_append_normal_lt nodes row r hkind hlt
    simp [this, Bool.and_comm]
  have hlastF : List.filter (nodeRowActive (nodes ++ [row])) [nodes.length] =
      [nodes.length] := by
    simp [hlast]
  simp [hpref, hlastF]

theorem represents_tombstone [BEq K] [LawfulBEq K] (slots : LiveSlots K)
    (keyOf : Nat → Option K) (expected : List Nat) (key : K)
    (hrep : RepresentsSlots slots keyOf expected) :
    RepresentsSlots (slots.tombstone key) keyOf
      (expected.filter fun r => keyOf r != some key) := by
  have hwf := tombstone_preserves_wf slots keyOf key hrep.wf
  cases ho : slots.offset key with
  | none =>
    have hlook := offset_none_mapLookup slots keyOf key hrep.wf ho
    have htomb : slots.tombstone key = slots := tombstone_absent slots key hlook
    have heq : (expected.filter fun r => keyOf r != some key) = expected := by
      apply List.filter_eq_self.mpr
      intro r hr
      have hr' : r ∈ slots.liveRows := by simpa [hrep.liveRows] using hr
      by_cases hk : keyOf r = some key
      · have := live_key_unique slots keyOf hrep.wf key r hr' hk
        simp [ho] at this
      · exact bne_iff_ne.mpr hk
    refine ⟨by simpa [htomb] using hrep.wf, ?_, ?_⟩
    · simp [htomb, hrep.liveRows, heq]
    · intro k
      simpa [htomb, heq] using hrep.lookup k
  | some row =>
    have hlook : ∃ i, mapLookup slots.pos key = some i := by
      cases hl : mapLookup slots.pos key with
      | none =>
        simp [LiveSlots.offset, hl] at ho
      | some i =>
        exact ⟨i, rfl⟩
    rcases hlook with ⟨i, hi⟩
    have hfilter := tombstone_liveRows_filter slots keyOf key i hrep.wf hi
    have hrow : (listGet? slots.rows i).getD 0 = row := by
      have : listGet? slots.rows i = some row := by
        simpa [LiveSlots.offset, hi] using ho
      simp [this]
    have hliveT : (slots.tombstone key).liveRows = expected.filter fun r => r != row := by
      have := hfilter
      simp [hrep.liveRows, hrow] at this
      exact this
    have hkey : keyOf row = some key := by
      rcases offset_eq_live_row slots keyOf hrep.wf key row ho with ⟨_, _, _, _, hk⟩
      exact hk
    have huniq : ∀ r ∈ expected, keyOf r = some key → r = row := by
      intro r hr hkr
      have := represents_key_unique slots keyOf expected hrep r key hr hkr
      exact Option.some.inj (this.symm.trans ho)
    have heq : (expected.filter fun r => keyOf r != some key) =
        expected.filter fun r => r != row := by
      apply List.filter_congr
      intro r hr
      have hr' : r ∈ slots.liveRows := by simpa [hrep.liveRows] using hr
      by_cases hk : keyOf r = some key
      · have := live_key_unique slots keyOf hrep.wf key r hr' hk
        have hrowEq : row = r := by simpa [ho] using this
        simp [hrowEq, hk]
      · have hrowNe : r ≠ row := by
          intro e
          subst e
          exact hk (offset_key slots keyOf hrep.wf key r ho)
        rw [bne_iff_ne.mpr hk, bne_iff_ne.mpr hrowNe]
    refine ⟨hwf, by simpa [heq] using hliveT, ?_⟩
    intro k
    by_cases hk : k = key
    · subst hk
      have hnone : (slots.tombstone k).offset k = none := by
        simp [LiveSlots.offset, LiveSlots.tombstone, hi, mapLookup_remove_eq _ _ hrep.wf.keysNodup]
      have hfind := findKeyOffset_filter_self keyOf expected row k hkey huniq
      simp [hnone, heq, hfind]
    · have hoff := tombstone_offset_ne slots key k hk
      have hfind := findKeyOffset_filter_other keyOf expected row key k hkey hk
      simp [hoff, heq, hfind, hrep.lookup]

theorem nodeSlotKey_append_lt (nodes : List NodeRow) (row : NodeRow) (i : Nat)
    (h : i < nodes.length) :
    nodeSlotKey (nodes ++ [row]) i = nodeSlotKey nodes i := by
  simp [nodeSlotKey, listGet?_append_lt nodes row i h]

theorem activeNodeRows_lt (nodes : List NodeRow) (off : Nat)
    (h : off ∈ activeNodeRows nodes) : off < nodes.length :=
  ((activeNodeRows_mem nodes off).mp h).1

theorem represents_node_append (slots : LiveSlots (NodeId × Kind)) (nodes : List NodeRow)
    (row : NodeRow)
    (hrep : RepresentsSlots slots (nodeSlotKey nodes) (activeNodeRows nodes)) :
    RepresentsSlots slots (nodeSlotKey (nodes ++ [row])) (activeNodeRows nodes) := by
  have hkeyLive : ∀ i, i < slots.rows.length → slotLive slots i = true →
      nodeSlotKey (nodes ++ [row]) ((listGet? slots.rows i).getD 0) =
        nodeSlotKey nodes ((listGet? slots.rows i).getD 0) := by
    intro i hi hlive
    have hget : listGet? slots.rows i = some slots.rows[i] := List.getElem?_eq_getElem hi
    rcases hrep.wf.liveMapped i hi hlive with ⟨k, _, hk⟩
    have hkey : nodeSlotKey nodes slots.rows[i] = some k := by
      simpa [hget] using hk
    have hlt : slots.rows[i] < nodes.length := by
      cases hg : listGet? nodes slots.rows[i] with
      | none =>
        simp [nodeSlotKey, hg] at hkey
      | some _ =>
        exact (List.getElem?_eq_some_iff.mp hg).1
    simpa [hget] using nodeSlotKey_append_lt nodes row slots.rows[i] hlt
  refine ⟨?_, hrep.liveRows, ?_⟩
  · rcases hrep.wf with ⟨hlen, hkeys, hvals, hsound, hmapped⟩
    refine ⟨hlen, hkeys, hvals, ?_, ?_⟩
    · intro k i hlook
      have hs := hsound k i hlook
      refine ⟨hs.1, hs.2.1, ?_⟩
      have hkeq := hkeyLive i hs.1 hs.2.1
      simpa [hkeq] using hs.2.2
    · intro i hi hlive
      rcases hmapped i hi hlive with ⟨k, hlook, hk⟩
      refine ⟨k, hlook, ?_⟩
      have hkeq := hkeyLive i hi hlive
      simpa [hkeq] using hk
  · intro k
    have hold := hrep.lookup k
    have hfind :=
      findKeyOffset_congr (nodeSlotKey (nodes ++ [row])) (nodeSlotKey nodes)
        (activeNodeRows nodes) k
        (fun r hr => nodeSlotKey_append_lt nodes row r (activeNodeRows_lt nodes r hr))
    simpa [hfind] using hold

theorem bumpActiveNode_slots (idx : GraphIndex) (nodes : List NodeRow) (i : Nat)
    (expected : List Nat) (row : NodeRow)
    (hrep : RepresentsSlots idx.activeNodes (nodeSlotKey nodes) expected)
    (hget : listGet? nodes i = some row) :
    RepresentsSlots (bumpActiveNode idx nodes i).activeNodes (nodeSlotKey nodes)
      ((expected.filter fun r => nodeSlotKey nodes r != some (row.nodeId, row.kind)) ++ [i]) := by
  have htomb :=
    represents_tombstone idx.activeNodes (nodeSlotKey nodes) expected (row.nodeId, row.kind) hrep
  have hfresh : (idx.activeNodes.tombstone (row.nodeId, row.kind)).offset (row.nodeId, row.kind) =
      none := by
    cases hl : mapLookup idx.activeNodes.pos (row.nodeId, row.kind) with
    | none =>
      have htombEq := tombstone_absent idx.activeNodes (row.nodeId, row.kind) hl
      simp [htombEq, LiveSlots.offset, hl]
    | some p =>
      simp [LiveSlots.offset, LiveSlots.tombstone, hl,
        mapLookup_remove_eq _ _ hrep.wf.keysNodup]
  have hkey : nodeSlotKey nodes i = some (row.nodeId, row.kind) := by
    simp [nodeSlotKey, hget]
  have hins :=
    represents_insert (idx.activeNodes.tombstone (row.nodeId, row.kind)) (nodeSlotKey nodes)
      (expected.filter fun r => nodeSlotKey nodes r != some (row.nodeId, row.kind))
      (row.nodeId, row.kind) i htomb hfresh hkey
  simpa [bumpActiveNode, hget] using hins

def nodeKeyPred (nodes : List NodeRow) (nid : NodeId) (k : Kind) (off : Nat) : Bool :=
  match listGet? nodes off with
  | some r => !(r.nodeId == nid && r.kind == k)
  | none => false

theorem nodeSlotKey_ne_pred (nodes : List NodeRow) (nid : NodeId) (k : Kind) (off : Nat)
    (h : ∃ row, listGet? nodes off = some row) :
    (nodeSlotKey nodes off != some (nid, k)) = nodeKeyPred nodes nid k off := by
  rcases h with ⟨row, hget⟩
  simp [nodeSlotKey, nodeKeyPred, hget]
  by_cases hid : row.nodeId = nid
  · by_cases hk : row.kind = k
    · simp [hid, hk]
    · have hne : (row.kind == k) = false := beq_false_of_ne hk
      have hopt : (some (nid, row.kind) == some (nid, k)) = false := by
        simp [hk]
      simp [hid, hne, bne, hopt]
  · have hne : (row.nodeId == nid) = false := beq_false_of_ne hid
    have hopt : (some (row.nodeId, row.kind) == some (nid, k)) = false := by
      simp [hid]
    simp [hne, bne, hopt]

theorem nodeExistsIn_append (nodes : List NodeRow) (row : NodeRow) (nid : NodeId) :
    nodeExistsIn (nodes ++ [row]) nid = (nodeExistsIn nodes nid || (row.nodeId == nid)) := by
  simp [nodeExistsIn, List.any_append]

theorem nodeActiveIn_append_normal (nodes : List NodeRow) (row : NodeRow) (nid : NodeId)
    (hkind : (row.kind == kRetired) = false)
    (hret : nodeRetiredIn nodes row.nodeId = false) :
    nodeActiveIn (nodes ++ [row]) nid =
      (nodeActiveIn nodes nid || (nid == row.nodeId)) := by
  have hretN : nodeRetiredIn (nodes ++ [row]) nid = nodeRetiredIn nodes nid :=
    nodeRetiredIn_append_unretired nodes row nid hkind
  have hex := nodeExistsIn_append nodes row nid
  unfold nodeActiveIn
  rw [hex, hretN]
  by_cases hid : nid = row.nodeId
  · subst hid
    simp [hret]
  · have hbeq : (row.nodeId == nid) = false := beq_false_of_ne (Ne.symm hid)
    have hbeq' : (nid == row.nodeId) = false := beq_false_of_ne hid
    simp [hbeq, hbeq']

theorem nodeExists_append_nodes (s s' : GraphState) (p : List NodeRow)
    (h : s'.nodes = p ++ s.nodes) (n : NodeId) (hn : s.nodeExists n = true) :
    s'.nodeExists n = true := by
  simp only [GraphState.nodeExists, List.any_eq_true] at hn ⊢
  rcases hn with ⟨x, hx, hid⟩
  refine ⟨x, ?_, hid⟩
  simp [h, hx]

theorem reachable_edge_nodes_exist (g : GraphState) (h : Reachable g) :
    ∀ e ∈ g.edges, g.nodeExists e.srcNodeId = true ∧ g.nodeExists e.dstNodeId = true := by
  induction h with
  | init t0 =>
    intro e he
    simp [GraphState.init] at he
  | step s s' now op eid hs hstep ih =>
    intro e he
    have happ := step_is_append_only s s' now op eid hstep
    rcases happ.2.2.1 with ⟨pN, hpN⟩
    have hnodes : ∀ n, s.nodeExists n = true → s'.nodeExists n = true :=
      fun n hn => nodeExists_append_nodes s s' pN hpN n hn
    cases op with
    | recordEdge x src dst k =>
      have hEnds : s.nodeExists src = true ∧ s.nodeExists dst = true := by
        by_cases hk : k = kRetired
        · subst hk
          have hg := (recordEdge_retire_ok_iff s s' now x src dst eid).mp hstep
          have hsA : s.nodeActive src = true := hg.2.2.1
          have hdA : s.nodeActive dst = true := hg.2.2.2.1
          simp [GraphState.nodeActive] at hsA hdA
          exact ⟨hsA.1, hdA.1⟩
        · have hg := (recordEdge_unretired_ok_iff s s' now x src dst k eid hk).mp hstep
          have hsA : s.nodeActive src = true := hg.2.2.2.1
          have hdA : s.nodeActive dst = true := hg.2.2.2.2.1
          simp [GraphState.nodeActive] at hsA hdA
          exact ⟨hsA.1, hdA.1⟩
      have hs' : s'.edges =
          { eventId := eid, edgeId := x, srcNodeId := src, dstNodeId := dst, kind := k } ::
            s.edges := by
        by_cases hk : k = kRetired
        · subst hk
          have hg := (recordEdge_retire_ok_iff s s' now x src dst eid).mp hstep
          have heid : eid = s.lastEventId + 1 := hg.2.2.2.2.2.2.1
          simp [hg.2.2.2.2.2.2.2, heid]
        · have hg := (recordEdge_unretired_ok_iff s s' now x src dst k eid hk).mp hstep
          have heid : eid = s.lastEventId + 1 := hg.2.2.2.2.2.2.1
          simp [hg.2.2.2.2.2.2.2, heid]
      have he' : e ∈ s'.edges := he
      rw [hs'] at he'
      simp only [List.mem_cons] at he'
      rcases he' with rfl | hold
      · refine ⟨hnodes src hEnds.1, hnodes dst hEnds.2⟩
      · have := ih e hold
        exact ⟨hnodes _ this.1, hnodes _ this.2⟩
    | addKind k =>
      have hs' : s'.edges = s.edges := by
        rcases happ.2.2.2.1 with ⟨pE, hpE⟩
        unfold step at hstep
        dsimp only at hstep
        split at hstep; · contradiction
        split at hstep; · contradiction
        split at hstep; · contradiction
        simp only [Except.ok.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨_, rfl⟩
        rfl
      have := ih e (by simpa [hs'] using he)
      exact ⟨hnodes _ this.1, hnodes _ this.2⟩
    | retireKind k =>
      have hs' : s'.edges = s.edges := by
        unfold step at hstep
        dsimp only at hstep
        split at hstep; · contradiction
        split at hstep; · contradiction
        split at hstep; · contradiction
        simp only [Except.ok.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨_, rfl⟩
        rfl
      have := ih e (by simpa [hs'] using he)
      exact ⟨hnodes _ this.1, hnodes _ this.2⟩
    | recordNode nid k val =>
      have hs' : s'.edges = s.edges := by
        have hg := (recordNode_ok_iff s s' now nid k val eid).mp hstep
        simp [hg.2.2.2.2.2.2]
      have := ih e (by simpa [hs'] using he)
      exact ⟨hnodes _ this.1, hnodes _ this.2⟩
    | acquireClaim nid holder exp cid =>
      have hs' : s'.edges = s.edges := by
        unfold step at hstep
        dsimp only at hstep
        split at hstep; · contradiction
        split at hstep; · contradiction
        split at hstep; · contradiction
        split at hstep; · contradiction
        split at hstep; · contradiction
        simp only [Except.ok.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨_, rfl⟩
        rfl
      have := ih e (by simpa [hs'] using he)
      exact ⟨hnodes _ this.1, hnodes _ this.2⟩
    | retireClaim cid =>
      have hs' : s'.edges = s.edges := by
        unfold step at hstep
        dsimp only at hstep
        split at hstep; · contradiction
        next old hlease =>
          split at hstep; · contradiction
          simp only [Except.ok.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨_, rfl⟩
          rfl
      have := ih e (by simpa [hs'] using he)
      exact ⟨hnodes _ this.1, hnodes _ this.2⟩
    | transferClaim oldCid newHolder newExp newCid =>
      have hs' : s'.edges = s.edges := by
        unfold step at hstep
        dsimp only at hstep
        split at hstep; · contradiction
        next old hlease =>
          split at hstep; · contradiction
          split at hstep; · contradiction
          split at hstep; · contradiction
          split at hstep; · contradiction
          split at hstep; · contradiction
          simp only [Except.ok.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨_, rfl⟩
          rfl
      have := ih e (by simpa [hs'] using he)
      exact ⟨hnodes _ this.1, hnodes _ this.2⟩

theorem activeEdgeRows_append_node_normal (nodes : List NodeRow) (edges : List EdgeRow)
    (row : NodeRow) (hkind : (row.kind == kRetired) = false)
    (hret : nodeRetiredIn nodes row.nodeId = false)
    (hkeep : ∀ e ∈ edges, (e.srcNodeId = row.nodeId ∨ e.dstNodeId = row.nodeId) →
      nodeActiveIn nodes row.nodeId = true) :
    activeEdgeRows (nodes ++ [row]) edges = activeEdgeRows nodes edges := by
  unfold activeEdgeRows
  apply List.filter_congr
  intro r hr
  have hlt : r < edges.length := List.mem_range.mp hr
  cases hg : listGet? edges r with
  | none =>
    simp [edgeRowActive, hg]
  | some e =>
    have hsrc := nodeActiveIn_append_normal nodes row e.srcNodeId hkind hret
    have hdst := nodeActiveIn_append_normal nodes row e.dstNodeId hkind hret
    have hmem : e ∈ edges := mem_of_listGet? edges r e hg
    have hsrcEq : nodeActiveIn (nodes ++ [row]) e.srcNodeId = nodeActiveIn nodes e.srcNodeId := by
      rw [hsrc]
      by_cases hid : e.srcNodeId = row.nodeId
      · have := hkeep e hmem (Or.inl hid)
        simp [hid, this]
      · simp [hid]
    have hdstEq : nodeActiveIn (nodes ++ [row]) e.dstNodeId = nodeActiveIn nodes e.dstNodeId := by
      rw [hdst]
      by_cases hid : e.dstNodeId = row.nodeId
      · have := hkeep e hmem (Or.inr hid)
        simp [hid, this]
      · simp [hid]
    simp [edgeRowActive, hg, hsrcEq, hdstEq]

theorem liveLeaseRows_nodeRetired_eq (claims : List ClaimRow) (nr nr' : NodeId → Bool)
    (h : ∀ nid, nr' nid = nr nid) :
    liveLeaseRows claims nr' = liveLeaseRows claims nr := by
  unfold liveLeaseRows
  apply List.filter_congr
  intro r _
  cases hg : listGet? claims r with
  | none =>
    simp [leaseRowLive, hg]
  | some row =>
    simp [leaseRowLive, hg, h row.nodeId]

def recordNodeRow (ev : EventRow) (nid : NodeId) (k : Kind) (val : Option String) : NodeRow :=
  { eventId := ev.eventId, nodeId := nid, kind := k, value := val }

theorem applyChecked_recordNode_eq (s : RecState) (ev : EventRow) (nid : NodeId) (k : Kind)
    (val : Option String) :
    applyChecked s ev (.recordNode nid k val) =
      { s with
        events := s.events ++ [ev]
        nodes := s.nodes ++ [recordNodeRow ev nid k val]
        index :=
          sealChanges
            { s with
              events := s.events ++ [ev]
              nodes := s.nodes ++ [recordNodeRow ev nid k val]
              index :=
                noteNode (noteEvent s.index ev)
                  (s.nodes ++ [recordNodeRow ev nid k val]) s.edges s.claims s.nodes.length } } := by
  unfold applyChecked recordNodeRow
  simp

theorem bumpActiveNode_stable (idx : GraphIndex) (nodes : List NodeRow) (i : Nat) :
    (bumpActiveNode idx nodes i).kinds = idx.kinds ∧
      (bumpActiveNode idx nodes i).nodeExists = idx.nodeExists ∧
        (bumpActiveNode idx nodes i).retiredNodes = idx.retiredNodes ∧
          (bumpActiveNode idx nodes i).edgeExists = idx.edgeExists ∧
            (bumpActiveNode idx nodes i).retiredEdges = idx.retiredEdges ∧
              (bumpActiveNode idx nodes i).activeEdges = idx.activeEdges ∧
                (bumpActiveNode idx nodes i).edgesFrom = idx.edgesFrom ∧
                  (bumpActiveNode idx nodes i).edgesTo = idx.edgesTo ∧
                    (bumpActiveNode idx nodes i).claimExists = idx.claimExists ∧
                      (bumpActiveNode idx nodes i).retiredClaims = idx.retiredClaims ∧
                        (bumpActiveNode idx nodes i).claimLease = idx.claimLease ∧
                          (bumpActiveNode idx nodes i).claimHistory = idx.claimHistory ∧
                            (bumpActiveNode idx nodes i).liveLeases = idx.liveLeases ∧
                              (bumpActiveNode idx nodes i).leasesByNode = idx.leasesByNode ∧
                                (bumpActiveNode idx nodes i).changesAt = idx.changesAt := by
  unfold bumpActiveNode
  cases h : listGet? nodes i with
  | none =>
    simp [h]
  | some row =>
    simp [h]

theorem noteNode_normal_eq (idx : GraphIndex) (nodes : List NodeRow) (edges : List EdgeRow)
    (claims : List ClaimRow) (i : Nat) (row : NodeRow)
    (hget : listGet? nodes i = some row)
    (hkind : (row.kind == kRetired) = false)
    (hret : listContains idx.retiredNodes row.nodeId = false) :
    noteNode idx nodes edges claims i =
      bumpActiveNode
        { idx with
          nodeExists := setInsert idx.nodeExists row.nodeId
          nodeIdsOldest :=
            if listContains idx.nodeExists row.nodeId then idx.nodeIdsOldest
            else idx.nodeIdsOldest ++ [row.nodeId]
          nodeHistory := pushListMap idx.nodeHistory row.nodeId i
          carriedKinds :=
            match mapLookup idx.carriedKinds row.nodeId with
            | none => mapInsert idx.carriedKinds row.nodeId [row.kind]
            | some ks => mapInsert idx.carriedKinds row.nodeId (setInsert ks row.kind) }
        nodes i := by
  have hret' :
      listContains
          ({ idx with
            nodeExists := setInsert idx.nodeExists row.nodeId
            nodeIdsOldest :=
              if listContains idx.nodeExists row.nodeId then idx.nodeIdsOldest
              else idx.nodeIdsOldest ++ [row.nodeId]
            nodeHistory := pushListMap idx.nodeHistory row.nodeId i
            carriedKinds :=
              match mapLookup idx.carriedKinds row.nodeId with
              | none => mapInsert idx.carriedKinds row.nodeId [row.kind]
              | some ks => mapInsert idx.carriedKinds row.nodeId (setInsert ks row.kind) }).retiredNodes
          row.nodeId = false := by
    simpa using hret
  have hk : row.kind ≠ kRetired := by
    intro heq
    simp [heq] at hkind
  unfold noteNode
  simp [hget, hk, hret']

theorem changesAt_push_node (g : GraphState) (row : NodeRow) (eid : EventId)
    (hrow : row.eventId = g.lastEventId + 1)
    (hv : ∀ r ∈ g.vocab, r.eventId ≠ g.lastEventId + 1)
    (hn : ∀ r ∈ g.nodes, r.eventId ≠ g.lastEventId + 1)
    (he : ∀ r ∈ g.edges, r.eventId ≠ g.lastEventId + 1)
    (hc : ∀ r ∈ g.claims, r.eventId ≠ g.lastEventId + 1) :
    ({ g with nodes := row :: g.nodes }).changesAt eid =
      if eid = g.lastEventId + 1 then [Change.node row] else g.changesAt eid := by
  unfold GraphState.changesAt
  by_cases hid : eid = g.lastEventId + 1
  · subst hid
    have hvf : g.vocab.filter (fun r => r.eventId == g.lastEventId + 1) = [] :=
      filter_event_none _ _ _ hv
    have hnf := filter_event_cons_eq (fun r : NodeRow => r.eventId) row g.nodes
      (g.lastEventId + 1) hrow hn
    have hef : g.edges.filter (fun r => r.eventId == g.lastEventId + 1) = [] :=
      filter_event_none _ _ _ he
    have hcf : g.claims.filter (fun r => r.eventId == g.lastEventId + 1) = [] :=
      filter_event_none _ _ _ hc
    simp [hvf, hnf, hef, hcf]
  · have hne : row.eventId ≠ eid := by
      intro heq
      exact hid (heq.symm.trans hrow)
    have hnf := filter_event_cons_ne (fun r : NodeRow => r.eventId) row g.nodes eid hne
    simp [hid, hnf]

theorem nodeByIdRows_append_normal (nodes : List NodeRow) (row : NodeRow) (nid : NodeId)
    (hkind : (row.kind == kRetired) = false)
    (hret : nodeRetiredIn nodes row.nodeId = false) :
    nodeByIdRows (nodes ++ [row]) nid =
      if nid == row.nodeId then
        (nodeByIdRows nodes nid).filter (fun off =>
            match listGet? nodes off with
            | some r => r.kind != row.kind
            | none => true) ++
          [nodes.length]
      else
        nodeByIdRows nodes nid := by
  have hrows := activeNodeRows_append_normal nodes row hkind hret
  unfold nodeByIdRows
  rw [hrows, List.filter_append]
  by_cases hid : nid = row.nodeId
  · subst hid
    simp
    have hlast : listGet? (nodes ++ [row]) nodes.length = some row :=
      listGet?_append_last nodes row
    simp [hlast]
    have hpref :
        ((activeNodeRows nodes).filter (fun off =>
            match listGet? nodes off with
            | some r => !(r.nodeId == row.nodeId && r.kind == row.kind)
            | none => false)).filter (fun off =>
            match listGet? (nodes ++ [row]) off with
            | some r => r.nodeId == row.nodeId
            | none => false) =
          ((activeNodeRows nodes).filter (fun off =>
            match listGet? nodes off with
            | some r => r.nodeId == row.nodeId
            | none => false)).filter (fun off =>
            match listGet? nodes off with
            | some r => r.kind != row.kind
            | none => true) := by
      rw [List.filter_filter, List.filter_filter]
      apply List.filter_congr
      intro off hoff
      have hlt := activeNodeRows_lt nodes off hoff
      cases hg : listGet? nodes off with
      | none =>
        simp [listGet?_append_lt nodes row off hlt, hg]
      | some r =>
        have hget' : listGet? (nodes ++ [row]) off = some r := by
          simpa [listGet?_append_lt nodes row off hlt] using hg
        simp [hget', hg]
        by_cases hidr : r.nodeId = row.nodeId
        · by_cases hkr : r.kind = row.kind
          · have hne : (r.kind != row.kind) = false := by simp [hkr]
            simp [hidr, hkr, hne]
          · have hne : (r.kind != row.kind) = true := by simp [hkr]
            have hnand : (!(true && (r.kind == row.kind))) = true := by
              simp [hkr]
            simp [hidr, hne, hnand, hkr]
        · have hneId : (r.nodeId == row.nodeId) = false := beq_false_of_ne hidr
          simp [hneId]
    simpa [List.filter_filter] using hpref
  · have hbeq : (nid == row.nodeId) = false := beq_false_of_ne hid
    simp [hbeq]
    have hlast : listGet? (nodes ++ [row]) nodes.length = some row :=
      listGet?_append_last nodes row
    have hlastF :
        (match listGet? (nodes ++ [row]) nodes.length with
          | some r => r.nodeId == nid
          | none => false) = false := by
      have : (row.nodeId == nid) = false := beq_false_of_ne (Ne.symm hid)
      simp [hlast, this]
    have hlastDrop :
        ([nodes.length].filter fun off =>
            match listGet? (nodes ++ [row]) off with
            | some r => r.nodeId == nid
            | none => false) = [] := by
      simp [hlastF]
    rw [hlastDrop, List.append_nil]
    apply List.filter_congr
    intro off hoff
    have hlt := activeNodeRows_lt nodes off hoff
    cases hg : listGet? nodes off with
    | none =>
      simp [listGet?_append_lt nodes row off hlt, hg]
    | some r =>
      have hget' : listGet? (nodes ++ [row]) off = some r := by
        simpa [listGet?_append_lt nodes row off hlt] using hg
      simp [hget', hg]
      by_cases hidr : r.nodeId = nid
      · have hne : r.nodeId ≠ row.nodeId := by
          intro heq
          exact hid (hidr.symm.trans heq)
        intro _
        have hne' : r.nodeId ≠ row.nodeId := by
          rw [hidr]
          exact hid
        exact Or.inl hne'
      · simp [hidr]

theorem bumpActiveNode_byId (idx : GraphIndex) (nodes : List NodeRow) (i : Nat)
    (nid : NodeId) (row : NodeRow) (hget : listGet? nodes i = some row) :
    (mapLookup (bumpActiveNode idx nodes i).activeNodesById nid).getD [] =
      if row.nodeId == nid then
        (((mapLookup idx.activeNodesById row.nodeId).getD []).filter fun item =>
            match listGet? nodes item with
            | some r => r.kind != row.kind
            | none => true) ++ [i]
      else
        (mapLookup idx.activeNodesById nid).getD [] := by
  unfold bumpActiveNode
  simp [hget]
  by_cases hid : row.nodeId = nid
  · subst hid
    simp [mapLookup_insert_eq]
  · have hne : nid ≠ row.nodeId := Ne.symm hid
    have hbeq : (row.nodeId == nid) = false := beq_false_of_ne hid
    have hlook := mapLookup_insert_ne idx.activeNodesById row.nodeId nid
      ((((mapLookup idx.activeNodesById row.nodeId).getD []).filter fun item =>
          match listGet? nodes item with
          | some r => r.kind != row.kind
          | none => true) ++ [i]) hne
    have hneIf : ¬ row.nodeId = nid := hid
    simp [hneIf, hlook]

theorem recordNode_normal_preserves (s : RecState) (now : Timestamp) (nid : NodeId)
    (k : Kind) (val : Option String) (eventId : EventId) (g' : GraphState)
    (hk : k ≠ kRetired)
    (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s)
    (hstep : step (toCore s) now (.recordNode nid k val) = .ok (eventId, g')) :
    IndexRepresents (applyChecked s (nextEventRec s now) (.recordNode nid k val)) ∧
      toCore (applyChecked s (nextEventRec s now) (.recordNode nid k val)) = g' := by
  let ev := nextEventRec s now
  let row := recordNodeRow ev nid k val
  let s' := applyChecked s ev (.recordNode nid k val)
  have hg := (recordNode_ok_iff (toCore s) g' now nid k val eventId).mp hstep
  have hev : ev = nextEvent (toCore s) now := nextEventRec_eq s now
  have hrowCore :
      row =
        { eventId := (toCore s).lastEventId + 1, nodeId := nid, kind := k, value := val } := by
    simp [row, recordNodeRow, ev, nextEventRec, lastEventId_toCore]
  have hcore : toCore s' = g' := by
    have hs' := applyChecked_recordNode_eq s ev nid k val
    simp [s', hs', hg.2.2.2.2.2.2, toCore, reverse_append_row, hev, row, recordNodeRow, ev,
      nextEvent, hrowCore]
  let nodes' := s.nodes ++ [row]
  let idx0 := noteEvent s.index ev
  let idx1 : GraphIndex :=
    { idx0 with
      nodeExists := setInsert idx0.nodeExists row.nodeId
      nodeIdsOldest :=
        if listContains idx0.nodeExists row.nodeId then idx0.nodeIdsOldest
        else idx0.nodeIdsOldest ++ [row.nodeId]
      nodeHistory := pushListMap idx0.nodeHistory row.nodeId s.nodes.length
      carriedKinds :=
        match mapLookup idx0.carriedKinds row.nodeId with
        | none => mapInsert idx0.carriedKinds row.nodeId [row.kind]
        | some ks => mapInsert idx0.carriedKinds row.nodeId (setInsert ks row.kind) }
  have hget : listGet? nodes' s.nodes.length = some row := listGet?_append_last s.nodes row
  have hkindB : (row.kind == kRetired) = false := by
    simp [row, recordNodeRow, hk]
  have hne := noteEvent_stable s.index ev
  have hsets0 : SetsRepresent idx0 (toCore s) := by
    rcases hrep.2.2.2.1 with ⟨a, b, c, d, e, f⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n; simpa [idx0, noteEvent_nodeExists] using a n
    · intro n; simpa [idx0, noteEvent_retiredNodes] using b n
    · intro e; simpa [idx0, noteEvent_edgeExists] using c e
    · intro e; simpa [idx0, noteEvent_retiredEdges] using d e
    · intro cid; simpa [idx0, noteEvent_claimExists] using e cid
    · intro cid; simpa [idx0, noteEvent_retiredClaims] using f cid
  have hretB : listContains idx0.retiredNodes row.nodeId = false := by
    have := hsets0.2.1 row.nodeId
    have hretC : (toCore s).nodeRetired row.nodeId = false := by
      simpa [row, recordNodeRow] using hg.2.2.1
    simpa [this] using hretC
  have hnote : noteNode idx0 nodes' s.edges s.claims s.nodes.length =
      bumpActiveNode idx1 nodes' s.nodes.length := by
    have := noteNode_normal_eq idx0 nodes' s.edges s.claims s.nodes.length row hget hkindB hretB
    simpa [idx1] using this
  have hretIn : nodeRetiredIn s.nodes row.nodeId = false := by
    have := nodeRetiredIn_toCore s row.nodeId
    have hretC : (toCore s).nodeRetired row.nodeId = false := by
      simpa [row, recordNodeRow] using hg.2.2.1
    simpa [this] using hretC
  have hkeep : ∀ e ∈ s.edges, (e.srcNodeId = row.nodeId ∨ e.dstNodeId = row.nodeId) →
      nodeActiveIn s.nodes row.nodeId = true := by
    intro e he htouch
    by_cases hact : nodeActiveIn s.nodes row.nodeId = true
    · exact hact
    · have hactF : nodeActiveIn s.nodes row.nodeId = false := by
        cases hb : nodeActiveIn s.nodes row.nodeId
        · rfl
        · exact (hact hb).elim
      have hexF : nodeExistsIn s.nodes row.nodeId = false := by
        simp [nodeActiveIn, hretIn] at hactF
        exact hactF
      have hends := reachable_edge_nodes_exist (toCore s) hreach e (by
        simpa [toCore] using List.mem_reverse.mpr he)
      have hexC : (toCore s).nodeExists row.nodeId = true := by
        rcases htouch with hs | hd
        · simpa [hs] using hends.1
        · simpa [hd] using hends.2
      have : nodeExistsIn s.nodes row.nodeId = true := by
        simpa [nodeExistsIn_toCore] using hexC
      simp [hexF] at this
  have hrowsN : activeNodeRows nodes' =
      (activeNodeRows s.nodes).filter (nodeKeyPred s.nodes row.nodeId row.kind) ++
        [s.nodes.length] := by
    have := activeNodeRows_append_normal s.nodes row hkindB hretIn
    have hcongr :
        (activeNodeRows s.nodes).filter (fun off =>
            match listGet? s.nodes off with
            | some r => !(r.nodeId == row.nodeId && r.kind == row.kind)
            | none => false) =
          (activeNodeRows s.nodes).filter (nodeKeyPred s.nodes row.nodeId row.kind) := by
      apply List.filter_congr
      intro off _
      rfl
    simp [nodes']
    rw [this, hcongr]
  have hrowsE : activeEdgeRows nodes' s.edges = activeEdgeRows s.nodes s.edges :=
    activeEdgeRows_append_node_normal s.nodes s.edges row hkindB hretIn hkeep
  have hslots0 :
      RepresentsSlots idx0.activeNodes (nodeSlotKey nodes') (activeNodeRows s.nodes) := by
    have hold := hrep.2.1.1
    have happ := represents_node_append s.index.activeNodes s.nodes row hold
    simpa [idx0, hne.2.2.2.1, nodes'] using happ
  have hslots1 :
      RepresentsSlots idx1.activeNodes (nodeSlotKey nodes') (activeNodeRows s.nodes) := by
    simpa [idx1] using hslots0
  have hbumpSlots :=
    bumpActiveNode_slots idx1 nodes' s.nodes.length (activeNodeRows s.nodes) row hslots1 hget
  have hpredEq :
      (activeNodeRows s.nodes).filter
          (fun r => nodeSlotKey nodes' r != some (row.nodeId, row.kind)) =
        (activeNodeRows s.nodes).filter (nodeKeyPred s.nodes row.nodeId row.kind) := by
    apply List.filter_congr
    intro off hoff
    have hlt := activeNodeRows_lt s.nodes off hoff
    have ⟨r0, hget0⟩ := activeNodeRows_get s.nodes off hoff
    have hget' : listGet? nodes' off = some r0 := by
      simpa [nodes', listGet?_append_lt s.nodes row off hlt] using hget0
    have h1 := nodeSlotKey_ne_pred nodes' row.nodeId row.kind off ⟨r0, hget'⟩
    have h2 : nodeKeyPred nodes' row.nodeId row.kind off =
        nodeKeyPred s.nodes row.nodeId row.kind off := by
      simp [nodeKeyPred, hget', hget0]
    simpa [h2] using h1
  let sNote : RecState :=
    { s with
      events := s.events ++ [ev]
      nodes := nodes'
      index := noteNode idx0 nodes' s.edges s.claims s.nodes.length }
  have hs' : s' = { sNote with index := sealChanges sNote } := by
    have := applyChecked_recordNode_eq s ev nid k val
    simp [s', sNote, nodes', idx0, row, this]
  have hb := bumpActiveNode_stable idx1 nodes' s.nodes.length
  have hkinds : KindsRepresent s'.index (toCore s') := by
    have hto : (toCore s').vocab = (toCore s).vocab := by
      simp [hcore, hg.2.2.2.2.2.2]
    have hkd : s'.index.kinds = s.index.kinds := by
      rw [hs']
      simp [sealChanges_kinds_eq]
      change sNote.index.kinds = s.index.kinds
      simp [sNote, hnote]
      rw [hb.1]
      simp [idx1, idx0, noteEvent_kinds]
    intro kk
    have hold := hrep.1 kk
    have hex : (toCore s').kindExists kk = (toCore s).kindExists kk := by
      simp [GraphState.kindExists, hto]
    have hret : (toCore s').kindRetired kk = (toCore s).kindRetired kk := by
      simp [GraphState.kindRetired, hto]
    simp [hkd, hex, hret, hold]
  have hslots : SlotsRepresentIndex s'.index s' := by
    have hnodes : s'.nodes = nodes' := by
      simp [hs', sNote]
    have hedges : s'.edges = s.edges := by
      simp [hs', sNote]
    refine ⟨?_, ?_⟩
    · have hact : s'.index.activeNodes =
          (bumpActiveNode idx1 nodes' s.nodes.length).activeNodes := by
        rw [hs']
        simp [sealChanges_activeNodes, sNote, hnote]
      rw [hact, hnodes, hrowsN]
      simpa [hpredEq] using hbumpSlots
    · have hold := hrep.2.1.2
      have hact : s'.index.activeEdges = s.index.activeEdges := by
        rw [hs']
        simp [sealChanges_activeEdges]
        change sNote.index.activeEdges = s.index.activeEdges
        simp [sNote, hnote]
        rw [hb.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_field_activeEdges]
      simpa [hnodes, hedges, hrowsE, hact] using hold
  have hsets : SetsRepresent s'.index (toCore s') := by
    have hnodesC : (toCore s').nodes = row :: (toCore s).nodes := by
      simp [hcore, hg.2.2.2.2.2.2, hrowCore]
    have hedgesC : (toCore s').edges = (toCore s).edges := by
      simp [hcore, hg.2.2.2.2.2.2]
    have hclaimsC : (toCore s').claims = (toCore s).claims := by
      simp [hcore, hg.2.2.2.2.2.2]
    have hold := hrep.2.2.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      have hx : (toCore s').nodeExists n = (row.nodeId == n || (toCore s).nodeExists n) := by
        simp [GraphState.nodeExists, hnodesC, List.any_cons]
      have hf : s'.index.nodeExists = setInsert s.index.nodeExists row.nodeId := by
        rw [hs']
        simp [sealChanges_nodeExists]
        change sNote.index.nodeExists = setInsert s.index.nodeExists row.nodeId
        simp [sNote, hnote]
        rw [hb.2.1]
        simp [idx1, idx0, noteEvent_nodeExists]
      have hset := setInsert_contains s.index.nodeExists row.nodeId n
      rw [hf, hx, hset, hold.1 n]
      exact Bool.or_comm _ _
    · intro n
      have hx : (toCore s').nodeRetired n = (toCore s).nodeRetired n := by
        have hk' : row.kind ≠ kRetired := by
          simp [row, recordNodeRow, hk]
        simp [GraphState.nodeRetired, hnodesC, hk']
      have hf : s'.index.retiredNodes = s.index.retiredNodes := by
        rw [hs']
        simp [sealChanges_retiredNodes]
        change sNote.index.retiredNodes = s.index.retiredNodes
        simp [sNote, hnote]
        rw [hb.2.2.1]
        simp [idx1, idx0, noteEvent_retiredNodes]
      rw [hf, hx]
      exact hold.2.1 n
    · intro e
      have hx : (toCore s').edgeExists e = (toCore s).edgeExists e := by
        simp [GraphState.edgeExists, hedgesC]
      have hf : s'.index.edgeExists = s.index.edgeExists := by
        rw [hs']
        simp [sealChanges_edgeExists]
        change sNote.index.edgeExists = s.index.edgeExists
        simp [sNote, hnote]
        rw [hb.2.2.2.1]
        simp [idx1, idx0, noteEvent_edgeExists]
      rw [hf, hx]
      exact hold.2.2.1 e
    · intro e
      have hx : (toCore s').edgeRetired e = (toCore s).edgeRetired e := by
        simp [GraphState.edgeRetired, hedgesC]
      have hf : s'.index.retiredEdges = s.index.retiredEdges := by
        rw [hs']
        simp [sealChanges_retiredEdges]
        change sNote.index.retiredEdges = s.index.retiredEdges
        simp [sNote, hnote]
        rw [hb.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_retiredEdges]
      rw [hf, hx]
      exact hold.2.2.2.1 e
    · intro cid
      have hx : (toCore s').claimExists cid = (toCore s).claimExists cid := by
        simp [GraphState.claimExists, hclaimsC]
      have hf : s'.index.claimExists = s.index.claimExists := by
        rw [hs']
        simp [sealChanges_claimExists]
        change sNote.index.claimExists = s.index.claimExists
        simp [sNote, hnote]
        rw [hb.2.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_claimExists]
      rw [hf, hx]
      exact hold.2.2.2.2.1 cid
    · intro cid
      have hx : (toCore s').claimRetired cid = (toCore s).claimRetired cid := by
        simp [GraphState.claimRetired, hclaimsC]
      have hf : s'.index.retiredClaims = s.index.retiredClaims := by
        rw [hs']
        simp [sealChanges_retiredClaims]
        change sNote.index.retiredClaims = s.index.retiredClaims
        simp [sNote, hnote]
        rw [hb.2.2.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_retiredClaims]
      rw [hf, hx]
      exact hold.2.2.2.2.2 cid
  have hclaims : ClaimsRepresent s'.index s' := by
    have hnr : (toCore s').nodeRetired = (toCore s).nodeRetired := by
      funext n
      simp [hcore, hg.2.2.2.2.2.2, GraphState.nodeRetired, hk]
    have hcl : s'.claims = s.claims := by
      simp [hs', sNote]
    rcases hrep.2.2.2.2.1 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro cid
      have hf : s'.index.claimExists = s.index.claimExists := by
        rw [hs']
        simp [sealChanges_claimExists]
        change sNote.index.claimExists = s.index.claimExists
        simp [sNote, hnote]
        rw [hb.2.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_claimExists]
      have hx : (toCore s').claimExists cid = (toCore s).claimExists cid := by
        simp [hcore, hg.2.2.2.2.2.2, GraphState.claimExists]
      rw [hf, hx]
      exact h1 cid
    · intro cid
      have hf : s'.index.retiredClaims = s.index.retiredClaims := by
        rw [hs']
        simp [sealChanges_retiredClaims]
        change sNote.index.retiredClaims = s.index.retiredClaims
        simp [sNote, hnote]
        rw [hb.2.2.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_retiredClaims]
      have hx : (toCore s').claimRetired cid = (toCore s).claimRetired cid := by
        simp [hcore, hg.2.2.2.2.2.2, GraphState.claimRetired]
      rw [hf, hx]
      exact h2 cid
    · intro cid
      have hf : s'.index.claimLease = s.index.claimLease := by
        rw [hs']
        simp [sealChanges_claimLease]
        change sNote.index.claimLease = s.index.claimLease
        simp [sNote, hnote]
        rw [hb.2.2.2.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_claimLease]
      have hx : (toCore s').claimLease cid = (toCore s).claimLease cid := by
        simp [hcore, hg.2.2.2.2.2.2, GraphState.claimLease]
      have hrowEq : claimLeaseRow s'.claims s'.index cid = claimLeaseRow s.claims s.index cid := by
        simp [claimLeaseRow, hf, hcl]
      rw [hrowEq, hx]
      exact h3 cid
    · intro n
      have hf : s'.index.claimHistory = s.index.claimHistory := by
        rw [hs']
        simp [sealChanges_claimHistory]
        change sNote.index.claimHistory = s.index.claimHistory
        simp [sNote, hnote]
        rw [hb.2.2.2.2.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_claimHistory]
      have hx : claimHistoryOffsets s'.claims n = claimHistoryOffsets s.claims n := by
        simp [hcl]
      rw [hf, hx]
      exact h4 n
    · have hf : s'.index.liveLeases = s.index.liveLeases := by
        rw [hs']
        simp [sealChanges_liveLeases]
        change sNote.index.liveLeases = s.index.liveLeases
        simp [sNote, hnote]
        rw [hb.2.2.2.2.2.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_liveLeases]
      simpa [LeasesCanonical, hf, hcl, hnr] using h5
    · intro cid i hlook
      have hf : s'.index.claimLease = s.index.claimLease := by
        rw [hs']
        simp [sealChanges_claimLease]
        change sNote.index.claimLease = s.index.claimLease
        simp [sNote, hnote]
        rw [hb.2.2.2.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_claimLease]
      have : mapLookup s.index.claimLease cid = some i := by
        simpa [hf] using hlook
      simpa [hcl] using h6 cid i this
    · intro n
      have hf : s'.index.leasesByNode = s.index.leasesByNode := by
        rw [hs']
        simp [sealChanges_leasesByNode]
        change sNote.index.leasesByNode = s.index.leasesByNode
        simp [sNote, hnote]
        rw [hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        simp [idx1, idx0, noteEvent_leasesByNode]
      have hx : leaseNodeRows s'.claims (toCore s').nodeRetired n =
          leaseNodeRows s.claims (toCore s).nodeRetired n := by
        simp [hcl, hnr]
      rw [hf, hx]
      exact h7 n
  have hfrom : EdgesFromRepresent s'.index s' := by
    intro n
    have hold := hrep.2.2.2.2.2.1 n
    have hf : s'.index.edgesFrom = s.index.edgesFrom := by
      rw [hs']
      simp [sealChanges_edgesFrom]
      change sNote.index.edgesFrom = s.index.edgesFrom
      simp [sNote, hnote]
      rw [hb.2.2.2.2.2.2.1]
      simp [idx1, idx0, noteEvent_edgesFrom]
    have hnodes : s'.nodes = nodes' := by simp [hs', sNote]
    have hedges : s'.edges = s.edges := by simp [hs', sNote]
    have hrows : edgeFromRows nodes' s.edges n = edgeFromRows s.nodes s.edges n := by
      simp [edgeFromRows, hrowsE]
    simpa [hf, hnodes, hedges, hrows] using hold
  have hto : EdgesToRepresent s'.index s' := by
    intro n
    have hold := hrep.2.2.2.2.2.2.1 n
    have hf : s'.index.edgesTo = s.index.edgesTo := by
      rw [hs']
      simp [sealChanges_edgesTo]
      change sNote.index.edgesTo = s.index.edgesTo
      simp [sNote, hnote]
      rw [hb.2.2.2.2.2.2.2.1]
      simp [idx1, idx0, noteEvent_edgesTo]
    have hnodes : s'.nodes = nodes' := by simp [hs', sNote]
    have hedges : s'.edges = s.edges := by simp [hs', sNote]
    have hrows : edgeToRows nodes' s.edges n = edgeToRows s.nodes s.edges n := by
      simp [edgeToRows, hrowsE]
    simpa [hf, hnodes, hedges, hrows] using hold
  have hchanges : ChangesRepresent s'.index (toCore s') := by
    intro eid'
    have hlast : sNote.events.getLast? = some ev := by
      simp [sNote, List.getLast?_concat]
    have hidEv : ev.eventId = (toCore s).lastEventId + 1 := by
      simp [ev, nextEventRec, lastEventId_toCore]
    have holdN : ∀ r ∈ s.nodes, r.eventId ≠ ev.eventId := by
      intro r hr
      rw [hidEv]
      exact old_rows_event_ne (fun r : NodeRow => r.eventId) s.nodes (toCore s).lastEventId
        (reachable_node_event_le s hreach) r hr
    have hnewN : ∀ r ∈ [row], r.eventId = ev.eventId := by
      intro r hr
      simp at hr
      simp [hr, row, recordNodeRow]
    by_cases hid : eid' = ev.eventId
    · have hsealEq :=
        sealChanges_eq_core sNote ev hlast s.vocab [] s.nodes [row] s.edges [] s.claims []
          (by simp [sNote]) (by simp [sNote, nodes']) (by simp [sNote]) (by simp [sNote])
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : VocabRow => r.eventId) s.vocab (toCore s).lastEventId
              (reachable_vocab_event_le s hreach) r hr)
          (by intro r hr; cases hr)
          (by intro r hr; cases hr)
          holdN hnewN
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : EdgeRow => r.eventId) s.edges (toCore s).lastEventId
              (reachable_edge_event_le s hreach) r hr)
          (by intro r hr; cases hr)
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : ClaimRow => r.eventId) s.claims (toCore s).lastEventId
              (reachable_claim_event_le s hreach) r hr)
          (by intro r hr; cases hr)
      have hsidx : s'.index = sealChanges sNote := by
        simp [hs']
      rw [hsidx, hid]
      have hch : (toCore s').changesAt ev.eventId = (toCore sNote).changesAt ev.eventId := by
        simp [hs', toCore]
      rw [hch]
      simp [hsealEq]
    · have hnoteCh : (noteNode idx0 nodes' s.edges s.claims s.nodes.length).changesAt =
          idx0.changesAt := by
        simp [hnote, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2, idx1]
      have holdLook : mapLookup s'.index.changesAt eid' = mapLookup s.index.changesAt eid' := by
        have h3 : mapLookup (sealChanges sNote).changesAt eid' = mapLookup sNote.index.changesAt eid' :=
          sealChanges_changes_other sNote ev eid' hlast hid
        have h1 := noteEvent_changes_other s.index ev eid' hid
        simp [hs', sNote, h3, hnoteCh, idx0, h1]
      have holdRep := hrep.2.2.1 eid'
      have hbound := old_core_event_ne s hreach
      have hrowId : row.eventId = (toCore s).lastEventId + 1 := by
        simp [row, recordNodeRow, hidEv]
      have hframe :=
        changesAt_push_node (toCore s) row eid' hrowId hbound.1 hbound.2.1 hbound.2.2.1 hbound.2.2.2
      have hneId : eid' ≠ (toCore s).lastEventId + 1 := by
        intro heq
        exact hid (by simp [hidEv, heq])
      have hcoreCh : (toCore s').changesAt eid' = (toCore s).changesAt eid' := by
        have hf := hframe
        simp [hneId] at hf
        have : toCore s' =
            { toCore s with events := ev :: (toCore s).events, nodes := row :: (toCore s).nodes } := by
          have hs'' := applyChecked_recordNode_eq s ev nid k val
          simp [s', hs'', toCore, reverse_append_row, row]
        have hch :
            ({ toCore s with events := ev :: (toCore s).events, nodes := row :: (toCore s).nodes }).changesAt
                eid' =
              ({ toCore s with nodes := row :: (toCore s).nodes }).changesAt eid' := by
          simp [GraphState.changesAt]
        simp [this, hch, hf]
      simp [holdLook, holdRep, hcoreCh]
  have hby : ActiveNodesByIdRepresent s'.index s' := by
    intro m
    have hold := hrep.2.2.2.2.2.2.2 m
    have hf : s'.index.activeNodesById =
        (bumpActiveNode idx1 nodes' s.nodes.length).activeNodesById := by
      rw [hs']
      simp [sealChanges_activeNodesById, sNote, hnote]
    have hnodes : s'.nodes = nodes' := by
      simp [hs', sNote]
    have hbump := bumpActiveNode_byId idx1 nodes' s.nodes.length m row hget
    have hidx1 : idx1.activeNodesById = s.index.activeNodesById := by
      simp [idx1, idx0, noteEvent_activeNodesById]
    have hnew := nodeByIdRows_append_normal s.nodes row m hkindB hretIn
    rw [hf, hnodes, hbump, hnew]
    by_cases hid : m = row.nodeId
    · have hL : (row.nodeId == m) = true := by simp [hid]
      have hR : (m == row.nodeId) = true := by simp [hid]
      simp [hL, hR, hidx1]
      have hold' :
          (mapLookup s.index.activeNodesById row.nodeId).getD [] =
            nodeByIdRows s.nodes row.nodeId := by
        simpa [hid] using hold
      rw [hold', hid]
      apply List.filter_congr
      intro off hoff
      have hact : off ∈ activeNodeRows s.nodes := (List.mem_filter.mp hoff).1
      have hlt := activeNodeRows_lt s.nodes off hact
      simp [nodes', listGet?_append_lt s.nodes row off hlt]
    · have hL : ¬ (row.nodeId == m) = true := by
        intro h
        exact hid (beq_iff_eq.mp h).symm
      have hR : ¬ (m == row.nodeId) = true := by
        intro h
        exact hid (beq_iff_eq.mp h)
      have hLf : (row.nodeId == m) = false := Bool.eq_false_iff.mpr hL
      have hRf : (m == row.nodeId) = false := Bool.eq_false_iff.mpr hR
      simp [hLf, hRf, hidx1, hold]
  exact ⟨⟨hkinds, hslots, hchanges, hsets, hclaims, hfrom, hto, hby⟩, hcore⟩

theorem nodeRetiredIn_append_retired (nodes : List NodeRow) (row : NodeRow) (nid : NodeId)
    (hkind : row.kind = kRetired) :
    nodeRetiredIn (nodes ++ [row]) nid =
      (nodeRetiredIn nodes nid || (row.nodeId == nid)) := by
  have hk : (row.kind == kRetired) = true := by simp [hkind]
  simp [nodeRetiredIn_append, hk]

theorem nodeActiveIn_append_retired (nodes : List NodeRow) (row : NodeRow) (nid : NodeId)
    (hkind : row.kind = kRetired) :
    nodeActiveIn (nodes ++ [row]) nid =
      (nodeActiveIn nodes nid && !(nid == row.nodeId)) := by
  have hret := nodeRetiredIn_append_retired nodes row nid hkind
  have hex := nodeExistsIn_append nodes row nid
  unfold nodeActiveIn
  rw [hex, hret]
  by_cases hid : nid = row.nodeId
  · subst hid
    simp
  · have hbeq : (row.nodeId == nid) = false := beq_false_of_ne (Ne.symm hid)
    have hbeq' : (nid == row.nodeId) = false := beq_false_of_ne hid
    simp [hbeq, hbeq']

theorem laterSameNodeKey_append_retired_other (nodes : List NodeRow) (added : NodeRow) (r : Nat)
    (row : NodeRow) (hlt : r < nodes.length) (hg : listGet? nodes r = some row)
    (hkind : added.kind = kRetired)
    (hact : nodeRetiredIn nodes row.nodeId = false) :
    laterSameNodeKey (nodes ++ [added]) r = laterSameNodeKey nodes r := by
  have hlat := laterSameNodeKey_append_lt nodes added r row hlt hg
  rw [hlat]
  by_cases hid : row.nodeId = added.nodeId
  · have hk : row.kind ≠ kRetired := by
      intro heq
      have : nodeRetiredIn nodes row.nodeId = true := by
        simp [nodeRetiredIn, List.any_eq_true]
        exact ⟨row, mem_of_listGet? nodes r row hg, by simp [heq]⟩
      simp [hact] at this
    have hne : (row.kind == added.kind) = false := by
      have : added.kind = kRetired := hkind
      simp [this, hk]
    simp [hne]
  · have hne : (row.nodeId == added.nodeId) = false := beq_false_of_ne hid
    simp [hne]

theorem nodeRowActive_append_retired_lt (nodes : List NodeRow) (added : NodeRow) (r : Nat)
    (hkind : added.kind = kRetired) (hlt : r < nodes.length) :
    nodeRowActive (nodes ++ [added]) r =
      (nodeRowActive nodes r &&
        match listGet? nodes r with
        | some row => !(row.nodeId == added.nodeId)
        | none => false) := by
  cases hg : listGet? nodes r with
  | none =>
    have : listGet? (nodes ++ [added]) r = none := by
      rw [listGet?_append_lt nodes added r hlt, hg]
    simp [nodeRowActive, this, hg]
  | some row =>
    have hg' : listGet? (nodes ++ [added]) r = some row := by
      rw [listGet?_append_lt nodes added r hlt, hg]
    have hret := nodeRetiredIn_append_retired nodes added row.nodeId hkind
    by_cases hid : row.nodeId = added.nodeId
    · have hret' : nodeRetiredIn (nodes ++ [added]) row.nodeId = true := by
        have hbeq : (added.nodeId == row.nodeId) = true := by simp [hid]
        simp [hret, hbeq]
      have hnew : nodeRowActive (nodes ++ [added]) r = false := by
        simp [nodeRowActive, hg', hret']
      have hbeq : (row.nodeId == added.nodeId) = true := by simp [hid]
      simp [hnew, hbeq]
    · have hbeq : (row.nodeId == added.nodeId) = false := beq_false_of_ne hid
      have hret' : nodeRetiredIn (nodes ++ [added]) row.nodeId = nodeRetiredIn nodes row.nodeId := by
        have : (added.nodeId == row.nodeId) = false := beq_false_of_ne (Ne.symm hid)
        simp [hret, this]
      by_cases hnr : nodeRetiredIn nodes row.nodeId = false
      · have hlat := laterSameNodeKey_append_retired_other nodes added r row hlt hg hkind hnr
        simp [nodeRowActive, hg, hg', hret', hlat, hbeq, hnr]
      · have hnrT : nodeRetiredIn nodes row.nodeId = true := by
          cases hb : nodeRetiredIn nodes row.nodeId
          · exact (hnr hb).elim
          · rfl
        have hold : nodeRowActive nodes r = false := by
          simp [nodeRowActive, hg, hnrT]
        have hnew : nodeRowActive (nodes ++ [added]) r = false := by
          simp [nodeRowActive, hg', hret', hnrT]
        simp [hold, hnew, hbeq]

theorem nodeRowActive_append_retired_last (nodes : List NodeRow) (added : NodeRow)
    (hkind : added.kind = kRetired) :
    nodeRowActive (nodes ++ [added]) nodes.length = false := by
  have hget : listGet? (nodes ++ [added]) nodes.length = some added :=
    listGet?_append_last nodes added
  have hret : nodeRetiredIn (nodes ++ [added]) added.nodeId = true := by
    simp [nodeRetiredIn_append_retired nodes added added.nodeId hkind]
  simp [nodeRowActive, hget, hret]

theorem activeNodeRows_append_retired (nodes : List NodeRow) (row : NodeRow)
    (hkind : row.kind = kRetired) :
    activeNodeRows (nodes ++ [row]) =
      (activeNodeRows nodes).filter (fun off =>
          match listGet? nodes off with
          | some r => !(r.nodeId == row.nodeId)
          | none => false) := by
  have hlen : (nodes ++ [row]).length = nodes.length + 1 := by simp
  have hlast := nodeRowActive_append_retired_last nodes row hkind
  unfold activeNodeRows
  rw [hlen, List.range_succ, List.filter_append]
  have hpref :
      (List.range nodes.length).filter (nodeRowActive (nodes ++ [row])) =
        ((List.range nodes.length).filter (nodeRowActive nodes)).filter (fun off =>
            match listGet? nodes off with
            | some r => !(r.nodeId == row.nodeId)
            | none => false) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro r hr
    have hlt : r < nodes.length := List.mem_range.mp hr
    have := nodeRowActive_append_retired_lt nodes row r hkind hlt
    simp [this, Bool.and_comm]
  have hlastF : List.filter (nodeRowActive (nodes ++ [row])) [nodes.length] = [] := by
    simp [hlast]
  simp [hpref, hlastF]

theorem liveLeaseRows_retire_node (claims : List ClaimRow) (nr : NodeId → Bool) (nid : NodeId) :
    liveLeaseRows claims (fun n => nr n || n == nid) =
      (liveLeaseRows claims nr).filter (fun r =>
        match listGet? claims r with
        | some c => !(c.nodeId == nid)
        | none => false) := by
  unfold liveLeaseRows
  rw [List.filter_filter]
  apply List.filter_congr
  intro r _
  cases hg : listGet? claims r with
  | none =>
    simp [leaseRowLive, hg]
  | some c =>
    simp [leaseRowLive, hg]
    by_cases hid : c.nodeId = nid
    · simp [hid]
    · have hbeq : (c.nodeId == nid) = false := beq_false_of_ne hid
      have hnr : (nr c.nodeId || c.nodeId == nid) = nr c.nodeId := by
        simp [hbeq]
      simp [hnr, hbeq]

theorem edgeRowActive_append_node_retired_lt (nodes : List NodeRow) (edges : List EdgeRow)
    (added : NodeRow) (r : Nat) (hkind : added.kind = kRetired) (hlt : r < edges.length) :
    edgeRowActive (nodes ++ [added]) edges r =
      (edgeRowActive nodes edges r &&
        match listGet? edges r with
        | some e => !(e.srcNodeId == added.nodeId || e.dstNodeId == added.nodeId)
        | none => false) := by
  cases hg : listGet? edges r with
  | none =>
    simp [edgeRowActive, hg]
  | some e =>
    have hsrc := nodeActiveIn_append_retired nodes added e.srcNodeId hkind
    have hdst := nodeActiveIn_append_retired nodes added e.dstNodeId hkind
    simp [edgeRowActive, hg, hsrc, hdst]
    cases edgeRetiredIn edges e.edgeId <;> cases laterSameEdge edges r <;>
      cases nodeActiveIn nodes e.srcNodeId <;> cases nodeActiveIn nodes e.dstNodeId <;>
        cases hs : e.srcNodeId == added.nodeId <;> cases hd : e.dstNodeId == added.nodeId <;>
          simp [hs, hd]

theorem activeEdgeRows_append_node_retired (nodes : List NodeRow) (edges : List EdgeRow)
    (row : NodeRow) (hkind : row.kind = kRetired) :
    activeEdgeRows (nodes ++ [row]) edges =
      (activeEdgeRows nodes edges).filter (fun off =>
        match listGet? edges off with
        | some e => !(e.srcNodeId == row.nodeId || e.dstNodeId == row.nodeId)
        | none => false) := by
  unfold activeEdgeRows
  rw [List.filter_filter]
  apply List.filter_congr
  intro r hr
  have hlt : r < edges.length := List.mem_range.mp hr
  have := edgeRowActive_append_node_retired_lt nodes edges row r hkind hlt
  simp [this, Bool.and_comm]

theorem edgeFromRows_append_node_retired (nodes : List NodeRow) (edges : List EdgeRow)
    (row : NodeRow) (nid : NodeId) (hkind : row.kind = kRetired) :
    edgeFromRows (nodes ++ [row]) edges nid =
      (edgeFromRows nodes edges nid).filter (fun off =>
        match listGet? edges off with
        | some e => !(e.srcNodeId == row.nodeId || e.dstNodeId == row.nodeId)
        | none => false) := by
  have hrows := activeEdgeRows_append_node_retired nodes edges row hkind
  simp [edgeFromRows, hrows, List.filter_filter]
  apply List.filter_congr
  intro off _
  cases listGet? edges off <;> simp [Bool.and_comm]

theorem mapLookup_remove_none [BEq K] [LawfulBEq K] (m : List (K × V)) (k : K) :
    mapLookup (mapRemove m k) k = none := by
  induction m with
  | nil =>
    simp [mapRemove, mapLookup]
  | cons p rest ih =>
    rcases p with ⟨k', v⟩
    by_cases h : k' = k
    · subst h
      simp [mapRemove, ih]
    · simp [mapRemove, mapLookup, beq_false_of_ne h, ih]

def tombstoneKeys [BEq K] (slots : LiveSlots K) (keys : List K) : LiveSlots K :=
  keys.foldl (fun acc key => acc.tombstone key) slots

theorem represents_tombstoneKeys [BEq K] [LawfulBEq K] (slots : LiveSlots K)
    (keyOf : Nat → Option K) (expected : List Nat) (keys : List K)
    (hrep : RepresentsSlots slots keyOf expected) :
    RepresentsSlots (tombstoneKeys slots keys) keyOf
      (expected.filter fun r =>
        match keyOf r with
        | some key => !(keys.contains key)
        | none => true) := by
  induction keys generalizing slots expected with
  | nil =>
    have hfold : tombstoneKeys slots [] = slots := rfl
    have hfilter :
        (expected.filter fun r =>
            match keyOf r with
            | some key => !(List.contains ([] : List K) key)
            | none => true) = expected := by
      apply List.filter_eq_self.mpr
      intro r _
      cases keyOf r <;> simp
    rw [hfold, hfilter]
    exact hrep
  | cons key rest ih =>
    have htomb := represents_tombstone slots keyOf expected key hrep
    have hfold : tombstoneKeys slots (key :: rest) =
        tombstoneKeys (slots.tombstone key) rest := by
      simp [tombstoneKeys]
    rw [hfold]
    have hih := ih (slots.tombstone key)
      (expected.filter fun r => keyOf r != some key) htomb
    have hfilter :
        ((expected.filter fun r => keyOf r != some key).filter fun r =>
            match keyOf r with
            | some k => !(rest.contains k)
            | none => true) =
          expected.filter fun r =>
            match keyOf r with
            | some k => !((key :: rest).contains k)
            | none => true := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro r _
      cases hk : keyOf r with
      | none =>
        simp [hk]
      | some k =>
        simp [hk, List.contains_cons]
        by_cases heq : k = key
        · subst heq
          simp
        · have hbne : (some k != some key) = true := by
            simp [heq]
          simp [hbne, heq]
    rw [hfilter] at hih
    exact hih


theorem edgeToRows_append_node_retired (nodes : List NodeRow) (edges : List EdgeRow)
    (row : NodeRow) (nid : NodeId) (hkind : row.kind = kRetired) :
    edgeToRows (nodes ++ [row]) edges nid =
      (edgeToRows nodes edges nid).filter (fun off =>
        match listGet? edges off with
        | some e => !(e.srcNodeId == row.nodeId || e.dstNodeId == row.nodeId)
        | none => false) := by
  have hrows := activeEdgeRows_append_node_retired nodes edges row hkind
  simp [edgeToRows, hrows, List.filter_filter]
  apply List.filter_congr
  intro off _
  cases listGet? edges off <;> simp [Bool.and_comm]

def genesisIndexed (t0 : Timestamp) : RecState :=
  { genesisRec t0 with index := rebuildIndex (genesisRec t0) }

theorem toCore_with_index (s : RecState) (idx : GraphIndex) :
    toCore { s with index := idx } = toCore s := by
  simp [toCore]

theorem genesisIndexed_toCore (t0 : Timestamp) :
    toCore (genesisIndexed t0) = GraphState.init t0 := by
  rw [genesisIndexed, toCore_with_index, genesis_toCore]

theorem genesis_edgesFrom_represent (t0 : Timestamp) :
    EdgesFromRepresent (genesisIndexed t0).index (genesisIndexed t0) := by
  intro nid
  have := rebuild_edgesFrom_represent (genesisRec t0) nid
  simpa [genesisIndexed, EdgesFromRepresent] using this

theorem genesis_edgesTo_represent (t0 : Timestamp) :
    EdgesToRepresent (genesisIndexed t0).index (genesisIndexed t0) := by
  intro nid
  have := rebuild_edgesTo_represent (genesisRec t0) nid
  simpa [genesisIndexed, EdgesToRepresent] using this

theorem empty_liveLeaseRows (nr : NodeId → Bool) : liveLeaseRows [] nr = [] := by
  simp [liveLeaseRows]

theorem empty_leaseNodeRows (nr : NodeId → Bool) (nid : NodeId) :
    leaseNodeRows [] nr nid = [] := by
  simp [leaseNodeRows, empty_liveLeaseRows]

theorem empty_activeNodeRows : activeNodeRows [] = [] := by
  simp [activeNodeRows]

theorem empty_nodeByIdRows (nid : NodeId) : nodeByIdRows [] nid = [] := by
  simp [nodeByIdRows, empty_activeNodeRows]

theorem represents_empty [BEq K] [LawfulBEq K] (keyOf : Nat → Option K) :
    RepresentsSlots (LiveSlots.empty : LiveSlots K) keyOf [] := by
  refine ⟨empty_wf keyOf, ?_, ?_⟩
  · simp [LiveSlots.liveRows, LiveSlots.empty, liveRowsOf, zipLive]
  · intro k
    simp [LiveSlots.offset, LiveSlots.empty, mapLookup, findKeyOffset]

theorem genesis_rebuild_claimLease (t0 : Timestamp) :
    (rebuildIndex (genesisRec t0)).claimLease = [] := by
  simp [rebuildIndex, genesisRec]

theorem genesis_rebuild_claimHistory (t0 : Timestamp) :
    (rebuildIndex (genesisRec t0)).claimHistory = [] := by
  simp [rebuildIndex, genesisRec]

theorem genesis_rebuild_leasesByNode (t0 : Timestamp) :
    (rebuildIndex (genesisRec t0)).leasesByNode = [] := by
  simp [rebuildIndex, genesisRec, leasePickFold]

theorem genesis_rebuild_liveLeases (t0 : Timestamp) :
    (rebuildIndex (genesisRec t0)).liveLeases =
      LiveSlots.reindex { rows := [], live := [], pos := [] } (leaseSlotKey []) := by
  simp [rebuildIndex, genesisRec, leasePickFold, LiveSlots.reindex]

theorem genesis_rebuild_activeNodesById (t0 : Timestamp) :
    (rebuildIndex (genesisRec t0)).activeNodesById = [] := by
  simp [rebuildIndex, genesisRec]

theorem genesis_claims_represent (t0 : Timestamp) :
    ClaimsRepresent (genesisIndexed t0).index (genesisIndexed t0) := by
  have hsets := rebuild_sets_represent (genesisRec t0)
  have hcore := genesisIndexed_toCore t0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cid
    have := hsets.2.2.2.2.1 cid
    have hto : toCore (genesisIndexed t0) = toCore (genesisRec t0) := by
      rw [genesisIndexed, toCore_with_index]
    change listContains (rebuildIndex (genesisRec t0)).claimExists cid =
      (toCore (genesisIndexed t0)).claimExists cid
    rw [hto]
    exact this
  · intro cid
    have := hsets.2.2.2.2.2 cid
    have hto : toCore (genesisIndexed t0) = toCore (genesisRec t0) := by
      rw [genesisIndexed, toCore_with_index]
    change listContains (rebuildIndex (genesisRec t0)).retiredClaims cid =
      (toCore (genesisIndexed t0)).claimRetired cid
    rw [hto]
    exact this
  · intro cid
    have hmap : (genesisIndexed t0).index.claimLease = [] := by
      simp [genesisIndexed, genesis_rebuild_claimLease]
    simp [claimLeaseRow, hmap, mapLookup, hcore, GraphState.init, GraphState.claimLease]
  · intro nid
    have hmap : (genesisIndexed t0).index.claimHistory = [] := by
      simp [genesisIndexed, genesis_rebuild_claimHistory]
    have hclaims : (genesisIndexed t0).claims = [] := by
      simp [genesisIndexed, genesisRec]
    simp [hmap, mapLookup, hclaims, claimHistoryOffsets]
  · have hrows : (genesisIndexed t0).index.liveLeases.rows = [] := by
      simp [genesisIndexed, genesis_rebuild_liveLeases, LiveSlots.reindex]
    have hlive : (genesisIndexed t0).index.liveLeases.live = [] := by
      simp [genesisIndexed, genesis_rebuild_liveLeases, LiveSlots.reindex]
    have hpos : (genesisIndexed t0).index.liveLeases.pos = [] := by
      simp [genesisIndexed, genesis_rebuild_liveLeases, LiveSlots.reindex, buildPos]
    have hempty : (genesisIndexed t0).index.liveLeases = LiveSlots.empty := by
      cases h : (genesisIndexed t0).index.liveLeases
      simp_all [LiveSlots.empty]
    have hrep := represents_empty (leaseSlotKey (genesisIndexed t0).claims)
    have hclaims : (genesisIndexed t0).claims = [] := by
      simp [genesisIndexed, genesisRec]
    refine ⟨?_, ?_⟩
    · simpa [hempty, hclaims, empty_liveLeaseRows] using hrep
    · intro r hr
      simp [hempty, LiveSlots.empty] at hr
  · intro cid i hlook
    have hmap : (genesisIndexed t0).index.claimLease = [] := by
      simp [genesisIndexed, genesis_rebuild_claimLease]
    simp [hmap, mapLookup] at hlook
  · intro nid
    have hmap : (genesisIndexed t0).index.leasesByNode = [] := by
      simp [genesisIndexed, genesis_rebuild_leasesByNode]
    have hclaims : (genesisIndexed t0).claims = [] := by
      simp [genesisIndexed, genesisRec]
    simp [hmap, mapLookup, hclaims, empty_leaseNodeRows]

theorem genesis_activeNodesById_represent (t0 : Timestamp) :
    ActiveNodesByIdRepresent (genesisIndexed t0).index (genesisIndexed t0) := by
  intro nid
  have hmap : (genesisIndexed t0).index.activeNodesById = [] := by
    simp [genesisIndexed, genesis_rebuild_activeNodesById]
  have hnodes : (genesisIndexed t0).nodes = [] := by
    simp [genesisIndexed, genesisRec]
  simp [hmap, mapLookup, hnodes, empty_nodeByIdRows]

theorem genesis_index_represents (t0 : Timestamp) :
    IndexRepresents (genesisIndexed t0) := by
  have h := genesis_represents t0
  have hcore := genesisIndexed_toCore t0
  refine ⟨?_, ?_, ?_, ?_, genesis_claims_represent t0, genesis_edgesFrom_represent t0,
    genesis_edgesTo_represent t0, genesis_activeNodesById_represent t0⟩
  · have hto : toCore (genesisIndexed t0) = GraphState.init t0 := hcore
    change KindsRepresent (rebuildIndex (genesisRec t0)) (toCore (genesisIndexed t0))
    rw [hto]
    exact h.1
  · change SlotsRepresentIndex (rebuildIndex (genesisRec t0)) (genesisIndexed t0)
    have hn : (genesisIndexed t0).nodes = (genesisRec t0).nodes := rfl
    have he : (genesisIndexed t0).edges = (genesisRec t0).edges := rfl
    simpa [SlotsRepresentIndex, hn, he] using h.2.1
  · have hto : toCore (genesisIndexed t0) = GraphState.init t0 := hcore
    change ChangesRepresent (rebuildIndex (genesisRec t0)) (toCore (genesisIndexed t0))
    rw [hto]
    exact h.2.2.1
  · have hto : toCore (genesisIndexed t0) = GraphState.init t0 := hcore
    change SetsRepresent (rebuildIndex (genesisRec t0)) (toCore (genesisIndexed t0))
    rw [hto]
    exact h.2.2.2

theorem represents_compact [BEq K] [LawfulBEq K] (slots : LiveSlots K) (keyOf : Nat → Option K)
    (expected : List Nat) (hrep : RepresentsSlots slots keyOf expected) :
    RepresentsSlots (slots.compact keyOf) keyOf expected := by
  refine ⟨compact_preserves_wf slots keyOf hrep.wf, ?_, ?_⟩
  · simpa [hrep.liveRows] using compact_liveRows slots keyOf
  · intro k
    rw [compact_preserves_offset slots keyOf k hrep.wf, hrep.lookup]

theorem liveLeaseRows_lt (claims : List ClaimRow) (nr : NodeId → Bool) (r : Nat)
    (h : r ∈ liveLeaseRows claims nr) : r < claims.length :=
  List.mem_range.mp (List.mem_filter.mp h).1

theorem liveLeaseRows_get (claims : List ClaimRow) (nr : NodeId → Bool) (r : Nat)
    (h : r ∈ liveLeaseRows claims nr) :
    ∃ row, listGet? claims r = some row ∧ row.kind = kLease ∧
      claimRetiredIn claims row.claimId = false ∧ nr row.nodeId = false := by
  have hf := List.mem_filter.mp h
  have hlt : r < claims.length := List.mem_range.mp hf.1
  have hlive := hf.2
  cases hg : listGet? claims r with
  | none =>
    simp [leaseRowLive, hg] at hlive
  | some row =>
    simp [leaseRowLive, hg] at hlive
    exact ⟨row, rfl, hlive.1.1, hlive.1.2, hlive.2⟩

def leaseClaimIds (claims : List ClaimRow) (rows : List Nat) : List ClaimId :=
  rows.filterMap fun i =>
    match listGet? claims i with
    | some row => some row.claimId
    | none => none

def tombstoneLeaseRows (slots : LiveSlots ClaimId) (claims : List ClaimRow) (rows : List Nat) :
    LiveSlots ClaimId :=
  rows.foldl
    (fun acc i =>
      match listGet? claims i with
      | some row => acc.tombstone row.claimId
      | none => acc)
    slots

theorem tombstoneLeaseRows_eq (slots : LiveSlots ClaimId) (claims : List ClaimRow)
    (rows : List Nat) (h : ∀ i ∈ rows, ∃ row, listGet? claims i = some row) :
    tombstoneLeaseRows slots claims rows = tombstoneKeys slots (leaseClaimIds claims rows) := by
  induction rows generalizing slots with
  | nil =>
    simp [tombstoneLeaseRows, tombstoneKeys, leaseClaimIds]
  | cons i rest ih =>
    rcases h i (by simp) with ⟨row, hget⟩
    have hrest : ∀ j ∈ rest, ∃ r, listGet? claims j = some r :=
      fun j hj => h j (List.mem_cons_of_mem i hj)
    simp [tombstoneLeaseRows, tombstoneKeys, leaseClaimIds, hget]
    exact ih (slots.tombstone row.claimId) hrest

theorem dropLeasesForNode_stable (idx : GraphIndex) (claims : List ClaimRow) (nid : NodeId) :
    (dropLeasesForNode idx claims nid).kinds = idx.kinds ∧
      (dropLeasesForNode idx claims nid).nodeExists = idx.nodeExists ∧
        (dropLeasesForNode idx claims nid).retiredNodes = idx.retiredNodes ∧
          (dropLeasesForNode idx claims nid).activeNodes = idx.activeNodes ∧
            (dropLeasesForNode idx claims nid).activeNodesById = idx.activeNodesById ∧
              (dropLeasesForNode idx claims nid).edgeExists = idx.edgeExists ∧
                (dropLeasesForNode idx claims nid).retiredEdges = idx.retiredEdges ∧
                  (dropLeasesForNode idx claims nid).activeEdges = idx.activeEdges ∧
                    (dropLeasesForNode idx claims nid).edgesFrom = idx.edgesFrom ∧
                      (dropLeasesForNode idx claims nid).edgesTo = idx.edgesTo ∧
                        (dropLeasesForNode idx claims nid).claimExists = idx.claimExists ∧
                          (dropLeasesForNode idx claims nid).retiredClaims = idx.retiredClaims ∧
                            (dropLeasesForNode idx claims nid).claimLease = idx.claimLease ∧
                              (dropLeasesForNode idx claims nid).claimHistory = idx.claimHistory ∧
                                (dropLeasesForNode idx claims nid).changesAt = idx.changesAt := by
  simp [dropLeasesForNode]

theorem dropLeasesForNode_leasesByNode_self (idx : GraphIndex) (claims : List ClaimRow)
    (nid : NodeId) :
    mapLookup (dropLeasesForNode idx claims nid).leasesByNode nid = none := by
  simp [dropLeasesForNode, mapLookup_remove_none]

theorem dropLeasesForNode_leasesByNode_other (idx : GraphIndex) (claims : List ClaimRow)
    (nid m : NodeId) (h : m ≠ nid) :
    mapLookup (dropLeasesForNode idx claims nid).leasesByNode m =
      mapLookup idx.leasesByNode m := by
  simp [dropLeasesForNode, mapLookup_remove_ne _ _ _ h]

theorem leaseNodeRows_retire_self (claims : List ClaimRow) (nr : NodeId → Bool) (nid : NodeId) :
    leaseNodeRows claims (fun n => nr n || n == nid) nid = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r hr
  have hlive := liveLeaseRows_retire_node claims nr nid
  have hr' : r ∈ (liveLeaseRows claims nr).filter (fun r =>
      match listGet? claims r with
      | some c => !(c.nodeId == nid)
      | none => false) := by
    simpa [hlive] using hr
  have hf := List.mem_filter.mp hr'
  cases hg : listGet? claims r with
  | none =>
    simp [hg]
  | some c =>
    have hkeep := hf.2
    simp [hg] at hkeep
    simp [hg, hkeep]

theorem leaseNodeRows_retire_other (claims : List ClaimRow) (nr : NodeId → Bool)
    (nid m : NodeId) (h : m ≠ nid) :
    leaseNodeRows claims (fun n => nr n || n == nid) m = leaseNodeRows claims nr m := by
  have hlive := liveLeaseRows_retire_node claims nr nid
  simp [leaseNodeRows, hlive, List.filter_filter]
  apply List.filter_congr
  intro r hr
  have hlt := liveLeaseRows_lt claims nr r hr
  cases hg : listGet? claims r with
  | none =>
    simp [hg]
  | some c =>
    by_cases hid : c.nodeId = nid
    · have hnm : nid ≠ m := Ne.symm h
      simp [hg, hid, beq_false_of_ne hnm]
    · have hbeq : (c.nodeId == nid) = false := beq_false_of_ne hid
      simp [hg, hbeq]

theorem leaseNodeRows_get (claims : List ClaimRow) (nr : NodeId → Bool) (nid : NodeId)
    (r : Nat) (h : r ∈ leaseNodeRows claims nr nid) :
    ∃ row, listGet? claims r = some row ∧ row.nodeId = nid ∧ row.kind = kLease := by
  have hm := (leaseNodeRows_mem claims nr nid r).mp h
  rcases liveLeaseRows_get claims nr r (List.mem_filter.mp h).1 with ⟨row, hget, hk, _, _⟩
  have hnid : row.nodeId = nid := by
    simpa [hget] using hm.2.2
  exact ⟨row, hget, hnid, hk⟩

theorem leaseClaimIds_mem (claims : List ClaimRow) (rows : List Nat) (cid : ClaimId) :
    cid ∈ leaseClaimIds claims rows ↔
      ∃ i ∈ rows, ∃ row, listGet? claims i = some row ∧ row.claimId = cid := by
  unfold leaseClaimIds
  constructor
  · intro h
    rcases List.mem_filterMap.mp h with ⟨i, hi, hsome⟩
    cases hg : listGet? claims i with
    | none =>
      simp [hg] at hsome
    | some row =>
      simp [hg] at hsome
      exact ⟨i, ⟨hi, ⟨row, hg, hsome⟩⟩⟩
  · intro ⟨i, hi, row, hget, hid⟩
    apply List.mem_filterMap.mpr
    refine ⟨i, hi, ?_⟩
    simp [hget, hid]

theorem dropLeasesForNode_liveLeases (idx : GraphIndex) (claims : List ClaimRow) (nid : NodeId) :
    (dropLeasesForNode idx claims nid).liveLeases =
      (tombstoneLeaseRows idx.liveLeases claims
          ((mapLookup idx.leasesByNode nid).getD [])).compact (leaseSlotKey claims) := by
  simp [dropLeasesForNode, tombstoneLeaseRows]

theorem dropLeasesForNode_slots (idx : GraphIndex) (claims : List ClaimRow)
    (nr : NodeId → Bool) (nid : NodeId)
    (hcan : LeasesCanonical idx claims nr)
    (hby : ∀ m, (mapLookup idx.leasesByNode m).getD [] = leaseNodeRows claims nr m) :
    RepresentsSlots (dropLeasesForNode idx claims nid).liveLeases (leaseSlotKey claims)
      (liveLeaseRows claims (fun n => nr n || n == nid)) := by
  have hrows : (mapLookup idx.leasesByNode nid).getD [] = leaseNodeRows claims nr nid := hby nid
  have hget : ∀ i ∈ leaseNodeRows claims nr nid, ∃ row, listGet? claims i = some row := by
    intro i hi
    rcases leaseNodeRows_get claims nr nid i hi with ⟨row, hget, _, _⟩
    exact ⟨row, hget⟩
  have htomb := tombstoneLeaseRows_eq idx.liveLeases claims (leaseNodeRows claims nr nid) hget
  have hrep := represents_tombstoneKeys idx.liveLeases (leaseSlotKey claims)
    (liveLeaseRows claims nr) (leaseClaimIds claims (leaseNodeRows claims nr nid)) hcan.1
  have hmemIff : ∀ r row, r ∈ liveLeaseRows claims nr → listGet? claims r = some row →
      (row.claimId ∈ leaseClaimIds claims (leaseNodeRows claims nr nid) ↔
        row.nodeId = nid) := by
    intro r row hr hgetr
    have hkey : leaseSlotKey claims r = some row.claimId := by
      simp [leaseSlotKey, hgetr]
    constructor
    · intro hcon
      rcases (leaseClaimIds_mem claims _ _).mp hcon with ⟨i, hi, row', hget', hid'⟩
      have hiLive : i ∈ liveLeaseRows claims nr := (List.mem_filter.mp hi).1
      have hkey' : leaseSlotKey claims i = some row.claimId := by
        simp [leaseSlotKey, hget', hid']
      have hoff := represents_key_unique idx.liveLeases (leaseSlotKey claims)
        (liveLeaseRows claims nr) hcan.1 i row.claimId hiLive hkey'
      have hoffr := represents_key_unique idx.liveLeases (leaseSlotKey claims)
        (liveLeaseRows claims nr) hcan.1 r row.claimId hr hkey
      have : i = r := Option.some.inj (hoff.symm.trans hoffr)
      subst this
      have hnid' : row'.nodeId = nid := by
        rcases leaseNodeRows_get claims nr nid i hi with ⟨got, hg, hn, _⟩
        have : got = row' := Option.some.inj (hg.symm.trans hget')
        simpa [this] using hn
      have : row = row' := Option.some.inj (hgetr.symm.trans hget')
      simpa [this] using hnid'
    · intro hid
      have hmem : r ∈ leaseNodeRows claims nr nid := by
        apply (leaseNodeRows_mem claims nr nid r).mpr
        refine ⟨liveLeaseRows_lt claims nr r hr, (List.mem_filter.mp hr).2, ?_⟩
        simp [hgetr, hid]
      exact (leaseClaimIds_mem claims _ _).mpr ⟨r, ⟨hmem, ⟨row, hgetr, rfl⟩⟩⟩
  have hfilter :
      (tombstoneKeys idx.liveLeases
          (leaseClaimIds claims (leaseNodeRows claims nr nid))).liveRows =
        liveLeaseRows claims (fun n => nr n || n == nid) := by
    rw [hrep.liveRows, liveLeaseRows_retire_node]
    apply List.filter_congr
    intro r hr
    rcases liveLeaseRows_get claims nr r hr with ⟨row, hgetr, hk, _, _⟩
    have hkey : leaseSlotKey claims r = some row.claimId := by
      simp [leaseSlotKey, hgetr]
    simp [hkey, hgetr, List.contains_eq_mem]
    by_cases hid : row.nodeId = nid
    · simp [hid, (hmemIff r row hr hgetr).mpr hid]
    · have hnin : row.claimId ∉ leaseClaimIds claims (leaseNodeRows claims nr nid) :=
        fun hcon => hid ((hmemIff r row hr hgetr).mp hcon)
      simp [hid, hnin]
  have hdrop : (dropLeasesForNode idx claims nid).liveLeases =
      (tombstoneKeys idx.liveLeases
          (leaseClaimIds claims (leaseNodeRows claims nr nid))).compact (leaseSlotKey claims) := by
    rw [dropLeasesForNode_liveLeases, hrows, htomb]
  rw [hdrop]
  refine ⟨compact_preserves_wf _ _ hrep.wf, ?_, ?_⟩
  · rw [compact_liveRows, hfilter]
  · intro k
    rw [compact_preserves_offset _ _ k hrep.wf, hrep.lookup, ← hrep.liveRows, hfilter]

theorem dropLeasesForNode_preserves (idx : GraphIndex) (claims : List ClaimRow)
    (nr : NodeId → Bool) (nid : NodeId)
    (hcan : LeasesCanonical idx claims nr)
    (hby : ∀ m, (mapLookup idx.leasesByNode m).getD [] = leaseNodeRows claims nr m)
    (hbound : ∀ r ∈ idx.liveLeases.rows, r < claims.length) :
    (∀ m, m ≠ nid →
        (mapLookup (dropLeasesForNode idx claims nid).leasesByNode m).getD [] =
          leaseNodeRows claims nr m) ∧
      (mapLookup (dropLeasesForNode idx claims nid).leasesByNode nid).getD [] = [] ∧
        (dropLeasesForNode idx claims nid).claimHistory = idx.claimHistory ∧
          (dropLeasesForNode idx claims nid).claimLease = idx.claimLease ∧
            LeasesCanonical (dropLeasesForNode idx claims nid) claims
              (fun n => nr n || n == nid) ∧
              (∀ m, m ≠ nid →
                  (mapLookup (dropLeasesForNode idx claims nid).leasesByNode m).getD [] =
                    leaseNodeRows claims (fun n => nr n || n == nid) m) ∧
                (mapLookup (dropLeasesForNode idx claims nid).leasesByNode nid).getD [] =
                  leaseNodeRows claims (fun n => nr n || n == nid) nid := by
  have hslots := dropLeasesForNode_slots idx claims nr nid hcan hby
  have hstable := dropLeasesForNode_stable idx claims nid
  refine ⟨?_, ?_, hstable.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hstable.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · intro m hm
    have hlook := dropLeasesForNode_leasesByNode_other idx claims nid m hm
    simp [hlook, hby m]
  · simp [dropLeasesForNode_leasesByNode_self]
  · refine ⟨hslots, ?_⟩
    intro r hr
    have hsub : r ∈ (tombstoneLeaseRows idx.liveLeases claims
        ((mapLookup idx.leasesByNode nid).getD [])).rows := by
      have := tombstone_compact_rows_subset
        (tombstoneLeaseRows idx.liveLeases claims
          ((mapLookup idx.leasesByNode nid).getD []))
        (leaseSlotKey claims) r
        (by simpa [dropLeasesForNode_liveLeases] using hr)
      exact this
    have hfold : ∀ rows sl, r ∈ (tombstoneLeaseRows sl claims rows).rows → r ∈ sl.rows := by
      intro rows
      induction rows with
      | nil =>
        intro sl h
        simpa [tombstoneLeaseRows] using h
      | cons i rest ih =>
        intro sl h
        have h' : r ∈ (tombstoneLeaseRows
            (match listGet? claims i with
              | some row => sl.tombstone row.claimId
              | none => sl) claims rest).rows := by
          simpa [tombstoneLeaseRows] using h
        have := ih _ h'
        cases hg : listGet? claims i with
        | none =>
          simpa [hg] using this
        | some row =>
          have ht : r ∈ (sl.tombstone row.claimId).rows := by
            simpa [hg] using this
          simpa [LiveSlots.tombstone] using
            (by
              cases hl : mapLookup sl.pos row.claimId with
              | none =>
                simpa [LiveSlots.tombstone, hl] using ht
              | some _ =>
                simpa [LiveSlots.tombstone, hl] using ht)
    exact hbound r (hfold _ _ hsub)
  · intro m hm
    have hlook := dropLeasesForNode_leasesByNode_other idx claims nid m hm
    have hold := hby m
    have hnew := leaseNodeRows_retire_other claims nr nid m hm
    simp [hlook, hold, hnew]
  · have hself := dropLeasesForNode_leasesByNode_self idx claims nid
    have hempty := leaseNodeRows_retire_self claims nr nid
    simp [hself, hempty]

theorem dropActiveEdge_twice (idx : GraphIndex) (edges : List EdgeRow) (eid : EdgeId)
    (hwf : LiveSlotsWF idx.activeEdges (edgeSlotKey edges))
    (hrowOk : ∀ off, idx.activeEdges.offset eid = some off → off < edges.length) :
    dropActiveEdge (dropActiveEdge idx edges eid) edges eid =
      dropActiveEdge idx edges eid := by
  have hnone := dropActiveEdge_offset_self idx edges eid hwf hrowOk
  exact dropActiveEdge_absent _ _ _ hnone

theorem dropEdgeIds_slots (idx : GraphIndex) (edges : List EdgeRow) (ids : List EdgeId)
    (expected : List Nat)
    (hrep : RepresentsSlots idx.activeEdges (edgeSlotKey edges) expected)
    (hvalid : ∀ r ∈ expected, r < edges.length) :
    RepresentsSlots (ids.foldl (fun acc eid => dropActiveEdge acc edges eid) idx).activeEdges
      (edgeSlotKey edges)
      (expected.filter fun r =>
        match edgeSlotKey edges r with
        | some eid => !(ids.contains eid)
        | none => true) := by
  induction ids generalizing idx expected with
  | nil =>
    have hfilter :
        (expected.filter fun r =>
            match edgeSlotKey edges r with
            | some eid => !(List.contains ([] : List EdgeId) eid)
            | none => true) = expected := by
      apply List.filter_eq_self.mpr
      intro r _
      cases edgeSlotKey edges r <;> simp
    have hkeep : RepresentsSlots idx.activeEdges (edgeSlotKey edges)
        (expected.filter fun r =>
          match edgeSlotKey edges r with
          | some eid => !(List.contains ([] : List EdgeId) eid)
          | none => true) := by
      rw [hfilter]
      exact hrep
    exact hkeep
  | cons eid rest ih =>
    have hdrop := dropActiveEdge_slots_of idx edges eid expected hrep hvalid
    have hvalid' : ∀ r ∈ expected.filter (edgeIdPred edges eid), r < edges.length :=
      fun r hr => hvalid r (List.mem_filter.mp hr).1
    have hih := ih (dropActiveEdge idx edges eid) (expected.filter (edgeIdPred edges eid))
      hdrop hvalid'
    have hfilter :
        ((expected.filter (edgeIdPred edges eid)).filter fun r =>
            match edgeSlotKey edges r with
            | some key => !(rest.contains key)
            | none => true) =
          expected.filter fun r =>
            match edgeSlotKey edges r with
            | some key => !((eid :: rest).contains key)
            | none => true := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro r hr
      have ⟨row, hget⟩ := expected_valid_get edges expected r hvalid hr
      simp [edgeSlotKey, edgeIdPred, hget, List.contains_cons]
      by_cases hid : row.edgeId = eid
      · simp [hid]
      · simp [hid]
    rw [List.foldl_cons]
    exact hfilter ▸ hih

theorem expectedFrom_filter_edge (edges : List EdgeRow) (expected : List Nat) (eid : EdgeId)
    (nid : NodeId) (hvalid : ∀ r ∈ expected, r < edges.length) :
    expectedFrom edges (expected.filter (edgeIdPred edges eid)) nid =
      (expectedFrom edges expected nid).filter (retainEdgeId edges eid) := by
  simp [expectedFrom, List.filter_filter]
  apply List.filter_congr
  intro r hr
  have ⟨row, hget⟩ := expected_valid_get edges expected r hvalid hr
  simp [edgeIdPred, retainEdgeId, hget]
  exact Bool.and_comm _ _

theorem expectedTo_filter_edge (edges : List EdgeRow) (expected : List Nat) (eid : EdgeId)
    (nid : NodeId) (hvalid : ∀ r ∈ expected, r < edges.length) :
    expectedTo edges (expected.filter (edgeIdPred edges eid)) nid =
      (expectedTo edges expected nid).filter (retainEdgeId edges eid) := by
  simp [expectedTo, List.filter_filter]
  apply List.filter_congr
  intro r hr
  have ⟨row, hget⟩ := expected_valid_get edges expected r hvalid hr
  simp [edgeIdPred, retainEdgeId, hget]
  exact Bool.and_comm _ _

theorem dropEdgeIds_from (idx : GraphIndex) (edges : List EdgeRow) (ids : List EdgeId)
    (expected : List Nat)
    (hrep : RepresentsSlots idx.activeEdges (edgeSlotKey edges) expected)
    (hvalid : ∀ r ∈ expected, r < edges.length)
    (hfrom : ∀ n, (mapLookup idx.edgesFrom n).getD [] = expectedFrom edges expected n)
    (himm : ∀ e1 ∈ edges, ∀ e2 ∈ edges, e1.edgeId = e2.edgeId →
      e1.srcNodeId = e2.srcNodeId ∧ e1.dstNodeId = e2.dstNodeId) :
    ∀ n, (mapLookup (ids.foldl (fun acc eid => dropActiveEdge acc edges eid) idx).edgesFrom n).getD
        [] =
      expectedFrom edges
        (expected.filter fun r =>
          match edgeSlotKey edges r with
          | some eid => !(ids.contains eid)
          | none => true)
        n := by
  induction ids generalizing idx expected with
  | nil =>
    intro n
    have hfilter :
        (expected.filter fun r =>
            match edgeSlotKey edges r with
            | some eid => !(List.contains ([] : List EdgeId) eid)
            | none => true) = expected := by
      apply List.filter_eq_self.mpr
      intro r _
      cases edgeSlotKey edges r <;> simp
    have hkeep :
        (mapLookup idx.edgesFrom n).getD [] =
          expectedFrom edges
            (expected.filter fun r =>
              match edgeSlotKey edges r with
              | some eid => !(List.contains ([] : List EdgeId) eid)
              | none => true)
            n := by
      rw [hfilter]
      exact hfrom n
    exact hkeep
  | cons eid rest ih =>
    have hdropSlots := dropActiveEdge_slots_of idx edges eid expected hrep hvalid
    have hvalid' : ∀ r ∈ expected.filter (edgeIdPred edges eid), r < edges.length :=
      fun r hr => hvalid r (List.mem_filter.mp hr).1
    have hfrom' : ∀ n,
        (mapLookup (dropActiveEdge idx edges eid).edgesFrom n).getD [] =
          expectedFrom edges (expected.filter (edgeIdPred edges eid)) n := by
      intro n
      have hdrop := dropActiveEdge_from_of idx edges eid expected n hrep hvalid hfrom himm
      have hkeep : ∀ off ∈ expectedFrom edges expected n,
          retainEdgeId edges eid off = edgeIdPred edges eid off := by
        intro off hoff
        have ⟨_, row, hget, _⟩ := expected_from_mem edges expected n off hoff
        exact retain_eq_edgeIdPred edges eid off ⟨row, hget⟩
      rw [hdrop, hfrom n, expectedFrom_filter_edge edges expected eid n hvalid]
    have hih := ih (dropActiveEdge idx edges eid) (expected.filter (edgeIdPred edges eid))
      hdropSlots hvalid' hfrom'
    intro n
    have hfilter :
        ((expected.filter (edgeIdPred edges eid)).filter fun r =>
            match edgeSlotKey edges r with
            | some key => !(rest.contains key)
            | none => true) =
          expected.filter fun r =>
            match edgeSlotKey edges r with
            | some key => !((eid :: rest).contains key)
            | none => true := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro r hr
      have ⟨row, hget⟩ := expected_valid_get edges expected r hvalid hr
      simp [edgeSlotKey, edgeIdPred, hget, List.contains_cons]
      by_cases hid : row.edgeId = eid
      · simp [hid]
      · simp [hid]
    rw [List.foldl_cons]
    have := hih n
    rw [hfilter] at this
    exact this

theorem dropEdgeIds_to (idx : GraphIndex) (edges : List EdgeRow) (ids : List EdgeId)
    (expected : List Nat)
    (hrep : RepresentsSlots idx.activeEdges (edgeSlotKey edges) expected)
    (hvalid : ∀ r ∈ expected, r < edges.length)
    (hto : ∀ n, (mapLookup idx.edgesTo n).getD [] = expectedTo edges expected n)
    (himm : ∀ e1 ∈ edges, ∀ e2 ∈ edges, e1.edgeId = e2.edgeId →
      e1.srcNodeId = e2.srcNodeId ∧ e1.dstNodeId = e2.dstNodeId) :
    ∀ n, (mapLookup (ids.foldl (fun acc eid => dropActiveEdge acc edges eid) idx).edgesTo n).getD
        [] =
      expectedTo edges
        (expected.filter fun r =>
          match edgeSlotKey edges r with
          | some eid => !(ids.contains eid)
          | none => true)
        n := by
  induction ids generalizing idx expected with
  | nil =>
    intro n
    have hfilter :
        (expected.filter fun r =>
            match edgeSlotKey edges r with
            | some eid => !(List.contains ([] : List EdgeId) eid)
            | none => true) = expected := by
      apply List.filter_eq_self.mpr
      intro r _
      cases edgeSlotKey edges r <;> simp
    have hkeep :
        (mapLookup idx.edgesTo n).getD [] =
          expectedTo edges
            (expected.filter fun r =>
              match edgeSlotKey edges r with
              | some eid => !(List.contains ([] : List EdgeId) eid)
              | none => true)
            n := by
      rw [hfilter]
      exact hto n
    exact hkeep
  | cons eid rest ih =>
    have hdropSlots := dropActiveEdge_slots_of idx edges eid expected hrep hvalid
    have hvalid' : ∀ r ∈ expected.filter (edgeIdPred edges eid), r < edges.length :=
      fun r hr => hvalid r (List.mem_filter.mp hr).1
    have hto' : ∀ n,
        (mapLookup (dropActiveEdge idx edges eid).edgesTo n).getD [] =
          expectedTo edges (expected.filter (edgeIdPred edges eid)) n := by
      intro n
      have hdrop := dropActiveEdge_to_of idx edges eid expected n hrep hvalid hto himm
      rw [hdrop, hto n, expectedTo_filter_edge edges expected eid n hvalid]
    have hih := ih (dropActiveEdge idx edges eid) (expected.filter (edgeIdPred edges eid))
      hdropSlots hvalid' hto'
    intro n
    have hfilter :
        ((expected.filter (edgeIdPred edges eid)).filter fun r =>
            match edgeSlotKey edges r with
            | some key => !(rest.contains key)
            | none => true) =
          expected.filter fun r =>
            match edgeSlotKey edges r with
            | some key => !((eid :: rest).contains key)
            | none => true := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro r hr
      have ⟨row, hget⟩ := expected_valid_get edges expected r hvalid hr
      simp [edgeSlotKey, edgeIdPred, hget, List.contains_cons]
      by_cases hid : row.edgeId = eid
      · simp [hid]
      · simp [hid]
    rw [List.foldl_cons]
    have := hih n
    rw [hfilter] at this
    exact this

def edgeTouchPred (edges : List EdgeRow) (nid : NodeId) (off : Nat) : Bool :=
  match listGet? edges off with
  | some e => e.srcNodeId == nid || e.dstNodeId == nid
  | none => false

theorem touchingFromIds_mem (idx : GraphIndex) (nodes : List NodeRow) (edges : List EdgeRow)
    (nid : NodeId) (eid : EdgeId)
    (hfrom : ∀ n, (mapLookup idx.edgesFrom n).getD [] = edgeFromRows nodes edges n) :
    eid ∈ (((mapLookup idx.edgesFrom nid).getD []).filterMap fun i =>
        match listGet? edges i with
        | some row => some row.edgeId
        | none => none) ↔
      ∃ off, off ∈ edgeFromRows nodes edges nid ∧
        ∃ row, listGet? edges off = some row ∧ row.edgeId = eid := by
  constructor
  · intro h
    rcases List.mem_filterMap.mp h with ⟨off, hoff, hsome⟩
    have hoff' : off ∈ edgeFromRows nodes edges nid := by
      simpa [hfrom nid] using hoff
    cases hg : listGet? edges off with
    | none =>
      simp [hg] at hsome
    | some row =>
      simp [hg] at hsome
      exact ⟨off, hoff', row, hg, hsome⟩
  · intro ⟨off, hoff, row, hget, hid⟩
    apply List.mem_filterMap.mpr
    refine ⟨off, ?_, ?_⟩
    · simpa [hfrom nid] using hoff
    · simp [hget, hid]

theorem touchingToIds_mem (idx : GraphIndex) (nodes : List NodeRow) (edges : List EdgeRow)
    (nid : NodeId) (eid : EdgeId)
    (hto : ∀ n, (mapLookup idx.edgesTo n).getD [] = edgeToRows nodes edges n) :
    eid ∈ (((mapLookup idx.edgesTo nid).getD []).filterMap fun i =>
        match listGet? edges i with
        | some row => some row.edgeId
        | none => none) ↔
      ∃ off, off ∈ edgeToRows nodes edges nid ∧
        ∃ row, listGet? edges off = some row ∧ row.edgeId = eid := by
  constructor
  · intro h
    rcases List.mem_filterMap.mp h with ⟨off, hoff, hsome⟩
    have hoff' : off ∈ edgeToRows nodes edges nid := by
      simpa [hto nid] using hoff
    cases hg : listGet? edges off with
    | none =>
      simp [hg] at hsome
    | some row =>
      simp [hg] at hsome
      exact ⟨off, hoff', row, hg, hsome⟩
  · intro ⟨off, hoff, row, hget, hid⟩
    apply List.mem_filterMap.mpr
    refine ⟨off, ?_, ?_⟩
    · simpa [hto nid] using hoff
    · simp [hget, hid]

theorem touchingEdgeIds_contains (idx : GraphIndex) (edges : List EdgeRow) (nid : NodeId)
    (eid : EdgeId) :
    listContains (touchingEdgeIds idx edges nid) eid =
      ((((mapLookup idx.edgesFrom nid).getD []).filterMap fun i =>
          match listGet? edges i with
          | some row => some row.edgeId
          | none => none) ++
        (((mapLookup idx.edgesTo nid).getD []).filterMap fun i =>
          match listGet? edges i with
          | some row => some row.edgeId
          | none => none)).any fun x => x == eid := by
  have hfold := setFold_contains (fun x : EdgeId => x)
    ((((mapLookup idx.edgesFrom nid).getD []).filterMap fun i =>
        match listGet? edges i with
        | some row => some row.edgeId
        | none => none) ++
      (((mapLookup idx.edgesTo nid).getD []).filterMap fun i =>
        match listGet? edges i with
        | some row => some row.edgeId
        | none => none))
    [] eid
  simpa [touchingEdgeIds, listContains] using hfold

theorem touchingEdgeIds_iff (idx : GraphIndex) (nodes : List NodeRow) (edges : List EdgeRow)
    (nid : NodeId) (eid : EdgeId)
    (hfrom : ∀ n, (mapLookup idx.edgesFrom n).getD [] = edgeFromRows nodes edges n)
    (hto : ∀ n, (mapLookup idx.edgesTo n).getD [] = edgeToRows nodes edges n) :
    listContains (touchingEdgeIds idx edges nid) eid = true ↔
      ∃ off, off ∈ activeEdgeRows nodes edges ∧
        ∃ row, listGet? edges off = some row ∧ row.edgeId = eid ∧
          (row.srcNodeId = nid ∨ row.dstNodeId = nid) := by
  have hcontains := touchingEdgeIds_contains idx edges nid eid
  constructor
  · intro h
    have hany : ((((mapLookup idx.edgesFrom nid).getD []).filterMap fun i =>
          match listGet? edges i with
          | some row => some row.edgeId
          | none => none) ++
        (((mapLookup idx.edgesTo nid).getD []).filterMap fun i =>
          match listGet? edges i with
          | some row => some row.edgeId
          | none => none)).any (fun x => x == eid) = true := by
      simpa [hcontains] using h
    have hmem : eid ∈
        (((mapLookup idx.edgesFrom nid).getD []).filterMap fun i =>
            match listGet? edges i with
            | some row => some row.edgeId
            | none => none) ++
          (((mapLookup idx.edgesTo nid).getD []).filterMap fun i =>
            match listGet? edges i with
            | some row => some row.edgeId
            | none => none) := by
      have := List.any_eq_true.mp hany
      rcases this with ⟨x, hx, hbeq⟩
      have : x = eid := beq_iff_eq.mp hbeq
      simpa [this] using hx
    rcases List.mem_append.mp hmem with hfromMem | htoMem
    · rcases (touchingFromIds_mem idx nodes edges nid eid hfrom).mp hfromMem with
        ⟨off, hoff, row, hget, hid⟩
      have hmemFrom := (edgeFromRows_mem nodes edges nid off).mp hoff
      rcases hmemFrom.2 with ⟨row', hget', hsrc⟩
      have heq : row' = row := Option.some.inj (hget'.symm.trans hget)
      rw [heq] at hsrc
      exact ⟨off, hmemFrom.1, row, hget, hid, Or.inl hsrc⟩
    · rcases (touchingToIds_mem idx nodes edges nid eid hto).mp htoMem with
        ⟨off, hoff, row, hget, hid⟩
      have hmemTo := (edgeToRows_mem nodes edges nid off).mp hoff
      rcases hmemTo.2 with ⟨row', hget', hdst⟩
      have heq : row' = row := Option.some.inj (hget'.symm.trans hget)
      rw [heq] at hdst
      exact ⟨off, hmemTo.1, row, hget, hid, Or.inr hdst⟩
  · intro ⟨off, hact, row, hget, hid, htouch⟩
    have hany :
        ((((mapLookup idx.edgesFrom nid).getD []).filterMap fun i =>
            match listGet? edges i with
            | some row => some row.edgeId
            | none => none) ++
          (((mapLookup idx.edgesTo nid).getD []).filterMap fun i =>
            match listGet? edges i with
            | some row => some row.edgeId
            | none => none)).any (fun x => x == eid) = true := by
      apply List.any_eq_true.mpr
      rcases htouch with hsrc | hdst
      · have hoff : off ∈ edgeFromRows nodes edges nid :=
          (edgeFromRows_mem nodes edges nid off).mpr ⟨hact, row, hget, hsrc⟩
        have hmem := (touchingFromIds_mem idx nodes edges nid eid hfrom).mpr
          ⟨off, hoff, row, hget, hid⟩
        exact ⟨eid, List.mem_append.mpr (Or.inl hmem), by simp⟩
      · have hoff : off ∈ edgeToRows nodes edges nid :=
          (edgeToRows_mem nodes edges nid off).mpr ⟨hact, row, hget, hdst⟩
        have hmem := (touchingToIds_mem idx nodes edges nid eid hto).mpr
          ⟨off, hoff, row, hget, hid⟩
        exact ⟨eid, List.mem_append.mpr (Or.inr hmem), by simp⟩
    simpa [hcontains] using hany

theorem dropEdgesTouching_eq_ids (idx : GraphIndex) (edges : List EdgeRow) (nid : NodeId) :
    dropEdgesTouching idx edges nid =
      (touchingEdgeIds idx edges nid).foldl (fun acc eid => dropActiveEdge acc edges eid) idx :=
  rfl

theorem dropEdgesTouching_slots (idx : GraphIndex) (nodes : List NodeRow) (edges : List EdgeRow)
    (nid : NodeId)
    (hrep : RepresentsSlots idx.activeEdges (edgeSlotKey edges) (activeEdgeRows nodes edges))
    (hfrom : ∀ n, (mapLookup idx.edgesFrom n).getD [] = edgeFromRows nodes edges n)
    (hto : ∀ n, (mapLookup idx.edgesTo n).getD [] = edgeToRows nodes edges n) :
    RepresentsSlots (dropEdgesTouching idx edges nid).activeEdges (edgeSlotKey edges)
      ((activeEdgeRows nodes edges).filter fun off => !(edgeTouchPred edges nid off)) := by
  have hvalid : ∀ r ∈ activeEdgeRows nodes edges, r < edges.length :=
    fun r hr => activeEdgeRows_lt nodes edges r hr
  have hdrop := dropEdgeIds_slots idx edges (touchingEdgeIds idx edges nid)
    (activeEdgeRows nodes edges) hrep hvalid
  have hfilter :
      (activeEdgeRows nodes edges).filter (fun r =>
          match edgeSlotKey edges r with
          | some eid => !((touchingEdgeIds idx edges nid).contains eid)
          | none => true) =
        (activeEdgeRows nodes edges).filter fun off => !(edgeTouchPred edges nid off) := by
    apply List.filter_congr
    intro off hoff
    have ⟨row, hget⟩ := activeEdgeRows_get nodes edges off hoff
    have hkey : edgeSlotKey edges off = some row.edgeId := by
      simp [edgeSlotKey, hget]
    have hiff :
        row.edgeId ∈ touchingEdgeIds idx edges nid ↔
          row.srcNodeId = nid ∨ row.dstNodeId = nid := by
      constructor
      · intro hmem
        have hcon : listContains (touchingEdgeIds idx edges nid) row.edgeId = true := by
          simpa [listContains, List.contains_eq_mem] using hmem
        rcases (touchingEdgeIds_iff idx nodes edges nid row.edgeId hfrom hto).mp hcon with
          ⟨off', hact', row', hget', hid', htouch'⟩
        have hkey' : edgeSlotKey edges off' = some row.edgeId := by
          simp [edgeSlotKey, hget', hid']
        have hoffEq := represents_key_unique idx.activeEdges (edgeSlotKey edges)
          (activeEdgeRows nodes edges) hrep off' row.edgeId hact' hkey'
        have hoffEq' := represents_key_unique idx.activeEdges (edgeSlotKey edges)
          (activeEdgeRows nodes edges) hrep off row.edgeId hoff hkey
        have : off' = off := Option.some.inj (hoffEq.symm.trans hoffEq')
        subst this
        have : row' = row := Option.some.inj (hget'.symm.trans hget)
        subst this
        exact htouch'
      · intro ht
        have hcon := (touchingEdgeIds_iff idx nodes edges nid row.edgeId hfrom hto).mpr
          ⟨off, hoff, row, hget, rfl, ht⟩
        simpa [listContains, List.contains_eq_mem] using hcon
    simp [hkey, edgeTouchPred, hget, List.contains_eq_mem]
    by_cases ht : row.srcNodeId = nid ∨ row.dstNodeId = nid
    · have hs : (row.srcNodeId == nid || row.dstNodeId == nid) = true := by
        rcases ht with hsrc | hdst
        · simp [hsrc]
        · simp [hdst]
      simp [hiff.mpr ht, hs]
    · have hs : (row.srcNodeId == nid) = false := by
        cases hb : row.srcNodeId == nid
        · rfl
        · exact (ht (Or.inl (beq_iff_eq.mp hb))).elim
      have hd : (row.dstNodeId == nid) = false := by
        cases hb : row.dstNodeId == nid
        · rfl
        · exact (ht (Or.inr (beq_iff_eq.mp hb))).elim
      have hnin : row.edgeId ∉ touchingEdgeIds idx edges nid :=
        fun hmem => ht (hiff.mp hmem)
      simp [hs, hd, hnin]
  rw [dropEdgesTouching_eq_ids]
  exact hfilter ▸ hdrop

theorem dropEdgesTouching_from (idx : GraphIndex) (nodes : List NodeRow) (edges : List EdgeRow)
    (nid m : NodeId)
    (hrep : RepresentsSlots idx.activeEdges (edgeSlotKey edges) (activeEdgeRows nodes edges))
    (hfrom : ∀ n, (mapLookup idx.edgesFrom n).getD [] = edgeFromRows nodes edges n)
    (hto : ∀ n, (mapLookup idx.edgesTo n).getD [] = edgeToRows nodes edges n)
    (himm : ∀ e1 ∈ edges, ∀ e2 ∈ edges, e1.edgeId = e2.edgeId →
      e1.srcNodeId = e2.srcNodeId ∧ e1.dstNodeId = e2.dstNodeId) :
    (mapLookup (dropEdgesTouching idx edges nid).edgesFrom m).getD [] =
      (edgeFromRows nodes edges m).filter fun off => !(edgeTouchPred edges nid off) := by
  have hvalid : ∀ r ∈ activeEdgeRows nodes edges, r < edges.length :=
    fun r hr => activeEdgeRows_lt nodes edges r hr
  have hfrom' : ∀ n, (mapLookup idx.edgesFrom n).getD [] =
      expectedFrom edges (activeEdgeRows nodes edges) n := by
    intro n
    simpa [expectedFrom, edgeFromRows] using hfrom n
  have hdrop := dropEdgeIds_from idx edges (touchingEdgeIds idx edges nid)
    (activeEdgeRows nodes edges) hrep hvalid hfrom' himm m
  have hslots := dropEdgesTouching_slots idx nodes edges nid hrep hfrom hto
  have hfilter :
      (activeEdgeRows nodes edges).filter (fun r =>
          match edgeSlotKey edges r with
          | some eid => !((touchingEdgeIds idx edges nid).contains eid)
          | none => true) =
        (activeEdgeRows nodes edges).filter fun off => !(edgeTouchPred edges nid off) := by
    have := hslots.liveRows
    have hdropLive := dropEdgeIds_slots idx edges (touchingEdgeIds idx edges nid)
      (activeEdgeRows nodes edges) hrep hvalid
    exact hdropLive.liveRows.symm.trans this
  rw [dropEdgesTouching_eq_ids, hdrop]
  have hfromEq :
      expectedFrom edges
          ((activeEdgeRows nodes edges).filter fun r =>
            match edgeSlotKey edges r with
            | some eid => !((touchingEdgeIds idx edges nid).contains eid)
            | none => true)
          m =
        expectedFrom edges
          ((activeEdgeRows nodes edges).filter fun off => !(edgeTouchPred edges nid off)) m := by
    rw [hfilter]
  rw [hfromEq]
  simp [expectedFrom, edgeFromRows, List.filter_filter, Bool.and_comm]

theorem dropEdgesTouching_to (idx : GraphIndex) (nodes : List NodeRow) (edges : List EdgeRow)
    (nid m : NodeId)
    (hrep : RepresentsSlots idx.activeEdges (edgeSlotKey edges) (activeEdgeRows nodes edges))
    (hfrom : ∀ n, (mapLookup idx.edgesFrom n).getD [] = edgeFromRows nodes edges n)
    (hto : ∀ n, (mapLookup idx.edgesTo n).getD [] = edgeToRows nodes edges n)
    (himm : ∀ e1 ∈ edges, ∀ e2 ∈ edges, e1.edgeId = e2.edgeId →
      e1.srcNodeId = e2.srcNodeId ∧ e1.dstNodeId = e2.dstNodeId) :
    (mapLookup (dropEdgesTouching idx edges nid).edgesTo m).getD [] =
      (edgeToRows nodes edges m).filter fun off => !(edgeTouchPred edges nid off) := by
  have hvalid : ∀ r ∈ activeEdgeRows nodes edges, r < edges.length :=
    fun r hr => activeEdgeRows_lt nodes edges r hr
  have hto' : ∀ n, (mapLookup idx.edgesTo n).getD [] =
      expectedTo edges (activeEdgeRows nodes edges) n := by
    intro n
    simpa [expectedTo, edgeToRows] using hto n
  have hdrop := dropEdgeIds_to idx edges (touchingEdgeIds idx edges nid)
    (activeEdgeRows nodes edges) hrep hvalid hto' himm m
  have hslots := dropEdgesTouching_slots idx nodes edges nid hrep hfrom hto
  have hfilter :
      (activeEdgeRows nodes edges).filter (fun r =>
          match edgeSlotKey edges r with
          | some eid => !((touchingEdgeIds idx edges nid).contains eid)
          | none => true) =
        (activeEdgeRows nodes edges).filter fun off => !(edgeTouchPred edges nid off) := by
    have := hslots.liveRows
    have hdropLive := dropEdgeIds_slots idx edges (touchingEdgeIds idx edges nid)
      (activeEdgeRows nodes edges) hrep hvalid
    exact hdropLive.liveRows.symm.trans this
  rw [dropEdgesTouching_eq_ids, hdrop]
  have htoEq :
      expectedTo edges
          ((activeEdgeRows nodes edges).filter fun r =>
            match edgeSlotKey edges r with
            | some eid => !((touchingEdgeIds idx edges nid).contains eid)
            | none => true)
          m =
        expectedTo edges
          ((activeEdgeRows nodes edges).filter fun off => !(edgeTouchPred edges nid off)) m := by
    rw [hfilter]
  rw [htoEq]
  simp [expectedTo, edgeToRows, List.filter_filter, Bool.and_comm]

theorem dropEdgesTouching_stable (idx : GraphIndex) (edges : List EdgeRow) (nid : NodeId) :
    (dropEdgesTouching idx edges nid).kinds = idx.kinds ∧
      (dropEdgesTouching idx edges nid).activeNodes = idx.activeNodes ∧
        (dropEdgesTouching idx edges nid).activeNodesById = idx.activeNodesById ∧
          (dropEdgesTouching idx edges nid).liveLeases = idx.liveLeases ∧
            (dropEdgesTouching idx edges nid).leasesByNode = idx.leasesByNode ∧
              (dropEdgesTouching idx edges nid).claimLease = idx.claimLease ∧
                (dropEdgesTouching idx edges nid).claimHistory = idx.claimHistory := by
  unfold dropEdgesTouching
  induction touchingEdgeIds idx edges nid generalizing idx with
  | nil =>
    simp
  | cons eid rest ih =>
    have hst := dropActiveEdge_stable idx edges eid
    have hby := dropActiveEdge_activeNodesById idx edges eid
    simp [List.foldl_cons]
    have := ih (dropActiveEdge idx edges eid)
    simp [this, hst, hby]

theorem nodeByIdRows_append_retired (nodes : List NodeRow) (row : NodeRow) (nid : NodeId)
    (hkind : row.kind = kRetired) :
    nodeByIdRows (nodes ++ [row]) nid =
      if nid == row.nodeId then [] else nodeByIdRows nodes nid := by
  have hrows := activeNodeRows_append_retired nodes row hkind
  unfold nodeByIdRows
  rw [hrows]
  by_cases hid : nid = row.nodeId
  · subst hid
    simp
    intro off hoff hnid
    have hlt := activeNodeRows_lt nodes off hoff
    cases hg : listGet? nodes off with
    | none =>
      simp [listGet?_append_lt nodes row off hlt, hg] at hnid
    | some r =>
      have hr : r.nodeId = row.nodeId := by
        simpa [listGet?_append_lt nodes row off hlt, hg] using hnid
      simp [hg, hr]
  · have hbeq : (nid == row.nodeId) = false := beq_false_of_ne hid
    simp [hbeq]
    apply List.filter_congr
    intro off hoff
    have hlt := activeNodeRows_lt nodes off hoff
    cases hg : listGet? nodes off with
    | none =>
      simp [listGet?_append_lt nodes row off hlt, hg]
    | some r =>
      simp [listGet?_append_lt nodes row off hlt, hg]
      by_cases hnid : r.nodeId = nid
      · have hne : (r.nodeId == row.nodeId) = false := by
          rw [hnid]
          exact beq_false_of_ne hid
        simp [hnid, hne, hid]
      · simp [hnid]

def nodeSlotKeysOf (nodes : List NodeRow) (rows : List Nat) : List (NodeId × Kind) :=
  rows.filterMap (nodeSlotKey nodes)

def tombstoneNodeRows (slots : LiveSlots (NodeId × Kind)) (nodes : List NodeRow)
    (rows : List Nat) : LiveSlots (NodeId × Kind) :=
  rows.foldl
    (fun acc i =>
      match nodeSlotKey nodes i with
      | some key => acc.tombstone key
      | none => acc)
    slots

theorem tombstoneNodeRows_eq (slots : LiveSlots (NodeId × Kind)) (nodes : List NodeRow)
    (rows : List Nat) (h : ∀ i ∈ rows, (nodeSlotKey nodes i).isSome = true) :
    tombstoneNodeRows slots nodes rows = tombstoneKeys slots (nodeSlotKeysOf nodes rows) := by
  induction rows generalizing slots with
  | nil =>
    simp [tombstoneNodeRows, tombstoneKeys, nodeSlotKeysOf]
  | cons i rest ih =>
    have hi := h i (by simp)
    cases hk : nodeSlotKey nodes i with
    | none =>
      simp [hk] at hi
    | some key =>
      have hrest : ∀ j ∈ rest, (nodeSlotKey nodes j).isSome = true :=
        fun j hj => h j (List.mem_cons_of_mem i hj)
      simp [tombstoneNodeRows, tombstoneKeys, nodeSlotKeysOf, hk]
      exact ih (slots.tombstone key) hrest

theorem nodeByIdRows_keys (nodes : List NodeRow) (nid : NodeId) (off : Nat)
    (h : off ∈ nodeByIdRows nodes nid) :
    ∃ row, listGet? nodes off = some row ∧ row.nodeId = nid ∧
      nodeSlotKey nodes off = some (nid, row.kind) := by
  have hf := List.mem_filter.mp h
  rcases activeNodeRows_get nodes off hf.1 with ⟨row, hget⟩
  have hnid : row.nodeId = nid := by
    simpa [hget] using hf.2
  exact ⟨row, hget, hnid, by simp [nodeSlotKey, hget, hnid]⟩

theorem retireNode_tombstone_slots (idx : GraphIndex) (nodes : List NodeRow) (nid : NodeId)
    (hrep : RepresentsSlots idx.activeNodes (nodeSlotKey nodes) (activeNodeRows nodes))
    (hby : (mapLookup idx.activeNodesById nid).getD [] = nodeByIdRows nodes nid) :
    RepresentsSlots
      (tombstoneNodeRows idx.activeNodes nodes
        ((mapLookup idx.activeNodesById nid).getD []))
      (nodeSlotKey nodes)
      ((activeNodeRows nodes).filter fun off =>
        match listGet? nodes off with
        | some row => !(row.nodeId == nid)
        | none => false) := by
  have hrows : (mapLookup idx.activeNodesById nid).getD [] = nodeByIdRows nodes nid := hby
  have hsome : ∀ i ∈ nodeByIdRows nodes nid, (nodeSlotKey nodes i).isSome = true := by
    intro i hi
    rcases nodeByIdRows_keys nodes nid i hi with ⟨_, _, _, hk⟩
    simp [hk]
  have htomb := tombstoneNodeRows_eq idx.activeNodes nodes (nodeByIdRows nodes nid) hsome
  have hrepT := represents_tombstoneKeys idx.activeNodes (nodeSlotKey nodes)
    (activeNodeRows nodes) (nodeSlotKeysOf nodes (nodeByIdRows nodes nid)) hrep
  have hfilter :
      (tombstoneKeys idx.activeNodes
          (nodeSlotKeysOf nodes (nodeByIdRows nodes nid))).liveRows =
        (activeNodeRows nodes).filter fun off =>
          match listGet? nodes off with
          | some row => !(row.nodeId == nid)
          | none => false := by
    rw [hrepT.liveRows]
    apply List.filter_congr
    intro off hoff
    rcases activeNodeRows_get nodes off hoff with ⟨row, hget⟩
    have hkey : nodeSlotKey nodes off = some (row.nodeId, row.kind) := by
      simp [nodeSlotKey, hget]
    have hiff :
        (row.nodeId, row.kind) ∈ nodeSlotKeysOf nodes (nodeByIdRows nodes nid) ↔
          row.nodeId = nid := by
      constructor
      · intro hmem
        rcases List.mem_filterMap.mp hmem with ⟨i, hi, hki⟩
        rcases nodeByIdRows_keys nodes nid i hi with ⟨row', hget', hnid', hk'⟩
        have hpair : (nid, row'.kind) = (row.nodeId, row.kind) :=
          Option.some.inj (hk'.symm.trans hki)
        have : nid = row.nodeId := congrArg Prod.fst hpair
        exact this.symm
      · intro hnid
        have hmem : off ∈ nodeByIdRows nodes nid := by
          apply List.mem_filter.mpr
          refine ⟨hoff, ?_⟩
          simp [hget, hnid]
        apply List.mem_filterMap.mpr
        exact ⟨off, hmem, by simp [hkey, hnid]⟩
    simp [hkey, hget, List.contains_eq_mem]
    by_cases hnid : row.nodeId = nid
    · have hmem := hiff.mpr hnid
      simp [hnid] at hmem
      simp [hnid, hmem]
    · have hnin : (row.nodeId, row.kind) ∉ nodeSlotKeysOf nodes (nodeByIdRows nodes nid) :=
        fun hmem => hnid (hiff.mp hmem)
      simp [hnid, hnin]
  rw [hrows, htomb]
  refine ⟨hrepT.wf, hfilter, ?_⟩
  intro k
  rw [hrepT.lookup, ← hrepT.liveRows, hfilter]

theorem retireNodeIndex_activeNodes (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).activeNodes =
      (tombstoneNodeRows idx.activeNodes nodes
        ((mapLookup idx.activeNodesById nid).getD [])).compact (nodeSlotKey nodes) := by
  unfold retireNodeIndex
  have hlease := (dropLeasesForNode_stable
    { idx with
      retiredNodes := setInsert idx.retiredNodes nid
      activeNodes :=
        ((mapLookup idx.activeNodesById nid).getD []).foldl
          (fun slots i =>
            match nodeSlotKey nodes i with
            | some key => slots.tombstone key
            | none => slots)
          idx.activeNodes
      activeNodesById := mapRemove idx.activeNodesById nid } claims nid).2.2.2.1
  have hedge := (dropEdgesTouching_stable
    (dropLeasesForNode
      { idx with
        retiredNodes := setInsert idx.retiredNodes nid
        activeNodes :=
          ((mapLookup idx.activeNodesById nid).getD []).foldl
            (fun slots i =>
              match nodeSlotKey nodes i with
              | some key => slots.tombstone key
              | none => slots)
            idx.activeNodes
        activeNodesById := mapRemove idx.activeNodesById nid } claims nid) edges nid).2.1
  simp [tombstoneNodeRows, hlease, hedge]

theorem retireNodeIndex_byId_self (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    mapLookup (retireNodeIndex idx nodes edges claims nid).activeNodesById nid = none := by
  unfold retireNodeIndex
  have hlease := (dropLeasesForNode_stable
    { idx with
      retiredNodes := setInsert idx.retiredNodes nid
      activeNodes :=
        ((mapLookup idx.activeNodesById nid).getD []).foldl
          (fun slots i =>
            match nodeSlotKey nodes i with
            | some key => slots.tombstone key
            | none => slots)
          idx.activeNodes
      activeNodesById := mapRemove idx.activeNodesById nid } claims nid).2.2.2.2.1
  have hedge := (dropEdgesTouching_stable
    (dropLeasesForNode
      { idx with
        retiredNodes := setInsert idx.retiredNodes nid
        activeNodes :=
          ((mapLookup idx.activeNodesById nid).getD []).foldl
            (fun slots i =>
              match nodeSlotKey nodes i with
              | some key => slots.tombstone key
              | none => slots)
            idx.activeNodes
        activeNodesById := mapRemove idx.activeNodesById nid } claims nid) edges nid).2.2.1
  simp [hlease, hedge, mapLookup_remove_none]

theorem retireNodeIndex_byId_other (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid m : NodeId) (h : m ≠ nid) :
    mapLookup (retireNodeIndex idx nodes edges claims nid).activeNodesById m =
      mapLookup idx.activeNodesById m := by
  unfold retireNodeIndex
  have hlease := (dropLeasesForNode_stable
    { idx with
      retiredNodes := setInsert idx.retiredNodes nid
      activeNodes :=
        ((mapLookup idx.activeNodesById nid).getD []).foldl
          (fun slots i =>
            match nodeSlotKey nodes i with
            | some key => slots.tombstone key
            | none => slots)
          idx.activeNodes
      activeNodesById := mapRemove idx.activeNodesById nid } claims nid).2.2.2.2.1
  have hedge := (dropEdgesTouching_stable
    (dropLeasesForNode
      { idx with
        retiredNodes := setInsert idx.retiredNodes nid
        activeNodes :=
          ((mapLookup idx.activeNodesById nid).getD []).foldl
            (fun slots i =>
              match nodeSlotKey nodes i with
              | some key => slots.tombstone key
              | none => slots)
            idx.activeNodes
        activeNodesById := mapRemove idx.activeNodesById nid } claims nid) edges nid).2.2.1
  simp [hlease, hedge, mapLookup_remove_ne _ _ _ h]

theorem retireNodeIndex_slots_append (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (row : NodeRow)
    (hkind : row.kind = kRetired)
    (hrep : RepresentsSlots idx.activeNodes (nodeSlotKey nodes) (activeNodeRows nodes))
    (hby : (mapLookup idx.activeNodesById row.nodeId).getD [] = nodeByIdRows nodes row.nodeId) :
    RepresentsSlots (retireNodeIndex idx (nodes ++ [row]) edges claims row.nodeId).activeNodes
      (nodeSlotKey (nodes ++ [row])) (activeNodeRows (nodes ++ [row])) := by
  have happ := represents_node_append idx.activeNodes nodes row hrep
  have hby' : (mapLookup idx.activeNodesById row.nodeId).getD [] =
      nodeByIdRows nodes row.nodeId := hby
  have htomb := retireNode_tombstone_slots idx nodes row.nodeId hrep hby'
  have hkey : ∀ off ∈ activeNodeRows nodes,
      nodeSlotKey (nodes ++ [row]) off = nodeSlotKey nodes off := by
    intro off hoff
    exact nodeSlotKey_append_lt nodes row off (activeNodeRows_lt nodes off hoff)
  have hsome : ∀ i ∈ nodeByIdRows nodes row.nodeId,
      (nodeSlotKey (nodes ++ [row]) i).isSome = true := by
    intro i hi
    rcases nodeByIdRows_keys nodes row.nodeId i hi with ⟨_, _, _, hk⟩
    have hlt := activeNodeRows_lt nodes i (List.mem_filter.mp hi).1
    have hk' := nodeSlotKey_append_lt nodes row i hlt
    simp [hk', hk]
  have htomb' := tombstoneNodeRows_eq idx.activeNodes (nodes ++ [row])
    (nodeByIdRows nodes row.nodeId) hsome
  have hkeysEq :
      nodeSlotKeysOf (nodes ++ [row]) (nodeByIdRows nodes row.nodeId) =
        nodeSlotKeysOf nodes (nodeByIdRows nodes row.nodeId) := by
    unfold nodeSlotKeysOf
    have hgen : ∀ rows : List Nat, (∀ i ∈ rows, i ∈ nodeByIdRows nodes row.nodeId) →
        rows.filterMap (nodeSlotKey (nodes ++ [row])) =
          rows.filterMap (nodeSlotKey nodes) := by
      intro rows
      induction rows with
      | nil =>
        intro _
        rfl
      | cons i rest ih =>
        intro hmem
        have hi := hmem i (by simp)
        have hlt := activeNodeRows_lt nodes i (List.mem_filter.mp hi).1
        have hk := nodeSlotKey_append_lt nodes row i hlt
        have hrest : ∀ j ∈ rest, j ∈ nodeByIdRows nodes row.nodeId :=
          fun j hj => hmem j (List.mem_cons_of_mem i hj)
        simp [List.filterMap_cons, hk, ih hrest]
    exact hgen _ (fun i hi => hi)
  have hrepApp := represents_tombstoneKeys idx.activeNodes (nodeSlotKey (nodes ++ [row]))
    (activeNodeRows nodes)
    (nodeSlotKeysOf (nodes ++ [row]) (nodeByIdRows nodes row.nodeId)) happ
  have hrowsNew := activeNodeRows_append_retired nodes row hkind
  have hfilter :
      (activeNodeRows nodes).filter (fun r =>
          match nodeSlotKey (nodes ++ [row]) r with
          | some key =>
            !((nodeSlotKeysOf (nodes ++ [row]) (nodeByIdRows nodes row.nodeId)).contains key)
          | none => true) =
        activeNodeRows (nodes ++ [row]) := by
    rw [hrowsNew]
    apply List.filter_congr
    intro off hoff
    rcases activeNodeRows_get nodes off hoff with ⟨r, hget⟩
    have hlt := activeNodeRows_lt nodes off hoff
    have hget' : listGet? (nodes ++ [row]) off = some r := by
      simpa [listGet?_append_lt nodes row off hlt] using hget
    have hkeyOff : nodeSlotKey (nodes ++ [row]) off = some (r.nodeId, r.kind) := by
      simp [nodeSlotKey, hget']
    simp [hkeyOff, hget]
    have hiff :
        (r.nodeId, r.kind) ∈ nodeSlotKeysOf (nodes ++ [row]) (nodeByIdRows nodes row.nodeId) ↔
          r.nodeId = row.nodeId := by
      constructor
      · intro hmem
        rcases List.mem_filterMap.mp hmem with ⟨i, hi, hki⟩
        rcases nodeByIdRows_keys nodes row.nodeId i hi with ⟨r', hgeti, hnid, hk⟩
        have hlt' := activeNodeRows_lt nodes i (List.mem_filter.mp hi).1
        have hkApp : nodeSlotKey (nodes ++ [row]) i = some (row.nodeId, r'.kind) := by
          have := nodeSlotKey_append_lt nodes row i hlt'
          simp [this, hk, hnid]
        have hpair : (row.nodeId, r'.kind) = (r.nodeId, r.kind) :=
          Option.some.inj (hkApp.symm.trans hki)
        exact (congrArg Prod.fst hpair).symm
      · intro hnid
        have hmem : off ∈ nodeByIdRows nodes row.nodeId := by
          apply List.mem_filter.mpr
          refine ⟨hoff, ?_⟩
          simp [hget, hnid]
        apply List.mem_filterMap.mpr
        exact ⟨off, hmem, by simp [hkeyOff, hnid]⟩
    by_cases hnid : r.nodeId = row.nodeId
    · have hmem := hiff.mpr hnid
      simp [hnid] at hmem
      simp [hnid, hmem]
    · have hnin : (r.nodeId, r.kind) ∉
          nodeSlotKeysOf (nodes ++ [row]) (nodeByIdRows nodes row.nodeId) :=
        fun hmem => hnid (hiff.mp hmem)
      have hne : (r.nodeId == row.nodeId) = false := beq_false_of_ne hnid
      simp [hne, hnin]
  have hlive :
      (tombstoneNodeRows idx.activeNodes (nodes ++ [row])
          ((mapLookup idx.activeNodesById row.nodeId).getD [])).liveRows =
        activeNodeRows (nodes ++ [row]) := by
    rw [hby', htomb', hrepApp.liveRows, hrowsNew]
    apply List.filter_congr
    intro off hoff
    rcases activeNodeRows_get nodes off hoff with ⟨r, hget⟩
    have hlt := activeNodeRows_lt nodes off hoff
    have hget' : listGet? (nodes ++ [row]) off = some r := by
      simpa [listGet?_append_lt nodes row off hlt] using hget
    have hkeyOff : nodeSlotKey (nodes ++ [row]) off = some (r.nodeId, r.kind) := by
      simp [nodeSlotKey, hget']
    simp [hkeyOff, hget]
    have hiff :
        (r.nodeId, r.kind) ∈ nodeSlotKeysOf (nodes ++ [row]) (nodeByIdRows nodes row.nodeId) ↔
          r.nodeId = row.nodeId := by
      constructor
      · intro hmem
        rcases List.mem_filterMap.mp hmem with ⟨i, hi, hki⟩
        rcases nodeByIdRows_keys nodes row.nodeId i hi with ⟨r', hgeti, hnid, hk⟩
        have hlt' := activeNodeRows_lt nodes i (List.mem_filter.mp hi).1
        have hkApp : nodeSlotKey (nodes ++ [row]) i = some (row.nodeId, r'.kind) := by
          have := nodeSlotKey_append_lt nodes row i hlt'
          simp [this, hk, hnid]
        have hpair : (row.nodeId, r'.kind) = (r.nodeId, r.kind) :=
          Option.some.inj (hkApp.symm.trans hki)
        exact (congrArg Prod.fst hpair).symm
      · intro hnid
        have hmem : off ∈ nodeByIdRows nodes row.nodeId := by
          apply List.mem_filter.mpr
          refine ⟨hoff, ?_⟩
          simp [hget, hnid]
        apply List.mem_filterMap.mpr
        exact ⟨off, hmem, by simp [hkeyOff, hnid]⟩
    by_cases hnid : r.nodeId = row.nodeId
    · have hmem := hiff.mpr hnid
      simp [hnid] at hmem
      simp [hnid, hmem]
    · have hnin : (r.nodeId, r.kind) ∉
          nodeSlotKeysOf (nodes ++ [row]) (nodeByIdRows nodes row.nodeId) :=
        fun hmem => hnid (hiff.mp hmem)
      have hne : (r.nodeId == row.nodeId) = false := beq_false_of_ne hnid
      simp [hne, hnin]
  have hact := retireNodeIndex_activeNodes idx (nodes ++ [row]) edges claims row.nodeId
  have hslotsEq :
      tombstoneNodeRows idx.activeNodes (nodes ++ [row])
          ((mapLookup idx.activeNodesById row.nodeId).getD []) =
        tombstoneKeys idx.activeNodes
          (nodeSlotKeysOf (nodes ++ [row]) (nodeByIdRows nodes row.nodeId)) := by
    rw [hby']
    exact htomb'
  rw [hact, hslotsEq]
  refine ⟨compact_preserves_wf _ _ hrepApp.wf, ?_, ?_⟩
  · rw [compact_liveRows, ← hslotsEq]
    exact hlive
  · intro k
    rw [compact_preserves_offset _ _ k hrepApp.wf, hrepApp.lookup, ← hrepApp.liveRows]
    have hliveT :
        (tombstoneKeys idx.activeNodes
            (nodeSlotKeysOf (nodes ++ [row]) (nodeByIdRows nodes row.nodeId))).liveRows =
          activeNodeRows (nodes ++ [row]) := by
      rw [← hslotsEq]
      exact hlive
    rw [hliveT]

theorem retireNodeIndex_byId_append (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (row : NodeRow) (nid : NodeId)
    (hkind : row.kind = kRetired)
    (hby : ∀ m, (mapLookup idx.activeNodesById m).getD [] = nodeByIdRows nodes m) :
    (mapLookup (retireNodeIndex idx (nodes ++ [row]) edges claims row.nodeId).activeNodesById
        nid).getD [] =
      nodeByIdRows (nodes ++ [row]) nid := by
  have hnew := nodeByIdRows_append_retired nodes row nid hkind
  by_cases hid : nid = row.nodeId
  · subst hid
    have hself := retireNodeIndex_byId_self idx (nodes ++ [row]) edges claims row.nodeId
    simp [hself, hnew]
  · have hother := retireNodeIndex_byId_other idx (nodes ++ [row]) edges claims row.nodeId nid
      hid
    have hbeq : (nid == row.nodeId) = false := beq_false_of_ne hid
    simp [hother, hby nid, hnew, hbeq]

theorem noteNode_retired_eq (idx : GraphIndex) (nodes : List NodeRow) (edges : List EdgeRow)
    (claims : List ClaimRow) (i : Nat) (row : NodeRow)
    (hget : listGet? nodes i = some row)
    (hkind : row.kind = kRetired) :
    noteNode idx nodes edges claims i =
      retireNodeIndex
        { idx with
          nodeExists := setInsert idx.nodeExists row.nodeId
          nodeIdsOldest :=
            if listContains idx.nodeExists row.nodeId then idx.nodeIdsOldest
            else idx.nodeIdsOldest ++ [row.nodeId]
          nodeHistory := pushListMap idx.nodeHistory row.nodeId i
          carriedKinds :=
            match mapLookup idx.carriedKinds row.nodeId with
            | none => mapInsert idx.carriedKinds row.nodeId [row.kind]
            | some ks => mapInsert idx.carriedKinds row.nodeId (setInsert ks row.kind) }
        nodes edges claims row.nodeId := by
  have hk : (row.kind == kRetired) = true := by simp [hkind]
  simp [noteNode, hget, hk]

theorem nodeRetired_append_retired (s : RecState) (row : NodeRow) (hkind : row.kind = kRetired)
    (n : NodeId) :
    (toCore { s with nodes := s.nodes ++ [row] }).nodeRetired n =
      ((toCore s).nodeRetired n || n == row.nodeId) := by
  have hto := toCore_push_node s row
  simp [hto, GraphState.nodeRetired, List.any_cons, hkind]
  by_cases hid : n = row.nodeId
  · subst hid
    simp
  · have hbeq : (row.nodeId == n) = false := beq_false_of_ne (Ne.symm hid)
    have hbeq' : (n == row.nodeId) = false := beq_false_of_ne hid
    simp [hbeq, hbeq']

theorem retireNodeIndex_claimLease (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).claimLease = idx.claimLease := by
  unfold retireNodeIndex
  have hlease := (dropLeasesForNode_stable
    { idx with
      retiredNodes := setInsert idx.retiredNodes nid
      activeNodes :=
        ((mapLookup idx.activeNodesById nid).getD []).foldl
          (fun slots i =>
            match nodeSlotKey nodes i with
            | some key => slots.tombstone key
            | none => slots)
          idx.activeNodes
      activeNodesById := mapRemove idx.activeNodesById nid } claims nid).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hedge := (dropEdgesTouching_stable
    (dropLeasesForNode
      { idx with
        retiredNodes := setInsert idx.retiredNodes nid
        activeNodes :=
          ((mapLookup idx.activeNodesById nid).getD []).foldl
            (fun slots i =>
              match nodeSlotKey nodes i with
              | some key => slots.tombstone key
              | none => slots)
            idx.activeNodes
        activeNodesById := mapRemove idx.activeNodesById nid } claims nid) edges nid).2.2.2.2.2.1
  simp [hlease, hedge]

theorem retireNodeIndex_claimHistory (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).claimHistory = idx.claimHistory := by
  unfold retireNodeIndex
  have hlease := (dropLeasesForNode_stable
    { idx with
      retiredNodes := setInsert idx.retiredNodes nid
      activeNodes :=
        ((mapLookup idx.activeNodesById nid).getD []).foldl
          (fun slots i =>
            match nodeSlotKey nodes i with
            | some key => slots.tombstone key
            | none => slots)
          idx.activeNodes
      activeNodesById := mapRemove idx.activeNodesById nid } claims nid).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hedge := (dropEdgesTouching_stable
    (dropLeasesForNode
      { idx with
        retiredNodes := setInsert idx.retiredNodes nid
        activeNodes :=
          ((mapLookup idx.activeNodesById nid).getD []).foldl
            (fun slots i =>
              match nodeSlotKey nodes i with
              | some key => slots.tombstone key
              | none => slots)
            idx.activeNodes
        activeNodesById := mapRemove idx.activeNodesById nid } claims nid) edges nid).2.2.2.2.2.2
  simp [hlease, hedge]

theorem retireNodeIndex_liveLeases (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).liveLeases =
      (dropLeasesForNode
        { idx with
          retiredNodes := setInsert idx.retiredNodes nid
          activeNodes :=
            ((mapLookup idx.activeNodesById nid).getD []).foldl
              (fun slots i =>
                match nodeSlotKey nodes i with
                | some key => slots.tombstone key
                | none => slots)
              idx.activeNodes
          activeNodesById := mapRemove idx.activeNodesById nid }
        claims nid).liveLeases := by
  unfold retireNodeIndex
  have hedge := (dropEdgesTouching_stable
    (dropLeasesForNode
      { idx with
        retiredNodes := setInsert idx.retiredNodes nid
        activeNodes :=
          ((mapLookup idx.activeNodesById nid).getD []).foldl
            (fun slots i =>
              match nodeSlotKey nodes i with
              | some key => slots.tombstone key
              | none => slots)
            idx.activeNodes
        activeNodesById := mapRemove idx.activeNodesById nid } claims nid) edges nid).2.2.2.1
  simp [hedge]

theorem retireNodeIndex_leasesByNode (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).leasesByNode =
      (dropLeasesForNode
        { idx with
          retiredNodes := setInsert idx.retiredNodes nid
          activeNodes :=
            ((mapLookup idx.activeNodesById nid).getD []).foldl
              (fun slots i =>
                match nodeSlotKey nodes i with
                | some key => slots.tombstone key
                | none => slots)
              idx.activeNodes
          activeNodesById := mapRemove idx.activeNodesById nid }
        claims nid).leasesByNode := by
  unfold retireNodeIndex
  have hedge := (dropEdgesTouching_stable
    (dropLeasesForNode
      { idx with
        retiredNodes := setInsert idx.retiredNodes nid
        activeNodes :=
          ((mapLookup idx.activeNodesById nid).getD []).foldl
            (fun slots i =>
              match nodeSlotKey nodes i with
              | some key => slots.tombstone key
              | none => slots)
            idx.activeNodes
        activeNodesById := mapRemove idx.activeNodesById nid } claims nid) edges nid).2.2.2.2.1
  simp [hedge]

theorem retireNodeIndex_activeEdges (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).activeEdges =
      (dropEdgesTouching
        (dropLeasesForNode
          { idx with
            retiredNodes := setInsert idx.retiredNodes nid
            activeNodes :=
              ((mapLookup idx.activeNodesById nid).getD []).foldl
                (fun slots i =>
                  match nodeSlotKey nodes i with
                  | some key => slots.tombstone key
                  | none => slots)
                idx.activeNodes
            activeNodesById := mapRemove idx.activeNodesById nid }
          claims nid)
        edges nid).activeEdges := by
  simp [retireNodeIndex]

theorem retireNodeIndex_edgesFrom (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).edgesFrom =
      (dropEdgesTouching
        (dropLeasesForNode
          { idx with
            retiredNodes := setInsert idx.retiredNodes nid
            activeNodes :=
              ((mapLookup idx.activeNodesById nid).getD []).foldl
                (fun slots i =>
                  match nodeSlotKey nodes i with
                  | some key => slots.tombstone key
                  | none => slots)
                idx.activeNodes
            activeNodesById := mapRemove idx.activeNodesById nid }
          claims nid)
        edges nid).edgesFrom := by
  simp [retireNodeIndex]

theorem retireNodeIndex_edgesTo (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).edgesTo =
      (dropEdgesTouching
        (dropLeasesForNode
          { idx with
            retiredNodes := setInsert idx.retiredNodes nid
            activeNodes :=
              ((mapLookup idx.activeNodesById nid).getD []).foldl
                (fun slots i =>
                  match nodeSlotKey nodes i with
                  | some key => slots.tombstone key
                  | none => slots)
                idx.activeNodes
            activeNodesById := mapRemove idx.activeNodesById nid }
          claims nid)
        edges nid).edgesTo := by
  simp [retireNodeIndex]

theorem dropLeasesForNode_edges (idx : GraphIndex) (claims : List ClaimRow) (nid : NodeId) :
    (dropLeasesForNode idx claims nid).activeEdges = idx.activeEdges ∧
      (dropLeasesForNode idx claims nid).edgesFrom = idx.edgesFrom ∧
        (dropLeasesForNode idx claims nid).edgesTo = idx.edgesTo := by
  simp [dropLeasesForNode]

theorem retireNodeIndex_kinds (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).kinds = idx.kinds := by
  unfold retireNodeIndex
  have hlease := (dropLeasesForNode_stable
    { idx with
      retiredNodes := setInsert idx.retiredNodes nid
      activeNodes :=
        ((mapLookup idx.activeNodesById nid).getD []).foldl
          (fun slots i =>
            match nodeSlotKey nodes i with
            | some key => slots.tombstone key
            | none => slots)
          idx.activeNodes
      activeNodesById := mapRemove idx.activeNodesById nid } claims nid).1
  have hedge := (dropEdgesTouching_stable
    (dropLeasesForNode
      { idx with
        retiredNodes := setInsert idx.retiredNodes nid
        activeNodes :=
          ((mapLookup idx.activeNodesById nid).getD []).foldl
            (fun slots i =>
              match nodeSlotKey nodes i with
              | some key => slots.tombstone key
              | none => slots)
            idx.activeNodes
        activeNodesById := mapRemove idx.activeNodesById nid } claims nid) edges nid).1
  simp [hlease, hedge]

theorem dropEdgesTouching_sets (idx : GraphIndex) (edges : List EdgeRow) (nid : NodeId) :
    (dropEdgesTouching idx edges nid).nodeExists = idx.nodeExists ∧
      (dropEdgesTouching idx edges nid).retiredNodes = idx.retiredNodes ∧
        (dropEdgesTouching idx edges nid).edgeExists = idx.edgeExists ∧
          (dropEdgesTouching idx edges nid).retiredEdges = idx.retiredEdges ∧
            (dropEdgesTouching idx edges nid).claimExists = idx.claimExists ∧
              (dropEdgesTouching idx edges nid).retiredClaims = idx.retiredClaims ∧
                (dropEdgesTouching idx edges nid).changesAt = idx.changesAt := by
  unfold dropEdgesTouching
  induction touchingEdgeIds idx edges nid generalizing idx with
  | nil =>
    simp
  | cons eid rest ih =>
    have hst := dropActiveEdge_stable idx edges eid
    simp [List.foldl_cons]
    have := ih (dropActiveEdge idx edges eid)
    simp [this, hst]

theorem retireNodeIndex_nodeExists (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).nodeExists = idx.nodeExists := by
  unfold retireNodeIndex
  have hlease := (dropLeasesForNode_stable
    { idx with
      retiredNodes := setInsert idx.retiredNodes nid
      activeNodes :=
        ((mapLookup idx.activeNodesById nid).getD []).foldl
          (fun slots i =>
            match nodeSlotKey nodes i with
            | some key => slots.tombstone key
            | none => slots)
          idx.activeNodes
      activeNodesById := mapRemove idx.activeNodesById nid } claims nid).2.1
  have hedge := (dropEdgesTouching_sets
    (dropLeasesForNode
      { idx with
        retiredNodes := setInsert idx.retiredNodes nid
        activeNodes :=
          ((mapLookup idx.activeNodesById nid).getD []).foldl
            (fun slots i =>
              match nodeSlotKey nodes i with
              | some key => slots.tombstone key
              | none => slots)
            idx.activeNodes
        activeNodesById := mapRemove idx.activeNodesById nid } claims nid) edges nid).1
  simp [hlease, hedge]

theorem retireNodeIndex_retiredNodes (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).retiredNodes =
      setInsert idx.retiredNodes nid := by
  unfold retireNodeIndex
  have hlease := (dropLeasesForNode_stable
    { idx with
      retiredNodes := setInsert idx.retiredNodes nid
      activeNodes :=
        ((mapLookup idx.activeNodesById nid).getD []).foldl
          (fun slots i =>
            match nodeSlotKey nodes i with
            | some key => slots.tombstone key
            | none => slots)
          idx.activeNodes
      activeNodesById := mapRemove idx.activeNodesById nid } claims nid).2.2.1
  have hedge := (dropEdgesTouching_sets
    (dropLeasesForNode
      { idx with
        retiredNodes := setInsert idx.retiredNodes nid
        activeNodes :=
          ((mapLookup idx.activeNodesById nid).getD []).foldl
            (fun slots i =>
              match nodeSlotKey nodes i with
              | some key => slots.tombstone key
              | none => slots)
            idx.activeNodes
        activeNodesById := mapRemove idx.activeNodesById nid } claims nid) edges nid).2.1
  simp [hlease, hedge]

theorem retireNodeIndex_claimExists (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).claimExists = idx.claimExists := by
  unfold retireNodeIndex
  have hlease := (dropLeasesForNode_stable
    { idx with
      retiredNodes := setInsert idx.retiredNodes nid
      activeNodes :=
        ((mapLookup idx.activeNodesById nid).getD []).foldl
          (fun slots i =>
            match nodeSlotKey nodes i with
            | some key => slots.tombstone key
            | none => slots)
          idx.activeNodes
      activeNodesById := mapRemove idx.activeNodesById nid } claims nid).2.2.2.2.2.2.2.2.2.2.1
  have hedge := (dropEdgesTouching_sets
    (dropLeasesForNode
      { idx with
        retiredNodes := setInsert idx.retiredNodes nid
        activeNodes :=
          ((mapLookup idx.activeNodesById nid).getD []).foldl
            (fun slots i =>
              match nodeSlotKey nodes i with
              | some key => slots.tombstone key
              | none => slots)
            idx.activeNodes
        activeNodesById := mapRemove idx.activeNodesById nid } claims nid) edges nid).2.2.2.2.1
  simp [hlease, hedge]

theorem retireNodeIndex_retiredClaims (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).retiredClaims = idx.retiredClaims := by
  unfold retireNodeIndex
  have hlease := (dropLeasesForNode_stable
    { idx with
      retiredNodes := setInsert idx.retiredNodes nid
      activeNodes :=
        ((mapLookup idx.activeNodesById nid).getD []).foldl
          (fun slots i =>
            match nodeSlotKey nodes i with
            | some key => slots.tombstone key
            | none => slots)
          idx.activeNodes
      activeNodesById := mapRemove idx.activeNodesById nid } claims nid).2.2.2.2.2.2.2.2.2.2.2.1
  have hedge := (dropEdgesTouching_sets
    (dropLeasesForNode
      { idx with
        retiredNodes := setInsert idx.retiredNodes nid
        activeNodes :=
          ((mapLookup idx.activeNodesById nid).getD []).foldl
            (fun slots i =>
              match nodeSlotKey nodes i with
              | some key => slots.tombstone key
              | none => slots)
            idx.activeNodes
        activeNodesById := mapRemove idx.activeNodesById nid } claims nid) edges nid).2.2.2.2.2.1
  simp [hlease, hedge]

theorem retireNodeIndex_edgeExists (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).edgeExists = idx.edgeExists := by
  unfold retireNodeIndex
  have hlease := (dropLeasesForNode_stable
    { idx with
      retiredNodes := setInsert idx.retiredNodes nid
      activeNodes :=
        ((mapLookup idx.activeNodesById nid).getD []).foldl
          (fun slots i =>
            match nodeSlotKey nodes i with
            | some key => slots.tombstone key
            | none => slots)
          idx.activeNodes
      activeNodesById := mapRemove idx.activeNodesById nid } claims nid).2.2.2.2.2.1
  have hedge := (dropEdgesTouching_sets
    (dropLeasesForNode
      { idx with
        retiredNodes := setInsert idx.retiredNodes nid
        activeNodes :=
          ((mapLookup idx.activeNodesById nid).getD []).foldl
            (fun slots i =>
              match nodeSlotKey nodes i with
              | some key => slots.tombstone key
              | none => slots)
            idx.activeNodes
        activeNodesById := mapRemove idx.activeNodesById nid } claims nid) edges nid).2.2.1
  simp [hlease, hedge]

theorem retireNodeIndex_retiredEdges (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).retiredEdges = idx.retiredEdges := by
  unfold retireNodeIndex
  have hlease := (dropLeasesForNode_stable
    { idx with
      retiredNodes := setInsert idx.retiredNodes nid
      activeNodes :=
        ((mapLookup idx.activeNodesById nid).getD []).foldl
          (fun slots i =>
            match nodeSlotKey nodes i with
            | some key => slots.tombstone key
            | none => slots)
          idx.activeNodes
      activeNodesById := mapRemove idx.activeNodesById nid } claims nid).2.2.2.2.2.2.1
  have hedge := (dropEdgesTouching_sets
    (dropLeasesForNode
      { idx with
        retiredNodes := setInsert idx.retiredNodes nid
        activeNodes :=
          ((mapLookup idx.activeNodesById nid).getD []).foldl
            (fun slots i =>
              match nodeSlotKey nodes i with
              | some key => slots.tombstone key
              | none => slots)
            idx.activeNodes
        activeNodesById := mapRemove idx.activeNodesById nid } claims nid) edges nid).2.2.2.1
  simp [hlease, hedge]

theorem retireNodeIndex_changesAt (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).changesAt = idx.changesAt := by
  unfold retireNodeIndex
  have hlease := (dropLeasesForNode_stable
    { idx with
      retiredNodes := setInsert idx.retiredNodes nid
      activeNodes :=
        ((mapLookup idx.activeNodesById nid).getD []).foldl
          (fun slots i =>
            match nodeSlotKey nodes i with
            | some key => slots.tombstone key
            | none => slots)
          idx.activeNodes
      activeNodesById := mapRemove idx.activeNodesById nid } claims nid).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hedge := (dropEdgesTouching_sets
    (dropLeasesForNode
      { idx with
        retiredNodes := setInsert idx.retiredNodes nid
        activeNodes :=
          ((mapLookup idx.activeNodesById nid).getD []).foldl
            (fun slots i =>
              match nodeSlotKey nodes i with
              | some key => slots.tombstone key
              | none => slots)
            idx.activeNodes
        activeNodesById := mapRemove idx.activeNodesById nid } claims nid) edges nid).2.2.2.2.2.2
  simp [hlease, hedge]

theorem dropLeasesForNode_congr (idx idx' : GraphIndex) (claims : List ClaimRow) (nid : NodeId)
    (hleases : idx'.liveLeases = idx.liveLeases)
    (hby : idx'.leasesByNode = idx.leasesByNode) :
    (dropLeasesForNode idx' claims nid).liveLeases =
        (dropLeasesForNode idx claims nid).liveLeases ∧
      (dropLeasesForNode idx' claims nid).leasesByNode =
        (dropLeasesForNode idx claims nid).leasesByNode := by
  simp [dropLeasesForNode, hleases, hby]

theorem edgeFromRows_append_retired_touch (nodes : List NodeRow) (edges : List EdgeRow)
    (row : NodeRow) (nid : NodeId) (hkind : row.kind = kRetired) :
    edgeFromRows (nodes ++ [row]) edges nid =
      (edgeFromRows nodes edges nid).filter fun off => !(edgeTouchPred edges row.nodeId off) := by
  have h := edgeFromRows_append_node_retired nodes edges row nid hkind
  rw [h]
  apply List.filter_congr
  intro off hoff
  have hact : off ∈ activeEdgeRows nodes edges := (List.mem_filter.mp hoff).1
  have ⟨e, hget⟩ := activeEdgeRows_get nodes edges off hact
  simp [edgeTouchPred, hget]

theorem edgeToRows_append_retired_touch (nodes : List NodeRow) (edges : List EdgeRow)
    (row : NodeRow) (nid : NodeId) (hkind : row.kind = kRetired) :
    edgeToRows (nodes ++ [row]) edges nid =
      (edgeToRows nodes edges nid).filter fun off => !(edgeTouchPred edges row.nodeId off) := by
  have h := edgeToRows_append_node_retired nodes edges row nid hkind
  rw [h]
  apply List.filter_congr
  intro off hoff
  have hact : off ∈ activeEdgeRows nodes edges := (List.mem_filter.mp hoff).1
  have ⟨e, hget⟩ := activeEdgeRows_get nodes edges off hact
  simp [edgeTouchPred, hget]

theorem activeEdgeRows_append_retired_touch (nodes : List NodeRow) (edges : List EdgeRow)
    (row : NodeRow) (hkind : row.kind = kRetired) :
    activeEdgeRows (nodes ++ [row]) edges =
      (activeEdgeRows nodes edges).filter fun off => !(edgeTouchPred edges row.nodeId off) := by
  have h := activeEdgeRows_append_node_retired nodes edges row hkind
  rw [h]
  apply List.filter_congr
  intro off hoff
  have ⟨e, hget⟩ := activeEdgeRows_get nodes edges off hoff
  simp [edgeTouchPred, hget]

theorem recordNode_retire_preserves (s : RecState) (now : Timestamp) (nid : NodeId)
    (val : Option String) (eventId : EventId) (g' : GraphState)
    (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s)
    (hstep : step (toCore s) now (.recordNode nid kRetired val) = .ok (eventId, g')) :
    IndexRepresents (applyChecked s (nextEventRec s now) (.recordNode nid kRetired val)) ∧
      toCore (applyChecked s (nextEventRec s now) (.recordNode nid kRetired val)) = g' := by
  let ev := nextEventRec s now
  let row := recordNodeRow ev nid kRetired val
  let s' := applyChecked s ev (.recordNode nid kRetired val)
  have hg := (recordNode_ok_iff (toCore s) g' now nid kRetired val eventId).mp hstep
  have hev : ev = nextEvent (toCore s) now := nextEventRec_eq s now
  have hrowCore :
      row =
        { eventId := (toCore s).lastEventId + 1, nodeId := nid, kind := kRetired, value := val } := by
    simp [row, recordNodeRow, ev, nextEventRec, lastEventId_toCore]
  have hcore : toCore s' = g' := by
    have hs' := applyChecked_recordNode_eq s ev nid kRetired val
    simp [s', hs', hg.2.2.2.2.2.2, toCore, reverse_append_row, hev, row, recordNodeRow, ev,
      nextEvent, hrowCore]
  let nodes' := s.nodes ++ [row]
  let idx0 := noteEvent s.index ev
  let idx1 : GraphIndex :=
    { idx0 with
      nodeExists := setInsert idx0.nodeExists row.nodeId
      nodeIdsOldest :=
        if listContains idx0.nodeExists row.nodeId then idx0.nodeIdsOldest
        else idx0.nodeIdsOldest ++ [row.nodeId]
      nodeHistory := pushListMap idx0.nodeHistory row.nodeId s.nodes.length
      carriedKinds :=
        match mapLookup idx0.carriedKinds row.nodeId with
        | none => mapInsert idx0.carriedKinds row.nodeId [row.kind]
        | some ks => mapInsert idx0.carriedKinds row.nodeId (setInsert ks row.kind) }
  have hget : listGet? nodes' s.nodes.length = some row := listGet?_append_last s.nodes row
  have hkind : row.kind = kRetired := by
    simp [row, recordNodeRow]
  have hnote : noteNode idx0 nodes' s.edges s.claims s.nodes.length =
      retireNodeIndex idx1 nodes' s.edges s.claims row.nodeId := by
    have := noteNode_retired_eq idx0 nodes' s.edges s.claims s.nodes.length row hget hkind
    simpa [idx1] using this
  let sNote : RecState :=
    { s with
      events := s.events ++ [ev]
      nodes := nodes'
      index := noteNode idx0 nodes' s.edges s.claims s.nodes.length }
  have hs' : s' = { sNote with index := sealChanges sNote } := by
    have := applyChecked_recordNode_eq s ev nid kRetired val
    simp [s', sNote, nodes', idx0, row, this]
  let idxR := retireNodeIndex idx1 nodes' s.edges s.claims row.nodeId
  have hnoteR : sNote.index = idxR := by
    simp [sNote, hnote, idxR]
  have hnodes' : s'.nodes = nodes' := by simp [hs', sNote]
  have hedges' : s'.edges = s.edges := by simp [hs', sNote]
  have hclaims' : s'.claims = s.claims := by simp [hs', sNote]
  have hnid : row.nodeId = nid := by simp [row, recordNodeRow]
  have hkinds : KindsRepresent s'.index (toCore s') := by
    have hkd : s'.index.kinds = s.index.kinds := by
      rw [hs']
      simp [sealChanges_kinds_eq, hnoteR, idxR, retireNodeIndex_kinds, idx1, idx0, noteEvent_kinds]
    have hto : (toCore s').vocab = (toCore s).vocab := by
      simp [hcore, hg.2.2.2.2.2.2]
    intro kk
    have hold := hrep.1 kk
    have hex : (toCore s').kindExists kk = (toCore s).kindExists kk := by
      simp [GraphState.kindExists, hto]
    have hret : (toCore s').kindRetired kk = (toCore s).kindRetired kk := by
      simp [GraphState.kindRetired, hto]
    simpa [hkd, hex, hret] using hold
  have hslots : SlotsRepresentIndex s'.index s' := by
    refine ⟨?_, ?_⟩
    · have hN : idx1.activeNodes = s.index.activeNodes := by
        simp [idx1, idx0, noteEvent_activeNodes]
      have hB : idx1.activeNodesById = s.index.activeNodesById := by
        simp [idx1, idx0, noteEvent_activeNodesById]
      have hsN := retireNodeIndex_slots_append idx1 s.nodes s.edges s.claims row hkind
        (by simpa [hN] using hrep.2.1.1)
        (by simpa [hB, hnid] using hrep.2.2.2.2.2.2.2 nid)
      have hf : s'.index.activeNodes = idxR.activeNodes := by
        rw [hs']; simp [sealChanges_activeNodes, hnoteR]
      simpa [hf, hnodes', nodes', idxR] using hsN
    · have hE : idx1.activeEdges = s.index.activeEdges := by
        simp [idx1, idx0, noteEvent_field_activeEdges]
      have hF : idx1.edgesFrom = s.index.edgesFrom := by
        simp [idx1, idx0, noteEvent_edgesFrom]
      have hT : idx1.edgesTo = s.index.edgesTo := by
        simp [idx1, idx0, noteEvent_edgesTo]
      let idxL := dropLeasesForNode
        { idx1 with
          retiredNodes := setInsert idx1.retiredNodes row.nodeId
          activeNodes :=
            ((mapLookup idx1.activeNodesById row.nodeId).getD []).foldl
              (fun slots i =>
                match nodeSlotKey nodes' i with
                | some key => slots.tombstone key
                | none => slots)
              idx1.activeNodes
          activeNodesById := mapRemove idx1.activeNodesById row.nodeId }
        s.claims row.nodeId
      have hdrop := dropEdgesTouching_slots idxL s.nodes s.edges row.nodeId
        (by simpa [idxL, dropLeasesForNode, hE] using hrep.2.1.2)
        (by intro n; simpa [idxL, dropLeasesForNode, hF] using hrep.2.2.2.2.2.1 n)
        (by intro n; simpa [idxL, dropLeasesForNode, hT] using hrep.2.2.2.2.2.2.1 n)
      have hAE : idxR.activeEdges = (dropEdgesTouching idxL s.edges row.nodeId).activeEdges := by
        simp [idxR, idxL, retireNodeIndex_activeEdges, nodes']
      have hrows := activeEdgeRows_append_retired_touch s.nodes s.edges row hkind
      have hf : s'.index.activeEdges = idxR.activeEdges := by
        rw [hs']; simp [sealChanges_activeEdges, hnoteR]
      have hrepE : RepresentsSlots s'.index.activeEdges (edgeSlotKey s'.edges)
          (activeEdgeRows s'.nodes s'.edges) := by
        rw [hf, hAE, hnodes', hedges']
        simpa [nodes', hrows] using hdrop
      exact hrepE
  have hchanges : ChangesRepresent s'.index (toCore s') := by
    intro eid'
    have hlast : sNote.events.getLast? = some ev := by
      simp [sNote, List.getLast?_concat]
    have hidEv : ev.eventId = (toCore s).lastEventId + 1 := by
      simp [ev, nextEventRec, lastEventId_toCore]
    have holdN : ∀ r ∈ s.nodes, r.eventId ≠ ev.eventId := by
      intro r hr
      rw [hidEv]
      exact old_rows_event_ne (fun r : NodeRow => r.eventId) s.nodes (toCore s).lastEventId
        (reachable_node_event_le s hreach) r hr
    have hnewN : ∀ r ∈ [row], r.eventId = ev.eventId := by
      intro r hr
      simp at hr
      simp [hr, row, recordNodeRow]
    by_cases hid : eid' = ev.eventId
    · have hsealEq :=
        sealChanges_eq_core sNote ev hlast s.vocab [] s.nodes [row] s.edges [] s.claims []
          (by simp [sNote]) (by simp [sNote, nodes']) (by simp [sNote]) (by simp [sNote])
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : VocabRow => r.eventId) s.vocab (toCore s).lastEventId
              (reachable_vocab_event_le s hreach) r hr)
          (by intro r hr; cases hr)
          (by intro r hr; cases hr)
          holdN hnewN
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : EdgeRow => r.eventId) s.edges (toCore s).lastEventId
              (reachable_edge_event_le s hreach) r hr)
          (by intro r hr; cases hr)
          (by
            intro r hr
            rw [hidEv]
            exact old_rows_event_ne (fun r : ClaimRow => r.eventId) s.claims (toCore s).lastEventId
              (reachable_claim_event_le s hreach) r hr)
          (by intro r hr; cases hr)
      have hsidx : s'.index = sealChanges sNote := by
        simp [hs']
      rw [hsidx, hid]
      have hch : (toCore s').changesAt ev.eventId = (toCore sNote).changesAt ev.eventId := by
        simp [hs', toCore]
      rw [hch]
      simp [hsealEq]
    · have hnoteCh : (noteNode idx0 nodes' s.edges s.claims s.nodes.length).changesAt =
          idx0.changesAt := by
        simp [hnote, idxR, retireNodeIndex_changesAt, idx1]
      have holdLook : mapLookup s'.index.changesAt eid' = mapLookup s.index.changesAt eid' := by
        have h3 : mapLookup (sealChanges sNote).changesAt eid' = mapLookup sNote.index.changesAt eid' :=
          sealChanges_changes_other sNote ev eid' hlast hid
        have h1 := noteEvent_changes_other s.index ev eid' hid
        simp [hs', sNote, h3, hnoteCh, idx0, h1]
      have holdRep := hrep.2.2.1 eid'
      have hbound := old_core_event_ne s hreach
      have hrowId : row.eventId = (toCore s).lastEventId + 1 := by
        simp [row, recordNodeRow, hidEv]
      have hframe :=
        changesAt_push_node (toCore s) row eid' hrowId hbound.1 hbound.2.1 hbound.2.2.1 hbound.2.2.2
      have hneId : eid' ≠ (toCore s).lastEventId + 1 := by
        intro heq
        exact hid (by simp [hidEv, heq])
      have hcoreCh : (toCore s').changesAt eid' = (toCore s).changesAt eid' := by
        have hf := hframe
        simp [hneId] at hf
        have : toCore s' =
            { toCore s with events := ev :: (toCore s).events, nodes := row :: (toCore s).nodes } := by
          have hs'' := applyChecked_recordNode_eq s ev nid kRetired val
          simp [s', hs'', toCore, reverse_append_row, row]
        have hch :
            ({ toCore s with events := ev :: (toCore s).events, nodes := row :: (toCore s).nodes }).changesAt
                eid' =
              ({ toCore s with nodes := row :: (toCore s).nodes }).changesAt eid' := by
          simp [GraphState.changesAt]
        simp [this, hch, hf]
      simp [holdLook, holdRep, hcoreCh]
  have hsets : SetsRepresent s'.index (toCore s') := by
    have hnodesC : (toCore s').nodes = row :: (toCore s).nodes := by
      simp [hcore, hg.2.2.2.2.2.2, hrowCore]
    have hedgesC : (toCore s').edges = (toCore s).edges := by
      simp [hcore, hg.2.2.2.2.2.2]
    have hclaimsC : (toCore s').claims = (toCore s).claims := by
      simp [hcore, hg.2.2.2.2.2.2]
    have hold := hrep.2.2.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      have hx : (toCore s').nodeExists n = (row.nodeId == n || (toCore s).nodeExists n) := by
        simp [GraphState.nodeExists, hnodesC, List.any_cons]
      have hf : s'.index.nodeExists = setInsert s.index.nodeExists row.nodeId := by
        rw [hs']
        simp [sealChanges_nodeExists, hnoteR, idxR, retireNodeIndex_nodeExists, idx1, idx0,
          noteEvent_nodeExists]
      have hset := setInsert_contains s.index.nodeExists row.nodeId n
      rw [hf, hx, hset, hold.1 n]
      exact Bool.or_comm _ _
    · intro n
      have hx : (toCore s').nodeRetired n =
          ((toCore s).nodeRetired n || n == row.nodeId) := by
        simp [GraphState.nodeRetired, hnodesC, List.any_cons, hkind]
        have hbeq : (row.nodeId == n) = (n == row.nodeId) := by
          by_cases h : row.nodeId = n
          · simp [h]
          · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
        rw [hbeq, Bool.or_comm]
      have hf : s'.index.retiredNodes = setInsert s.index.retiredNodes row.nodeId := by
        rw [hs']
        simp [sealChanges_retiredNodes, hnoteR, idxR, retireNodeIndex_retiredNodes, idx1, idx0,
          noteEvent_retiredNodes]
      have hset := setInsert_contains s.index.retiredNodes row.nodeId n
      rw [hf, hx, hset, hold.2.1 n]
      have hbeq : (row.nodeId == n) = (n == row.nodeId) := by
        by_cases h : row.nodeId = n
        · simp [h]
        · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
      rw [hbeq, Bool.or_comm]
    · intro e
      have hx : (toCore s').edgeExists e = (toCore s).edgeExists e := by
        simp [GraphState.edgeExists, hedgesC]
      have hf : s'.index.edgeExists = s.index.edgeExists := by
        rw [hs']
        simp [sealChanges_edgeExists, hnoteR, idxR, retireNodeIndex_edgeExists, idx1, idx0,
          noteEvent_edgeExists]
      rw [hf, hx]
      exact hold.2.2.1 e
    · intro e
      have hx : (toCore s').edgeRetired e = (toCore s).edgeRetired e := by
        simp [GraphState.edgeRetired, hedgesC]
      have hf : s'.index.retiredEdges = s.index.retiredEdges := by
        rw [hs']
        simp [sealChanges_retiredEdges, hnoteR, idxR, retireNodeIndex_retiredEdges, idx1, idx0,
          noteEvent_retiredEdges]
      rw [hf, hx]
      exact hold.2.2.2.1 e
    · intro cid
      have hx : (toCore s').claimExists cid = (toCore s).claimExists cid := by
        simp [GraphState.claimExists, hclaimsC]
      have hf : s'.index.claimExists = s.index.claimExists := by
        rw [hs']
        simp [sealChanges_claimExists, hnoteR, idxR, retireNodeIndex_claimExists, idx1, idx0,
          noteEvent_claimExists]
      rw [hf, hx]
      exact hold.2.2.2.2.1 cid
    · intro cid
      have hx : (toCore s').claimRetired cid = (toCore s).claimRetired cid := by
        simp [GraphState.claimRetired, hclaimsC]
      have hf : s'.index.retiredClaims = s.index.retiredClaims := by
        rw [hs']
        simp [sealChanges_retiredClaims, hnoteR, idxR, retireNodeIndex_retiredClaims, idx1, idx0,
          noteEvent_retiredClaims]
      rw [hf, hx]
      exact hold.2.2.2.2.2 cid
  have hclaimsR : ClaimsRepresent s'.index s' := by
    have hnr : ∀ n, (toCore s').nodeRetired n =
        ((toCore s).nodeRetired n || n == row.nodeId) := by
      intro n
      have : (toCore s').nodes = row :: (toCore s).nodes := by
        simp [hcore, hg.2.2.2.2.2.2, hrowCore]
      simp [GraphState.nodeRetired, this, List.any_cons, hkind]
      have hbeq : (row.nodeId == n) = (n == row.nodeId) := by
        by_cases h : row.nodeId = n
        · simp [h]
        · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
      rw [hbeq, Bool.or_comm]
    rcases hrep.2.2.2.2.1 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hL : idx1.liveLeases = s.index.liveLeases := by
      simp [idx1, idx0, noteEvent_liveLeases]
    have hBN : idx1.leasesByNode = s.index.leasesByNode := by
      simp [idx1, idx0, noteEvent_leasesByNode]
    have hcan0 : LeasesCanonical idx1 s.claims (toCore s).nodeRetired := by
      simpa [LeasesCanonical, hL] using h5
    have hby0 : ∀ m, (mapLookup idx1.leasesByNode m).getD [] =
        leaseNodeRows s.claims (toCore s).nodeRetired m := by
      intro m
      simpa [hBN] using h7 m
    have hdrop := dropLeasesForNode_preserves idx1 s.claims (toCore s).nodeRetired row.nodeId
      hcan0 hby0 hcan0.2
    let afterN : GraphIndex :=
      { idx1 with
        retiredNodes := setInsert idx1.retiredNodes row.nodeId
        activeNodes :=
          ((mapLookup idx1.activeNodesById row.nodeId).getD []).foldl
            (fun slots i =>
              match nodeSlotKey nodes' i with
              | some key => slots.tombstone key
              | none => slots)
            idx1.activeNodes
        activeNodesById := mapRemove idx1.activeNodesById row.nodeId }
    have hcong := dropLeasesForNode_congr idx1 afterN s.claims row.nodeId
      (by simp [afterN]) (by simp [afterN])
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro cid
      have hf : s'.index.claimExists = s.index.claimExists := by
        rw [hs']
        simp [sealChanges_claimExists, hnoteR, idxR, retireNodeIndex_claimExists, idx1, idx0,
          noteEvent_claimExists]
      have hx : (toCore s').claimExists cid = (toCore s).claimExists cid := by
        simp [hcore, hg.2.2.2.2.2.2, GraphState.claimExists]
      rw [hf, hx]
      exact h1 cid
    · intro cid
      have hf : s'.index.retiredClaims = s.index.retiredClaims := by
        rw [hs']
        simp [sealChanges_retiredClaims, hnoteR, idxR, retireNodeIndex_retiredClaims, idx1, idx0,
          noteEvent_retiredClaims]
      have hx : (toCore s').claimRetired cid = (toCore s).claimRetired cid := by
        simp [hcore, hg.2.2.2.2.2.2, GraphState.claimRetired]
      rw [hf, hx]
      exact h2 cid
    · intro cid
      have hf : s'.index.claimLease = s.index.claimLease := by
        rw [hs']
        simp [sealChanges_claimLease, hnoteR, idxR, retireNodeIndex_claimLease, idx1, idx0,
          noteEvent_claimLease]
      have hx : (toCore s').claimLease cid = (toCore s).claimLease cid := by
        simp [hcore, hg.2.2.2.2.2.2, GraphState.claimLease]
      have hrowEq : claimLeaseRow s'.claims s'.index cid = claimLeaseRow s.claims s.index cid := by
        simp [claimLeaseRow, hf, hclaims']
      rw [hrowEq, hx]
      exact h3 cid
    · intro n
      have hf : s'.index.claimHistory = s.index.claimHistory := by
        rw [hs']
        simp [sealChanges_claimHistory, hnoteR, idxR, retireNodeIndex_claimHistory, idx1, idx0,
          noteEvent_claimHistory]
      have hx : claimHistoryOffsets s'.claims n = claimHistoryOffsets s.claims n := by
        simp [hclaims']
      rw [hf, hx]
      exact h4 n
    · have hf : s'.index.liveLeases = idxR.liveLeases := by
        rw [hs']; simp [sealChanges_liveLeases, hnoteR]
      have hliveR : idxR.liveLeases = (dropLeasesForNode afterN s.claims row.nodeId).liveLeases := by
        simp [idxR, afterN, retireNodeIndex_liveLeases, nodes']
      have hliveEq : idxR.liveLeases =
          (dropLeasesForNode idx1 s.claims row.nodeId).liveLeases := by
        rw [hliveR, hcong.1]
      have hnrEq : liveLeaseRows s.claims (toCore s').nodeRetired =
          liveLeaseRows s.claims (fun n => (toCore s).nodeRetired n || n == row.nodeId) :=
        liveLeaseRows_nodeRetired_eq s.claims _ _ hnr
      have hcanD := hdrop.2.2.2.2.1
      refine ⟨?_, ?_⟩
      · have hslotsL : RepresentsSlots s'.index.liveLeases (leaseSlotKey s'.claims)
            (liveLeaseRows s'.claims (toCore s').nodeRetired) := by
          rw [hf, hliveEq, hclaims', hnrEq]
          exact hcanD.1
        exact hslotsL
      · intro r hr
        have : r ∈ (dropLeasesForNode idx1 s.claims row.nodeId).liveLeases.rows := by
          simpa [hf, hliveEq] using hr
        simpa [hclaims'] using hcanD.2 r this
    · intro cid i hlook
      have hf : s'.index.claimLease = s.index.claimLease := by
        rw [hs']
        simp [sealChanges_claimLease, hnoteR, idxR, retireNodeIndex_claimLease, idx1, idx0,
          noteEvent_claimLease]
      have : mapLookup s.index.claimLease cid = some i := by
        simpa [hf] using hlook
      simpa [hclaims'] using h6 cid i this
    · intro n
      have hf : s'.index.leasesByNode = idxR.leasesByNode := by
        rw [hs']; simp [sealChanges_leasesByNode, hnoteR]
      have hbyR : idxR.leasesByNode = (dropLeasesForNode afterN s.claims row.nodeId).leasesByNode := by
        simp [idxR, afterN, retireNodeIndex_leasesByNode, nodes']
      have hbyEq : idxR.leasesByNode =
          (dropLeasesForNode idx1 s.claims row.nodeId).leasesByNode := by
        rw [hbyR, hcong.2]
      have hnrEq : ∀ m, leaseNodeRows s.claims (toCore s').nodeRetired m =
          leaseNodeRows s.claims (fun x => (toCore s).nodeRetired x || x == row.nodeId) m := by
        intro m
        simp [leaseNodeRows, liveLeaseRows_nodeRetired_eq s.claims _ _ hnr]
      rw [hf, hbyEq, hclaims', hnrEq n]
      by_cases hn : n = row.nodeId
      · subst hn
        exact hdrop.2.2.2.2.2.2
      · exact hdrop.2.2.2.2.2.1 n hn
  have hfrom : EdgesFromRepresent s'.index s' := by
    intro n
    have hE : idx1.activeEdges = s.index.activeEdges := by
      simp [idx1, idx0, noteEvent_field_activeEdges]
    have hF : idx1.edgesFrom = s.index.edgesFrom := by
      simp [idx1, idx0, noteEvent_edgesFrom]
    have hT : idx1.edgesTo = s.index.edgesTo := by
      simp [idx1, idx0, noteEvent_edgesTo]
    let idxL := dropLeasesForNode
      { idx1 with
        retiredNodes := setInsert idx1.retiredNodes row.nodeId
        activeNodes :=
          ((mapLookup idx1.activeNodesById row.nodeId).getD []).foldl
            (fun slots i =>
              match nodeSlotKey nodes' i with
              | some key => slots.tombstone key
              | none => slots)
            idx1.activeNodes
        activeNodesById := mapRemove idx1.activeNodesById row.nodeId }
      s.claims row.nodeId
    have hdrop := dropEdgesTouching_from idxL s.nodes s.edges row.nodeId n
      (by simpa [idxL, dropLeasesForNode, hE] using hrep.2.1.2)
      (by intro m; simpa [idxL, dropLeasesForNode, hF] using hrep.2.2.2.2.2.1 m)
      (by intro m; simpa [idxL, dropLeasesForNode, hT] using hrep.2.2.2.2.2.2.1 m)
      (reachable_edge_endpoints s hreach)
    have hf : s'.index.edgesFrom = idxR.edgesFrom := by
      rw [hs']; simp [sealChanges_edgesFrom, hnoteR]
    have hFR : idxR.edgesFrom = (dropEdgesTouching idxL s.edges row.nodeId).edgesFrom := by
      simp [idxR, idxL, retireNodeIndex_edgesFrom, nodes']
    have hrows := edgeFromRows_append_retired_touch s.nodes s.edges row n hkind
    rw [hf, hFR, hdrop, hnodes', hedges', hrows]
  have hto : EdgesToRepresent s'.index s' := by
    intro n
    have hE : idx1.activeEdges = s.index.activeEdges := by
      simp [idx1, idx0, noteEvent_field_activeEdges]
    have hF : idx1.edgesFrom = s.index.edgesFrom := by
      simp [idx1, idx0, noteEvent_edgesFrom]
    have hT : idx1.edgesTo = s.index.edgesTo := by
      simp [idx1, idx0, noteEvent_edgesTo]
    let idxL := dropLeasesForNode
      { idx1 with
        retiredNodes := setInsert idx1.retiredNodes row.nodeId
        activeNodes :=
          ((mapLookup idx1.activeNodesById row.nodeId).getD []).foldl
            (fun slots i =>
              match nodeSlotKey nodes' i with
              | some key => slots.tombstone key
              | none => slots)
            idx1.activeNodes
        activeNodesById := mapRemove idx1.activeNodesById row.nodeId }
      s.claims row.nodeId
    have hdrop := dropEdgesTouching_to idxL s.nodes s.edges row.nodeId n
      (by simpa [idxL, dropLeasesForNode, hE] using hrep.2.1.2)
      (by intro m; simpa [idxL, dropLeasesForNode, hF] using hrep.2.2.2.2.2.1 m)
      (by intro m; simpa [idxL, dropLeasesForNode, hT] using hrep.2.2.2.2.2.2.1 m)
      (reachable_edge_endpoints s hreach)
    have hf : s'.index.edgesTo = idxR.edgesTo := by
      rw [hs']; simp [sealChanges_edgesTo, hnoteR]
    have hTR : idxR.edgesTo = (dropEdgesTouching idxL s.edges row.nodeId).edgesTo := by
      simp [idxR, idxL, retireNodeIndex_edgesTo, nodes']
    have hrows := edgeToRows_append_retired_touch s.nodes s.edges row n hkind
    rw [hf, hTR, hdrop, hnodes', hedges', hrows]
  have hby : ActiveNodesByIdRepresent s'.index s' := by
    intro m
    have hB : idx1.activeNodesById = s.index.activeNodesById := by
      simp [idx1, idx0, noteEvent_activeNodesById]
    have hby1 : ∀ x, (mapLookup idx1.activeNodesById x).getD [] = nodeByIdRows s.nodes x := by
      intro x
      simpa [hB] using hrep.2.2.2.2.2.2.2 x
    have happ := retireNodeIndex_byId_append idx1 s.nodes s.edges s.claims row m hkind hby1
    have hf : s'.index.activeNodesById = idxR.activeNodesById := by
      rw [hs']; simp [sealChanges_activeNodesById, hnoteR]
    simpa [hf, hnodes', nodes', idxR] using happ
  exact ⟨⟨hkinds, hslots, hchanges, hsets, hclaimsR, hfrom, hto, hby⟩, hcore⟩

theorem step_ok_isOk (g : GraphState) (now : Timestamp) (op : WriteOp) (eid : EventId)
    (g' : GraphState) (h : step g now op = .ok (eid, g')) :
    (step g now op).isOk = true := by
  rw [h]
  rfl

theorem applyChecked_preserves (s : RecState) (now : Timestamp) (op : WriteOp)
    (eid : EventId) (g' : GraphState)
    (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s)
    (hstep : step (toCore s) now op = .ok (eid, g')) :
    IndexRepresents (applyChecked s (nextEventRec s now) op) ∧
      toCore (applyChecked s (nextEventRec s now) op) = g' := by
  cases op with
  | addKind k =>
    have hokStep := step_ok_isOk (toCore s) now (.addKind k) eid g' hstep
    have hguard := checkOp_addKind_guards s now k hrep.1
    have hok : (checkOp s now (.addKind k)).isOk = true := by
      rw [hguard, hokStep]
    have h := addKind_preserves s now k hreach hrep hok
    rcases h.2 with ⟨eid', g'', hstep', hto⟩
    have hgEq : g'' = g' := by
      have := Except.ok.inj (hstep'.symm.trans hstep)
      exact (Prod.mk.inj this).2
    exact ⟨h.1, by rw [hto, hgEq]⟩
  | retireKind k =>
    have hokStep := step_ok_isOk (toCore s) now (.retireKind k) eid g' hstep
    have hguard := checkOp_retireKind_guards s now k hrep.1
    have hok : (checkOp s now (.retireKind k)).isOk = true := by
      rw [hguard, hokStep]
    have h := retireKind_preserves s now k hreach hrep hok
    rcases h.2 with ⟨eid', g'', hstep', hto⟩
    have hgEq : g'' = g' := by
      have := Except.ok.inj (hstep'.symm.trans hstep)
      exact (Prod.mk.inj this).2
    exact ⟨h.1, by rw [hto, hgEq]⟩
  | recordNode nid k val =>
    by_cases hk : k = kRetired
    · subst hk
      exact recordNode_retire_preserves s now nid val eid g' hreach hrep hstep
    · exact recordNode_normal_preserves s now nid k val eid g' hk hreach hrep hstep
  | recordEdge edgeId src dst k =>
    by_cases hk : k = kRetired
    · subst hk
      exact recordEdge_retire_preserves s now edgeId src dst eid g' hreach hrep hstep
    · exact recordEdge_normal_preserves s now edgeId src dst k eid g' hk hreach hrep hstep
  | acquireClaim nodeId holder exp claimId =>
    exact acquireClaim_preserves s now nodeId holder exp claimId eid g' hreach hrep hstep
  | retireClaim claimId =>
    exact retireClaim_preserves s now claimId eid g' hreach hrep hstep
  | transferClaim oldCid newHolder newExp newCid =>
    exact transferClaim_preserves s now oldCid newHolder newExp newCid eid g' hreach hrep hstep

inductive IndexedTrace (t0 : Timestamp) : List (Timestamp × WriteOp) → RecState → Prop where
  | genesis : IndexedTrace t0 [] (genesisIndexed t0)
  | step (ops : List (Timestamp × WriteOp)) (s : RecState) (now : Timestamp) (op : WriteOp)
      (eid : EventId) (g' : GraphState)
      (hs : IndexedTrace t0 ops s)
      (hstep : step (toCore s) now op = .ok (eid, g')) :
      IndexedTrace t0 (ops ++ [(now, op)]) (applyChecked s (nextEventRec s now) op)

theorem indexedTrace_represents (t0 : Timestamp) (ops : List (Timestamp × WriteOp))
    (s : RecState) (h : IndexedTrace t0 ops s) :
    IndexRepresents s ∧ Reachable (toCore s) := by
  induction h with
  | genesis =>
    refine ⟨genesis_index_represents t0, ?_⟩
    rw [genesisIndexed_toCore]
    exact Reachable.init t0
  | step ops s now op eid g' hs hstep ih =>
    have hpres := applyChecked_preserves s now op eid g' ih.2 ih.1 hstep
    refine ⟨hpres.1, ?_⟩
    have hreach' : Reachable g' := Reachable.step (toCore s) g' now op eid ih.2 hstep
    simpa [hpres.2] using hreach'

def runCoreOps (g : GraphState) : List (Timestamp × WriteOp) → Option GraphState
  | [] => some g
  | (now, op) :: rest =>
    match step g now op with
    | .ok (_, g') => runCoreOps g' rest
    | .error _ => none

theorem runCoreOps_append (g : GraphState) (ops : List (Timestamp × WriteOp))
    (now : Timestamp) (op : WriteOp) :
    runCoreOps g (ops ++ [(now, op)]) =
      match runCoreOps g ops with
      | none => none
      | some g1 =>
        match step g1 now op with
        | .ok (_, g2) => some g2
        | .error _ => none := by
  induction ops generalizing g with
  | nil =>
    simp [runCoreOps]
  | cons p rest ih =>
    cases p with
    | mk now0 op0 =>
      simp [runCoreOps]
      cases hst : step g now0 op0 with
      | error err =>
        simp [runCoreOps]
      | ok pair =>
        simp [runCoreOps]
        exact ih pair.2

theorem indexedTrace_toCore (t0 : Timestamp) (ops : List (Timestamp × WriteOp))
    (s : RecState) (h : IndexedTrace t0 ops s) :
    runCoreOps (GraphState.init t0) ops = some (toCore s) := by
  induction h with
  | genesis =>
    simp [runCoreOps, genesisIndexed_toCore]
  | step ops s now op eid g' hs hstep ih =>
    have hrep := indexedTrace_represents t0 ops s hs
    have hpres := applyChecked_preserves s now op eid g' hrep.2 hrep.1 hstep
    rw [runCoreOps_append, ih]
    simp [hstep, hpres.2]

theorem nodePickFold_byId_inv (nodes : List NodeRow) (retired : List NodeId)
    (xs : List (NodeRow × Nat))
    (seen : List (NodeId × Kind)) (rows : List Nat) (byId : List (NodeId × List Nat))
    (hzip : ∀ p ∈ xs, p.2 < nodes.length ∧ listGet? nodes p.2 = some p.1)
    (hrows : ∀ r ∈ rows, r < nodes.length ∧ ∃ row, listGet? nodes r = some row)
    (hinv : ∀ nid, ((mapLookup byId nid).getD []).reverse =
      rows.filter fun off =>
        match listGet? nodes off with
        | some row => row.nodeId == nid
        | none => false) :
    ∀ nid,
      ((mapLookup (nodePickFold nodes retired xs (seen, rows, byId)).2.2 nid).getD []).reverse =
        (nodePickFold nodes retired xs (seen, rows, byId)).2.1.filter fun off =>
          match listGet? nodes off with
          | some row => row.nodeId == nid
          | none => false := by
  induction xs generalizing seen rows byId with
  | nil =>
    intro nid
    simpa [nodePickFold] using hinv nid
  | cons p rest ih =>
    have hrestZip : ∀ q ∈ rest, q.2 < nodes.length ∧ listGet? nodes q.2 = some q.1 :=
      fun q hq => hzip q (List.mem_cons_of_mem p hq)
    have hp := hzip p (by simp)
    have hfold :
        nodePickFold nodes retired (p :: rest) (seen, rows, byId) =
          nodePickFold nodes retired rest (nodePickStep nodes retired (seen, rows, byId) p) :=
      rfl
    rw [hfold]
    by_cases hret : listContains retired p.1.nodeId = true
    · have hstep : nodePickStep nodes retired (seen, rows, byId) p = (seen, rows, byId) := by
        simp [nodePickStep, hret]
      rw [hstep]
      exact ih seen rows byId hrestZip hrows hinv
    · have hretF : listContains retired p.1.nodeId = false := by
        cases hb : listContains retired p.1.nodeId <;> simp_all
      by_cases hseen : (seen.contains (p.1.nodeId, p.1.kind)) = true
      · have hmem : (p.1.nodeId, p.1.kind) ∈ seen := by
          simpa [List.contains_eq_mem] using hseen
        have hstep : nodePickStep nodes retired (seen, rows, byId) p = (seen, rows, byId) := by
          simp [nodePickStep, hretF, hmem]
        rw [hstep]
        exact ih seen rows byId hrestZip hrows hinv
      · have hseenF : (seen.contains (p.1.nodeId, p.1.kind)) = false := by
          cases hb : seen.contains (p.1.nodeId, p.1.kind) <;> simp_all
        have hnin : (p.1.nodeId, p.1.kind) ∉ seen := by
          simpa [List.contains_eq_mem] using hseenF
        have hstep :
            nodePickStep nodes retired (seen, rows, byId) p =
              ((p.1.nodeId, p.1.kind) :: seen, p.2 :: rows,
                pushListMap byId p.1.nodeId p.2) := by
          simp [nodePickStep, hretF, hnin]
        rw [hstep]
        have hrows' : ∀ r ∈ p.2 :: rows, r < nodes.length ∧ ∃ row, listGet? nodes r = some row := by
          intro r hr
          cases hr with
          | head =>
            exact ⟨hp.1, p.1, hp.2⟩
          | tail _ hr' =>
            exact hrows r hr'
        have hinv' : ∀ nid,
            ((mapLookup (pushListMap byId p.1.nodeId p.2) nid).getD []).reverse =
              (p.2 :: rows).filter fun off =>
                match listGet? nodes off with
                | some row => row.nodeId == nid
                | none => false := by
          intro nid
          by_cases hs : p.1.nodeId = nid
          · have hpush := pushListMap_lookup_self byId nid p.2
            have hold := hinv nid
            simp [hs, hpush, hp.2]
            rw [hold]
          · have hne : nid ≠ p.1.nodeId := Ne.symm hs
            have hpush := pushListMap_lookup_ne byId p.1.nodeId nid p.2 hne
            have hbeq : (p.1.nodeId == nid) = false := beq_false_of_ne hs
            simp [hpush, hp.2, hbeq]
            exact hinv nid
        exact ih _ _ _ hrestZip hrows' hinv'

theorem rebuild_activeNodesById_represent (s : RecState) :
    ActiveNodesByIdRepresent (rebuildIndex s) s := by
  intro nid
  let retired :=
    s.nodes.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.nodeId else acc) []
  have hzip : ∀ p ∈ s.nodes.zipIdx.reverse,
      p.2 < s.nodes.length ∧ listGet? s.nodes p.2 = some p.1 := by
    intro p hp
    have hp' : p ∈ s.nodes.zipIdx := (List.reverse_perm s.nodes.zipIdx).mem_iff.mp hp
    have h := List.mem_zipIdx hp'
    have hi : p.2 < s.nodes.length := by simpa using h.2.1
    have hrow : s.nodes[p.2] = p.1 := by simpa using h.2.2.symm
    have hget : listGet? s.nodes p.2 = some s.nodes[p.2] := List.getElem?_eq_getElem hi
    exact ⟨hi, by simp [hget, hrow]⟩
  have hinv0 : ∀ nid, ((mapLookup ([] : List (NodeId × List Nat)) nid).getD []).reverse =
      ([] : List Nat).filter fun off =>
        match listGet? s.nodes off with
        | some row => row.nodeId == nid
        | none => false := by
    intro nid
    simp [mapLookup]
  have hfold := nodePickFold_byId_inv s.nodes retired s.nodes.zipIdx.reverse [] [] []
    hzip (by intro r hr; simp at hr) hinv0 nid
  have hrows := rebuild_activeNode_rows_canonical s
  have hmap : (rebuildIndex s).activeNodesById =
      (nodePickFold s.nodes retired s.nodes.zipIdx.reverse ([], [], [])).2.2.map
        fun p => (p.1, p.2.reverse) := by
    simp [rebuildIndex, nodePickFold, nodePickStep, retired]
  have hlook := mapLookup_map_reverse
    (nodePickFold s.nodes retired s.nodes.zipIdx.reverse ([], [], [])).2.2 nid
  have hrowsFold :
      (nodePickFold s.nodes retired s.nodes.zipIdx.reverse ([], [], [])).2.1 =
        activeNodeRows s.nodes := by
    have hre : (rebuildIndex s).activeNodes.rows =
        (nodePickFold s.nodes retired s.nodes.zipIdx.reverse ([], [], [])).2.1 := by
      simp [rebuildIndex, LiveSlots.reindex, nodePickFold, nodePickStep, retired]
    simpa [hre] using hrows
  rw [hmap]
  cases hl : mapLookup
      ((nodePickFold s.nodes retired s.nodes.zipIdx.reverse ([], [], [])).2.2.map
        fun p => (p.1, p.2.reverse)) nid with
  | none =>
    have hnone :
        mapLookup (nodePickFold s.nodes retired s.nodes.zipIdx.reverse ([], [], [])).2.2 nid =
          none := by
      simpa [hlook] using hl
    have hrev := hfold
    simp [hnone] at hrev
    have hempty :
        (activeNodeRows s.nodes).filter (fun off =>
            match listGet? s.nodes off with
            | some row => row.nodeId == nid
            | none => false) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro off hoff
      have := hrev off (by simpa [hrowsFold] using hoff)
      simp [this]
    simp [nodeByIdRows, hempty]
  | some xs =>
    have hsome :
        mapLookup (nodePickFold s.nodes retired s.nodes.zipIdx.reverse ([], [], [])).2.2 nid =
          some xs.reverse := by
      have := hlook
      simp [hl] at this
      cases hm : mapLookup
          (nodePickFold s.nodes retired s.nodes.zipIdx.reverse ([], [], [])).2.2 nid with
      | none =>
        simp [hm] at this
      | some ys =>
        simp [hm] at this
        simp [this]
    have hrev := hfold
    simp [hsome] at hrev
    have hfilter :
        (activeNodeRows s.nodes).filter (fun off =>
            match listGet? s.nodes off with
            | some row => row.nodeId == nid
            | none => false) = xs := by
      have := hrev
      simpa [hrowsFold] using this.symm
    simp [nodeByIdRows, hfilter]

theorem indexedTrace_queries (t0 : Timestamp) (ops : List (Timestamp × WriteOp))
    (s : RecState) (h : IndexedTrace t0 ops s) :
    (∀ nid now, nodeHasActiveClaimQ s nid now = (toCore s).nodeHasActiveClaim nid now) ∧
      activeNodesQ s = (toCore s).activeNodes ∧
        activeEdgesQ s = (toCore s).activeEdges ∧
          (∀ nid, edgesFromQ s nid = (toCore s).edgesFrom nid) ∧
            (∀ nid, edgesToQ s nid = (toCore s).edgesTo nid) := by
  have hr := indexedTrace_represents t0 ops s h
  refine ⟨?_, activeNodesQ_eq_core s hr.2 hr.1, activeEdgesQ_eq_core s hr.2 hr.1, ?_, ?_⟩
  · intro nid now
    exact nodeHasActiveClaimQ_eq_core s nid now hr.1
  · intro nid
    exact edgesFromQ_eq_core s hr.2 hr.1 nid
  · intro nid
    exact edgesToQ_eq_core s hr.2 hr.1 nid

theorem find?_reverse_getLast {α : Type} (xs : List α) (p : α → Bool) :
    xs.reverse.find? p = (xs.filter p).getLast? := by
  induction xs with
  | nil =>
    rfl
  | cons x rest ih =>
    rw [List.reverse_cons, List.find?_append, List.filter_cons, ih]
    cases hp : p x with
    | false =>
      simp [hp]
    | true =>
      cases hg : (rest.filter p).getLast? with
      | none =>
        have hnil : rest.filter p = [] := List.getLast?_eq_none_iff.mp hg
        simp [hp, hnil]
      | some y =>
        have hcons : (x :: rest.filter p).getLast? = some y := by
          simp [List.getLast?_cons, hg]
        simp [hp, hg, hcons]

theorem zipIdx_get_claim (claims : List ClaimRow) (p : ClaimRow × Nat) (hp : p ∈ claims.zipIdx) :
    listGet? claims p.2 = some p.1 := by
  have h := List.mem_zipIdx hp
  have hi : p.2 < claims.length := by simpa using h.2.1
  have hrow : claims[p.2] = p.1 := by simpa using h.2.2.symm
  have hget : listGet? claims p.2 = some claims[p.2] := List.getElem?_eq_getElem hi
  simp [hget, hrow]

theorem zipIdx_filter_map_fst (claims : List ClaimRow) (pred : ClaimRow → Bool) :
    (claims.zipIdx.filter fun p => pred p.1).map (·.1) = claims.filter pred := by
  induction claims with
  | nil =>
    rfl
  | cons c rest ih =>
    have hzip : (c :: rest).zipIdx = (c, 0) :: rest.zipIdx.map (fun q => (q.1, q.2 + 1)) := by
      induction rest with
      | nil =>
        rfl
      | cons d ds ih =>
        simp [List.zipIdx, List.zipIdx_succ]
    have hmap :
        ((rest.zipIdx.map fun q => (q.1, q.2 + 1)).filter fun p => pred p.1).map (·.1) =
          (rest.zipIdx.filter fun p => pred p.1).map (·.1) := by
      induction rest.zipIdx with
      | nil =>
        rfl
      | cons q qs ihq =>
        cases hq : pred q.1 with
        | false =>
          simp [List.filter_cons, hq, ihq]
        | true =>
          simp [List.filter_cons, hq, ihq]
    rw [hzip, List.filter_cons, List.filter_cons]
    cases hc : pred c with
    | false =>
      simp [hc, hmap, ih]
    | true =>
      simp [hc, hmap, ih]

theorem zipIdx_filter_getLast_fst (claims : List ClaimRow) (pred : ClaimRow → Bool) :
    ((claims.zipIdx.filter fun p => pred p.1).getLast?).map (·.1) =
      (claims.filter pred).getLast? := by
  have hmap := zipIdx_filter_map_fst claims pred
  rw [← hmap]
  cases hg : (claims.zipIdx.filter fun p => pred p.1).getLast? with
  | none =>
    have hnil : claims.zipIdx.filter (fun p => pred p.1) = [] :=
      List.getLast?_eq_none_iff.mp hg
    simp [hnil]
  | some p =>
    have hne : claims.zipIdx.filter (fun q => pred q.1) ≠ [] := by
      intro h
      simp [h] at hg
    simp [List.getLast?_map, hg]

theorem rebuild_claimLease_eq_core (s : RecState) (cid : ClaimId) :
    claimLeaseRow s.claims (rebuildIndex s) cid = (toCore s).claimLease cid := by
  have hmap : (rebuildIndex s).claimLease =
      s.claims.zipIdx.foldl
        (fun acc p => if p.1.kind == kLease then mapInsert acc p.1.claimId p.2 else acc) [] := by
    simp [rebuildIndex]
  have hzip : ∀ p ∈ s.claims.zipIdx, listGet? s.claims p.2 = some p.1 :=
    fun p hp => zipIdx_get_claim s.claims p hp
  have hlook := claimLeaseFold_lookup s.claims s.claims.zipIdx [] cid hzip
  let pred := fun c : ClaimRow => c.claimId == cid && c.kind == kLease
  have hfind := find?_reverse_getLast s.claims pred
  have hzipLast := zipIdx_filter_getLast_fst s.claims pred
  have hlook' :
      mapLookup (rebuildIndex s).claimLease cid =
        match (s.claims.zipIdx.filter fun p =>
            p.1.claimId == cid && p.1.kind == kLease).getLast? with
        | some p => some p.2
        | none => none := by
    rw [hmap, hlook]
    cases (s.claims.zipIdx.filter fun p => p.1.claimId == cid && p.1.kind == kLease).getLast? <;>
      simp [mapLookup]
  cases hg : (s.claims.zipIdx.filter fun p =>
      p.1.claimId == cid && p.1.kind == kLease).getLast? with
  | none =>
    have hnone : (s.claims.filter pred).getLast? = none := by
      simpa [pred, hg] using hzipLast.symm
    have hrev : s.claims.reverse.find? pred = none := by
      simpa [hnone] using hfind
    have hL : mapLookup (rebuildIndex s).claimLease cid = none := by
      simpa [hg] using hlook'
    simp [claimLeaseRow, GraphState.claimLease, toCore, hL, hrev, pred]
  | some p =>
    have hp : p ∈ s.claims.zipIdx := by
      have hmem : p ∈ s.claims.zipIdx.filter fun q => pred q.1 := by
        simpa [pred] using List.mem_of_getLast? hg
      exact (List.mem_filter.mp hmem).1
    have hget := zipIdx_get_claim s.claims p hp
    have hrow : (s.claims.filter pred).getLast? = some p.1 := by
      simpa [pred, hg] using hzipLast.symm
    have hrev : s.claims.reverse.find? pred = some p.1 := by
      simpa [hrow] using hfind
    have hL : mapLookup (rebuildIndex s).claimLease cid = some p.2 := by
      simpa [hg] using hlook'
    simp [claimLeaseRow, GraphState.claimLease, toCore, hL, hget, hrev, pred]

theorem rebuild_retiredClaims_contains (s : RecState) (cid : ClaimId) :
    listContains
        (s.claims.foldl
          (fun acc row => if row.kind == kRetired then setInsert acc row.claimId else acc) [])
        cid =
      claimRetiredIn s.claims cid := by
  have hfold := retiredFold_contains (fun row : ClaimRow => row.claimId)
    (fun row => row.kind == kRetired) s.claims [] cid
  simpa [claimRetiredIn, listContains] using hfold

theorem zipIdx_pairwise_from_claims (claims : List ClaimRow) (i : Nat) :
    (claims.zipIdx i).Pairwise (fun a b => a.2 < b.2) := by
  induction claims generalizing i with
  | nil =>
    simp
  | cons row rest ih =>
    rw [List.zipIdx_cons, List.pairwise_cons]
    constructor
    · intro p hp
      have h := List.mem_zipIdx hp
      exact Nat.lt_of_succ_le h.1
    · exact ih (i + 1)

theorem zipIdx_reverse_pairwise_claims (claims : List ClaimRow) :
    claims.zipIdx.reverse.Pairwise (fun a b => b.2 < a.2) := by
  simpa [List.pairwise_reverse] using zipIdx_pairwise_from_claims claims 0

theorem leasePick_rows_pairwise (claims : List ClaimRow) (retiredClaims : List ClaimId)
    (retiredNodes : List NodeId) (xs : List (ClaimRow × Nat))
    (rows : List Nat) (byNode : List (NodeId × List Nat))
    (hxs : xs.Pairwise (fun a b => b.2 < a.2))
    (hrows : rows.Pairwise (· < ·))
    (hsep : ∀ r ∈ rows, ∀ p ∈ xs, p.2 < r) :
    (leasePickFold claims retiredClaims retiredNodes xs (rows, byNode)).1.Pairwise (· < ·) := by
  induction xs generalizing rows byNode with
  | nil =>
    simpa [leasePickFold] using hrows
  | cons p rest ih =>
    have hrest : rest.Pairwise (fun a b => b.2 < a.2) := (List.pairwise_cons.mp hxs).2
    have hp : ∀ q ∈ rest, q.2 < p.2 := (List.pairwise_cons.mp hxs).1
    have hfold :
        leasePickFold claims retiredClaims retiredNodes (p :: rest) (rows, byNode) =
          leasePickFold claims retiredClaims retiredNodes rest
            (leasePickStep claims retiredClaims retiredNodes (rows, byNode) p) :=
      rfl
    rw [hfold]
    cases hlive :
        (p.1.kind == kLease && !listContains retiredClaims p.1.claimId &&
          !listContains retiredNodes p.1.nodeId) with
    | false =>
      have hstep :
          leasePickStep claims retiredClaims retiredNodes (rows, byNode) p = (rows, byNode) := by
        simp [leasePickStep, hlive]
      rw [hstep]
      exact ih rows byNode hrest hrows (fun r hr q hq => hsep r hr q (List.mem_cons_of_mem p hq))
    | true =>
      have hstep :
          leasePickStep claims retiredClaims retiredNodes (rows, byNode) p =
            (p.2 :: rows, pushListMap byNode p.1.nodeId p.2) := by
        simp [leasePickStep, hlive]
      rw [hstep]
      have hrows' : (p.2 :: rows).Pairwise (· < ·) := by
        rw [List.pairwise_cons]
        exact ⟨fun r hr => hsep r hr p (by simp), hrows⟩
      have hsep' : ∀ r ∈ p.2 :: rows, ∀ q ∈ rest, q.2 < r := by
        intro r hr q hq
        cases hr with
        | head =>
          exact hp q hq
        | tail _ hr' =>
          exact Nat.lt_trans (hp q hq) (hsep r hr' p (by simp))
      exact ih _ _ hrest hrows' hsep'

theorem leaseRowLive_pick (claims : List ClaimRow) (retiredClaims : List ClaimId)
    (retiredNodes : List NodeId) (nr : NodeId → Bool) (p : ClaimRow × Nat)
    (hretC : ∀ cid, listContains retiredClaims cid = claimRetiredIn claims cid)
    (hretN : ∀ nid, listContains retiredNodes nid = nr nid)
    (hget : listGet? claims p.2 = some p.1) :
    (p.1.kind == kLease && !listContains retiredClaims p.1.claimId &&
        !listContains retiredNodes p.1.nodeId) =
      leaseRowLive claims nr p.2 := by
  simp [leaseRowLive, hget, hretC, hretN]

theorem leasePick_mem_acc (claims : List ClaimRow) (retiredClaims : List ClaimId)
    (retiredNodes : List NodeId) (nr : NodeId → Bool)
    (hretC : ∀ cid, listContains retiredClaims cid = claimRetiredIn claims cid)
    (hretN : ∀ nid, listContains retiredNodes nid = nr nid)
    (xs : List (ClaimRow × Nat)) (rows : List Nat) (byNode : List (NodeId × List Nat))
    (hzip : ∀ p ∈ xs, listGet? claims p.2 = some p.1)
    (r : Nat) :
    r ∈ (leasePickFold claims retiredClaims retiredNodes xs (rows, byNode)).1 ↔
      r ∈ rows ∨
        ∃ p ∈ xs, p.2 = r ∧ leaseRowLive claims nr r = true := by
  induction xs generalizing rows byNode with
  | nil =>
    simp [leasePickFold]
  | cons p rest ih =>
    have hrestZip : ∀ q ∈ rest, listGet? claims q.2 = some q.1 :=
      fun q hq => hzip q (List.mem_cons_of_mem p hq)
    have hp := hzip p (by simp)
    have hfold :
        leasePickFold claims retiredClaims retiredNodes (p :: rest) (rows, byNode) =
          leasePickFold claims retiredClaims retiredNodes rest
            (leasePickStep claims retiredClaims retiredNodes (rows, byNode) p) :=
      rfl
    rw [hfold]
    have hpick := leaseRowLive_pick claims retiredClaims retiredNodes nr p hretC hretN hp
    cases hlive :
        (p.1.kind == kLease && !listContains retiredClaims p.1.claimId &&
          !listContains retiredNodes p.1.nodeId) with
    | false =>
      have hstep :
          leasePickStep claims retiredClaims retiredNodes (rows, byNode) p = (rows, byNode) := by
        simp [leasePickStep, hlive]
      rw [hstep, ih rows byNode hrestZip]
      constructor
      · intro h
        rcases h with hin | ⟨q, hq, heq, hliveq⟩
        · exact Or.inl hin
        · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, heq, hliveq⟩
      · intro h
        rcases h with hin | ⟨q, hq, heq, hliveq⟩
        · exact Or.inl hin
        · cases hq with
          | head =>
            subst heq
            have : leaseRowLive claims nr p.2 = false := by
              simpa [hpick] using hlive
            simp [this] at hliveq
          | tail _ hq' =>
            exact Or.inr ⟨q, hq', heq, hliveq⟩
    | true =>
      have hstep :
          leasePickStep claims retiredClaims retiredNodes (rows, byNode) p =
            (p.2 :: rows, pushListMap byNode p.1.nodeId p.2) := by
        simp [leasePickStep, hlive]
      rw [hstep, ih _ _ hrestZip]
      constructor
      · intro h
        rcases h with hin | ⟨q, hq, heq, hliveq⟩
        · have hmem : r = p.2 ∨ r ∈ rows := by
            simpa using hin
          cases hmem with
          | inl heq =>
            have hlivep : leaseRowLive claims nr p.2 = true := by
              simpa [hpick] using hlive
            exact Or.inr ⟨p, by simp, heq.symm, by simpa [heq] using hlivep⟩
          | inr hin' =>
            exact Or.inl hin'
        · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, heq, hliveq⟩
      · intro h
        rcases h with hin | ⟨q, hq, heq, hliveq⟩
        · exact Or.inl (List.mem_cons_of_mem p.2 hin)
        · cases hq with
          | head =>
            subst heq
            exact Or.inl (by simp)
          | tail _ hq' =>
            exact Or.inr ⟨q, hq', heq, hliveq⟩

theorem leaseRowLive_toCore (s : RecState) (r : Nat) :
    leaseRowLive s.claims (toCore s).nodeRetired r =
      leaseRowLive s.claims (nodeRetiredIn s.nodes) r := by
  cases hg : listGet? s.claims r with
  | none =>
    simp [leaseRowLive, hg]
  | some c =>
    have := nodeRetiredIn_toCore s c.nodeId
    simp [leaseRowLive, hg, this]

theorem rebuild_liveLease_rows_canonical (s : RecState) :
    (rebuildIndex s).liveLeases.rows =
      liveLeaseRows s.claims (toCore s).nodeRetired := by
  let retiredClaims :=
    s.claims.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.claimId else acc) []
  let retiredNodes :=
    s.nodes.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.nodeId else acc) []
  have hrows : (rebuildIndex s).liveLeases.rows =
      (leasePickFold s.claims retiredClaims retiredNodes s.claims.zipIdx.reverse ([], [])).1 := by
    simp [rebuildIndex, LiveSlots.reindex, retiredClaims, retiredNodes]
  have hretC : ∀ cid, listContains retiredClaims cid = claimRetiredIn s.claims cid :=
    rebuild_retiredClaims_contains s
  have hretN : ∀ nid, listContains retiredNodes nid = nodeRetiredIn s.nodes nid :=
    rebuild_retiredNodes_contains s
  have hzip : ∀ p ∈ s.claims.zipIdx.reverse, listGet? s.claims p.2 = some p.1 := by
    intro p hp
    have hp' : p ∈ s.claims.zipIdx := (List.reverse_perm s.claims.zipIdx).mem_iff.mp hp
    exact zipIdx_get_claim s.claims p hp'
  have hpw := leasePick_rows_pairwise s.claims retiredClaims retiredNodes s.claims.zipIdx.reverse
    [] [] (zipIdx_reverse_pairwise_claims s.claims) (by simp) (by intro r hr; simp at hr)
  have hcan := range_filter_pairwise s.claims.length
    (leaseRowLive s.claims (toCore s).nodeRetired)
  rw [hrows]
  apply eq_of_pairwise_lt_mem _ _ hpw hcan
  intro r
  constructor
  · intro hr
    have hmem := (leasePick_mem_acc s.claims retiredClaims retiredNodes (nodeRetiredIn s.nodes)
      hretC hretN s.claims.zipIdx.reverse [] [] hzip r).mp hr
    rcases hmem with hin | ⟨p, hp, heq, hlive⟩
    · simp at hin
    · have hpz : p ∈ s.claims.zipIdx := (List.reverse_perm s.claims.zipIdx).mem_iff.mp hp
      have hlt : r < s.claims.length := by
        have := zipIdx_snd_lt s.claims p hpz
        simpa [heq] using this
      have hlive' : leaseRowLive s.claims (toCore s).nodeRetired r = true := by
        simpa [leaseRowLive_toCore] using hlive
      exact (mem_range_filter s.claims.length r
        (leaseRowLive s.claims (toCore s).nodeRetired)).mpr ⟨hlt, hlive'⟩
  · intro hr
    have hf := (mem_range_filter s.claims.length r
      (leaseRowLive s.claims (toCore s).nodeRetired)).mp hr
    have hget : listGet? s.claims r = some s.claims[r] := List.getElem?_eq_getElem hf.1
    have hp : (s.claims[r], r) ∈ s.claims.zipIdx := by
      have hget : s.claims.zipIdx[r]? = some (s.claims[r], r) := by
        simp [List.getElem?_zipIdx, hf.1]
      exact List.mem_of_getElem? hget
    have hp' : (s.claims[r], r) ∈ s.claims.zipIdx.reverse :=
      (List.reverse_perm s.claims.zipIdx).mem_iff.mpr hp
    have hlive : leaseRowLive s.claims (nodeRetiredIn s.nodes) r = true := by
      simpa [leaseRowLive_toCore] using hf.2
    exact (leasePick_mem_acc s.claims retiredClaims retiredNodes (nodeRetiredIn s.nodes)
      hretC hretN s.claims.zipIdx.reverse [] [] hzip r).mpr
      (Or.inr ⟨(s.claims[r], r), hp', rfl, hlive⟩)

theorem rebuild_leases_canonical (s : RecState) (hreach : Reachable (toCore s)) :
    LeasesCanonical (rebuildIndex s) s.claims (toCore s).nodeRetired := by
  have hrep := rebuild_liveLeases_represents s hreach
  have hrows := rebuild_liveLease_rows_canonical s
  have hlive := rebuild_liveLeases_rows s
  refine ⟨?_, ?_⟩
  · have hrep' : RepresentsSlots (rebuildIndex s).liveLeases (leaseSlotKey s.claims)
        (rebuildIndex s).liveLeases.rows := hrep
    have hliveRows : (rebuildIndex s).liveLeases.liveRows =
        liveLeaseRows s.claims (toCore s).nodeRetired := by
      rw [hlive, hrows]
    refine ⟨hrep'.wf, hliveRows, ?_⟩
    intro k
    have := hrep'.lookup k
    rw [this]
    have hrowsEq : (rebuildIndex s).liveLeases.rows =
        liveLeaseRows s.claims (toCore s).nodeRetired := hrows
    have hliveEq : (rebuildIndex s).liveLeases.liveRows =
        (rebuildIndex s).liveLeases.rows := hlive
    rw [← hliveEq, hliveRows]
  · intro r hr
    have hmem : r ∈ (rebuildIndex s).liveLeases.rows := hr
    have : r ∈ liveLeaseRows s.claims (toCore s).nodeRetired := by
      simpa [rebuild_liveLease_rows_canonical] using hmem
    exact liveLeaseRows_lt s.claims (toCore s).nodeRetired r this

theorem leasePickFold_byNode_inv (claims : List ClaimRow) (retiredClaims : List ClaimId)
    (retiredNodes : List NodeId) (xs : List (ClaimRow × Nat))
    (rows : List Nat) (byNode : List (NodeId × List Nat))
    (hzip : ∀ p ∈ xs, listGet? claims p.2 = some p.1)
    (hinv : ∀ nid, ((mapLookup byNode nid).getD []).reverse =
      rows.filter fun off =>
        match listGet? claims off with
        | some row => row.nodeId == nid
        | none => false) :
    ∀ nid,
      ((mapLookup (leasePickFold claims retiredClaims retiredNodes xs (rows, byNode)).2 nid).getD
          []).reverse =
        (leasePickFold claims retiredClaims retiredNodes xs (rows, byNode)).1.filter fun off =>
          match listGet? claims off with
          | some row => row.nodeId == nid
          | none => false := by
  induction xs generalizing rows byNode with
  | nil =>
    intro nid
    simpa [leasePickFold] using hinv nid
  | cons p rest ih =>
    have hrestZip : ∀ q ∈ rest, listGet? claims q.2 = some q.1 :=
      fun q hq => hzip q (List.mem_cons_of_mem p hq)
    have hp := hzip p (by simp)
    have hfold :
        leasePickFold claims retiredClaims retiredNodes (p :: rest) (rows, byNode) =
          leasePickFold claims retiredClaims retiredNodes rest
            (leasePickStep claims retiredClaims retiredNodes (rows, byNode) p) :=
      rfl
    rw [hfold]
    cases hlive :
        (p.1.kind == kLease && !listContains retiredClaims p.1.claimId &&
          !listContains retiredNodes p.1.nodeId) with
    | false =>
      have hstep :
          leasePickStep claims retiredClaims retiredNodes (rows, byNode) p = (rows, byNode) := by
        simp [leasePickStep, hlive]
      rw [hstep]
      exact ih rows byNode hrestZip hinv
    | true =>
      have hstep :
          leasePickStep claims retiredClaims retiredNodes (rows, byNode) p =
            (p.2 :: rows, pushListMap byNode p.1.nodeId p.2) := by
        simp [leasePickStep, hlive]
      rw [hstep]
      have hinv' : ∀ nid,
          ((mapLookup (pushListMap byNode p.1.nodeId p.2) nid).getD []).reverse =
            (p.2 :: rows).filter fun off =>
              match listGet? claims off with
              | some row => row.nodeId == nid
              | none => false := by
        intro nid
        by_cases hs : p.1.nodeId = nid
        · have hpush := pushListMap_lookup_self byNode nid p.2
          have hold := hinv nid
          simp [hs, hpush, hp]
          rw [hold]
        · have hne : nid ≠ p.1.nodeId := Ne.symm hs
          have hpush := pushListMap_lookup_ne byNode p.1.nodeId nid p.2 hne
          have hbeq : (p.1.nodeId == nid) = false := beq_false_of_ne hs
          simp [hpush, hp, hbeq]
          exact hinv nid
      exact ih _ _ hrestZip hinv'

theorem rebuild_leasesByNode_eq (s : RecState) (nid : NodeId) :
    (mapLookup (rebuildIndex s).leasesByNode nid).getD [] =
      leaseNodeRows s.claims (toCore s).nodeRetired nid := by
  let retiredClaims :=
    s.claims.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.claimId else acc) []
  let retiredNodes :=
    s.nodes.foldl (fun acc row => if row.kind == kRetired then setInsert acc row.nodeId else acc) []
  have hzip : ∀ p ∈ s.claims.zipIdx.reverse, listGet? s.claims p.2 = some p.1 := by
    intro p hp
    have hp' : p ∈ s.claims.zipIdx := (List.reverse_perm s.claims.zipIdx).mem_iff.mp hp
    exact zipIdx_get_claim s.claims p hp'
  have hinv0 : ∀ nid, ((mapLookup ([] : List (NodeId × List Nat)) nid).getD []).reverse =
      ([] : List Nat).filter fun off =>
        match listGet? s.claims off with
        | some row => row.nodeId == nid
        | none => false := by
    intro nid
    simp [mapLookup]
  have hfold := leasePickFold_byNode_inv s.claims retiredClaims retiredNodes
    s.claims.zipIdx.reverse [] [] hzip hinv0 nid
  have hrows := rebuild_liveLease_rows_canonical s
  have hmap : (rebuildIndex s).leasesByNode =
      (leasePickFold s.claims retiredClaims retiredNodes s.claims.zipIdx.reverse ([], [])).2.map
        fun p => (p.1, p.2.reverse) := by
    simp [rebuildIndex, retiredClaims, retiredNodes]
  have hlook := mapLookup_map_reverse
    (leasePickFold s.claims retiredClaims retiredNodes s.claims.zipIdx.reverse ([], [])).2 nid
  have hrowsFold :
      (leasePickFold s.claims retiredClaims retiredNodes s.claims.zipIdx.reverse ([], [])).1 =
        liveLeaseRows s.claims (toCore s).nodeRetired := by
    have hre : (rebuildIndex s).liveLeases.rows =
        (leasePickFold s.claims retiredClaims retiredNodes s.claims.zipIdx.reverse ([], [])).1 := by
      simp [rebuildIndex, LiveSlots.reindex, retiredClaims, retiredNodes]
    simpa [hre] using hrows
  rw [hmap]
  cases hl : mapLookup
      ((leasePickFold s.claims retiredClaims retiredNodes s.claims.zipIdx.reverse ([], [])).2.map
        fun p => (p.1, p.2.reverse)) nid with
  | none =>
    have hnone :
        mapLookup
            (leasePickFold s.claims retiredClaims retiredNodes s.claims.zipIdx.reverse ([], [])).2
            nid =
          none := by
      simpa [hlook] using hl
    have hrev := hfold
    simp [hnone] at hrev
    have hempty :
        (liveLeaseRows s.claims (toCore s).nodeRetired).filter (fun off =>
            match listGet? s.claims off with
            | some row => row.nodeId == nid
            | none => false) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro off hoff
      have := hrev off (by simpa [hrowsFold] using hoff)
      simp [this]
    simp [leaseNodeRows, hempty]
  | some xs =>
    have hsome :
        mapLookup
            (leasePickFold s.claims retiredClaims retiredNodes s.claims.zipIdx.reverse ([], [])).2
            nid =
          some xs.reverse := by
      have := hlook
      simp [hl] at this
      cases hm : mapLookup
          (leasePickFold s.claims retiredClaims retiredNodes s.claims.zipIdx.reverse ([], [])).2
          nid with
      | none =>
        simp [hm] at this
      | some ys =>
        simp [hm] at this
        simp [this]
    have hrev := hfold
    simp [hsome] at hrev
    have hfilter :
        (liveLeaseRows s.claims (toCore s).nodeRetired).filter (fun off =>
            match listGet? s.claims off with
            | some row => row.nodeId == nid
            | none => false) = xs := by
      have := hrev
      simpa [hrowsFold] using this.symm
    simp [leaseNodeRows, hfilter]

theorem rebuild_claims_represent (s : RecState) (hreach : Reachable (toCore s)) :
    ClaimsRepresent (rebuildIndex s) s := by
  have hsets := rebuild_sets_represent s
  refine ⟨?_, ?_, ?_, ?_, rebuild_leases_canonical s hreach, rebuild_claimLease_bound s, ?_⟩
  · intro cid
    exact hsets.2.2.2.2.1 cid
  · intro cid
    exact hsets.2.2.2.2.2 cid
  · intro cid
    exact rebuild_claimLease_eq_core s cid
  · intro nid
    exact rebuild_claimHistory_eq s nid
  · intro nid
    exact rebuild_leasesByNode_eq s nid

def rebuiltState (s : RecState) : RecState :=
  { s with index := rebuildIndex s }

theorem rebuiltState_toCore (s : RecState) : toCore (rebuiltState s) = toCore s :=
  toCore_with_index s (rebuildIndex s)

theorem rebuild_index_represents (s : RecState) (hreach : Reachable (toCore s)) :
    IndexRepresents (rebuiltState s) := by
  have h := rebuild_represents s hreach
  have hto := rebuiltState_toCore s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change KindsRepresent (rebuildIndex s) (toCore (rebuiltState s))
    rw [hto]
    exact h.1
  · change SlotsRepresentIndex (rebuildIndex s) (rebuiltState s)
    have hn : (rebuiltState s).nodes = s.nodes := rfl
    have he : (rebuiltState s).edges = s.edges := rfl
    simpa [SlotsRepresentIndex, hn, he] using h.2.1
  · change ChangesRepresent (rebuildIndex s) (toCore (rebuiltState s))
    rw [hto]
    exact h.2.2.1
  · change SetsRepresent (rebuildIndex s) (toCore (rebuiltState s))
    rw [hto]
    exact h.2.2.2
  · change ClaimsRepresent (rebuildIndex s) (rebuiltState s)
    have hc : (rebuiltState s).claims = s.claims := rfl
    have hclaims := rebuild_claims_represent s hreach
    simpa [ClaimsRepresent, hc, hto] using hclaims
  · change EdgesFromRepresent (rebuildIndex s) (rebuiltState s)
    intro nid
    have := rebuild_edgesFrom_represent s nid
    simpa [EdgesFromRepresent, rebuiltState] using this
  · change EdgesToRepresent (rebuildIndex s) (rebuiltState s)
    intro nid
    have := rebuild_edgesTo_represent s nid
    simpa [EdgesToRepresent, rebuiltState] using this
  · change ActiveNodesByIdRepresent (rebuildIndex s) (rebuiltState s)
    intro nid
    have := rebuild_activeNodesById_represent s nid
    simpa [ActiveNodesByIdRepresent, rebuiltState] using this

theorem rebuild_queries_eq_core (s : RecState) (hreach : Reachable (toCore s)) :
    (∀ nid now, nodeHasActiveClaimQ (rebuiltState s) nid now =
        (toCore (rebuiltState s)).nodeHasActiveClaim nid now) ∧
      activeNodesQ (rebuiltState s) = (toCore (rebuiltState s)).activeNodes ∧
        activeEdgesQ (rebuiltState s) = (toCore (rebuiltState s)).activeEdges ∧
          (∀ nid, edgesFromQ (rebuiltState s) nid = (toCore (rebuiltState s)).edgesFrom nid) ∧
            (∀ nid, edgesToQ (rebuiltState s) nid = (toCore (rebuiltState s)).edgesTo nid) := by
  have hrep := rebuild_index_represents s hreach
  have hreach' : Reachable (toCore (rebuiltState s)) := by
    simpa [rebuiltState_toCore] using hreach
  refine ⟨?_, activeNodesQ_eq_core _ hreach' hrep, activeEdgesQ_eq_core _ hreach' hrep, ?_, ?_⟩
  · intro nid now
    exact nodeHasActiveClaimQ_eq_core _ nid now hrep
  · intro nid
    exact edgesFromQ_eq_core _ hreach' hrep nid
  · intro nid
    exact edgesToQ_eq_core _ hreach' hrep nid

inductive IndexedFrom (s0 : RecState) : List (Timestamp × WriteOp) → RecState → Prop where
  | start : IndexedFrom s0 [] s0
  | step (ops : List (Timestamp × WriteOp)) (s : RecState) (now : Timestamp) (op : WriteOp)
      (eid : EventId) (g' : GraphState)
      (hs : IndexedFrom s0 ops s)
      (hstep : step (toCore s) now op = .ok (eid, g')) :
      IndexedFrom s0 (ops ++ [(now, op)]) (applyChecked s (nextEventRec s now) op)

theorem indexedFrom_represents (s0 : RecState) (ops : List (Timestamp × WriteOp))
    (s : RecState)
    (hrep0 : IndexRepresents s0) (hreach0 : Reachable (toCore s0))
    (h : IndexedFrom s0 ops s) :
    IndexRepresents s ∧ Reachable (toCore s) := by
  induction h with
  | start =>
    exact ⟨hrep0, hreach0⟩
  | step ops s now op eid g' hs hstep ih =>
    have hpres := applyChecked_preserves s now op eid g' ih.2 ih.1 hstep
    refine ⟨hpres.1, ?_⟩
    have hreach' : Reachable g' := Reachable.step (toCore s) g' now op eid ih.2 hstep
    simpa [hpres.2] using hreach'

theorem indexedTrace_from_genesis (t0 : Timestamp) (ops : List (Timestamp × WriteOp))
    (s : RecState) (h : IndexedTrace t0 ops s) :
    IndexedFrom (genesisIndexed t0) ops s := by
  induction h with
  | genesis =>
    exact IndexedFrom.start
  | step ops s now op eid g' hs hstep ih =>
    exact IndexedFrom.step ops s now op eid g' ih hstep

theorem rebuilt_from_represents (s : RecState) (hreach : Reachable (toCore s))
    (ops : List (Timestamp × WriteOp)) (s' : RecState)
    (h : IndexedFrom (rebuiltState s) ops s') :
    IndexRepresents s' ∧ Reachable (toCore s') :=
  indexedFrom_represents (rebuiltState s) ops s'
    (rebuild_index_represents s hreach)
    (by simpa [rebuiltState_toCore] using hreach) h

def checkErrToStore : CheckErr → StoreError
  | .invariantViolation msg => .invariantViolation msg
  | .claimConflict msg => .claimConflict msg
  | .notFound msg => .notFound msg

def CheckAgrees (c : Except CheckErr EventRow)
    (st : Except StoreError (EventId × GraphState)) : Prop :=
  match c, st with
  | .ok ev, .ok (eid, _) => ev.eventId = eid
  | .error e, .error e' => checkErrToStore e = e'
  | _, _ => False

theorem kindExistsQ_eq_core (s : RecState) (hrep : IndexRepresents s) (k : Kind) :
    kindExistsQ s k = (toCore s).kindExists k := by
  simpa [kindExistsQ] using (hrep.1 k).1

theorem kindRetiredQ_eq_core (s : RecState) (hrep : IndexRepresents s) (k : Kind) :
    kindRetiredQ s k = (toCore s).kindRetired k :=
  (hrep.1 k).2

theorem kindActiveQ_eq_core (s : RecState) (hrep : IndexRepresents s) (k : Kind) :
    kindActiveQ s k = (toCore s).kindActive k := by
  simp [kindActiveQ, GraphState.kindActive, kindExistsQ_eq_core s hrep k,
    kindRetiredQ_eq_core s hrep k]

theorem nodeExistsQ_eq_core (s : RecState) (hrep : IndexRepresents s) (nid : NodeId) :
    nodeExistsQ s nid = (toCore s).nodeExists nid :=
  hrep.2.2.2.1.1 nid

theorem nodeRetiredQ_eq_core (s : RecState) (hrep : IndexRepresents s) (nid : NodeId) :
    nodeRetiredQ s nid = (toCore s).nodeRetired nid :=
  hrep.2.2.2.1.2.1 nid

theorem edgeExistsQ_eq_core (s : RecState) (hrep : IndexRepresents s) (eid : EdgeId) :
    edgeExistsQ s eid = (toCore s).edgeExists eid :=
  hrep.2.2.2.1.2.2.1 eid

theorem edgeRetiredQ_eq_core (s : RecState) (hrep : IndexRepresents s) (eid : EdgeId) :
    edgeRetiredQ s eid = (toCore s).edgeRetired eid :=
  hrep.2.2.2.1.2.2.2.1 eid

theorem claimExistsQ_eq_core (s : RecState) (hrep : IndexRepresents s) (cid : ClaimId) :
    claimExistsQ s cid = (toCore s).claimExists cid :=
  hrep.2.2.2.2.1.1 cid

theorem claimRetiredQ_eq_core (s : RecState) (hrep : IndexRepresents s) (cid : ClaimId) :
    claimRetiredQ s cid = (toCore s).claimRetired cid :=
  hrep.2.2.2.2.1.2.1 cid

theorem claimLeaseQ_eq_core (s : RecState) (hrep : IndexRepresents s) (cid : ClaimId) :
    claimLeaseQ s cid = (toCore s).claimLease cid := by
  have h := hrep.2.2.2.2.1.2.2.1 cid
  simpa [claimLeaseQ, claimLeaseRow] using h

def edgeFirstOffset (edges : List EdgeRow) (eid : EdgeId) : Option Nat :=
  (edges.zipIdx.find? fun p => p.1.edgeId == eid).map (·.2)

def EdgeFirstRepresent (idx : GraphIndex) (edges : List EdgeRow) : Prop :=
  ∀ eid, mapLookup idx.edgeFirst eid = edgeFirstOffset edges eid

theorem zipIdx_get_claim_edge (edges : List EdgeRow) (p : EdgeRow × Nat)
    (hp : p ∈ edges.zipIdx) :
    listGet? edges p.2 = some p.1 := by
  have h := List.mem_zipIdx hp
  have hi : p.2 < edges.length := by simpa using h.2.1
  have hrow : edges[p.2] = p.1 := by simpa using h.2.2.symm
  have hget : listGet? edges p.2 = some edges[p.2] := List.getElem?_eq_getElem hi
  simp [hget, hrow]

theorem zipIdx_edge_mem (edges : List EdgeRow) (eid : EdgeId) :
    (∃ p ∈ edges.zipIdx, p.1.edgeId = eid) ↔ ∃ e ∈ edges, e.edgeId = eid := by
  constructor
  · intro ⟨p, hp, hid⟩
    have hget := zipIdx_get_claim_edge edges p hp
    exact ⟨p.1, mem_of_listGet? edges p.2 p.1 hget, hid⟩
  · intro ⟨e, he, hid⟩
    rcases List.mem_iff_getElem.mp he with ⟨i, hi, hrow⟩
    have hp : (e, i) ∈ edges.zipIdx := by
      have hget : edges.zipIdx[i]? = some (edges[i], i) := by
        simp [hi]
      rw [hrow] at hget
      exact List.mem_of_getElem? hget
    exact ⟨(e, i), hp, hid⟩

theorem edgeFirstOffset_row (edges : List EdgeRow) (eid : EdgeId) (i : Nat)
    (h : edgeFirstOffset edges eid = some i) :
    ∃ row, listGet? edges i = some row ∧ row.edgeId = eid := by
  unfold edgeFirstOffset at h
  cases hf : edges.zipIdx.find? fun p => p.1.edgeId == eid with
  | none =>
    simp [hf] at h
  | some p =>
    simp [hf] at h
    subst h
    have hp : p ∈ edges.zipIdx := List.mem_of_find?_eq_some hf
    have hget := zipIdx_get_claim_edge edges p hp
    have hid : p.1.edgeId = eid := by
      have := List.find?_some hf
      simpa using this
    exact ⟨p.1, hget, hid⟩

theorem edgeEndpointsQ_eq_core (s : RecState) (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s) (hfirst : EdgeFirstRepresent s.index s.edges) (eid : EdgeId) :
    edgeEndpointsQ s eid = (toCore s).edgeEndpoints eid := by
  have himm := reachable_edge_endpoints s hreach
  cases hf : mapLookup s.index.edgeFirst eid with
  | none =>
    have hnone : edgeFirstOffset s.edges eid = none := by
      simpa [hfirst eid] using hf
    have hfind : s.edges.find? (fun e => e.edgeId == eid) = none := by
      apply List.find?_eq_none.mpr
      intro e he
      cases hb : e.edgeId == eid with
      | false =>
        simp [hb]
      | true =>
        have hid : e.edgeId = eid := by
          simpa using hb
        have : ∃ p ∈ s.edges.zipIdx, p.1.edgeId = eid :=
          (zipIdx_edge_mem s.edges eid).mpr ⟨e, he, hid⟩
        rcases this with ⟨p, hp, hidp⟩
        have hany : (s.edges.zipIdx.find? fun q => q.1.edgeId == eid) ≠ none := by
          intro hnone'
          have := List.find?_eq_none.mp hnone' p hp
          simp [hidp] at this
        unfold edgeFirstOffset at hnone
        cases hz : s.edges.zipIdx.find? fun q => q.1.edgeId == eid with
        | none =>
          exact (hany hz).elim
        | some q =>
          simp [hz] at hnone
    have hcore : (toCore s).edges.find? (fun e => e.edgeId == eid) = none := by
      apply List.find?_eq_none.mpr
      intro e he
      have he' : e ∈ s.edges := by
        simpa [toCore] using List.mem_reverse.mp he
      have := List.find?_eq_none.mp hfind e he'
      simpa using this
    simp [edgeEndpointsQ, hf, GraphState.edgeEndpoints, hcore]
  | some i =>
    have hoff : edgeFirstOffset s.edges eid = some i := by
      simpa [hfirst eid] using hf
    rcases edgeFirstOffset_row s.edges eid i hoff with ⟨row, hget, hid⟩
    have hmem : row ∈ (toCore s).edges := by
      have : row ∈ s.edges := mem_of_listGet? s.edges i row hget
      simpa [toCore] using List.mem_reverse.mpr this
    cases hc : (toCore s).edges.find? (fun e => e.edgeId == eid) with
    | none =>
      have := List.find?_eq_none.mp hc row hmem
      simp [hid] at this
    | some coreRow =>
      have hcoreMem : coreRow ∈ (toCore s).edges := List.mem_of_find?_eq_some hc
      have hcoreId : coreRow.edgeId = eid := by
        have := List.find?_some hc
        simpa using this
      have hrowCore : row ∈ s.edges := mem_of_listGet? s.edges i row hget
      have hcoreEdges : coreRow ∈ s.edges := by
        simpa [toCore] using List.mem_reverse.mp hcoreMem
      have hends := himm row hrowCore coreRow hcoreEdges (hid.trans hcoreId.symm)
      simp [edgeEndpointsQ, hf, hget, GraphState.edgeEndpoints, hc, hends.1, hends.2]

theorem edgeEndpointsMismatchQ_eq_core (s : RecState) (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s) (hfirst : EdgeFirstRepresent s.index s.edges)
    (eid : EdgeId) (src dst : NodeId) :
    edgeEndpointsMismatchQ s eid src dst =
      (toCore s).edgeEndpointsMismatch eid src dst := by
  have h := edgeEndpointsQ_eq_core s hreach hrep hfirst eid
  cases hq : edgeEndpointsQ s eid with
  | none =>
    have hc : (toCore s).edgeEndpoints eid = none := by
      simpa [hq] using h.symm
    simp [edgeEndpointsMismatchQ, GraphState.edgeEndpointsMismatch, hq, hc]
  | some ends =>
    have hc : (toCore s).edgeEndpoints eid = some ends := by
      simpa [hq] using h.symm
    cases ends with
    | mk esrc edst =>
      simp [edgeEndpointsMismatchQ, GraphState.edgeEndpointsMismatch, hq, hc]

theorem nextEventRec_id (s : RecState) (now : Timestamp) :
    (nextEventRec s now).eventId = (nextEvent (toCore s) now).eventId := by
  simp [nextEventRec_eq]

theorem checkOp_addKind_agrees (s : RecState) (now : Timestamp) (k : Kind)
    (hrep : IndexRepresents s) :
    CheckAgrees (checkOp s now (.addKind k)) (step (toCore s) now (.addKind k)) := by
  have hex := kindExistsQ_eq_core s hrep k
  have hret := kindRetiredQ_eq_core s hrep k
  have hid := nextEventRec_id s now
  simp [checkOp, step, nextEventRec_eq, CheckAgrees, checkErrToStore, hex, hret]
  cases isReserved k <;> cases (toCore s).kindRetired k <;> cases (toCore s).kindExists k <;>
    simp [hid]

theorem checkOp_retireKind_agrees (s : RecState) (now : Timestamp) (k : Kind)
    (hrep : IndexRepresents s) :
    CheckAgrees (checkOp s now (.retireKind k)) (step (toCore s) now (.retireKind k)) := by
  have hex := kindExistsQ_eq_core s hrep k
  have hret := kindRetiredQ_eq_core s hrep k
  have hid := nextEventRec_id s now
  simp [checkOp, step, nextEventRec_eq, CheckAgrees, checkErrToStore, hex, hret]
  cases isSeedKind k <;> cases (toCore s).kindExists k <;> cases (toCore s).kindRetired k <;>
    simp [hid]

theorem checkOp_recordNode_agrees (s : RecState) (now : Timestamp) (nid : NodeId) (k : Kind)
    (val : Option String) (hrep : IndexRepresents s) :
    CheckAgrees (checkOp s now (.recordNode nid k val))
      (step (toCore s) now (.recordNode nid k val)) := by
  have hact := kindActiveQ_eq_core s hrep k
  have hret := nodeRetiredQ_eq_core s hrep nid
  have hex := nodeExistsQ_eq_core s hrep nid
  have hid := nextEventRec_id s now
  simp [checkOp, step, nextEventRec_eq, hact, hret, hex]
  by_cases hka : (toCore s).kindActive k = false
  · simp [hka, CheckAgrees, checkErrToStore]
  · have hka' : (toCore s).kindActive k = true := by
      cases hb : (toCore s).kindActive k <;> simp_all
    simp [hka']
    by_cases hl : k = kLease
    · simp [hl, CheckAgrees, checkErrToStore]
    · simp [hl]
      by_cases hnr : (toCore s).nodeRetired nid = true
      · simp [hnr, CheckAgrees, checkErrToStore]
      · have hnr' : (toCore s).nodeRetired nid = false := by
          cases hb : (toCore s).nodeRetired nid <;> simp_all
        simp [hnr']
        by_cases hkr : k = kRetired
        · simp [hkr]
          by_cases hne : (toCore s).nodeExists nid = false
          · simp [hne, CheckAgrees, checkErrToStore]
          · have hne' : (toCore s).nodeExists nid = true := by
              cases hb : (toCore s).nodeExists nid <;> simp_all
            simp [hne']
            cases val with
            | none =>
              simp [CheckAgrees, hid]
            | some v =>
              simp [CheckAgrees, checkErrToStore]
        · simp [hkr, CheckAgrees, hid]

theorem checkOp_recordEdge_agrees (s : RecState) (now : Timestamp) (eid : EdgeId)
    (src dst : NodeId) (k : Kind) (hreach : Reachable (toCore s)) (hrep : IndexRepresents s)
    (hfirst : EdgeFirstRepresent s.index s.edges) :
    CheckAgrees (checkOp s now (.recordEdge eid src dst k))
      (step (toCore s) now (.recordEdge eid src dst k)) := by
  have hact := kindActiveQ_eq_core s hrep k
  have hret := edgeRetiredQ_eq_core s hrep eid
  have hsrcE := nodeExistsQ_eq_core s hrep src
  have hdstE := nodeExistsQ_eq_core s hrep dst
  have hsrcR := nodeRetiredQ_eq_core s hrep src
  have hdstR := nodeRetiredQ_eq_core s hrep dst
  have hmm := edgeEndpointsMismatchQ_eq_core s hreach hrep hfirst eid src dst
  have hex := edgeExistsQ_eq_core s hrep eid
  have hid := nextEventRec_id s now
  simp [checkOp, step, nextEventRec_eq, hact, hret, hsrcE, hdstE, hsrcR, hdstR, hmm, hex]
  by_cases hka : (toCore s).kindActive k = false
  · simp [hka, CheckAgrees, checkErrToStore]
  · have hka' : (toCore s).kindActive k = true := by
      cases hb : (toCore s).kindActive k <;> simp_all
    simp [hka']
    by_cases hl : k = kLease
    · simp [hl, CheckAgrees, checkErrToStore]
    · simp [hl]
      by_cases her : (toCore s).edgeRetired eid = true
      · simp [her, CheckAgrees, checkErrToStore]
      · have her' : (toCore s).edgeRetired eid = false := by
          cases hb : (toCore s).edgeRetired eid <;> simp_all
        simp [her']
        by_cases hmiss : (toCore s).nodeExists src = false ∨ (toCore s).nodeExists dst = false
        · simp [hmiss, CheckAgrees, checkErrToStore]
        · simp [hmiss]
          by_cases hretn : (toCore s).nodeRetired src = true ∨ (toCore s).nodeRetired dst = true
          · simp [hretn, CheckAgrees, checkErrToStore]
          · simp [hretn]
            by_cases hmm' : (toCore s).edgeEndpointsMismatch eid src dst = true
            · simp [hmm', CheckAgrees, checkErrToStore]
            · have hmmf : (toCore s).edgeEndpointsMismatch eid src dst = false := by
                cases hb : (toCore s).edgeEndpointsMismatch eid src dst <;> simp_all
              simp [hmmf]
              by_cases hkr : k = kRetired
              · simp [hkr]
                by_cases hexe : (toCore s).edgeExists eid = false
                · simp [hexe, CheckAgrees, checkErrToStore]
                · have hexe' : (toCore s).edgeExists eid = true := by
                    cases hb : (toCore s).edgeExists eid <;> simp_all
                  simp [hexe', CheckAgrees, hid]
              · simp [hkr, CheckAgrees, hid]

theorem checkOp_acquireClaim_agrees (s : RecState) (now : Timestamp) (nid : NodeId)
    (holder : String) (exp : Timestamp) (cid : ClaimId) (hrep : IndexRepresents s) :
    CheckAgrees (checkOp s now (.acquireClaim nid holder exp cid))
      (step (toCore s) now (.acquireClaim nid holder exp cid)) := by
  have hex := nodeExistsQ_eq_core s hrep nid
  have hret := nodeRetiredQ_eq_core s hrep nid
  have hcid := claimExistsQ_eq_core s hrep cid
  have hclaim := nodeHasActiveClaimQ_eq_core s nid (nextEventRec s now).recordedAt hrep
  have hclock : (nextEventRec s now).recordedAt = (nextEvent (toCore s) now).recordedAt := by
    simp [nextEventRec_eq]
  have hid := nextEventRec_id s now
  simp [checkOp, step, nextEventRec_eq, hex, hret, hcid, hclaim, hclock]
  by_cases hne : (toCore s).nodeExists nid = false
  · simp [hne, CheckAgrees, checkErrToStore]
  · have hne' : (toCore s).nodeExists nid = true := by
      cases hb : (toCore s).nodeExists nid <;> simp_all
    simp [hne']
    by_cases hnr : (toCore s).nodeRetired nid = true
    · simp [hnr, CheckAgrees, checkErrToStore]
    · have hnr' : (toCore s).nodeRetired nid = false := by
        cases hb : (toCore s).nodeRetired nid <;> simp_all
      simp [hnr']
      by_cases hce : (toCore s).claimExists cid = true
      · simp [hce, CheckAgrees, checkErrToStore]
      · have hce' : (toCore s).claimExists cid = false := by
          cases hb : (toCore s).claimExists cid <;> simp_all
        simp [hce']
        by_cases hle : exp ≤ (nextEvent (toCore s) now).recordedAt
        · simp [hle, CheckAgrees, checkErrToStore]
        · simp [hle]
          have hcq :
              nodeHasActiveClaimQ s nid (nextEvent (toCore s) now).recordedAt =
                (toCore s).nodeHasActiveClaim nid (nextEvent (toCore s) now).recordedAt := by
            simpa [hclock] using hclaim
          by_cases hac : (toCore s).nodeHasActiveClaim nid (nextEvent (toCore s) now).recordedAt = true
          · simp [hcq, hac, CheckAgrees, checkErrToStore]
          · have hac' :
                (toCore s).nodeHasActiveClaim nid (nextEvent (toCore s) now).recordedAt = false := by
              cases hb : (toCore s).nodeHasActiveClaim nid
                  (nextEvent (toCore s) now).recordedAt <;> simp_all
            simp [hcq, hac', CheckAgrees, hid]

theorem checkOp_retireClaim_agrees (s : RecState) (now : Timestamp) (cid : ClaimId)
    (hrep : IndexRepresents s) :
    CheckAgrees (checkOp s now (.retireClaim cid)) (step (toCore s) now (.retireClaim cid)) := by
  have hlease := claimLeaseQ_eq_core s hrep cid
  have hret := claimRetiredQ_eq_core s hrep cid
  have hid := nextEventRec_id s now
  simp [checkOp, step, nextEventRec_eq, CheckAgrees, checkErrToStore, hlease, hret]
  cases (toCore s).claimLease cid with
  | none =>
    simp
  | some old =>
    cases (toCore s).claimRetired cid <;> simp [hid]

theorem checkOp_transferClaim_agrees (s : RecState) (now : Timestamp) (oldCid : ClaimId)
    (newHolder : String) (newExp : Timestamp) (newCid : ClaimId) (hrep : IndexRepresents s) :
    CheckAgrees (checkOp s now (.transferClaim oldCid newHolder newExp newCid))
      (step (toCore s) now (.transferClaim oldCid newHolder newExp newCid)) := by
  have hlease := claimLeaseQ_eq_core s hrep oldCid
  have hretC := claimRetiredQ_eq_core s hrep oldCid
  have hfresh := claimExistsQ_eq_core s hrep newCid
  have hid := nextEventRec_id s now
  have hclock : (nextEventRec s now).recordedAt = (nextEvent (toCore s) now).recordedAt := by
    simp [nextEventRec_eq]
  simp [checkOp, step, nextEventRec_eq, hlease, hretC, hfresh, hclock]
  cases hlook : (toCore s).claimLease oldCid with
  | none =>
    simp [CheckAgrees, checkErrToStore]
  | some old =>
    have hnode := nodeRetiredQ_eq_core s hrep old.nodeId
    simp [hnode]
    by_cases hcr : (toCore s).claimRetired oldCid = true
    · simp [hcr, CheckAgrees, checkErrToStore]
    · have hcr' : (toCore s).claimRetired oldCid = false := by
        cases hb : (toCore s).claimRetired oldCid <;> simp_all
      simp [hcr']
      by_cases hnr : (toCore s).nodeRetired old.nodeId = true
      · simp [hnr, CheckAgrees, checkErrToStore]
      · have hnr' : (toCore s).nodeRetired old.nodeId = false := by
          cases hb : (toCore s).nodeRetired old.nodeId <;> simp_all
        simp [hnr']
        by_cases hge : (nextEvent (toCore s) now).recordedAt ≥ old.expiresAt
        · simp [hge, CheckAgrees, checkErrToStore]
        · simp [hge]
          by_cases hfr : (toCore s).claimExists newCid = true ∨ newCid = oldCid
          · simp [hfr, CheckAgrees, checkErrToStore]
          · simp [hfr]
            by_cases hle : newExp ≤ (nextEvent (toCore s) now).recordedAt
            · simp [hle, CheckAgrees, checkErrToStore]
            · simp [hle, CheckAgrees, hid]

theorem edgeFirstFold_lookup (edges : List EdgeRow) (xs : List (EdgeRow × Nat))
    (acc : List (EdgeId × Nat)) (eid : EdgeId)
    (hzip : ∀ p ∈ xs, listGet? edges p.2 = some p.1) :
    mapLookup
        (xs.foldl
          (fun acc p =>
            if mapLookup acc p.1.edgeId = none then mapInsert acc p.1.edgeId p.2 else acc)
          acc)
        eid =
      match mapLookup acc eid with
      | some i => some i
      | none => (xs.find? fun p => p.1.edgeId == eid).map (·.2) := by
  induction xs generalizing acc with
  | nil =>
    cases h : mapLookup acc eid <;> simp [h]
  | cons p rest ih =>
    have hrest : ∀ q ∈ rest, listGet? edges q.2 = some q.1 :=
      fun q hq => hzip q (List.mem_cons_of_mem p hq)
    simp [List.foldl_cons]
    by_cases hseen : mapLookup acc p.1.edgeId = none
    · simp [hseen]
      have ih' := ih (mapInsert acc p.1.edgeId p.2) hrest
      rw [ih']
      by_cases hid : p.1.edgeId = eid
      · subst hid
        simp [mapLookup_insert_eq, hseen]
      · have hne : eid ≠ p.1.edgeId := Ne.symm hid
        have hbeq : (p.1.edgeId == eid) = false := beq_false_of_ne hid
        simp [mapLookup_insert_ne _ _ _ _ hne, hbeq]
    · have hsome : ∃ i, mapLookup acc p.1.edgeId = some i := by
        cases hl : mapLookup acc p.1.edgeId with
        | none => exact (hseen hl).elim
        | some i => exact ⟨i, rfl⟩
      simp [hseen]
      have ih' := ih acc hrest
      rw [ih']
      by_cases hid : p.1.edgeId = eid
      · subst hid
        rcases hsome with ⟨i, hi⟩
        simp [hi]
      · have hbeq : (p.1.edgeId == eid) = false := beq_false_of_ne hid
        simp [hbeq]

theorem rebuild_edgeFirst_represent (s : RecState) :
    EdgeFirstRepresent (rebuildIndex s) s.edges := by
  intro eid
  have hmap : (rebuildIndex s).edgeFirst =
      s.edges.zipIdx.foldl
        (fun acc p =>
          if mapLookup acc p.1.edgeId = none then mapInsert acc p.1.edgeId p.2 else acc)
        [] := by
    simp [rebuildIndex]
  have hzip : ∀ p ∈ s.edges.zipIdx, listGet? s.edges p.2 = some p.1 :=
    fun p hp => zipIdx_get_claim_edge s.edges p hp
  have hlook := edgeFirstFold_lookup s.edges s.edges.zipIdx [] eid hzip
  rw [hmap, hlook]
  simp [mapLookup, edgeFirstOffset]

theorem genesis_edgeFirst_represent (t0 : Timestamp) :
    EdgeFirstRepresent (genesisIndexed t0).index (genesisIndexed t0).edges := by
  simpa [genesisIndexed] using rebuild_edgeFirst_represent (genesisRec t0)

theorem noteEvent_edgeFirst (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).edgeFirst = idx.edgeFirst := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> rfl

theorem sealChanges_edgeFirst (s : RecState) :
    (sealChanges s).edgeFirst = s.index.edgeFirst := by
  unfold sealChanges
  cases s.events.getLast? <;> rfl

theorem noteVocab_edgeFirst (idx : GraphIndex) (row : VocabRow) :
    (noteVocab idx row).edgeFirst = idx.edgeFirst := by
  unfold noteVocab
  cases row.action <;> rfl

theorem bumpActiveNode_edgeFirst (idx : GraphIndex) (nodes : List NodeRow) (i : Nat) :
    (bumpActiveNode idx nodes i).edgeFirst = idx.edgeFirst := by
  unfold bumpActiveNode
  cases listGet? nodes i <;> rfl

theorem dropActiveEdge_edgeFirst (idx : GraphIndex) (edges : List EdgeRow) (eid : EdgeId) :
    (dropActiveEdge idx edges eid).edgeFirst = idx.edgeFirst := by
  unfold dropActiveEdge
  cases hoff : idx.activeEdges.offset eid with
  | none =>
    rfl
  | some off =>
    cases hget : listGet? edges off <;> simp [hoff, hget]

theorem dropEdgesTouching_edgeFirst (idx : GraphIndex) (edges : List EdgeRow) (nid : NodeId) :
    (dropEdgesTouching idx edges nid).edgeFirst = idx.edgeFirst := by
  unfold dropEdgesTouching
  generalize touchingEdgeIds idx edges nid = ids
  induction ids generalizing idx with
  | nil =>
    rfl
  | cons eid rest ih =>
    simp [List.foldl_cons]
    have hdrop := dropActiveEdge_edgeFirst idx edges eid
    simpa [hdrop] using ih (dropActiveEdge idx edges eid)

theorem retireNodeIndex_edgeFirst (idx : GraphIndex) (nodes : List NodeRow) (edges : List EdgeRow)
    (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).edgeFirst = idx.edgeFirst := by
  unfold retireNodeIndex
  simp [dropLeasesForNode, dropEdgesTouching_edgeFirst]

theorem noteNode_edgeFirst (idx : GraphIndex) (nodes : List NodeRow) (edges : List EdgeRow)
    (claims : List ClaimRow) (i : Nat) :
    (noteNode idx nodes edges claims i).edgeFirst = idx.edgeFirst := by
  unfold noteNode
  cases hg : listGet? nodes i with
  | none =>
    rfl
  | some row =>
    simp [hg]
    by_cases hr : row.kind = kRetired
    · rw [ite_eq_left hr]
      exact retireNodeIndex_edgeFirst _ nodes edges claims row.nodeId
    · rw [ite_eq_right hr]
      by_cases hret : listContains idx.retiredNodes row.nodeId = true
      · rw [ite_eq_left hret]
      · have hret' : listContains idx.retiredNodes row.nodeId = false := by
          cases hc : listContains idx.retiredNodes row.nodeId <;> simp_all
        rw [ite_eq_right]
        · exact bumpActiveNode_edgeFirst _ nodes i
        · simp [hret']

theorem noteClaim_edgeFirst (idx : GraphIndex) (claims : List ClaimRow) (i : Nat) :
    (noteClaim idx claims i).edgeFirst = idx.edgeFirst := by
  unfold noteClaim
  cases hg : listGet? claims i with
  | none =>
    rfl
  | some row =>
    simp [hg]
    split
    · simp [dropLiveLease]
    · split
      · split <;> rfl
      · split <;> rfl

theorem bumpActiveEdge_edgeFirst (idx : GraphIndex) (edges : List EdgeRow) (i : Nat) :
    (bumpActiveEdge idx edges i).edgeFirst = idx.edgeFirst := by
  unfold bumpActiveEdge
  cases listGet? edges i <;> rfl

theorem noteEdge_edgeFirst (idx : GraphIndex) (edges : List EdgeRow) (i : Nat)
    (row : EdgeRow) (hget : listGet? edges i = some row) :
    (noteEdge idx edges i).edgeFirst =
      if mapLookup idx.edgeFirst row.edgeId = none then
        mapInsert idx.edgeFirst row.edgeId i
      else
        idx.edgeFirst := by
  unfold noteEdge
  rw [hget]
  dsimp
  by_cases hr : row.kind = kRetired
  · have hb : (row.kind == kRetired) = true := by simp [hr]
    rw [ite_eq_left]
    · exact dropActiveEdge_edgeFirst _ edges row.edgeId
    · simp [hb]
  · have hb : (row.kind == kRetired) = false := beq_false_of_ne hr
    rw [ite_eq_right]
    · by_cases hret : listContains idx.retiredEdges row.edgeId = true
      · rw [ite_eq_left hret]
      · have hret' : listContains idx.retiredEdges row.edgeId = false := by
          cases hc : listContains idx.retiredEdges row.edgeId <;> simp_all
        rw [ite_eq_right]
        · by_cases ha :
              (nodeActiveIdx
                  { idx with
                    edgeExists := setInsert idx.edgeExists row.edgeId
                    edgeFirst :=
                      if mapLookup idx.edgeFirst row.edgeId = none then
                        mapInsert idx.edgeFirst row.edgeId i
                      else
                        idx.edgeFirst }
                  row.srcNodeId &&
                nodeActiveIdx
                  { idx with
                    edgeExists := setInsert idx.edgeExists row.edgeId
                    edgeFirst :=
                      if mapLookup idx.edgeFirst row.edgeId = none then
                        mapInsert idx.edgeFirst row.edgeId i
                      else
                        idx.edgeFirst }
                  row.dstNodeId) = true
          · rw [ite_eq_left ha, bumpActiveEdge_edgeFirst, dropActiveEdge_edgeFirst]
          · have ha' :
                (nodeActiveIdx
                    { idx with
                      edgeExists := setInsert idx.edgeExists row.edgeId
                      edgeFirst :=
                        if mapLookup idx.edgeFirst row.edgeId = none then
                          mapInsert idx.edgeFirst row.edgeId i
                        else
                          idx.edgeFirst }
                    row.srcNodeId &&
                  nodeActiveIdx
                    { idx with
                      edgeExists := setInsert idx.edgeExists row.edgeId
                      edgeFirst :=
                        if mapLookup idx.edgeFirst row.edgeId = none then
                          mapInsert idx.edgeFirst row.edgeId i
                        else
                          idx.edgeFirst }
                    row.dstNodeId) = false := by
              cases hc : nodeActiveIdx
                    { idx with
                      edgeExists := setInsert idx.edgeExists row.edgeId
                      edgeFirst :=
                        if mapLookup idx.edgeFirst row.edgeId = none then
                          mapInsert idx.edgeFirst row.edgeId i
                        else
                          idx.edgeFirst }
                    row.srcNodeId &&
                  nodeActiveIdx
                    { idx with
                      edgeExists := setInsert idx.edgeExists row.edgeId
                      edgeFirst :=
                        if mapLookup idx.edgeFirst row.edgeId = none then
                          mapInsert idx.edgeFirst row.edgeId i
                        else
                          idx.edgeFirst }
                    row.dstNodeId <;> simp_all
            rw [ite_eq_right]
            · simp [ha']
        · simp [hret']
    · simp [hb]

theorem edgeFirstOffset_append (edges : List EdgeRow) (row : EdgeRow) (eid : EdgeId) :
    edgeFirstOffset (edges ++ [row]) eid =
      match edgeFirstOffset edges eid with
      | some i => some i
      | none => if row.edgeId == eid then some edges.length else none := by
  unfold edgeFirstOffset
  have hzip : (edges ++ [row]).zipIdx = edges.zipIdx ++ [(row, edges.length)] := by
    simp [List.zipIdx_append]
  rw [hzip, List.find?_append]
  cases hf : edges.zipIdx.find? fun p => p.1.edgeId == eid with
  | some p =>
    simp [hf]
  | none =>
    simp [hf]

theorem noteEdge_preserves_edgeFirst (idx : GraphIndex) (edges : List EdgeRow) (row : EdgeRow)
    (hfirst : EdgeFirstRepresent idx edges) :
    EdgeFirstRepresent (noteEdge idx (edges ++ [row]) edges.length) (edges ++ [row]) := by
  intro eid
  have hget : listGet? (edges ++ [row]) edges.length = some row := listGet?_append_last edges row
  have hnote := noteEdge_edgeFirst idx (edges ++ [row]) edges.length row hget
  rw [hnote, edgeFirstOffset_append]
  cases hf : mapLookup idx.edgeFirst row.edgeId with
  | none =>
    simp [hf]
    by_cases hid : row.edgeId = eid
    · have hnone : edgeFirstOffset edges eid = none := by
        have hlook := hfirst eid
        rw [← hid] at hlook
        have := hlook.symm.trans hf
        simpa [hid] using this
      rw [hid]
      simp [mapLookup_insert_eq, hnone]
    · have hne : eid ≠ row.edgeId := Ne.symm hid
      have hbeq : (row.edgeId == eid) = false := beq_false_of_ne hid
      rw [mapLookup_insert_ne _ _ _ _ hne]
      cases hoff : edgeFirstOffset edges eid with
      | none =>
        have := hfirst eid
        simp [hoff] at this
        simp [hid, this]
      | some i =>
        have := hfirst eid
        simp [hoff] at this
        exact this
  | some i =>
    rw [ite_eq_right]
    · have hsome : edgeFirstOffset edges row.edgeId = some i := by
        have := hfirst row.edgeId
        simpa using this.symm.trans hf
      by_cases hid : row.edgeId = eid
      · rw [hid] at hsome
        rw [hid, hsome]
        have := hfirst eid
        simpa [hsome] using this
      · have hbeq : (row.edgeId == eid) = false := beq_false_of_ne hid
        simp [hbeq]
        cases hoff : edgeFirstOffset edges eid with
        | none =>
          have := hfirst eid
          simp [hoff] at this
          simp [hid, this]
        | some j =>
          have := hfirst eid
          simp [hoff] at this
          exact this
    · simp [hf]

theorem edgeFirstRepresent_congr (idx idx' : GraphIndex) (edges edges' : List EdgeRow)
    (hidx : idx'.edgeFirst = idx.edgeFirst) (hedges : edges' = edges)
    (h : EdgeFirstRepresent idx edges) : EdgeFirstRepresent idx' edges' := by
  intro eid
  simpa [hidx, hedges] using h eid

theorem applyChecked_preserves_edgeFirst (s : RecState) (now : Timestamp) (op : WriteOp)
    (hfirst : EdgeFirstRepresent s.index s.edges) :
    EdgeFirstRepresent (applyChecked s (nextEventRec s now) op).index
      (applyChecked s (nextEventRec s now) op).edges := by
  let ev := nextEventRec s now
  cases op with
  | addKind k =>
    refine edgeFirstRepresent_congr s.index _ s.edges _ ?_ ?_ hfirst
    · simp [applyChecked, sealChanges_edgeFirst, noteVocab_edgeFirst, noteEvent_edgeFirst]
    · simp [applyChecked]
  | retireKind k =>
    refine edgeFirstRepresent_congr s.index _ s.edges _ ?_ ?_ hfirst
    · simp [applyChecked, sealChanges_edgeFirst, noteVocab_edgeFirst, noteEvent_edgeFirst]
    · simp [applyChecked]
  | recordNode nid k val =>
    refine edgeFirstRepresent_congr s.index _ s.edges _ ?_ ?_ hfirst
    · simp [applyChecked, sealChanges_edgeFirst, noteNode_edgeFirst, noteEvent_edgeFirst]
    · simp [applyChecked]
  | recordEdge eid src dst k =>
    let row : EdgeRow :=
      { eventId := ev.eventId, edgeId := eid, srcNodeId := src, dstNodeId := dst, kind := k }
    have h1 : (noteEvent s.index ev).edgeFirst = s.index.edgeFirst := noteEvent_edgeFirst s.index ev
    have hfirst' : EdgeFirstRepresent (noteEvent s.index ev) s.edges :=
      edgeFirstRepresent_congr s.index (noteEvent s.index ev) s.edges s.edges h1 rfl hfirst
    have hnote := noteEdge_preserves_edgeFirst (noteEvent s.index ev) s.edges row hfirst'
    have hedges : (applyChecked s ev (.recordEdge eid src dst k)).edges = s.edges ++ [row] := by
      simp [applyChecked, row]
    have hidx :
        (applyChecked s ev (.recordEdge eid src dst k)).index.edgeFirst =
          (noteEdge (noteEvent s.index ev) (s.edges ++ [row]) s.edges.length).edgeFirst := by
      simp [applyChecked, sealChanges_edgeFirst, row]
    exact edgeFirstRepresent_congr _ _ _ _ hidx hedges hnote
  | acquireClaim nid holder exp cid =>
    refine edgeFirstRepresent_congr s.index _ s.edges _ ?_ ?_ hfirst
    · simp [applyChecked, sealChanges_edgeFirst, noteClaim_edgeFirst, noteEvent_edgeFirst]
    · simp [applyChecked]
  | retireClaim cid =>
    have hQev :
        claimLeaseQ { s with events := s.events ++ [ev], index := noteEvent s.index ev } cid =
          claimLeaseQ s cid :=
      claimLeaseQ_noteEvent s ev cid
    cases hQ : claimLeaseQ s cid with
    | none =>
      have happ : applyChecked s ev (.retireClaim cid) =
          { s with events := s.events ++ [ev], index := noteEvent s.index ev } := by
        unfold applyChecked
        simp [hQev, hQ]
      rw [happ]
      exact edgeFirstRepresent_congr s.index (noteEvent s.index ev) s.edges s.edges
        (noteEvent_edgeFirst s.index ev) rfl hfirst
    | some old =>
      have happ :
          (applyChecked s ev (.retireClaim cid)).index.edgeFirst = s.index.edgeFirst ∧
            (applyChecked s ev (.retireClaim cid)).edges = s.edges := by
        unfold applyChecked
        simp [hQev, hQ, sealChanges_edgeFirst, noteClaim_edgeFirst, noteEvent_edgeFirst]
      exact edgeFirstRepresent_congr s.index _ s.edges _ happ.1 happ.2 hfirst
  | transferClaim oldCid newHolder newExp newCid =>
    have hQev :
        claimLeaseQ { s with events := s.events ++ [ev], index := noteEvent s.index ev } oldCid =
          claimLeaseQ s oldCid :=
      claimLeaseQ_noteEvent s ev oldCid
    cases hQ : claimLeaseQ s oldCid with
    | none =>
      have happ : applyChecked s ev (.transferClaim oldCid newHolder newExp newCid) =
          { s with events := s.events ++ [ev], index := noteEvent s.index ev } := by
        unfold applyChecked
        simp [hQev, hQ]
      rw [happ]
      exact edgeFirstRepresent_congr s.index (noteEvent s.index ev) s.edges s.edges
        (noteEvent_edgeFirst s.index ev) rfl hfirst
    | some old =>
      have happ :
          (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).index.edgeFirst =
              s.index.edgeFirst ∧
            (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).edges = s.edges := by
        unfold applyChecked
        simp [hQev, hQ, sealChanges_edgeFirst, noteClaim_edgeFirst, noteEvent_edgeFirst]
      exact edgeFirstRepresent_congr s.index _ s.edges _ happ.1 happ.2 hfirst

theorem indexedTrace_edgeFirst (t0 : Timestamp) (ops : List (Timestamp × WriteOp))
    (s : RecState) (h : IndexedTrace t0 ops s) :
    EdgeFirstRepresent s.index s.edges := by
  induction h with
  | genesis =>
    exact genesis_edgeFirst_represent t0
  | step ops s now op eid g' hs hstep ih =>
    exact applyChecked_preserves_edgeFirst s now op ih

theorem checkAgrees_ok_iff (c : Except CheckErr EventRow)
    (st : Except StoreError (EventId × GraphState)) (h : CheckAgrees c st) :
    c.isOk = st.isOk := by
  cases c with
  | error e =>
    cases st with
    | error e' =>
      rfl
    | ok pair =>
      simp [CheckAgrees] at h
  | ok ev =>
    cases st with
    | error e' =>
      simp [CheckAgrees] at h
    | ok pair =>
      rfl

inductive CheckTrace (t0 : Timestamp) : List (Timestamp × WriteOp) → RecState → Prop where
  | genesis : CheckTrace t0 [] (genesisIndexed t0)
  | step (ops : List (Timestamp × WriteOp)) (s : RecState) (now : Timestamp) (op : WriteOp)
      (hs : CheckTrace t0 ops s)
      (hcheck : (checkOp s now op).isOk = true) :
      CheckTrace t0 (ops ++ [(now, op)]) (applyChecked s (nextEventRec s now) op)

theorem checkTrace_edgeFirst (t0 : Timestamp) (ops : List (Timestamp × WriteOp))
    (s : RecState) (h : CheckTrace t0 ops s) :
    EdgeFirstRepresent s.index s.edges := by
  induction h with
  | genesis =>
    exact genesis_edgeFirst_represent t0
  | step ops s now op hs hcheck ih =>
    exact applyChecked_preserves_edgeFirst s now op ih

theorem checkOp_agrees (s : RecState) (now : Timestamp) (op : WriteOp)
    (hreach : Reachable (toCore s)) (hrep : IndexRepresents s)
    (hfirst : EdgeFirstRepresent s.index s.edges) :
    CheckAgrees (checkOp s now op) (step (toCore s) now op) := by
  cases op with
  | addKind k =>
    exact checkOp_addKind_agrees s now k hrep
  | retireKind k =>
    exact checkOp_retireKind_agrees s now k hrep
  | recordNode nid k val =>
    exact checkOp_recordNode_agrees s now nid k val hrep
  | recordEdge eid src dst k =>
    exact checkOp_recordEdge_agrees s now eid src dst k hreach hrep hfirst
  | acquireClaim nid holder exp cid =>
    exact checkOp_acquireClaim_agrees s now nid holder exp cid hrep
  | retireClaim cid =>
    exact checkOp_retireClaim_agrees s now cid hrep
  | transferClaim oldCid newHolder newExp newCid =>
    exact checkOp_transferClaim_agrees s now oldCid newHolder newExp newCid hrep

theorem checkTrace_to_indexed (t0 : Timestamp) (ops : List (Timestamp × WriteOp))
    (s : RecState) (h : CheckTrace t0 ops s) :
    IndexedTrace t0 ops s := by
  induction h with
  | genesis =>
    exact IndexedTrace.genesis
  | step ops s now op hs hcheck ih =>
    have hrep := indexedTrace_represents t0 ops s ih
    have hfirst := indexedTrace_edgeFirst t0 ops s ih
    have hag := checkOp_agrees s now op hrep.2 hrep.1 hfirst
    cases hstep : step (toCore s) now op with
    | error err =>
      have hokStep : (step (toCore s) now op).isOk = true := by
        have := checkAgrees_ok_iff _ _ hag
        simpa [hcheck] using this.symm
      rw [hstep] at hokStep
      cases hokStep
    | ok pair =>
      exact IndexedTrace.step ops s now op pair.1 pair.2 ih hstep

theorem indexed_to_checkTrace (t0 : Timestamp) (ops : List (Timestamp × WriteOp))
    (s : RecState) (h : IndexedTrace t0 ops s) :
    CheckTrace t0 ops s := by
  induction h with
  | genesis =>
    exact CheckTrace.genesis
  | step ops s now op eid g' hs hstep ih =>
    have hrep := indexedTrace_represents t0 ops s hs
    have hfirst := indexedTrace_edgeFirst t0 ops s hs
    have hag := checkOp_agrees s now op hrep.2 hrep.1 hfirst
    cases hcheck : checkOp s now op with
    | error err =>
      have hokCheck : (checkOp s now op).isOk = true := by
        have := checkAgrees_ok_iff _ _ hag
        have hstepOk : (step (toCore s) now op).isOk = true := by
          rw [hstep]
          rfl
        simpa [hstepOk] using this
      rw [hcheck] at hokCheck
      cases hokCheck
    | ok ev =>
      have hok : (checkOp s now op).isOk = true := by
        rw [hcheck]
        rfl
      exact CheckTrace.step ops s now op ih hok

theorem checkTrace_queries (t0 : Timestamp) (ops : List (Timestamp × WriteOp))
    (s : RecState) (h : CheckTrace t0 ops s) :
    (∀ nid now, nodeHasActiveClaimQ s nid now = (toCore s).nodeHasActiveClaim nid now) ∧
      activeNodesQ s = (toCore s).activeNodes ∧
        activeEdgesQ s = (toCore s).activeEdges ∧
          (∀ nid, edgesFromQ s nid = (toCore s).edgesFrom nid) ∧
            (∀ nid, edgesToQ s nid = (toCore s).edgesTo nid) :=
  indexedTrace_queries t0 ops s (checkTrace_to_indexed t0 ops s h)

theorem nodeActiveQ_eq_core (s : RecState) (hrep : IndexRepresents s) (nid : NodeId) :
    nodeActiveQ s nid = (toCore s).nodeActive nid := by
  simp [nodeActiveQ, GraphState.nodeActive, nodeExistsQ_eq_core s hrep nid,
    nodeRetiredQ_eq_core s hrep nid]

theorem represented_lookup_eq_rebuild (s : RecState) (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s) :
    (∀ k, kindExistsQ s k = kindExistsQ (rebuiltState s) k) ∧
      (∀ nid, nodeExistsQ s nid = nodeExistsQ (rebuiltState s) nid) ∧
        (∀ eid, edgeExistsQ s eid = edgeExistsQ (rebuiltState s) eid) ∧
          (∀ cid, claimLeaseQ s cid = claimLeaseQ (rebuiltState s) cid) ∧
            activeNodesQ s = activeNodesQ (rebuiltState s) ∧
              activeEdgesQ s = activeEdgesQ (rebuiltState s) ∧
                (∀ nid, edgesFromQ s nid = edgesFromQ (rebuiltState s) nid) ∧
                  (∀ nid, edgesToQ s nid = edgesToQ (rebuiltState s) nid) ∧
                    (∀ nid now, nodeHasActiveClaimQ s nid now =
                      nodeHasActiveClaimQ (rebuiltState s) nid now) := by
  have hreb := rebuild_index_represents s hreach
  have hreach' : Reachable (toCore (rebuiltState s)) := by
    simpa [rebuiltState_toCore] using hreach
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [kindExistsQ_eq_core s hrep k, kindExistsQ_eq_core (rebuiltState s) hreb k,
      rebuiltState_toCore]
  · intro nid
    rw [nodeExistsQ_eq_core s hrep nid, nodeExistsQ_eq_core (rebuiltState s) hreb nid,
      rebuiltState_toCore]
  · intro eid
    rw [edgeExistsQ_eq_core s hrep eid, edgeExistsQ_eq_core (rebuiltState s) hreb eid,
      rebuiltState_toCore]
  · intro cid
    rw [claimLeaseQ_eq_core s hrep cid, claimLeaseQ_eq_core (rebuiltState s) hreb cid,
      rebuiltState_toCore]
  · rw [activeNodesQ_eq_core s hreach hrep, activeNodesQ_eq_core (rebuiltState s) hreach' hreb,
      rebuiltState_toCore]
  · rw [activeEdgesQ_eq_core s hreach hrep, activeEdgesQ_eq_core (rebuiltState s) hreach' hreb,
      rebuiltState_toCore]
  · intro nid
    rw [edgesFromQ_eq_core s hreach hrep nid, edgesFromQ_eq_core (rebuiltState s) hreach' hreb nid,
      rebuiltState_toCore]
  · intro nid
    rw [edgesToQ_eq_core s hreach hrep nid, edgesToQ_eq_core (rebuiltState s) hreach' hreb nid,
      rebuiltState_toCore]
  · intro nid now
    rw [nodeHasActiveClaimQ_eq_core s nid now hrep,
      nodeHasActiveClaimQ_eq_core (rebuiltState s) nid now hreb, rebuiltState_toCore]

def runChecked : RecState → List (Timestamp × WriteOp) → RecState
  | s, [] => s
  | s, (now, op) :: rest => runChecked (applyChecked s (nextEventRec s now) op) rest

theorem runCoreOps_concat (g : GraphState) (pre tail : List (Timestamp × WriteOp)) :
    runCoreOps g (pre ++ tail) =
      match runCoreOps g pre with
      | none => none
      | some g1 => runCoreOps g1 tail := by
  induction pre generalizing g with
  | nil =>
    simp [runCoreOps]
  | cons p rest ih =>
    cases p with
    | mk now op =>
      simp [runCoreOps]
      cases hst : step g now op with
      | error err =>
        simp [runCoreOps]
      | ok pair =>
        simp [runCoreOps]
        exact ih pair.2

theorem snapshot_tail_toCore (t0 : Timestamp) (pre tail : List (Timestamp × WriteOp))
    (s s' : RecState)
    (hpre : IndexedTrace t0 pre s)
    (htail : IndexedFrom (rebuiltState s) tail s') :
    runCoreOps (GraphState.init t0) (pre ++ tail) = some (toCore s') := by
  have hcorePre := indexedTrace_toCore t0 pre s hpre
  rw [runCoreOps_concat, hcorePre]
  have htailCore : ∀ ops s0, IndexedFrom (rebuiltState s) ops s0 →
      runCoreOps (toCore (rebuiltState s)) ops = some (toCore s0) := by
    intro ops s0 hfrom
    induction hfrom with
    | start =>
      simp [runCoreOps]
    | step ops s0 now op eid g' hs hstep ih =>
      have hrep := rebuilt_from_represents s (indexedTrace_represents t0 pre s hpre).2 ops s0 hs
      have hpres := applyChecked_preserves s0 now op eid g' hrep.2 hrep.1 hstep
      rw [runCoreOps_append, ih]
      simp [hstep, hpres.2]
  have := htailCore tail s' htail
  simpa [rebuiltState_toCore] using this

theorem snapshot_tail_queries (t0 : Timestamp) (pre tail : List (Timestamp × WriteOp))
    (s s' : RecState)
    (hpre : IndexedTrace t0 pre s)
    (htail : IndexedFrom (rebuiltState s) tail s') :
    (∀ nid now, nodeHasActiveClaimQ s' nid now = (toCore s').nodeHasActiveClaim nid now) ∧
      activeNodesQ s' = (toCore s').activeNodes ∧
        activeEdgesQ s' = (toCore s').activeEdges ∧
          (∀ nid, edgesFromQ s' nid = (toCore s').edgesFrom nid) ∧
            (∀ nid, edgesToQ s' nid = (toCore s').edgesTo nid) := by
  have hrep := rebuilt_from_represents s (indexedTrace_represents t0 pre s hpre).2 tail s' htail
  refine ⟨?_, activeNodesQ_eq_core s' hrep.2 hrep.1, activeEdgesQ_eq_core s' hrep.2 hrep.1, ?_, ?_⟩
  · intro nid now
    exact nodeHasActiveClaimQ_eq_core s' nid now hrep.1
  · intro nid
    exact edgesFromQ_eq_core s' hrep.2 hrep.1 nid
  · intro nid
    exact edgesToQ_eq_core s' hrep.2 hrep.1 nid

inductive CheckFrom (s0 : RecState) : List (Timestamp × WriteOp) → RecState → Prop where
  | start : CheckFrom s0 [] s0
  | step (ops : List (Timestamp × WriteOp)) (s : RecState) (now : Timestamp) (op : WriteOp)
      (hs : CheckFrom s0 ops s)
      (hcheck : (checkOp s now op).isOk = true) :
      CheckFrom s0 (ops ++ [(now, op)]) (applyChecked s (nextEventRec s now) op)

theorem checkFrom_edgeFirst (s0 : RecState) (ops : List (Timestamp × WriteOp)) (s : RecState)
    (hfirst0 : EdgeFirstRepresent s0.index s0.edges)
    (h : CheckFrom s0 ops s) :
    EdgeFirstRepresent s.index s.edges := by
  induction h with
  | start =>
    exact hfirst0
  | step ops s now op hs hcheck ih =>
    exact applyChecked_preserves_edgeFirst s now op ih

theorem checkFrom_to_indexedFrom (s0 : RecState) (ops : List (Timestamp × WriteOp))
    (s : RecState)
    (hrep0 : IndexRepresents s0) (hreach0 : Reachable (toCore s0))
    (hfirst0 : EdgeFirstRepresent s0.index s0.edges)
    (h : CheckFrom s0 ops s) :
    IndexedFrom s0 ops s := by
  induction h with
  | start =>
    exact IndexedFrom.start
  | step ops s now op hs hcheck ih =>
    have hrep := indexedFrom_represents s0 ops s hrep0 hreach0 ih
    have hfirst := checkFrom_edgeFirst s0 ops s hfirst0 hs
    have hag := checkOp_agrees s now op hrep.2 hrep.1 hfirst
    cases hstep : step (toCore s) now op with
    | error err =>
      have hokStep : (step (toCore s) now op).isOk = true := by
        have := checkAgrees_ok_iff _ _ hag
        simpa [hcheck] using this.symm
      rw [hstep] at hokStep
      cases hokStep
    | ok pair =>
      exact IndexedFrom.step ops s now op pair.1 pair.2 ih hstep

theorem indexedFrom_edgeFirst (s0 : RecState) (ops : List (Timestamp × WriteOp))
    (s : RecState)
    (hfirst0 : EdgeFirstRepresent s0.index s0.edges)
    (h : IndexedFrom s0 ops s) :
    EdgeFirstRepresent s.index s.edges := by
  induction h with
  | start =>
    exact hfirst0
  | step ops s now op eid g' hs hstep ih =>
    exact applyChecked_preserves_edgeFirst s now op ih

theorem indexedFrom_to_checkFrom (s0 : RecState) (ops : List (Timestamp × WriteOp))
    (s : RecState)
    (hrep0 : IndexRepresents s0) (hreach0 : Reachable (toCore s0))
    (hfirst0 : EdgeFirstRepresent s0.index s0.edges)
    (h : IndexedFrom s0 ops s) :
    CheckFrom s0 ops s := by
  induction h with
  | start =>
    exact CheckFrom.start
  | step ops s now op eid g' hs hstep ih =>
    have hrep := indexedFrom_represents s0 ops s hrep0 hreach0 hs
    have hfirst := indexedFrom_edgeFirst s0 ops s hfirst0 hs
    have hag := checkOp_agrees s now op hrep.2 hrep.1 hfirst
    cases hcheck : checkOp s now op with
    | error err =>
      have hokCheck : (checkOp s now op).isOk = true := by
        have := checkAgrees_ok_iff _ _ hag
        have hstepOk : (step (toCore s) now op).isOk = true := by
          rw [hstep]
          rfl
        simpa [hstepOk] using this
      rw [hcheck] at hokCheck
      cases hokCheck
    | ok ev =>
      have hok : (checkOp s now op).isOk = true := by
        rw [hcheck]
        rfl
      exact CheckFrom.step ops s now op ih hok

theorem checkTrace_snapshot_tail_queries (t0 : Timestamp)
    (pre tail : List (Timestamp × WriteOp)) (s s' : RecState)
    (hpre : CheckTrace t0 pre s)
    (htail : CheckFrom (rebuiltState s) tail s') :
    (∀ nid now, nodeHasActiveClaimQ s' nid now = (toCore s').nodeHasActiveClaim nid now) ∧
      activeNodesQ s' = (toCore s').activeNodes ∧
        activeEdgesQ s' = (toCore s').activeEdges ∧
          (∀ nid, edgesFromQ s' nid = (toCore s').edgesFrom nid) ∧
            (∀ nid, edgesToQ s' nid = (toCore s').edgesTo nid) := by
  have hpreI := checkTrace_to_indexed t0 pre s hpre
  have hreach := (indexedTrace_represents t0 pre s hpreI).2
  have hreb := rebuild_index_represents s hreach
  have hfirst : EdgeFirstRepresent (rebuiltState s).index (rebuiltState s).edges :=
    rebuild_edgeFirst_represent s
  have htailI :=
    checkFrom_to_indexedFrom (rebuiltState s) tail s' hreb
      (by simpa [rebuiltState_toCore] using hreach) hfirst htail
  exact snapshot_tail_queries t0 pre tail s s' hpreI htailI

theorem activeNodeQ_eq_core (s : RecState) (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s) (nid : NodeId) :
    activeNodeQ s nid = (toCore s).nodeById nid := by
  have hlist : (mapLookup s.index.activeNodesById nid).getD [] = nodeByIdRows s.nodes nid :=
    hrep.2.2.2.2.2.2.2 nid
  have hrows : activeNodeQ s nid =
      ((nodeByIdRows s.nodes nid).reverse.filterMap fun i => listGet? s.nodes i) := by
    simp [activeNodeQ, hlist]
  have hcore : (toCore s).nodeById nid =
      (toCore s).activeNodes.filter fun r => r.nodeId == nid := rfl
  have hactive := activeNodeList_eq_core s hreach
  rw [hrows, hcore, ← hactive]
  simp [activeNodeList, nodeByIdRows, List.filter_reverse]
  induction activeNodeRows s.nodes with
  | nil =>
    simp
  | cons off rest ih =>
    cases hg : listGet? s.nodes off with
    | none =>
      simp [hg, ih]
    | some row =>
      by_cases hid : row.nodeId = nid
      · simp [hg, hid, ih]
      · simp [hg, hid, ih]

theorem filterMap_add_vocab (rows : List VocabRow) (retired : Kind → Bool) :
    (rows.filterMap fun v =>
        if v.action == .add && !retired v.kind then some v.kind else none) =
      (rows.filter fun v => v.action == .add && !retired v.kind).map (·.kind) := by
  induction rows with
  | nil =>
    rfl
  | cons v rest ih =>
    rw [List.filterMap_cons, List.filter_cons]
    by_cases ha : v.action = VocabAction.add
    · by_cases hr : retired v.kind = true
      · have hcond : (v.action == .add && !retired v.kind) = false := by
          simp [ha, hr]
        have hif :
            (if v.action == .add && !retired v.kind then some v.kind else none) = none := by
          simp [hcond]
        rw [hif, hcond]
        simpa using ih
      · have hr' : retired v.kind = false := by
          cases h : retired v.kind with
          | true => exact (hr h).elim
          | false => rfl
        have hcond : (v.action == .add && !retired v.kind) = true := by
          simp [ha, hr']
        have hif :
            (if v.action == .add && !retired v.kind then some v.kind else none) = some v.kind := by
          simp [hcond]
        rw [hif, hcond]
        simpa using ih
    · have hcond : (v.action == .add && !retired v.kind) = false := by
        simp [ha]
      have hif :
          (if v.action == .add && !retired v.kind then some v.kind else none) = none := by
        simp [hcond]
      rw [hif, hcond]
      simpa using ih

theorem activeVocabularyQ_eq_core (s : RecState) (hrep : IndexRepresents s) :
    activeVocabularyQ s = (toCore s).activeVocabulary := by
  have hret : kindRetiredQ s = (toCore s).kindRetired := by
    funext k
    exact kindRetiredQ_eq_core s hrep k
  have hmap := filterMap_add_vocab (vocabWire s.vocab) (toCore s).kindRetired
  have hQ : activeVocabularyQ s =
      ((vocabWire s.vocab).filter fun v =>
          v.action == .add && !(toCore s).kindRetired v.kind).map (·.kind) := by
    simpa [activeVocabularyQ, hret] using hmap
  simpa [GraphState.activeVocabulary, toCore] using hQ

theorem activeEdgeQ_eq_core (s : RecState) (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s) (eid : EdgeId) :
    activeEdgeQ s eid = (toCore s).edgeById eid := by
  have hslots := hrep.2.1.2
  have hlook := hslots.lookup eid
  cases hoff : s.index.activeEdges.offset eid with
  | none =>
    have hfind :
        findKeyOffset (edgeSlotKey s.edges) (activeEdgeRows s.nodes s.edges) eid = none := by
      simpa [hlook] using hoff
    have hQ : activeEdgeQ s eid = none := by
      simp [activeEdgeQ, hoff]
    rw [hQ]
    refine Eq.symm ((edgeById_eq_none_iff (toCore s) eid).mpr ?_)
    intro r hr hid
    have hrList : r ∈ activeEdgeList s.nodes s.edges := by
      have heq := activeEdgeList_eq_core s hreach
      simpa [heq] using hr
    have ⟨off, hget, hact⟩ := (activeEdgeList_mem s.nodes s.edges r).mp hrList
    have hlt : off < s.edges.length := (List.getElem?_eq_some_iff.mp hget).1
    have hmem : off ∈ activeEdgeRows s.nodes s.edges :=
      (activeEdgeRows_mem s.nodes s.edges off).mpr ⟨hlt, hact⟩
    have hkey : edgeSlotKey s.edges off = some eid := by
      simp [edgeSlotKey, hget, hid]
    exact (findKeyOffset_none_imp_absent (edgeSlotKey s.edges)
      (activeEdgeRows s.nodes s.edges) eid hfind off hmem) hkey
  | some i =>
    have hfind :
        findKeyOffset (edgeSlotKey s.edges) (activeEdgeRows s.nodes s.edges) eid = some i := by
      simpa [hlook] using hoff
    have ⟨hmem, hkey⟩ :=
      findKeyOffset_mem (edgeSlotKey s.edges) (activeEdgeRows s.nodes s.edges) eid i hfind
    have ⟨row, hget⟩ := activeEdgeRows_get s.nodes s.edges i hmem
    have hid : row.edgeId = eid := by
      simp [edgeSlotKey, hget] at hkey
      exact hkey
    have hQ : activeEdgeQ s eid = some row := by
      simp [activeEdgeQ, hoff, hget]
    have hact := ((activeEdgeRows_mem s.nodes s.edges i).mp hmem).2
    have hinList : row ∈ activeEdgeList s.nodes s.edges :=
      (activeEdgeList_mem s.nodes s.edges row).mpr ⟨i, hget, hact⟩
    have hinCore : row ∈ (toCore s).activeEdges :=
      (activeEdgeList_mem_core s row).mp hinList
    have hcore : (toCore s).edgeById eid = some row :=
      (edgeById_exact (toCore s) eid row).mpr ⟨hinCore, hid⟩
    simp [hQ, hcore]

theorem range_filterMap_get_claims (claims : List ClaimRow) :
    (List.range claims.length).filterMap (fun i => listGet? claims i) = claims := by
  induction claims with
  | nil =>
    simp
  | cons x xs ih =>
    have hlen : (x :: xs).length = xs.length + 1 := rfl
    rw [hlen, List.range_succ_eq_map]
    simp [listGet?, List.filterMap_cons]
    have hmap : List.filterMap ((fun i => (x :: xs)[i]?) ∘ Nat.succ) (List.range xs.length) =
        List.filterMap (fun i => xs[i]?) (List.range xs.length) := by
      have : ((fun i => (x :: xs)[i]?) ∘ Nat.succ) = fun i => xs[i]? := by
        funext i
        simp [Function.comp, List.getElem?_cons_succ]
      simp [this]
    have ih' : List.filterMap (fun i => xs[i]?) (List.range xs.length) = xs := by
      simpa [listGet?] using ih
    simpa [hmap] using ih'

def liveLeasePred (claims : List ClaimRow) (nr : NodeId → Bool) (c : ClaimRow) : Bool :=
  c.kind == kLease && !claimRetiredIn claims c.claimId && !nr c.nodeId

theorem leaseRowLive_eq_pred (claims : List ClaimRow) (nr : NodeId → Bool)
    (i : Nat) (c : ClaimRow) (hget : listGet? claims i = some c) :
    leaseRowLive claims nr i = liveLeasePred claims nr c := by
  simp [leaseRowLive, liveLeasePred, hget]

theorem filter_range_get_claims (claims : List ClaimRow) (p : ClaimRow → Bool) :
    ((List.range claims.length).filter fun i =>
        match listGet? claims i with
        | some c => p c
        | none => false).filterMap (fun i => listGet? claims i) =
      claims.filter p := by
  induction claims with
  | nil =>
    simp
  | cons x xs ih =>
    have hlen : (x :: xs).length = xs.length + 1 := rfl
    rw [hlen, List.range_succ_eq_map]
    have htailPred :
        ∀ i,
          (match listGet? (x :: xs) (i + 1) with
            | some c => p c
            | none => false) =
            (match listGet? xs i with
              | some c => p c
              | none => false) := by
      intro i
      simp [listGet?]
    have hmapFilter :
        ((List.range xs.length).map Nat.succ).filter
            (fun i =>
              match listGet? (x :: xs) i with
              | some c => p c
              | none => false) =
          ((List.range xs.length).filter fun i =>
              match listGet? xs i with
              | some c => p c
              | none => false).map Nat.succ := by
      rw [List.filter_map]
      refine congrArg (List.map Nat.succ) ?_
      apply List.filter_congr
      intro i _
      simpa [Function.comp] using htailPred i
    have htailGet :
        (((List.range xs.length).filter fun i =>
              match listGet? xs i with
              | some c => p c
              | none => false).map Nat.succ).filterMap
            (fun i => listGet? (x :: xs) i) =
          xs.filter p := by
      have hfun :
          ((fun i => listGet? (x :: xs) i) ∘ Nat.succ) = fun i => listGet? xs i := by
        funext i
        simp [listGet?, Function.comp]
      rw [List.filterMap_map, hfun]
      exact ih
    have hget0 : listGet? (x :: xs) 0 = some x := by
      simp [listGet?]
    by_cases hx : p x = true
    · have h0 :
          (match listGet? (x :: xs) 0 with
            | some c => p c
            | none => false) = true := by
        simp [hget0, hx]
      rw [List.filter_cons, h0]
      simp [List.filterMap_cons, hget0, hx]
      have htail' :
          ((List.range xs.length).map Nat.succ).filter
              (fun i =>
                match listGet? (x :: xs) i with
                | some c => p c
                | none => false) =
            ((List.range xs.length).filter fun i =>
                match listGet? xs i with
                | some c => p c
                | none => false).map Nat.succ :=
        hmapFilter
      rw [htail']
      exact htailGet
    · have hx' : p x = false := by
        cases h : p x with
        | true => exact (hx h).elim
        | false => rfl
      have h0 :
          (match listGet? (x :: xs) 0 with
            | some c => p c
            | none => false) = false := by
        simp [hget0, hx']
      rw [List.filter_cons, h0]
      simp [List.filterMap_cons, hx']
      have htail' :
          ((List.range xs.length).map Nat.succ).filter
              (fun i =>
                match listGet? (x :: xs) i with
                | some c => p c
                | none => false) =
            ((List.range xs.length).filter fun i =>
                match listGet? xs i with
                | some c => p c
                | none => false).map Nat.succ :=
        hmapFilter
      rw [htail']
      exact htailGet

theorem filterMap_get_filter_live (claims : List ClaimRow) (nr : NodeId → Bool) :
    ((List.range claims.length).filter (leaseRowLive claims nr)).filterMap
        (fun i => listGet? claims i) =
      claims.filter (liveLeasePred claims nr) := by
  have hpred :
      (fun i =>
          match listGet? claims i with
          | some c => liveLeasePred claims nr c
          | none => false) =
        leaseRowLive claims nr := by
    funext i
    cases hg : listGet? claims i with
    | none =>
      simp [leaseRowLive, hg]
    | some c =>
      simp [leaseRowLive_eq_pred claims nr i c hg, hg]
  have := filter_range_get_claims claims (liveLeasePred claims nr)
  simpa [hpred] using this

theorem liveLeaseRows_filterMap (claims : List ClaimRow) (nr : NodeId → Bool) :
    (liveLeaseRows claims nr).filterMap (fun i => listGet? claims i) =
      claims.filter (liveLeasePred claims nr) := by
  simpa [liveLeaseRows] using filterMap_get_filter_live claims nr

theorem liveLeasesRevQ_eq_filter (s : RecState) (hrep : IndexRepresents s) :
    liveLeasesRevQ s =
      (s.claims.filter (liveLeasePred s.claims (toCore s).nodeRetired)).reverse := by
  have hslots := hrep.2.2.2.2.1.2.2.2.2.1
  have hlive : s.index.liveLeases.liveRows =
      liveLeaseRows s.claims (toCore s).nodeRetired :=
    hslots.1.liveRows
  have hrev : s.index.liveLeases.liveRev =
      (liveLeaseRows s.claims (toCore s).nodeRetired).reverse := by
    simp [liveRev_eq_reverse_liveRows, hlive]
  simp [liveLeasesRevQ, hrev, List.filterMap_reverse, liveLeaseRows_filterMap]

theorem liveLeasePred_toCore (s : RecState) (c : ClaimRow) :
    liveLeasePred s.claims (toCore s).nodeRetired c =
      (c.kind == kLease && !(toCore s).claimRetired c.claimId &&
        !(toCore s).nodeRetired c.nodeId) := by
  simp [liveLeasePred, claimRetiredIn_toCore]

theorem activeClaimsQ_eq_core (s : RecState) (hrep : IndexRepresents s) (now : Timestamp) :
    activeClaimsQ s now = (toCore s).activeClaims now := by
  have hclock : maxTs (lastRecordedAtRec s) now = maxTs (toCore s).lastRecordedAt now := by
    simp [lastRecordedAt_toCore]
  have hlive := liveLeasesRevQ_eq_filter s hrep
  have hpred :
      s.claims.filter (liveLeasePred s.claims (toCore s).nodeRetired) =
        s.claims.filter fun c =>
          c.kind == kLease && !(toCore s).claimRetired c.claimId &&
            !(toCore s).nodeRetired c.nodeId := by
    apply List.filter_congr
    intro c _
    exact liveLeasePred_toCore s c
  have hleft : activeClaimsQ s now =
      ((s.claims.filter fun c =>
          c.kind == kLease && !(toCore s).claimRetired c.claimId &&
            !(toCore s).nodeRetired c.nodeId).reverse.filter fun c =>
        decide (maxTs (toCore s).lastRecordedAt now < c.expiresAt)) := by
    simp [activeClaimsQ, hlive, hpred, hclock]
  have hright : (toCore s).activeClaims now =
      (s.claims.reverse.filter fun c =>
        c.kind == kLease && !(toCore s).claimRetired c.claimId &&
          !(toCore s).nodeRetired c.nodeId &&
            decide (maxTs (toCore s).lastRecordedAt now < c.expiresAt)) := by
    simp [GraphState.activeClaims, toCore]
  rw [hleft, hright, ← List.filter_reverse, List.filter_filter]
  apply List.filter_congr
  intro c _
  cases h1 : c.kind == kLease <;>
    cases h2 : (toCore s).claimRetired c.claimId <;>
      cases h3 : (toCore s).nodeRetired c.nodeId <;>
        cases h4 : decide (maxTs (toCore s).lastRecordedAt now < c.expiresAt) <;>
          simp [h1, h2, h3, h4]

theorem find?_filter_comm {α : Type} (xs : List α) (p q : α → Bool) :
    (xs.filter p).find? q = (xs.filter q).find? p := by
  induction xs with
  | nil =>
    simp
  | cons x rest ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq, ih]

theorem filterMap_filter_node (claims : List ClaimRow) (xs : List Nat) (nid : NodeId) :
    (xs.filter fun i =>
        match listGet? claims i with
        | some row => row.nodeId == nid
        | none => false).filterMap (fun i => listGet? claims i) =
      (xs.filterMap fun i => listGet? claims i).filter fun c => c.nodeId == nid := by
  induction xs with
  | nil =>
    simp
  | cons i rest ih =>
    cases hg : listGet? claims i with
    | none =>
      simp [hg, ih]
    | some c =>
      by_cases hn : c.nodeId = nid
      · simp [hg, hn, ih]
      · have hbeq : (c.nodeId == nid) = false := beq_false_of_ne hn
        simp [hg, hbeq, ih]

theorem leaseNodeRows_filterMap (claims : List ClaimRow) (nr : NodeId → Bool) (nid : NodeId) :
    (leaseNodeRows claims nr nid).filterMap (fun i => listGet? claims i) =
      (claims.filter (liveLeasePred claims nr)).filter fun c => c.nodeId == nid := by
  have hrows := liveLeaseRows_filterMap claims nr
  have hmap := filterMap_filter_node claims (liveLeaseRows claims nr) nid
  simpa [leaseNodeRows, hrows] using hmap

theorem liveLeaseNodeRevQ_eq (s : RecState) (hrep : IndexRepresents s) (nid : NodeId) :
    ((mapLookup s.index.leasesByNode nid).getD []).reverse.filterMap
        (fun i => listGet? s.claims i) =
      (liveLeasesRevQ s).filter fun c => c.nodeId == nid := by
  have hleases := hrep.2.2.2.2.1.2.2.2.2.2.2 nid
  have hlive := liveLeasesRevQ_eq_filter s hrep
  have hmap := leaseNodeRows_filterMap s.claims (toCore s).nodeRetired nid
  simp [hleases, List.filterMap_reverse, hmap, hlive, List.filter_reverse]

theorem activeLeaseQ_eq_core (s : RecState) (hrep : IndexRepresents s)
    (nid : NodeId) (now : Timestamp) :
    activeLeaseQ s nid now = (toCore s).leaseOn nid now := by
  have hnode := liveLeaseNodeRevQ_eq s hrep nid
  have hclaims := activeClaimsQ_eq_core s hrep now
  have hQ : activeLeaseQ s nid now =
      ((liveLeasesRevQ s).filter fun c => c.nodeId == nid).find?
        fun c => decide (maxTs (lastRecordedAtRec s) now < c.expiresAt) := by
    simp [activeLeaseQ, hnode]
  have hfind :
      ((liveLeasesRevQ s).filter fun c =>
          decide (maxTs (lastRecordedAtRec s) now < c.expiresAt)).find?
        (fun c => c.nodeId == nid) =
      ((liveLeasesRevQ s).filter fun c => c.nodeId == nid).find?
        fun c => decide (maxTs (lastRecordedAtRec s) now < c.expiresAt) :=
    find?_filter_comm (liveLeasesRevQ s)
      (fun c => decide (maxTs (lastRecordedAtRec s) now < c.expiresAt))
      (fun c => c.nodeId == nid)
  have hcore : (toCore s).leaseOn nid now =
      ((toCore s).activeClaims now).find? fun c => c.nodeId == nid :=
    rfl
  have hclaimsQ : activeClaimsQ s now =
      (liveLeasesRevQ s).filter fun c =>
        decide (maxTs (lastRecordedAtRec s) now < c.expiresAt) :=
    rfl
  rw [hQ, hcore, ← hfind, ← hclaimsQ, hclaims]

def nodeCarriesKind (nodes : List NodeRow) (nid : NodeId) (k : Kind) : Bool :=
  nodes.any fun r => r.nodeId == nid && r.kind == k

def CarriedKindsRepresent (idx : GraphIndex) (nodes : List NodeRow) : Prop :=
  ∀ nid k, listContains ((mapLookup idx.carriedKinds nid).getD []) k = nodeCarriesKind nodes nid k

def nodeHistoryOffsets (nodes : List NodeRow) (nid : NodeId) : List Nat :=
  nodes.zipIdx.filterMap fun p => if p.1.nodeId == nid then some p.2 else none

def NodeHistoryRepresent (idx : GraphIndex) (nodes : List NodeRow) : Prop :=
  ∀ nid, (mapLookup idx.nodeHistory nid).getD [] = nodeHistoryOffsets nodes nid

def firstSeenIds (nodes : List NodeRow) : List NodeId :=
  nodes.foldl (fun acc row => if listContains acc row.nodeId then acc else acc ++ [row.nodeId]) []

def NodeIdsOldestRepresent (idx : GraphIndex) (nodes : List NodeRow) : Prop :=
  idx.nodeIdsOldest = firstSeenIds nodes

theorem nodeCarriesKind_append (nodes : List NodeRow) (row : NodeRow) (nid : NodeId) (k : Kind) :
    nodeCarriesKind (nodes ++ [row]) nid k =
      (nodeCarriesKind nodes nid k || (row.nodeId == nid && row.kind == k)) := by
  simp [nodeCarriesKind, List.any_append]

theorem carriedKinds_note_lookup (idx : GraphIndex) (row : NodeRow) (nid : NodeId) :
    mapLookup
        (match mapLookup idx.carriedKinds row.nodeId with
          | none => mapInsert idx.carriedKinds row.nodeId [row.kind]
          | some ks => mapInsert idx.carriedKinds row.nodeId (setInsert ks row.kind))
        nid =
      if row.nodeId == nid then
        some
          (match mapLookup idx.carriedKinds row.nodeId with
            | none => [row.kind]
            | some ks => setInsert ks row.kind)
      else
        mapLookup idx.carriedKinds nid := by
  by_cases hn : row.nodeId = nid
  · subst hn
    cases hl : mapLookup idx.carriedKinds row.nodeId with
    | none =>
      simp [hl, mapLookup_insert_eq]
    | some ks =>
      simp [hl, mapLookup_insert_eq]
  · have hne : nid ≠ row.nodeId := Ne.symm hn
    have hbeq : (row.nodeId == nid) = false := beq_false_of_ne hn
    cases hl : mapLookup idx.carriedKinds row.nodeId with
    | none =>
      simp [hl, hbeq, mapLookup_insert_ne _ _ _ _ hne]
    | some ks =>
      simp [hl, hbeq, mapLookup_insert_ne _ _ _ _ hne]

theorem dropActiveEdge_carriedKinds (idx : GraphIndex) (edges : List EdgeRow) (eid : EdgeId) :
    (dropActiveEdge idx edges eid).carriedKinds = idx.carriedKinds := by
  unfold dropActiveEdge
  cases idx.activeEdges.offset eid with
  | none =>
    rfl
  | some off =>
    cases hg : listGet? edges off with
    | none =>
      simp [hg]
    | some row =>
      simp [hg]

theorem dropEdgesTouching_carriedKinds (idx : GraphIndex) (edges : List EdgeRow) (nid : NodeId) :
    (dropEdgesTouching idx edges nid).carriedKinds = idx.carriedKinds := by
  unfold dropEdgesTouching
  induction touchingEdgeIds idx edges nid generalizing idx with
  | nil =>
    rfl
  | cons eid rest ih =>
    have := ih (dropActiveEdge idx edges eid)
    simpa [dropActiveEdge_carriedKinds] using this

theorem retireNodeIndex_carriedKinds (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).carriedKinds = idx.carriedKinds := by
  simp [retireNodeIndex, dropLeasesForNode, dropEdgesTouching_carriedKinds]

theorem noteNode_carriedKinds (idx : GraphIndex) (nodes : List NodeRow) (edges : List EdgeRow)
    (claims : List ClaimRow) (i : Nat) (row : NodeRow)
    (hget : listGet? nodes i = some row) :
    (noteNode idx nodes edges claims i).carriedKinds =
      match mapLookup idx.carriedKinds row.nodeId with
      | none => mapInsert idx.carriedKinds row.nodeId [row.kind]
      | some ks => mapInsert idx.carriedKinds row.nodeId (setInsert ks row.kind) := by
  unfold noteNode
  simp [hget]
  by_cases hr : row.kind = kRetired
  · simp [hr, retireNodeIndex_carriedKinds]
  · have hr' : (row.kind == kRetired) = false := beq_false_of_ne hr
    by_cases hret : listContains idx.retiredNodes row.nodeId = true
    · simp [hr, hr', hret]
    · have hret' : listContains idx.retiredNodes row.nodeId = false := by
        cases hb : listContains idx.retiredNodes row.nodeId <;> simp_all
      simp [hr, hr', hret', bumpActiveNode, hget]

theorem carriedFold_contains (nodes : List NodeRow) (acc : List (NodeId × List Kind))
    (nid : NodeId) (k : Kind) :
    listContains
        ((mapLookup
            (nodes.foldl
              (fun acc row =>
                match mapLookup acc row.nodeId with
                | none => mapInsert acc row.nodeId [row.kind]
                | some ks => mapInsert acc row.nodeId (setInsert ks row.kind))
              acc)
            nid).getD [])
        k =
      (listContains ((mapLookup acc nid).getD []) k || nodeCarriesKind nodes nid k) := by
  induction nodes generalizing acc with
  | nil =>
    simp [nodeCarriesKind]
  | cons row rest ih =>
    rw [List.foldl_cons, ih]
    have hany : nodeCarriesKind (row :: rest) nid k =
        ((row.nodeId == nid && row.kind == k) || nodeCarriesKind rest nid k) := by
      simp [nodeCarriesKind]
    rw [hany]
    by_cases hn : row.nodeId = nid
    · subst hn
      cases hl : mapLookup acc row.nodeId with
      | none =>
        simp [hl, mapLookup_insert_eq, listContains]
        by_cases hk : row.kind = k
        · simp [hk]
        · have hbeq : (row.kind == k) = false := beq_false_of_ne hk
          have hdec : decide (k = row.kind) = false := by
            simp [Ne.symm hk]
          simp [hbeq, hdec]
      | some ks =>
        simp [hl, mapLookup_insert_eq, setInsert_contains]
        ac_rfl
    · have hne : nid ≠ row.nodeId := Ne.symm hn
      have hbeq : (row.nodeId == nid) = false := beq_false_of_ne hn
      cases hl : mapLookup acc row.nodeId with
      | none =>
        simp [hl, hbeq, mapLookup_insert_ne _ _ _ _ hne]
      | some ks =>
        simp [hl, hbeq, mapLookup_insert_ne _ _ _ _ hne]

theorem rebuild_carriedKinds_represent (s : RecState) :
    CarriedKindsRepresent (rebuildIndex s) s.nodes := by
  intro nid k
  have hmap : (rebuildIndex s).carriedKinds =
      s.nodes.foldl
        (fun acc row =>
          match mapLookup acc row.nodeId with
          | none => mapInsert acc row.nodeId [row.kind]
          | some ks => mapInsert acc row.nodeId (setInsert ks row.kind))
        [] := by
    simp [rebuildIndex]
  rw [hmap, carriedFold_contains]
  simp [mapLookup, listContains]

theorem noteVocab_carriedKinds (idx : GraphIndex) (row : VocabRow) :
    (noteVocab idx row).carriedKinds = idx.carriedKinds := by
  unfold noteVocab
  cases row.action <;> rfl

theorem noteEdge_carriedKinds (idx : GraphIndex) (edges : List EdgeRow) (i : Nat) :
    (noteEdge idx edges i).carriedKinds = idx.carriedKinds := by
  unfold noteEdge
  cases hget : listGet? edges i with
  | none =>
    rfl
  | some row =>
    simp [hget]
    by_cases hr : row.kind = kRetired
    · simp [hr, dropActiveEdge_carriedKinds]
    · simp [hr]
      by_cases hret : listContains idx.retiredEdges row.edgeId = true
      · simp [hret]
      · simp [hret]
        by_cases hact :
            nodeActiveIdx
                  { idx with
                    edgeExists := setInsert idx.edgeExists row.edgeId
                    edgeFirst :=
                      if mapLookup idx.edgeFirst row.edgeId = none then
                        mapInsert idx.edgeFirst row.edgeId i
                      else
                        idx.edgeFirst }
                  row.srcNodeId = true ∧
              nodeActiveIdx
                  { idx with
                    edgeExists := setInsert idx.edgeExists row.edgeId
                    edgeFirst :=
                      if mapLookup idx.edgeFirst row.edgeId = none then
                        mapInsert idx.edgeFirst row.edgeId i
                      else
                        idx.edgeFirst }
                  row.dstNodeId = true
        · simp [hact, bumpActiveEdge, dropActiveEdge_carriedKinds, hget]
        · simp [hact]

theorem noteClaim_carriedKinds (idx : GraphIndex) (claims : List ClaimRow) (i : Nat) :
    (noteClaim idx claims i).carriedKinds = idx.carriedKinds := by
  unfold noteClaim
  cases hget : listGet? claims i with
  | none =>
    rfl
  | some row =>
    simp [hget]
    by_cases hr : row.kind = kRetired
    · simp [hr, dropLiveLease]
    · simp [hr]
      by_cases hl :
          leaseLiveIdx
              { idx with
                claimExists := setInsert idx.claimExists row.claimId
                claimHistory := pushListMap idx.claimHistory row.nodeId i
                claimLease :=
                  if row.kind = kLease then mapInsert idx.claimLease row.claimId i
                  else idx.claimLease }
              row = true
      · simp [hl]
      · simp [hl]

theorem noteEvent_carriedKinds (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).carriedKinds = idx.carriedKinds := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> rfl

theorem sealChanges_carriedKinds (s : RecState) :
    (sealChanges s).carriedKinds = s.index.carriedKinds := by
  unfold sealChanges
  cases s.events.getLast? <;> rfl

theorem noteNode_preserves_carriedKinds (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (row : NodeRow)
    (hrep : CarriedKindsRepresent idx nodes) :
    CarriedKindsRepresent (noteNode idx (nodes ++ [row]) edges claims nodes.length)
      (nodes ++ [row]) := by
  intro nid k
  have hget : listGet? (nodes ++ [row]) nodes.length = some row := listGet?_append_last nodes row
  have hnote := noteNode_carriedKinds idx (nodes ++ [row]) edges claims nodes.length row hget
  rw [hnote, nodeCarriesKind_append]
  have hlook := carriedKinds_note_lookup idx row nid
  rw [hlook]
  by_cases hn : row.nodeId = nid
  · subst hn
    cases hl : mapLookup idx.carriedKinds row.nodeId with
    | none =>
      have hold : listContains ([] : List Kind) k = false := by
        simp [listContains]
      have hcar : nodeCarriesKind nodes row.nodeId k = false := by
        have := hrep row.nodeId k
        simpa [hl, hold] using this.symm
      simp [hl, hcar, listContains, setInsert_contains]
      by_cases hk : row.kind = k
      · simp [hk]
      · have hbeq : (row.kind == k) = false := beq_false_of_ne hk
        simp [hbeq, Ne.symm hk]
    | some ks =>
      have hold := hrep row.nodeId k
      simp [hl] at hold
      simp [hl, hold, setInsert_contains]
  · have hbeq : (row.nodeId == nid) = false := beq_false_of_ne hn
    simp [hbeq, hrep nid k]

theorem carriedKinds_congr (idx idx' : GraphIndex) (nodes nodes' : List NodeRow)
    (hidx : idx'.carriedKinds = idx.carriedKinds) (hnodes : nodes' = nodes)
    (hrep : CarriedKindsRepresent idx nodes) :
    CarriedKindsRepresent idx' nodes' := by
  intro nid k
  simpa [hidx, hnodes] using hrep nid k

theorem applyChecked_preserves_carriedKinds (s : RecState) (now : Timestamp) (op : WriteOp)
    (hrep : CarriedKindsRepresent s.index s.nodes) :
    CarriedKindsRepresent (applyChecked s (nextEventRec s now) op).index
      (applyChecked s (nextEventRec s now) op).nodes := by
  let ev := nextEventRec s now
  have hnote : CarriedKindsRepresent (noteEvent s.index ev) s.nodes :=
    carriedKinds_congr s.index (noteEvent s.index ev) s.nodes s.nodes
      (noteEvent_carriedKinds s.index ev) rfl hrep
  cases op with
  | addKind k =>
    have happ :
        (applyChecked s ev (.addKind k)).index.carriedKinds = s.index.carriedKinds ∧
          (applyChecked s ev (.addKind k)).nodes = s.nodes := by
      unfold applyChecked
      simp [noteEvent_carriedKinds, noteVocab_carriedKinds, sealChanges_carriedKinds]
    exact carriedKinds_congr s.index _ s.nodes _ happ.1 happ.2 hrep
  | retireKind k =>
    have happ :
        (applyChecked s ev (.retireKind k)).index.carriedKinds = s.index.carriedKinds ∧
          (applyChecked s ev (.retireKind k)).nodes = s.nodes := by
      unfold applyChecked
      simp [noteEvent_carriedKinds, noteVocab_carriedKinds, sealChanges_carriedKinds]
    exact carriedKinds_congr s.index _ s.nodes _ happ.1 happ.2 hrep
  | recordNode nid k val =>
    let row : NodeRow := { eventId := ev.eventId, nodeId := nid, kind := k, value := val }
    have hnodes : (s.nodes ++ [row]).length - 1 = s.nodes.length := by
      simp
    have hpres :=
      noteNode_preserves_carriedKinds (noteEvent s.index ev) s.nodes s.edges s.claims row hnote
    have happ :
        (applyChecked s ev (.recordNode nid k val)).index.carriedKinds =
            (noteNode (noteEvent s.index ev) (s.nodes ++ [row]) s.edges s.claims s.nodes.length).carriedKinds ∧
          (applyChecked s ev (.recordNode nid k val)).nodes = s.nodes ++ [row] := by
      unfold applyChecked
      simp [row, hnodes, sealChanges_carriedKinds]
    exact carriedKinds_congr _ _ _ _ happ.1 happ.2 hpres
  | recordEdge eid src dst k =>
    have happ :
        (applyChecked s ev (.recordEdge eid src dst k)).index.carriedKinds = s.index.carriedKinds ∧
          (applyChecked s ev (.recordEdge eid src dst k)).nodes = s.nodes := by
      unfold applyChecked
      simp [noteEvent_carriedKinds, noteEdge_carriedKinds, sealChanges_carriedKinds]
    exact carriedKinds_congr s.index _ s.nodes _ happ.1 happ.2 hrep
  | acquireClaim nid holder exp cid =>
    have happ :
        (applyChecked s ev (.acquireClaim nid holder exp cid)).index.carriedKinds =
            s.index.carriedKinds ∧
          (applyChecked s ev (.acquireClaim nid holder exp cid)).nodes = s.nodes := by
      unfold applyChecked
      simp [noteEvent_carriedKinds, noteClaim_carriedKinds, sealChanges_carriedKinds]
    exact carriedKinds_congr s.index _ s.nodes _ happ.1 happ.2 hrep
  | retireClaim cid =>
    cases hQ : claimLeaseQ { s with events := s.events ++ [ev], index := noteEvent s.index ev } cid with
    | none =>
      have happ :
          (applyChecked s ev (.retireClaim cid)).index.carriedKinds = s.index.carriedKinds ∧
            (applyChecked s ev (.retireClaim cid)).nodes = s.nodes := by
        unfold applyChecked
        simp [hQ, noteEvent_carriedKinds]
      exact carriedKinds_congr s.index _ s.nodes _ happ.1 happ.2 hrep
    | some old =>
      have happ :
          (applyChecked s ev (.retireClaim cid)).index.carriedKinds = s.index.carriedKinds ∧
            (applyChecked s ev (.retireClaim cid)).nodes = s.nodes := by
        unfold applyChecked
        simp [hQ, noteEvent_carriedKinds, noteClaim_carriedKinds, sealChanges_carriedKinds]
      exact carriedKinds_congr s.index _ s.nodes _ happ.1 happ.2 hrep
  | transferClaim oldCid newHolder newExp newCid =>
    cases hQ : claimLeaseQ { s with events := s.events ++ [ev], index := noteEvent s.index ev } oldCid with
    | none =>
      have happ :
          (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).index.carriedKinds =
              s.index.carriedKinds ∧
            (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).nodes = s.nodes := by
        unfold applyChecked
        simp [hQ, noteEvent_carriedKinds]
      exact carriedKinds_congr s.index _ s.nodes _ happ.1 happ.2 hrep
    | some old =>
      have happ :
          (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).index.carriedKinds =
              s.index.carriedKinds ∧
            (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).nodes = s.nodes := by
        unfold applyChecked
        simp [hQ, noteEvent_carriedKinds, noteClaim_carriedKinds, sealChanges_carriedKinds]
      exact carriedKinds_congr s.index _ s.nodes _ happ.1 happ.2 hrep

theorem genesis_carriedKinds_represent (t0 : Timestamp) :
    CarriedKindsRepresent (genesisIndexed t0).index (genesisIndexed t0).nodes := by
  simpa [genesisIndexed] using rebuild_carriedKinds_represent (genesisRec t0)

theorem indexedTrace_carriedKinds (t0 : Timestamp) (ops : List (Timestamp × WriteOp))
    (s : RecState) (h : IndexedTrace t0 ops s) :
    CarriedKindsRepresent s.index s.nodes := by
  induction h with
  | genesis =>
    exact genesis_carriedKinds_represent t0
  | step ops s now op eid g' hs hstep ih =>
    exact applyChecked_preserves_carriedKinds s now op ih

theorem carriesQ_eq_core (s : RecState) (hrep : IndexRepresents s)
    (hcar : CarriedKindsRepresent s.index s.nodes) (nid : NodeId) (k : Kind) :
    carriesQ s nid k = (toCore s).carries nid k := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hQ
    have hret : nodeRetiredQ s nid = false := by
      unfold carriesQ at hQ
      cases hr : nodeRetiredQ s nid with
      | true =>
        simp [hr] at hQ
      | false =>
        rfl
    have hcontains :
        listContains ((mapLookup s.index.carriedKinds nid).getD []) k = true := by
      unfold carriesQ at hQ
      simpa [hret] using hQ
    have hrow : nodeCarriesKind s.nodes nid k = true := by
      simpa [hcar nid k] using hcontains
    have hretC : (toCore s).nodeRetired nid = false := by
      simpa [nodeRetiredQ_eq_core s hrep nid] using hret
    have ⟨r, hr, hid, hk⟩ : ∃ r ∈ s.nodes, r.nodeId = nid ∧ r.kind = k := by
      simpa [nodeCarriesKind, List.any_eq_true, beq_iff_eq] using hrow
    have hrC : r ∈ (toCore s).nodes := by
      simpa [toCore] using List.mem_reverse.mpr hr
    exact (carries_iff_unretired_row (toCore s) nid k).mpr ⟨hretC, r, hrC, hid, hk⟩
  · intro hC
    have ⟨hretC, r, hr, hid, hk⟩ := (carries_iff_unretired_row (toCore s) nid k).mp hC
    have hret : nodeRetiredQ s nid = false := by
      simpa [nodeRetiredQ_eq_core s hrep nid] using hretC
    have hr' : r ∈ s.nodes := by
      simpa [toCore] using List.mem_reverse.mp hr
    have hrow : nodeCarriesKind s.nodes nid k = true := by
      simp [nodeCarriesKind, List.any_eq_true, beq_iff_eq]
      exact ⟨r, hr', hid, hk⟩
    have hcontains :
        listContains ((mapLookup s.index.carriedKinds nid).getD []) k = true := by
      simpa [hcar nid k] using hrow
    simp [carriesQ, hret, hcontains]

theorem matchesKindsQ_eq_core (s : RecState) (hrep : IndexRepresents s)
    (hcar : CarriedKindsRepresent s.index s.nodes) (allOf noneOf : List Kind) (nid : NodeId) :
    matchesKindsQ s allOf noneOf nid = (toCore s).matchesKinds allOf noneOf nid := by
  have hcarries : ∀ k, carriesQ s nid k = (toCore s).carries nid k :=
    fun k => carriesQ_eq_core s hrep hcar nid k
  have hall : carriesQ s nid = (toCore s).carries nid := funext hcarries
  simp [matchesKindsQ, GraphState.matchesKinds, hall]

theorem distinctIdsRec_eq (ids : List NodeId) : distinctIdsRec ids = distinctIds ids := by
  induction ids with
  | nil =>
    rfl
  | cons x xs ih =>
    simp [distinctIdsRec, distinctIds, ih]

theorem nodesByKindsQ_eq_core (s : RecState) (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s) (hcar : CarriedKindsRepresent s.index s.nodes)
    (allOf noneOf : List Kind) (limit : Nat) :
    nodesByKindsQ s allOf noneOf limit = (toCore s).nodesByKinds allOf noneOf limit := by
  have hnodes := activeNodesQ_eq_core s hreach hrep
  have hmatch : ∀ nid, matchesKindsQ s allOf noneOf nid =
      (toCore s).matchesKinds allOf noneOf nid :=
    fun nid => matchesKindsQ_eq_core s hrep hcar allOf noneOf nid
  have hfun : (fun r : NodeRow => matchesKindsQ s allOf noneOf r.nodeId) =
      (fun r => (toCore s).matchesKinds allOf noneOf r.nodeId) :=
    funext fun r => hmatch r.nodeId
  have hlive : liveNodesRevQ s = (toCore s).activeNodes := by
    simpa [activeNodesQ] using hnodes
  simp [nodesByKindsQ, GraphState.nodesByKinds, hlive, hfun, distinctIdsRec_eq]

theorem nodeHistoryFold_lookup (nodes : List NodeRow) (xs : List (NodeRow × Nat))
    (acc : List (NodeId × List Nat)) (nid : NodeId) :
    (mapLookup (xs.foldl (fun acc p => pushListMap acc p.1.nodeId p.2) acc) nid).getD [] =
      (mapLookup acc nid).getD [] ++
        (xs.filter fun p => p.1.nodeId == nid).map (·.2) := by
  induction xs generalizing acc with
  | nil =>
    simp
  | cons p rest ih =>
    have hstep :
        (p :: rest).foldl (fun acc p => pushListMap acc p.1.nodeId p.2) acc =
          rest.foldl (fun acc p => pushListMap acc p.1.nodeId p.2)
            (pushListMap acc p.1.nodeId p.2) :=
      rfl
    rw [hstep, ih]
    by_cases hn : p.1.nodeId = nid
    · have hpush := pushListMap_lookup_self acc nid p.2
      simp [hn, hpush]
    · have hne : nid ≠ p.1.nodeId := Ne.symm hn
      have hpush := pushListMap_lookup_ne acc p.1.nodeId nid p.2 hne
      have hbeq : (p.1.nodeId == nid) = false := beq_false_of_ne hn
      simp [hpush, hbeq]

theorem filterMap_nodeRow_eq_filter_map (xs : List (NodeRow × Nat)) (nid : NodeId) :
    (xs.filterMap fun p => if p.1.nodeId == nid then some p.2 else none) =
      (xs.filter fun p => p.1.nodeId == nid).map (·.2) := by
  induction xs with
  | nil =>
    simp
  | cons p rest ih =>
    have hfun :
        (fun p : NodeRow × Nat => if p.1.nodeId == nid then some p.2 else none) =
          (fun p => if p.1.nodeId = nid then some p.2 else none) := by
      funext q
      by_cases hq : q.1.nodeId = nid <;> simp [hq]
    by_cases hn : p.1.nodeId = nid
    · have hbeq : (p.1.nodeId == nid) = true := by simp [hn]
      rw [List.filterMap_cons, List.filter_cons, hbeq]
      simp
      rw [← hfun]
      exact ih
    · have hbeq : (p.1.nodeId == nid) = false := beq_false_of_ne hn
      rw [List.filterMap_cons, List.filter_cons, hbeq]
      simp
      rw [← hfun]
      exact ih

theorem nodeHistoryOffsets_zip (nodes : List NodeRow) (nid : NodeId) :
    nodeHistoryOffsets nodes nid =
      (nodes.zipIdx.filter fun p => p.1.nodeId == nid).map (·.2) := by
  simpa [nodeHistoryOffsets] using filterMap_nodeRow_eq_filter_map nodes.zipIdx nid

theorem rebuild_nodeHistory_eq (s : RecState) (nid : NodeId) :
    (mapLookup (rebuildIndex s).nodeHistory nid).getD [] = nodeHistoryOffsets s.nodes nid := by
  have hmap : (rebuildIndex s).nodeHistory =
      s.nodes.zipIdx.foldl (fun acc p => pushListMap acc p.1.nodeId p.2) [] := by
    simp [rebuildIndex]
  rw [hmap]
  rw [nodeHistoryFold_lookup s.nodes s.nodes.zipIdx [] nid]
  rw [nodeHistoryOffsets_zip]
  simp [mapLookup]

theorem rebuild_nodeHistory_represent (s : RecState) :
    NodeHistoryRepresent (rebuildIndex s) s.nodes :=
  rebuild_nodeHistory_eq s

theorem zipIdx_filter_map_fst_nodes (nodes : List NodeRow) (pred : NodeRow → Bool) :
    (nodes.zipIdx.filter fun p => pred p.1).map (·.1) = nodes.filter pred := by
  induction nodes with
  | nil =>
    rfl
  | cons n rest ih =>
    have hzip : (n :: rest).zipIdx = (n, 0) :: rest.zipIdx.map (fun q => (q.1, q.2 + 1)) := by
      induction rest with
      | nil =>
        rfl
      | cons d ds ih =>
        simp [List.zipIdx, List.zipIdx_succ]
    have hmap :
        ((rest.zipIdx.map fun q => (q.1, q.2 + 1)).filter fun p => pred p.1).map (·.1) =
          (rest.zipIdx.filter fun p => pred p.1).map (·.1) := by
      induction rest.zipIdx with
      | nil =>
        rfl
      | cons q qs ihq =>
        cases hq : pred q.1 with
        | false =>
          simp [List.filter_cons, hq, ihq]
        | true =>
          simp [List.filter_cons, hq, ihq]
    rw [hzip, List.filter_cons, List.filter_cons]
    cases hc : pred n with
    | false =>
      simp [hc, hmap, ih]
    | true =>
      simp [hc, hmap, ih]

theorem zipIdx_get_node (nodes : List NodeRow) (p : NodeRow × Nat) (hp : p ∈ nodes.zipIdx) :
    listGet? nodes p.2 = some p.1 := by
  have h := List.mem_zipIdx hp
  have hi : p.2 < nodes.length := by simpa using h.2.1
  have hrow : nodes[p.2] = p.1 := by simpa using h.2.2.symm
  have hget : listGet? nodes p.2 = some nodes[p.2] := List.getElem?_eq_getElem hi
  simp [hget, hrow]

theorem filterMap_zip_offsets (nodes : List NodeRow) (xs : List (NodeRow × Nat))
    (hxs : ∀ p ∈ xs, listGet? nodes p.2 = some p.1) :
    (xs.map (·.2)).filterMap (fun i => listGet? nodes i) = xs.map (·.1) := by
  induction xs with
  | nil =>
    simp
  | cons p rest ih =>
    have hp := hxs p List.mem_cons_self
    have hrest : ∀ q ∈ rest, listGet? nodes q.2 = some q.1 :=
      fun q hq => hxs q (List.mem_cons_of_mem p hq)
    simp [hp, ih hrest]

theorem nodeHistoryOffsets_filterMap (nodes : List NodeRow) (nid : NodeId) :
    (nodeHistoryOffsets nodes nid).filterMap (fun i => listGet? nodes i) =
      nodes.filter fun r => r.nodeId == nid := by
  rw [nodeHistoryOffsets_zip]
  have hxs : ∀ p ∈ nodes.zipIdx.filter fun p => p.1.nodeId == nid,
      listGet? nodes p.2 = some p.1 := by
    intro p hp
    exact zipIdx_get_node nodes p (List.mem_filter.mp hp).1
  rw [filterMap_zip_offsets nodes _ hxs]
  exact zipIdx_filter_map_fst_nodes nodes (fun r => r.nodeId == nid)

theorem events_mem_toCore (s : RecState) (e : EventRow) :
    e ∈ s.events ↔ e ∈ (toCore s).events := by
  simp [toCore]

theorem recordedAtQ_eq_core (s : RecState) (hreach : Reachable (toCore s)) (eid : EventId) :
    recordedAtQ s eid = (toCore s).recordedAt eid := by
  have hm := (reachable_wellFormed (toCore s) hreach).monotonicClock
  cases hf : s.events.find? fun e => e.eventId == eid with
  | none =>
    have hnone : (toCore s).events.find? (fun e => e.eventId == eid) = none := by
      apply List.find?_eq_none.mpr
      intro e he
      have he' : e ∈ s.events := (events_mem_toCore s e).mpr he
      exact (List.find?_eq_none.mp hf) e he'
    simp [recordedAtQ, GraphState.recordedAt, hf, hnone]
  | some e =>
    have hchar := List.find?_eq_some_iff_append.mp hf
    have hpred : (e.eventId == eid) = true := hchar.1
    have hmem : e ∈ s.events := by
      have ⟨as, bs, heq, _⟩ := hchar.2
      simp [heq]
    have hid : e.eventId = eid := by
      simpa using hpred
    have hmemC : e ∈ (toCore s).events := (events_mem_toCore s e).mp hmem
    have hcore := recordedAt_of_event (toCore s) hm e hmemC
    simp [recordedAtQ, hf]
    rw [← hid]
    exact hcore.symm

theorem filterMap_history_rows {α : Type} (xs : List Nat) (rows : List α)
    (recorded : EventId → Timestamp) (eventOf : α → EventId)
    (hget : ∀ i ∈ xs, (listGet? rows i).isSome) :
    (xs.reverse.filterMap fun i =>
        match listGet? rows i with
        | some r => some (recorded (eventOf r), r)
        | none => none) =
      (xs.reverse.filterMap fun i => listGet? rows i).map
        fun r => (recorded (eventOf r), r) := by
  induction xs with
  | nil =>
    simp
  | cons i rest ih =>
    have hi : (listGet? rows i).isSome := hget i List.mem_cons_self
    have hrest : ∀ j ∈ rest, (listGet? rows j).isSome :=
      fun j hj => hget j (List.mem_cons_of_mem i hj)
    cases hg : listGet? rows i with
    | none =>
      simp [hg] at hi
    | some r =>
      simp [List.reverse_cons, List.filterMap_append, hg, ih hrest]

theorem nodeHistoryOffsets_bound (nodes : List NodeRow) (nid : NodeId) (i : Nat)
    (hi : i ∈ nodeHistoryOffsets nodes nid) :
    (listGet? nodes i).isSome := by
  have hzip := nodeHistoryOffsets_zip nodes nid
  have : i ∈ (nodes.zipIdx.filter fun p => p.1.nodeId == nid).map (·.2) := by
    simpa [hzip] using hi
  have ⟨p, hp, hid⟩ := List.mem_map.mp this
  have hget := zipIdx_get_node nodes p (List.mem_filter.mp hp).1
  simp [← hid, hget]

theorem nodeHistoryQ_eq_core (s : RecState) (hreach : Reachable (toCore s))
    (hhist : NodeHistoryRepresent s.index s.nodes) (nid : NodeId) :
    nodeHistoryQ s nid = (toCore s).nodeHistory nid := by
  have hlist := hhist nid
  have hbound : ∀ i ∈ nodeHistoryOffsets s.nodes nid, (listGet? s.nodes i).isSome :=
    fun i hi => nodeHistoryOffsets_bound s.nodes nid i hi
  have hrows := nodeHistoryOffsets_filterMap s.nodes nid
  have hrec : ∀ eid, recordedAtQ s eid = (toCore s).recordedAt eid :=
    fun eid => recordedAtQ_eq_core s hreach eid
  have hcore : (toCore s).nodeHistory nid =
      (s.nodes.reverse.filter fun r => r.nodeId == nid).map
        fun r => ((toCore s).recordedAt r.eventId, r) := by
    simp [GraphState.nodeHistory, toCore]
  have hmap :
      ((nodeHistoryOffsets s.nodes nid).reverse.filterMap fun i =>
          match listGet? s.nodes i with
          | some r => some (recordedAtQ s r.eventId, r)
          | none => none) =
        ((nodeHistoryOffsets s.nodes nid).reverse.filterMap fun i => listGet? s.nodes i).map
          fun r => (recordedAtQ s r.eventId, r) := by
    generalize hxs : nodeHistoryOffsets s.nodes nid = xs
    have hbound' : ∀ i ∈ xs, (listGet? s.nodes i).isSome := by
      intro i hi
      exact hbound i (by simpa [hxs] using hi)
    clear hbound hxs
    induction xs with
    | nil =>
      simp
    | cons i rest ih =>
      have hi := hbound' i List.mem_cons_self
      have hrest : ∀ j ∈ rest, (listGet? s.nodes j).isSome :=
        fun j hj => hbound' j (List.mem_cons_of_mem i hj)
      cases hg : listGet? s.nodes i with
      | none =>
        simp [hg] at hi
      | some r =>
        simp [List.reverse_cons, List.filterMap_append, hg, ih hrest]
  unfold nodeHistoryQ
  rw [hlist, hmap, hcore, List.filterMap_reverse, hrows, List.filter_reverse]
  apply List.map_congr_left
  intro r hr
  simp [hrec]

theorem zipIdx_get_claim_row (claims : List ClaimRow) (p : ClaimRow × Nat)
    (hp : p ∈ claims.zipIdx) :
    listGet? claims p.2 = some p.1 :=
  zipIdx_get_claim claims p hp

theorem filterMap_zip_claim_offsets (claims : List ClaimRow) (xs : List (ClaimRow × Nat))
    (hxs : ∀ p ∈ xs, listGet? claims p.2 = some p.1) :
    (xs.map (·.2)).filterMap (fun i => listGet? claims i) = xs.map (·.1) := by
  induction xs with
  | nil =>
    simp
  | cons p rest ih =>
    have hp := hxs p List.mem_cons_self
    have hrest : ∀ q ∈ rest, listGet? claims q.2 = some q.1 :=
      fun q hq => hxs q (List.mem_cons_of_mem p hq)
    simp [hp, ih hrest]

theorem claimHistoryOffsets_filterMap (claims : List ClaimRow) (nid : NodeId) :
    (claimHistoryOffsets claims nid).filterMap (fun i => listGet? claims i) =
      claims.filter fun c => c.nodeId == nid := by
  rw [claimHistoryOffsets_zip]
  have hxs : ∀ p ∈ claims.zipIdx.filter fun p => p.1.nodeId == nid,
      listGet? claims p.2 = some p.1 := by
    intro p hp
    exact zipIdx_get_claim claims p (List.mem_filter.mp hp).1
  rw [filterMap_zip_claim_offsets claims _ hxs]
  exact zipIdx_filter_map_fst claims (fun c => c.nodeId == nid)

theorem claimHistoryOffsets_bound (claims : List ClaimRow) (nid : NodeId) (i : Nat)
    (hi : i ∈ claimHistoryOffsets claims nid) :
    (listGet? claims i).isSome := by
  have hzip := claimHistoryOffsets_zip claims nid
  have : i ∈ (claims.zipIdx.filter fun p => p.1.nodeId == nid).map (·.2) := by
    simpa [hzip] using hi
  have ⟨p, hp, hid⟩ := List.mem_map.mp this
  have hget := zipIdx_get_claim claims p (List.mem_filter.mp hp).1
  simp [← hid, hget]

theorem claimHistoryQ_eq_core (s : RecState) (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s) (nid : NodeId) :
    claimHistoryQ s nid = (toCore s).claimHistory nid := by
  have hlist := hrep.2.2.2.2.1.2.2.2.1 nid
  have hbound : ∀ i ∈ claimHistoryOffsets s.claims nid, (listGet? s.claims i).isSome :=
    fun i hi => claimHistoryOffsets_bound s.claims nid i hi
  have hrows := claimHistoryOffsets_filterMap s.claims nid
  have hrec : ∀ eid, recordedAtQ s eid = (toCore s).recordedAt eid :=
    fun eid => recordedAtQ_eq_core s hreach eid
  have hcore : (toCore s).claimHistory nid =
      (s.claims.reverse.filter fun c => c.nodeId == nid).map
        fun c => ((toCore s).recordedAt c.eventId, c) := by
    simp [GraphState.claimHistory, toCore]
  have hmap :
      ((claimHistoryOffsets s.claims nid).reverse.filterMap fun i =>
          match listGet? s.claims i with
          | some c => some (recordedAtQ s c.eventId, c)
          | none => none) =
        ((claimHistoryOffsets s.claims nid).reverse.filterMap fun i => listGet? s.claims i).map
          fun c => (recordedAtQ s c.eventId, c) := by
    generalize hxs : claimHistoryOffsets s.claims nid = xs
    have hbound' : ∀ i ∈ xs, (listGet? s.claims i).isSome := by
      intro i hi
      exact hbound i (by simpa [hxs] using hi)
    clear hbound hxs
    induction xs with
    | nil =>
      simp
    | cons i rest ih =>
      have hi := hbound' i List.mem_cons_self
      have hrest : ∀ j ∈ rest, (listGet? s.claims j).isSome :=
        fun j hj => hbound' j (List.mem_cons_of_mem i hj)
      cases hg : listGet? s.claims i with
      | none =>
        simp [hg] at hi
      | some c =>
        simp [List.reverse_cons, List.filterMap_append, hg, ih hrest]
  unfold claimHistoryQ
  rw [hlist, hmap, hcore, List.filterMap_reverse, hrows, List.filter_reverse]
  apply List.map_congr_left
  intro c hc
  simp [hrec]

def firstSeenList (ids : List NodeId) : List NodeId :=
  ids.foldl (fun acc x => if listContains acc x then acc else acc ++ [x]) []

theorem fold_nodes_eq_fold_ids (nodes : List NodeRow) (acc : List NodeId) :
    nodes.foldl (fun acc row => if listContains acc row.nodeId then acc else acc ++ [row.nodeId]) acc =
      (nodes.map (·.nodeId)).foldl (fun acc x => if listContains acc x then acc else acc ++ [x]) acc := by
  induction nodes generalizing acc with
  | nil =>
    rfl
  | cons row rest ih =>
    simp [List.foldl_cons, ih]

theorem firstSeenIds_eq_list (nodes : List NodeRow) :
    firstSeenIds nodes = firstSeenList (nodes.map (·.nodeId)) := by
  simpa [firstSeenIds, firstSeenList] using fold_nodes_eq_fold_ids nodes []

theorem fold_firstSeen_eq_distinct (ids : List NodeId) (acc : List NodeId) :
    ids.foldl (fun acc x => if listContains acc x then acc else acc ++ [x]) acc =
      acc ++ (distinctIds ids).filter fun y => !listContains acc y := by
  induction ids generalizing acc with
  | nil =>
    simp [distinctIds]
  | cons x xs ih =>
    simp [List.foldl_cons, distinctIds]
    by_cases hx : listContains acc x = true
    · simp [hx, ih]
      apply List.filter_congr
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        simp [hx]
      · have hne : (y != x) = true := by
          simp [hyx]
        simp [hne]
    · have hx' : listContains acc x = false := by
        cases hb : listContains acc x <;> simp_all
      simp [hx', ih]
      have hxacc : listContains (acc ++ [x]) x = true := by
        simp [listContains]
      apply List.filter_congr
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        simp [listContains, hx']
      · have hne : (y == x) = false := beq_false_of_ne hyx
        have hne' : (y != x) = true := by
          simp [hyx]
        simp [listContains, List.contains_append, hne, hne', hyx]

theorem distinctIds_eq_firstSeenList (ids : List NodeId) :
    distinctIds ids = firstSeenList ids := by
  have h := fold_firstSeen_eq_distinct ids []
  have hfilter : (distinctIds ids).filter (fun y => !listContains [] y) = distinctIds ids := by
    apply List.filter_eq_self.mpr
    intro y hy
    simp [listContains]
  simpa [firstSeenList, hfilter] using h.symm

theorem distinctIds_eq_firstSeenIds (nodes : List NodeRow) :
    distinctIds (nodes.map (·.nodeId)) = firstSeenIds nodes := by
  rw [distinctIds_eq_firstSeenList, ← firstSeenIds_eq_list]

theorem rebuild_nodeIdsOldest_eq (s : RecState) :
    (rebuildIndex s).nodeIdsOldest = firstSeenIds s.nodes := by
  simp [rebuildIndex, firstSeenIds]

theorem unclaimedMatchQ_eq_core (s : RecState) (hrep : IndexRepresents s)
    (hcar : CarriedKindsRepresent s.index s.nodes)
    (nid : NodeId) (allOf noneOf : List Kind) (now : Timestamp) :
    unclaimedMatchQ s nid allOf noneOf now =
      ((toCore s).nodeActive nid && (toCore s).matchesKinds allOf noneOf nid &&
        !(toCore s).nodeHasActiveClaim nid now) := by
  simp [unclaimedMatchQ, nodeActiveQ_eq_core s hrep nid,
    matchesKindsQ_eq_core s hrep hcar allOf noneOf nid,
    nodeHasActiveClaimQ_eq_core s nid now hrep]

theorem unclaimedGo_eq (s : RecState) (allOf noneOf : List Kind) (now : Timestamp)
    (limit taken : Nat) (ids : List NodeId) (hle : taken ≤ limit) :
    unclaimedNodesQ.go s allOf noneOf now limit taken ids =
      ((ids.filter fun nid => unclaimedMatchQ s nid allOf noneOf now).take (limit - taken)).flatMap
        (activeNodeQ s) := by
  induction ids generalizing taken with
  | nil =>
    simp [unclaimedNodesQ.go]
  | cons nid rest ih =>
    by_cases heq : taken = limit
    · simp [unclaimedNodesQ.go, heq]
    · have hlt : taken < limit := Nat.lt_of_le_of_ne hle heq
      have hne : (taken == limit) = false := by
        simp [heq]
      simp [unclaimedNodesQ.go, hne]
      by_cases hm : unclaimedMatchQ s nid allOf noneOf now = true
      · have hle' : taken + 1 ≤ limit := Nat.succ_le_of_lt hlt
        have hsub : limit - taken = (limit - (taken + 1)).succ := by
          omega
        simp [hm, ih (taken + 1) hle', hsub, List.take_succ_cons]
      · have hm' : unclaimedMatchQ s nid allOf noneOf now = false := by
          cases hb : unclaimedMatchQ s nid allOf noneOf now <;> simp_all
        simp [hm', ih taken hle]

theorem changesAtQ_eq_core (s : RecState) (hrep : IndexRepresents s) (eid : EventId) :
    (mapLookup s.index.changesAt eid).getD [] = (toCore s).changesAt eid :=
  hrep.2.2.1 eid

theorem eventsAfterGo_eq (s : RecState) (hrep : IndexRepresents s)
    (after : EventId) (limit taken : Nat) (events : List EventRow) (hle : taken ≤ limit) :
    eventsAfterQ.go s after limit taken events =
      ((events.filter fun e => after < e.eventId).take (limit - taken)).flatMap fun e =>
        ((mapLookup s.index.changesAt e.eventId).getD []).map fun c => (e.recordedAt, c) := by
  induction events generalizing taken with
  | nil =>
    simp [eventsAfterQ.go]
  | cons event rest ih =>
    by_cases hleId : event.eventId ≤ after
    · have hnot : ¬ after < event.eventId := Nat.not_lt_of_ge hleId
      simp [eventsAfterQ.go, hleId, hnot, ih taken hle]
    · have hltId : after < event.eventId := Nat.lt_of_not_ge hleId
      by_cases heq : taken = limit
      · simp [eventsAfterQ.go, hleId, heq]
      · have hlt : taken < limit := Nat.lt_of_le_of_ne hle heq
        have hne : (taken == limit) = false := by simp [heq]
        have hle' : taken + 1 ≤ limit := Nat.succ_le_of_lt hlt
        have hsub : limit - taken = (limit - (taken + 1)).succ := by
          omega
        simp [eventsAfterQ.go, hleId, hltId, hne]
        cases hl : mapLookup s.index.changesAt event.eventId with
        | none =>
          simp [hl, ih (taken + 1) hle', hsub, List.take_succ_cons]
        | some changes =>
          simp [hl, ih (taken + 1) hle', hsub, List.take_succ_cons]

theorem unclaimedNodesQ_eq_core (s : RecState) (hreach : Reachable (toCore s))
    (hrep : IndexRepresents s) (hcar : CarriedKindsRepresent s.index s.nodes)
    (hids : NodeIdsOldestRepresent s.index s.nodes)
    (allOf noneOf : List Kind) (now : Timestamp) (limit : Nat) :
    unclaimedNodesQ s allOf noneOf now limit =
      (toCore s).unclaimedNodes allOf noneOf now limit := by
  have hmatch : ∀ nid, unclaimedMatchQ s nid allOf noneOf now =
      ((toCore s).nodeActive nid && (toCore s).matchesKinds allOf noneOf nid &&
        !(toCore s).nodeHasActiveClaim nid now) :=
    fun nid => unclaimedMatchQ_eq_core s hrep hcar nid allOf noneOf now
  have hfun :
      (fun nid => unclaimedMatchQ s nid allOf noneOf now) =
        (fun nid =>
          (toCore s).nodeActive nid && (toCore s).matchesKinds allOf noneOf nid &&
            !(toCore s).nodeHasActiveClaim nid now) :=
    funext hmatch
  have hnode : ∀ nid, activeNodeQ s nid = (toCore s).nodeById nid :=
    fun nid => activeNodeQ_eq_core s hreach hrep nid
  have hids' : s.index.nodeIdsOldest = distinctIds (s.nodes.map (·.nodeId)) := by
    rw [hids, ← distinctIds_eq_firstSeenIds]
  have hcoreIds :
      distinctIds (((toCore s).nodes.map (·.nodeId)).reverse) =
        distinctIds (s.nodes.map (·.nodeId)) := by
    simp [toCore, List.map_reverse]
  unfold unclaimedNodesQ GraphState.unclaimedNodes
  rw [unclaimedGo_eq s allOf noneOf now limit 0 s.index.nodeIdsOldest (Nat.zero_le _)]
  simp [hids', hfun, hcoreIds]
  let ids :=
    ((distinctIds (s.nodes.map (·.nodeId))).filter fun nid =>
        (toCore s).nodeActive nid && (toCore s).matchesKinds allOf noneOf nid &&
          !(toCore s).nodeHasActiveClaim nid now).take limit
  change ids.flatMap (activeNodeQ s) = ids.flatMap (toCore s).nodeById
  induction ids with
  | nil =>
    simp
  | cons nid rest ih =>
    simp [List.flatMap_cons, hnode nid, ih]

theorem eventsAfterQ_eq_core (s : RecState) (hrep : IndexRepresents s)
    (after : EventId) (limit : Nat) :
    eventsAfterQ s after limit = (toCore s).eventsAfter after limit := by
  unfold eventsAfterQ GraphState.eventsAfter
  rw [eventsAfterGo_eq s hrep after limit 0 s.events (Nat.zero_le _)]
  simp [toCore]
  let evs := (s.events.filter fun e => after < e.eventId).take limit
  change
      evs.flatMap (fun e =>
          ((mapLookup s.index.changesAt e.eventId).getD []).map fun c => (e.recordedAt, c)) =
        evs.flatMap (fun e => ((toCore s).changesAt e.eventId).map fun c => (e.recordedAt, c))
  induction evs with
  | nil =>
    simp
  | cons e rest ih =>
    simp [List.flatMap_cons, changesAtQ_eq_core s hrep e.eventId, ih]

theorem dropActiveEdge_nodeHistory (idx : GraphIndex) (edges : List EdgeRow) (eid : EdgeId) :
    (dropActiveEdge idx edges eid).nodeHistory = idx.nodeHistory := by
  unfold dropActiveEdge
  cases idx.activeEdges.offset eid with
  | none =>
    rfl
  | some off =>
    cases hg : listGet? edges off with
    | none =>
      simp [hg]
    | some row =>
      simp [hg]

theorem dropEdgesTouching_nodeHistory (idx : GraphIndex) (edges : List EdgeRow) (nid : NodeId) :
    (dropEdgesTouching idx edges nid).nodeHistory = idx.nodeHistory := by
  unfold dropEdgesTouching
  induction touchingEdgeIds idx edges nid generalizing idx with
  | nil =>
    rfl
  | cons eid rest ih =>
    have := ih (dropActiveEdge idx edges eid)
    simpa [dropActiveEdge_nodeHistory] using this

theorem retireNodeIndex_nodeHistory (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).nodeHistory = idx.nodeHistory := by
  simp [retireNodeIndex, dropLeasesForNode, dropEdgesTouching_nodeHistory]

theorem noteNode_nodeHistory (idx : GraphIndex) (nodes : List NodeRow) (edges : List EdgeRow)
    (claims : List ClaimRow) (i : Nat) (row : NodeRow)
    (hget : listGet? nodes i = some row) :
    (noteNode idx nodes edges claims i).nodeHistory =
      pushListMap idx.nodeHistory row.nodeId i := by
  unfold noteNode
  simp [hget]
  by_cases hr : row.kind = kRetired
  · simp [hr, retireNodeIndex_nodeHistory]
  · have hr' : (row.kind == kRetired) = false := beq_false_of_ne hr
    by_cases hret : listContains idx.retiredNodes row.nodeId = true
    · simp [hr, hr', hret]
    · have hret' : listContains idx.retiredNodes row.nodeId = false := by
        cases hb : listContains idx.retiredNodes row.nodeId <;> simp_all
      simp [hr, hr', hret', bumpActiveNode, hget]

theorem noteVocab_nodeHistory (idx : GraphIndex) (row : VocabRow) :
    (noteVocab idx row).nodeHistory = idx.nodeHistory := by
  unfold noteVocab
  cases row.action <;> rfl

theorem noteEdge_nodeHistory (idx : GraphIndex) (edges : List EdgeRow) (i : Nat) :
    (noteEdge idx edges i).nodeHistory = idx.nodeHistory := by
  unfold noteEdge
  cases hget : listGet? edges i with
  | none =>
    rfl
  | some row =>
    simp [hget]
    by_cases hr : row.kind = kRetired
    · simp [hr, dropActiveEdge_nodeHistory]
    · simp [hr]
      by_cases hret : listContains idx.retiredEdges row.edgeId = true
      · simp [hret]
      · simp [hret]
        by_cases hact :
            nodeActiveIdx
                  { idx with
                    edgeExists := setInsert idx.edgeExists row.edgeId
                    edgeFirst :=
                      if mapLookup idx.edgeFirst row.edgeId = none then
                        mapInsert idx.edgeFirst row.edgeId i
                      else
                        idx.edgeFirst }
                  row.srcNodeId = true ∧
              nodeActiveIdx
                  { idx with
                    edgeExists := setInsert idx.edgeExists row.edgeId
                    edgeFirst :=
                      if mapLookup idx.edgeFirst row.edgeId = none then
                        mapInsert idx.edgeFirst row.edgeId i
                      else
                        idx.edgeFirst }
                  row.dstNodeId = true
        · simp [hact, bumpActiveEdge, dropActiveEdge_nodeHistory, hget]
        · simp [hact]

theorem noteClaim_nodeHistory (idx : GraphIndex) (claims : List ClaimRow) (i : Nat) :
    (noteClaim idx claims i).nodeHistory = idx.nodeHistory := by
  unfold noteClaim
  cases hget : listGet? claims i with
  | none =>
    rfl
  | some row =>
    simp [hget]
    by_cases hr : row.kind = kRetired
    · simp [hr, dropLiveLease]
    · simp [hr]
      by_cases hl :
          leaseLiveIdx
              { idx with
                claimExists := setInsert idx.claimExists row.claimId
                claimHistory := pushListMap idx.claimHistory row.nodeId i
                claimLease :=
                  if row.kind = kLease then mapInsert idx.claimLease row.claimId i
                  else idx.claimLease }
              row = true
      · simp [hl]
      · simp [hl]

theorem noteEvent_nodeHistory (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).nodeHistory = idx.nodeHistory := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> rfl

theorem sealChanges_nodeHistory (s : RecState) :
    (sealChanges s).nodeHistory = s.index.nodeHistory := by
  unfold sealChanges
  cases s.events.getLast? <;> rfl

theorem nodeHistoryOffsets_append (nodes : List NodeRow) (row : NodeRow) (nid : NodeId) :
    nodeHistoryOffsets (nodes ++ [row]) nid =
      if row.nodeId == nid then nodeHistoryOffsets nodes nid ++ [nodes.length]
      else nodeHistoryOffsets nodes nid := by
  unfold nodeHistoryOffsets
  have hz : (nodes ++ [row]).zipIdx = nodes.zipIdx ++ [(row, nodes.length)] := by
    simp [List.zipIdx_append]
  rw [hz, List.filterMap_append]
  by_cases hn : row.nodeId = nid
  · simp [hn]
  · simp [hn]

theorem noteNode_preserves_nodeHistory (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (row : NodeRow)
    (hrep : NodeHistoryRepresent idx nodes) :
    NodeHistoryRepresent (noteNode idx (nodes ++ [row]) edges claims nodes.length)
      (nodes ++ [row]) := by
  intro nid
  have hget : listGet? (nodes ++ [row]) nodes.length = some row := listGet?_append_last nodes row
  have hnote := noteNode_nodeHistory idx (nodes ++ [row]) edges claims nodes.length row hget
  rw [hnote, nodeHistoryOffsets_append]
  by_cases hn : row.nodeId = nid
  · subst hn
    have hpush := pushListMap_lookup_self idx.nodeHistory row.nodeId nodes.length
    simp [hpush, hrep row.nodeId]
  · have hne : nid ≠ row.nodeId := Ne.symm hn
    have hpush := pushListMap_lookup_ne idx.nodeHistory row.nodeId nid nodes.length hne
    have hbeq : (row.nodeId == nid) = false := beq_false_of_ne hn
    simp [hpush, hbeq, hrep nid]

theorem nodeHistory_congr (idx idx' : GraphIndex) (nodes nodes' : List NodeRow)
    (hidx : idx'.nodeHistory = idx.nodeHistory) (hnodes : nodes' = nodes)
    (hrep : NodeHistoryRepresent idx nodes) :
    NodeHistoryRepresent idx' nodes' := by
  intro nid
  simpa [hidx, hnodes] using hrep nid

theorem genesis_nodeHistory_represent (t0 : Timestamp) :
    NodeHistoryRepresent (genesisIndexed t0).index (genesisIndexed t0).nodes := by
  simpa [genesisIndexed] using rebuild_nodeHistory_represent (genesisRec t0)

theorem rebuild_nodeIdsOldest_represent (s : RecState) :
    NodeIdsOldestRepresent (rebuildIndex s) s.nodes :=
  rebuild_nodeIdsOldest_eq s

theorem genesis_nodeIdsOldest_represent (t0 : Timestamp) :
    NodeIdsOldestRepresent (genesisIndexed t0).index (genesisIndexed t0).nodes := by
  simpa [genesisIndexed] using rebuild_nodeIdsOldest_represent (genesisRec t0)

theorem applyChecked_preserves_nodeHistory (s : RecState) (now : Timestamp) (op : WriteOp)
    (hrep : NodeHistoryRepresent s.index s.nodes) :
    NodeHistoryRepresent (applyChecked s (nextEventRec s now) op).index
      (applyChecked s (nextEventRec s now) op).nodes := by
  let ev := nextEventRec s now
  have hnote : NodeHistoryRepresent (noteEvent s.index ev) s.nodes :=
    nodeHistory_congr s.index (noteEvent s.index ev) s.nodes s.nodes
      (noteEvent_nodeHistory s.index ev) rfl hrep
  cases op with
  | addKind k =>
    have happ :
        (applyChecked s ev (.addKind k)).index.nodeHistory = s.index.nodeHistory ∧
          (applyChecked s ev (.addKind k)).nodes = s.nodes := by
      unfold applyChecked
      simp [noteEvent_nodeHistory, noteVocab_nodeHistory, sealChanges_nodeHistory]
    exact nodeHistory_congr s.index _ s.nodes _ happ.1 happ.2 hrep
  | retireKind k =>
    have happ :
        (applyChecked s ev (.retireKind k)).index.nodeHistory = s.index.nodeHistory ∧
          (applyChecked s ev (.retireKind k)).nodes = s.nodes := by
      unfold applyChecked
      simp [noteEvent_nodeHistory, noteVocab_nodeHistory, sealChanges_nodeHistory]
    exact nodeHistory_congr s.index _ s.nodes _ happ.1 happ.2 hrep
  | recordNode nid k val =>
    let row : NodeRow := { eventId := ev.eventId, nodeId := nid, kind := k, value := val }
    have hnodes : (s.nodes ++ [row]).length - 1 = s.nodes.length := by
      simp
    have hpres :=
      noteNode_preserves_nodeHistory (noteEvent s.index ev) s.nodes s.edges s.claims row hnote
    have happ :
        (applyChecked s ev (.recordNode nid k val)).index.nodeHistory =
            (noteNode (noteEvent s.index ev) (s.nodes ++ [row]) s.edges s.claims s.nodes.length).nodeHistory ∧
          (applyChecked s ev (.recordNode nid k val)).nodes = s.nodes ++ [row] := by
      unfold applyChecked
      simp [row, hnodes, sealChanges_nodeHistory]
    exact nodeHistory_congr _ _ _ _ happ.1 happ.2 hpres
  | recordEdge eid src dst k =>
    have happ :
        (applyChecked s ev (.recordEdge eid src dst k)).index.nodeHistory = s.index.nodeHistory ∧
          (applyChecked s ev (.recordEdge eid src dst k)).nodes = s.nodes := by
      unfold applyChecked
      simp [noteEvent_nodeHistory, noteEdge_nodeHistory, sealChanges_nodeHistory]
    exact nodeHistory_congr s.index _ s.nodes _ happ.1 happ.2 hrep
  | acquireClaim nid holder exp cid =>
    have happ :
        (applyChecked s ev (.acquireClaim nid holder exp cid)).index.nodeHistory =
            s.index.nodeHistory ∧
          (applyChecked s ev (.acquireClaim nid holder exp cid)).nodes = s.nodes := by
      unfold applyChecked
      simp [noteEvent_nodeHistory, noteClaim_nodeHistory, sealChanges_nodeHistory]
    exact nodeHistory_congr s.index _ s.nodes _ happ.1 happ.2 hrep
  | retireClaim cid =>
    cases hQ : claimLeaseQ { s with events := s.events ++ [ev], index := noteEvent s.index ev } cid with
    | none =>
      have happ :
          (applyChecked s ev (.retireClaim cid)).index.nodeHistory = s.index.nodeHistory ∧
            (applyChecked s ev (.retireClaim cid)).nodes = s.nodes := by
        unfold applyChecked
        simp [hQ, noteEvent_nodeHistory]
      exact nodeHistory_congr s.index _ s.nodes _ happ.1 happ.2 hrep
    | some old =>
      have happ :
          (applyChecked s ev (.retireClaim cid)).index.nodeHistory = s.index.nodeHistory ∧
            (applyChecked s ev (.retireClaim cid)).nodes = s.nodes := by
        unfold applyChecked
        simp [hQ, noteEvent_nodeHistory, noteClaim_nodeHistory, sealChanges_nodeHistory]
      exact nodeHistory_congr s.index _ s.nodes _ happ.1 happ.2 hrep
  | transferClaim oldCid newHolder newExp newCid =>
    cases hQ : claimLeaseQ { s with events := s.events ++ [ev], index := noteEvent s.index ev } oldCid with
    | none =>
      have happ :
          (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).index.nodeHistory =
              s.index.nodeHistory ∧
            (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).nodes = s.nodes := by
        unfold applyChecked
        simp [hQ, noteEvent_nodeHistory]
      exact nodeHistory_congr s.index _ s.nodes _ happ.1 happ.2 hrep
    | some old =>
      have happ :
          (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).index.nodeHistory =
              s.index.nodeHistory ∧
            (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).nodes = s.nodes := by
        unfold applyChecked
        simp [hQ, noteEvent_nodeHistory, noteClaim_nodeHistory, sealChanges_nodeHistory]
      exact nodeHistory_congr s.index _ s.nodes _ happ.1 happ.2 hrep

theorem indexedTrace_nodeHistory (t0 : Timestamp) (ops : List (Timestamp × WriteOp))
    (s : RecState) (h : IndexedTrace t0 ops s) :
    NodeHistoryRepresent s.index s.nodes := by
  induction h with
  | genesis =>
    exact genesis_nodeHistory_represent t0
  | step ops s now op eid g' hs hstep ih =>
    exact applyChecked_preserves_nodeHistory s now op ih

theorem checkTrace_carriedKinds (t0 : Timestamp) (ops : List (Timestamp × WriteOp))
    (s : RecState) (h : CheckTrace t0 ops s) :
    CarriedKindsRepresent s.index s.nodes :=
  indexedTrace_carriedKinds t0 ops s (checkTrace_to_indexed t0 ops s h)

theorem checkTrace_nodeHistory (t0 : Timestamp) (ops : List (Timestamp × WriteOp))
    (s : RecState) (h : CheckTrace t0 ops s) :
    NodeHistoryRepresent s.index s.nodes :=
  indexedTrace_nodeHistory t0 ops s (checkTrace_to_indexed t0 ops s h)

theorem indexedTrace_remaining_queries (t0 : Timestamp) (ops : List (Timestamp × WriteOp))
    (s : RecState) (h : IndexedTrace t0 ops s) :
    (∀ now, activeClaimsQ s now = (toCore s).activeClaims now) ∧
      (∀ eid, activeEdgeQ s eid = (toCore s).edgeById eid) ∧
        (∀ nid now, activeLeaseQ s nid now = (toCore s).leaseOn nid now) ∧
          (∀ nid k, carriesQ s nid k = (toCore s).carries nid k) ∧
            (∀ allOf noneOf nid, matchesKindsQ s allOf noneOf nid =
              (toCore s).matchesKinds allOf noneOf nid) ∧
              (∀ allOf noneOf limit, nodesByKindsQ s allOf noneOf limit =
                (toCore s).nodesByKinds allOf noneOf limit) ∧
                activeVocabularyQ s = (toCore s).activeVocabulary ∧
                  (∀ nid, nodeHistoryQ s nid = (toCore s).nodeHistory nid) ∧
                    (∀ nid, claimHistoryQ s nid = (toCore s).claimHistory nid) ∧
                      (∀ after limit, eventsAfterQ s after limit =
                        (toCore s).eventsAfter after limit) := by
  have hr := indexedTrace_represents t0 ops s h
  have hcar := indexedTrace_carriedKinds t0 ops s h
  have hhist := indexedTrace_nodeHistory t0 ops s h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro now
    exact activeClaimsQ_eq_core s hr.1 now
  · intro eid
    exact activeEdgeQ_eq_core s hr.2 hr.1 eid
  · intro nid now
    exact activeLeaseQ_eq_core s hr.1 nid now
  · intro nid k
    exact carriesQ_eq_core s hr.1 hcar nid k
  · intro allOf noneOf nid
    exact matchesKindsQ_eq_core s hr.1 hcar allOf noneOf nid
  · intro allOf noneOf limit
    exact nodesByKindsQ_eq_core s hr.2 hr.1 hcar allOf noneOf limit
  · exact activeVocabularyQ_eq_core s hr.1
  · intro nid
    exact nodeHistoryQ_eq_core s hr.2 hhist nid
  · intro nid
    exact claimHistoryQ_eq_core s hr.2 hr.1 nid
  · intro after limit
    exact eventsAfterQ_eq_core s hr.1 after limit

theorem dropActiveEdge_nodeIdsOldest (idx : GraphIndex) (edges : List EdgeRow) (eid : EdgeId) :
    (dropActiveEdge idx edges eid).nodeIdsOldest = idx.nodeIdsOldest := by
  unfold dropActiveEdge
  cases idx.activeEdges.offset eid with
  | none =>
    rfl
  | some off =>
    cases hg : listGet? edges off with
    | none =>
      simp [hg]
    | some row =>
      simp [hg]

theorem dropEdgesTouching_nodeIdsOldest (idx : GraphIndex) (edges : List EdgeRow) (nid : NodeId) :
    (dropEdgesTouching idx edges nid).nodeIdsOldest = idx.nodeIdsOldest := by
  unfold dropEdgesTouching
  induction touchingEdgeIds idx edges nid generalizing idx with
  | nil =>
    rfl
  | cons eid rest ih =>
    have := ih (dropActiveEdge idx edges eid)
    simpa [dropActiveEdge_nodeIdsOldest] using this

theorem retireNodeIndex_nodeIdsOldest (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (nid : NodeId) :
    (retireNodeIndex idx nodes edges claims nid).nodeIdsOldest = idx.nodeIdsOldest := by
  simp [retireNodeIndex, dropLeasesForNode, dropEdgesTouching_nodeIdsOldest]

theorem noteNode_nodeIdsOldest (idx : GraphIndex) (nodes : List NodeRow) (edges : List EdgeRow)
    (claims : List ClaimRow) (i : Nat) (row : NodeRow)
    (hget : listGet? nodes i = some row) :
    (noteNode idx nodes edges claims i).nodeIdsOldest =
      if listContains idx.nodeExists row.nodeId then idx.nodeIdsOldest
      else idx.nodeIdsOldest ++ [row.nodeId] := by
  unfold noteNode
  simp [hget]
  by_cases hr : row.kind = kRetired
  · simp [hr, retireNodeIndex_nodeIdsOldest]
  · have hr' : (row.kind == kRetired) = false := beq_false_of_ne hr
    by_cases hret : listContains idx.retiredNodes row.nodeId = true
    · simp [hr, hr', hret]
    · have hret' : listContains idx.retiredNodes row.nodeId = false := by
        cases hb : listContains idx.retiredNodes row.nodeId <;> simp_all
      simp [hr, hr', hret', bumpActiveNode, hget]

theorem noteVocab_nodeIdsOldest (idx : GraphIndex) (row : VocabRow) :
    (noteVocab idx row).nodeIdsOldest = idx.nodeIdsOldest := by
  unfold noteVocab
  cases row.action <;> rfl

theorem noteEdge_nodeIdsOldest (idx : GraphIndex) (edges : List EdgeRow) (i : Nat) :
    (noteEdge idx edges i).nodeIdsOldest = idx.nodeIdsOldest := by
  unfold noteEdge
  cases hget : listGet? edges i with
  | none =>
    rfl
  | some row =>
    simp [hget]
    by_cases hr : row.kind = kRetired
    · simp [hr, dropActiveEdge_nodeIdsOldest]
    · simp [hr]
      by_cases hret : listContains idx.retiredEdges row.edgeId = true
      · simp [hret]
      · simp [hret]
        by_cases hact :
            nodeActiveIdx
                  { idx with
                    edgeExists := setInsert idx.edgeExists row.edgeId
                    edgeFirst :=
                      if mapLookup idx.edgeFirst row.edgeId = none then
                        mapInsert idx.edgeFirst row.edgeId i
                      else
                        idx.edgeFirst }
                  row.srcNodeId = true ∧
              nodeActiveIdx
                  { idx with
                    edgeExists := setInsert idx.edgeExists row.edgeId
                    edgeFirst :=
                      if mapLookup idx.edgeFirst row.edgeId = none then
                        mapInsert idx.edgeFirst row.edgeId i
                      else
                        idx.edgeFirst }
                  row.dstNodeId = true
        · simp [hact, bumpActiveEdge, dropActiveEdge_nodeIdsOldest, hget]
        · simp [hact]

theorem noteClaim_nodeIdsOldest (idx : GraphIndex) (claims : List ClaimRow) (i : Nat) :
    (noteClaim idx claims i).nodeIdsOldest = idx.nodeIdsOldest := by
  unfold noteClaim
  cases hget : listGet? claims i with
  | none =>
    rfl
  | some row =>
    simp [hget]
    by_cases hr : row.kind = kRetired
    · simp [hr, dropLiveLease]
    · simp [hr]
      by_cases hl :
          leaseLiveIdx
              { idx with
                claimExists := setInsert idx.claimExists row.claimId
                claimHistory := pushListMap idx.claimHistory row.nodeId i
                claimLease :=
                  if row.kind = kLease then mapInsert idx.claimLease row.claimId i
                  else idx.claimLease }
              row = true
      · simp [hl]
      · simp [hl]

theorem noteEvent_nodeIdsOldest (idx : GraphIndex) (ev : EventRow) :
    (noteEvent idx ev).nodeIdsOldest = idx.nodeIdsOldest := by
  unfold noteEvent
  cases mapLookup idx.changesAt ev.eventId <;> rfl

theorem sealChanges_nodeIdsOldest (s : RecState) :
    (sealChanges s).nodeIdsOldest = s.index.nodeIdsOldest := by
  unfold sealChanges
  cases s.events.getLast? <;> rfl

theorem fold_firstSeen_contains (nodes : List NodeRow) (acc : List NodeId) (nid : NodeId) :
    listContains
        (nodes.foldl (fun acc row => if listContains acc row.nodeId then acc else acc ++ [row.nodeId])
          acc)
        nid =
      (listContains acc nid || nodes.any fun r => r.nodeId == nid) := by
  induction nodes generalizing acc with
  | nil =>
    simp
  | cons row rest ih =>
    simp [List.foldl_cons, List.any_cons]
    by_cases hin : listContains acc row.nodeId = true
    · simp [hin, ih]
      by_cases heq : row.nodeId = nid
      · subst heq
        simp [hin]
      · have hbeq : (row.nodeId == nid) = false := beq_false_of_ne heq
        simp [hbeq]
    · have hin' : listContains acc row.nodeId = false := by
        cases hb : listContains acc row.nodeId <;> simp_all
      simp [hin', ih]
      by_cases heq : row.nodeId = nid
      · subst heq
        simp [listContains, hin']
      · have hbeq : (row.nodeId == nid) = false := beq_false_of_ne heq
        have hmem : listContains (acc ++ [row.nodeId]) nid = listContains acc nid := by
          simp [listContains, List.contains_append, heq, Ne.symm heq]
        simp [hmem, hbeq]

theorem mem_firstSeenIds (nodes : List NodeRow) (nid : NodeId) :
    listContains (firstSeenIds nodes) nid = nodes.any fun r => r.nodeId == nid := by
  simpa [firstSeenIds, listContains] using fold_firstSeen_contains nodes [] nid

theorem firstSeenIds_append (nodes : List NodeRow) (row : NodeRow) :
    firstSeenIds (nodes ++ [row]) =
      if listContains (firstSeenIds nodes) row.nodeId then firstSeenIds nodes
      else firstSeenIds nodes ++ [row.nodeId] := by
  unfold firstSeenIds
  rw [List.foldl_append]
  simp [List.foldl_cons]

theorem nodeExists_eq_firstSeen (s : RecState) (hrep : IndexRepresents s) (nid : NodeId) :
    listContains s.index.nodeExists nid = listContains (firstSeenIds s.nodes) nid := by
  have h := nodeExistsQ_eq_core s hrep nid
  have hcore : (toCore s).nodeExists nid = s.nodes.any fun r => r.nodeId == nid := by
    simp [toCore, GraphState.nodeExists, List.any_reverse]
  rw [mem_firstSeenIds]
  simpa [nodeExistsQ, hcore] using h

theorem noteNode_preserves_nodeIdsOldest (idx : GraphIndex) (nodes : List NodeRow)
    (edges : List EdgeRow) (claims : List ClaimRow) (row : NodeRow)
    (hids : NodeIdsOldestRepresent idx nodes)
    (hex : listContains idx.nodeExists row.nodeId =
      listContains (firstSeenIds nodes) row.nodeId) :
    NodeIdsOldestRepresent (noteNode idx (nodes ++ [row]) edges claims nodes.length)
      (nodes ++ [row]) := by
  have hget : listGet? (nodes ++ [row]) nodes.length = some row :=
    listGet?_append_last nodes row
  have hnote := noteNode_nodeIdsOldest idx (nodes ++ [row]) edges claims nodes.length row hget
  unfold NodeIdsOldestRepresent
  rw [hnote, hids, firstSeenIds_append, hex]

theorem nodeIdsOldest_congr (idx idx' : GraphIndex) (nodes nodes' : List NodeRow)
    (hidx : idx'.nodeIdsOldest = idx.nodeIdsOldest) (hnodes : nodes' = nodes)
    (hrep : NodeIdsOldestRepresent idx nodes) :
    NodeIdsOldestRepresent idx' nodes' := by
  simpa [NodeIdsOldestRepresent, hidx, hnodes] using hrep

theorem applyChecked_preserves_nodeIdsOldest (s : RecState) (now : Timestamp) (op : WriteOp)
    (hrep : IndexRepresents s) (hids : NodeIdsOldestRepresent s.index s.nodes) :
    NodeIdsOldestRepresent (applyChecked s (nextEventRec s now) op).index
      (applyChecked s (nextEventRec s now) op).nodes := by
  let ev := nextEventRec s now
  have hnote : NodeIdsOldestRepresent (noteEvent s.index ev) s.nodes :=
    nodeIdsOldest_congr s.index (noteEvent s.index ev) s.nodes s.nodes
      (noteEvent_nodeIdsOldest s.index ev) rfl hids
  cases op with
  | addKind k =>
    have happ :
        (applyChecked s ev (.addKind k)).index.nodeIdsOldest = s.index.nodeIdsOldest ∧
          (applyChecked s ev (.addKind k)).nodes = s.nodes := by
      unfold applyChecked
      simp [noteEvent_nodeIdsOldest, noteVocab_nodeIdsOldest, sealChanges_nodeIdsOldest]
    exact nodeIdsOldest_congr s.index _ s.nodes _ happ.1 happ.2 hids
  | retireKind k =>
    have happ :
        (applyChecked s ev (.retireKind k)).index.nodeIdsOldest = s.index.nodeIdsOldest ∧
          (applyChecked s ev (.retireKind k)).nodes = s.nodes := by
      unfold applyChecked
      simp [noteEvent_nodeIdsOldest, noteVocab_nodeIdsOldest, sealChanges_nodeIdsOldest]
    exact nodeIdsOldest_congr s.index _ s.nodes _ happ.1 happ.2 hids
  | recordNode nid k val =>
    let row : NodeRow := { eventId := ev.eventId, nodeId := nid, kind := k, value := val }
    have hnodes : (s.nodes ++ [row]).length - 1 = s.nodes.length := by
      simp
    have hex : listContains (noteEvent s.index ev).nodeExists row.nodeId =
        listContains (firstSeenIds s.nodes) row.nodeId := by
      rw [noteEvent_nodeExists]
      exact nodeExists_eq_firstSeen s hrep row.nodeId
    have hpres :=
      noteNode_preserves_nodeIdsOldest (noteEvent s.index ev) s.nodes s.edges s.claims row hnote hex
    have happ :
        (applyChecked s ev (.recordNode nid k val)).index.nodeIdsOldest =
            (noteNode (noteEvent s.index ev) (s.nodes ++ [row]) s.edges s.claims s.nodes.length).nodeIdsOldest ∧
          (applyChecked s ev (.recordNode nid k val)).nodes = s.nodes ++ [row] := by
      unfold applyChecked
      simp [row, hnodes, sealChanges_nodeIdsOldest]
    exact nodeIdsOldest_congr _ _ _ _ happ.1 happ.2 hpres
  | recordEdge eid src dst k =>
    have happ :
        (applyChecked s ev (.recordEdge eid src dst k)).index.nodeIdsOldest =
            s.index.nodeIdsOldest ∧
          (applyChecked s ev (.recordEdge eid src dst k)).nodes = s.nodes := by
      unfold applyChecked
      simp [noteEvent_nodeIdsOldest, noteEdge_nodeIdsOldest, sealChanges_nodeIdsOldest]
    exact nodeIdsOldest_congr s.index _ s.nodes _ happ.1 happ.2 hids
  | acquireClaim nid holder exp cid =>
    have happ :
        (applyChecked s ev (.acquireClaim nid holder exp cid)).index.nodeIdsOldest =
            s.index.nodeIdsOldest ∧
          (applyChecked s ev (.acquireClaim nid holder exp cid)).nodes = s.nodes := by
      unfold applyChecked
      simp [noteEvent_nodeIdsOldest, noteClaim_nodeIdsOldest, sealChanges_nodeIdsOldest]
    exact nodeIdsOldest_congr s.index _ s.nodes _ happ.1 happ.2 hids
  | retireClaim cid =>
    cases hQ : claimLeaseQ { s with events := s.events ++ [ev], index := noteEvent s.index ev } cid with
    | none =>
      have happ :
          (applyChecked s ev (.retireClaim cid)).index.nodeIdsOldest = s.index.nodeIdsOldest ∧
            (applyChecked s ev (.retireClaim cid)).nodes = s.nodes := by
        unfold applyChecked
        simp [hQ, noteEvent_nodeIdsOldest]
      exact nodeIdsOldest_congr s.index _ s.nodes _ happ.1 happ.2 hids
    | some old =>
      have happ :
          (applyChecked s ev (.retireClaim cid)).index.nodeIdsOldest = s.index.nodeIdsOldest ∧
            (applyChecked s ev (.retireClaim cid)).nodes = s.nodes := by
        unfold applyChecked
        simp [hQ, noteEvent_nodeIdsOldest, noteClaim_nodeIdsOldest, sealChanges_nodeIdsOldest]
      exact nodeIdsOldest_congr s.index _ s.nodes _ happ.1 happ.2 hids
  | transferClaim oldCid newHolder newExp newCid =>
    cases hQ : claimLeaseQ { s with events := s.events ++ [ev], index := noteEvent s.index ev } oldCid with
    | none =>
      have happ :
          (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).index.nodeIdsOldest =
              s.index.nodeIdsOldest ∧
            (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).nodes = s.nodes := by
        unfold applyChecked
        simp [hQ, noteEvent_nodeIdsOldest]
      exact nodeIdsOldest_congr s.index _ s.nodes _ happ.1 happ.2 hids
    | some old =>
      have happ :
          (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).index.nodeIdsOldest =
              s.index.nodeIdsOldest ∧
            (applyChecked s ev (.transferClaim oldCid newHolder newExp newCid)).nodes = s.nodes := by
        unfold applyChecked
        simp [hQ, noteEvent_nodeIdsOldest, noteClaim_nodeIdsOldest, sealChanges_nodeIdsOldest]
      exact nodeIdsOldest_congr s.index _ s.nodes _ happ.1 happ.2 hids

theorem indexedTrace_nodeIdsOldest (t0 : Timestamp) (ops : List (Timestamp × WriteOp))
    (s : RecState) (h : IndexedTrace t0 ops s) :
    NodeIdsOldestRepresent s.index s.nodes := by
  induction h with
  | genesis =>
    exact genesis_nodeIdsOldest_represent t0
  | step ops s now op eid g' hs hstep ih =>
    have hr := indexedTrace_represents t0 ops s hs
    exact applyChecked_preserves_nodeIdsOldest s now op hr.1 ih

theorem indexedTrace_unclaimed_queries (t0 : Timestamp) (ops : List (Timestamp × WriteOp))
    (s : RecState) (h : IndexedTrace t0 ops s)
    (allOf noneOf : List Kind) (now : Timestamp) (limit : Nat) :
    unclaimedNodesQ s allOf noneOf now limit =
      (toCore s).unclaimedNodes allOf noneOf now limit := by
  have hr := indexedTrace_represents t0 ops s h
  exact unclaimedNodesQ_eq_core s hr.2 hr.1 (indexedTrace_carriedKinds t0 ops s h)
    (indexedTrace_nodeIdsOldest t0 ops s h) allOf noneOf now limit

theorem checkTrace_unclaimed_queries (t0 : Timestamp) (ops : List (Timestamp × WriteOp))
    (s : RecState) (h : CheckTrace t0 ops s)
    (allOf noneOf : List Kind) (now : Timestamp) (limit : Nat) :
    unclaimedNodesQ s allOf noneOf now limit =
      (toCore s).unclaimedNodes allOf noneOf now limit :=
  indexedTrace_unclaimed_queries t0 ops s (checkTrace_to_indexed t0 ops s h)
    allOf noneOf now limit

theorem checkTrace_remaining_queries (t0 : Timestamp) (ops : List (Timestamp × WriteOp))
    (s : RecState) (h : CheckTrace t0 ops s) :
    (∀ now, activeClaimsQ s now = (toCore s).activeClaims now) ∧
      (∀ eid, activeEdgeQ s eid = (toCore s).edgeById eid) ∧
        (∀ nid now, activeLeaseQ s nid now = (toCore s).leaseOn nid now) ∧
          (∀ nid k, carriesQ s nid k = (toCore s).carries nid k) ∧
            (∀ allOf noneOf nid, matchesKindsQ s allOf noneOf nid =
              (toCore s).matchesKinds allOf noneOf nid) ∧
              (∀ allOf noneOf limit, nodesByKindsQ s allOf noneOf limit =
                (toCore s).nodesByKinds allOf noneOf limit) ∧
                activeVocabularyQ s = (toCore s).activeVocabulary ∧
                  (∀ nid, nodeHistoryQ s nid = (toCore s).nodeHistory nid) ∧
                    (∀ nid, claimHistoryQ s nid = (toCore s).claimHistory nid) ∧
                      (∀ after limit, eventsAfterQ s after limit =
                        (toCore s).eventsAfter after limit) :=
  indexedTrace_remaining_queries t0 ops s (checkTrace_to_indexed t0 ops s h)

end GraphIndexSpec
