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

def toCore (s : RecState) : GraphState :=
  { events := s.events.reverse
    vocab := vocabWire s.vocab
    nodes := s.nodes.reverse
    edges := s.edges.reverse
    claims := s.claims.reverse }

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
  let activeNodeRows := pickedNodes.2.1.reverse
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
    s.edges.zipIdx.reverse.foldl
      (fun (seen, rows, froms, tos) p =>
        if listContains retiredEdges p.1.edgeId || seen.contains p.1.edgeId then
          (seen, rows, froms, tos)
        else if nodeActive p.1.srcNodeId && nodeActive p.1.dstNodeId then
          (p.1.edgeId :: seen, p.2 :: rows, pushListMap froms p.1.srcNodeId p.2,
            pushListMap tos p.1.dstNodeId p.2)
        else
          (p.1.edgeId :: seen, rows, froms, tos))
      ([], [], [], [])
  let activeEdges :=
    LiveSlots.reindex { rows := pickedEdges.2.1.reverse, live := [], pos := [] } (edgeSlotKey s.edges)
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
  let leaseLive := fun row =>
    row.kind == kLease && !listContains retiredClaims row.claimId &&
      !listContains retiredNodes row.nodeId
  let pickedLeases :=
    s.claims.zipIdx.reverse.foldl
      (fun (rows, byNode) p =>
        if leaseLive p.1 then
          (p.2 :: rows, pushListMap byNode p.1.nodeId p.2)
        else
          (rows, byNode))
      ([], [])
  let liveLeases :=
    LiveSlots.reindex { rows := pickedLeases.1.reverse, live := [], pos := [] } (leaseSlotKey s.claims)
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

def retireNodeIndex (idx : GraphIndex) (nodes : List NodeRow) (edges : List EdgeRow)
    (claims : List ClaimRow) (nid : NodeId) : GraphIndex :=
  let retiredNodes := setInsert idx.retiredNodes nid
  let rows := (mapLookup idx.activeNodesById nid).getD []
  let activeNodes :=
    (rows.foldl
        (fun slots i =>
          match nodeSlotKey nodes i with
          | some key => slots.tombstone key
          | none => slots)
        idx.activeNodes).compact (nodeSlotKey nodes)
  let leaseRows := (mapLookup idx.leasesByNode nid).getD []
  let liveLeases :=
    (leaseRows.foldl
        (fun slots i =>
          match listGet? claims i with
          | some row => slots.tombstone row.claimId
          | none => slots)
        idx.liveLeases).compact (leaseSlotKey claims)
  { idx with
    retiredNodes
    activeNodes
    activeNodesById := mapRemove idx.activeNodesById nid
    liveLeases
    leasesByNode := mapRemove idx.leasesByNode nid }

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

theorem rebuild_empty_nodes_wf (s : RecState) (h : s.nodes = []) :
    (rebuildIndex s).activeNodes.rows = [] := by
  simp [rebuildIndex, h, LiveSlots.reindex, LiveSlots.empty]

end GraphIndexSpec
