import GraphBridge
import R1Rules
set_option linter.unusedSimpArgs false

namespace RevisedAlgebra

open EventLogSpec (encodeU64 decodeU64 decodeU64_encode)
open GraphBridge (decodeU64_sound)
open GraphBridge (encodeString decodeString encodeOptString decodeOptString encodeTs decodeTs
  strBytes strFits optStrFits tsFits u32Max decodeString_encode decodeString_sound
  decodeOptString_encode decodeOptString_sound decodeTs_encode decodeTs_sound)

abbrev Bytes := List UInt8

inductive Record where
  | genesis
  | op (o : Op KindName)
  deriving DecidableEq, Repr

def encodeRecord : Record → Bytes
  | .genesis => [0x10]
  | .op (.addKind k) => 0x11 :: encodeString k
  | .op (.retireKind k) => 0x12 :: encodeString k
  | .op (.createNode k v) => 0x13 :: encodeString k ++ encodeOptString v
  | .op (.labelNode n k v) => 0x14 :: encodeU64 n ++ encodeString k ++ encodeOptString v
  | .op (.retireNode n) => 0x15 :: encodeU64 n
  | .op (.createEdge a b k) => 0x16 :: encodeU64 a ++ encodeU64 b ++ encodeString k
  | .op (.labelEdge e k) => 0x17 :: encodeU64 e ++ encodeString k
  | .op (.retireEdge e) => 0x18 :: encodeU64 e
  | .op (.acquireClaim n h x) => 0x19 :: encodeU64 n ++ encodeString h ++ encodeTs x
  | .op (.retireClaim c) => 0x1A :: encodeU64 c
  | .op (.transferClaim o h x) => 0x1B :: encodeU64 o ++ encodeString h ++ encodeTs x

abbrev Parser (α : Type) := Bytes → Option (α × Bytes)

def decodeBody (tag : UInt8) (r : Bytes) : Option (Record × Bytes) :=
  if tag = 0x10 then some (.genesis, r)
  else if tag = 0x11 then (decodeString r).map fun p => (.op (.addKind p.1), p.2)
  else if tag = 0x12 then (decodeString r).map fun p => (.op (.retireKind p.1), p.2)
  else if tag = 0x13 then
    (decodeString r).bind fun k => (decodeOptString k.2).map fun v =>
      (.op (.createNode k.1 v.1), v.2)
  else if tag = 0x14 then
    (decodeU64 r).bind fun n => (decodeString n.2).bind fun k => (decodeOptString k.2).map fun v =>
      (.op (.labelNode n.1 k.1 v.1), v.2)
  else if tag = 0x15 then (decodeU64 r).map fun p => (.op (.retireNode p.1), p.2)
  else if tag = 0x16 then
    (decodeU64 r).bind fun a => (decodeU64 a.2).bind fun b => (decodeString b.2).map fun k =>
      (.op (.createEdge a.1 b.1 k.1), k.2)
  else if tag = 0x17 then
    (decodeU64 r).bind fun e => (decodeString e.2).map fun k => (.op (.labelEdge e.1 k.1), k.2)
  else if tag = 0x18 then (decodeU64 r).map fun p => (.op (.retireEdge p.1), p.2)
  else if tag = 0x19 then
    (decodeU64 r).bind fun n => (decodeString n.2).bind fun h => (decodeTs h.2).map fun x =>
      (.op (.acquireClaim n.1 h.1 x.1), x.2)
  else if tag = 0x1A then (decodeU64 r).map fun p => (.op (.retireClaim p.1), p.2)
  else if tag = 0x1B then
    (decodeU64 r).bind fun o => (decodeString o.2).bind fun h => (decodeTs h.2).map fun x =>
      (.op (.transferClaim o.1 h.1 x.1), x.2)
  else none

def decodeRecord (bs : Bytes) : Option Record :=
  if maxPayload < bs.length then none
  else
    match bs with
    | [] => none
    | tag :: r =>
      match decodeBody tag r with
      | some (rec, []) => some rec
      | _ => none

def recordSize : Record → Nat
  | .genesis => genesisPayloadBytes
  | .op o => opSize o

def Record.inRange : Record → Prop
  | .op (.acquireClaim _ _ x) => tsFits x = true
  | .op (.transferClaim _ _ x) => tsFits x = true
  | _ => True

theorem strBytes_length (s : String) : (strBytes s).length = s.utf8ByteSize := by
  show s.toUTF8.data.toList.length = _
  rw [Array.length_toList]
  rfl

theorem encodeString_length (s : String) : (encodeString s).length = textSize s := by
  simp [encodeString, textSize, strBytes_length, EventLogSpec.encodeU32_length]

theorem encodeOptString_length (v : Option String) : (encodeOptString v).length = valueSize v := by
  cases v <;> simp [encodeOptString, valueSize, encodeString_length, Nat.add_comm]

theorem encodeTs_length (t : Timestamp) : (encodeTs t).length = 8 := by
  simp [encodeTs, EventLogSpec.encodeI64_length]

theorem encodeRecord_length (r : Record) : (encodeRecord r).length = recordSize r := by
  rcases r with _ | o
  · rfl
  · cases o <;>
      simp [encodeRecord, recordSize, opSize, encodeString_length, encodeOptString_length,
        encodeTs_length, EventLogSpec.encodeU64_length] <;> omega

theorem textFits (s : String) (n : Nat) (hn : n ≤ maxPayload) (h : textSize s ≤ n) :
    strFits s = true := by
  have := maxPayload_value
  simp only [strFits, decide_eq_true_eq, strBytes_length, u32Max]
  unfold textSize at h
  omega

theorem valueFits (v : Option String) (n : Nat) (hn : n ≤ maxPayload) (h : valueSize v ≤ n) :
    optStrFits v = true := by
  cases v with
  | none => rfl
  | some s => exact textFits s n hn (by simp only [valueSize] at h; omega)

theorem decode_encode (r : Record) (size : recordSize r ≤ maxPayload) (range : r.inRange) :
    decodeRecord (encodeRecord r) = some r := by
  have hlen : ¬ maxPayload < (encodeRecord r).length := by
    rw [encodeRecord_length]; exact Nat.not_lt.mpr size
  have fit : ∀ s, textSize s ≤ recordSize r → strFits s = true := fun s h => textFits s _ size h
  have fitv : ∀ v, valueSize v ≤ recordSize r → optStrFits v = true := fun v h => valueFits v _ size h
  unfold decodeRecord
  rw [ite_eq_right hlen]
  rcases r with _ | o
  · rfl
  · cases o with
    | addKind k =>
      have h1 := fit k (by simp [recordSize, opSize])
      have := decodeString_encode k h1 []
      simp only [List.append_nil] at this
      simp [encodeRecord, decodeBody, this]
    | retireKind k =>
      have h1 := fit k (by simp [recordSize, opSize])
      have := decodeString_encode k h1 []
      simp only [List.append_nil] at this
      simp [encodeRecord, decodeBody, this]
    | createNode k v =>
      have h2 := fit k (by simp [recordSize, opSize]; omega)
      have h3 := decodeOptString_encode v (fitv v (by simp [recordSize, opSize])) []
      simp only [List.append_nil] at h3
      simp [encodeRecord, decodeBody, decodeString_encode _ h2, h3]
    | labelNode n k v =>
      have h2 := fit k (by simp [recordSize, opSize]; omega)
      have h3 := decodeOptString_encode v (fitv v (by simp [recordSize, opSize])) []
      simp only [List.append_nil] at h3
      simp [encodeRecord, decodeBody, decodeU64_encode, decodeString_encode _ h2, h3]
    | retireNode n =>
      have h1 := decodeU64_encode n []
      simp only [List.append_nil] at h1
      simp [encodeRecord, decodeBody, h1]
    | createEdge a b k =>
      have h2 := decodeString_encode k (fit k (by simp [recordSize, opSize])) []
      simp only [List.append_nil] at h2
      simp [encodeRecord, decodeBody, decodeU64_encode, h2]
    | labelEdge e k =>
      have h2 := decodeString_encode k (fit k (by simp [recordSize, opSize])) []
      simp only [List.append_nil] at h2
      simp [encodeRecord, decodeBody, decodeU64_encode, h2]
    | retireEdge e =>
      have h1 := decodeU64_encode e []
      simp only [List.append_nil] at h1
      simp [encodeRecord, decodeBody, h1]
    | acquireClaim n h x =>
      have h2 := fit h (by simp [recordSize, opSize]; omega)
      have h3 := decodeTs_encode x range []
      simp only [List.append_nil] at h3
      simp [encodeRecord, decodeBody, decodeU64_encode, decodeString_encode _ h2, h3]
    | retireClaim c =>
      have h1 := decodeU64_encode c []
      simp only [List.append_nil] at h1
      simp [encodeRecord, decodeBody, h1]
    | transferClaim o h x =>
      have h2 := fit h (by simp [recordSize, opSize]; omega)
      have h3 := decodeTs_encode x range []
      simp only [List.append_nil] at h3
      simp [encodeRecord, decodeBody, decodeU64_encode, decodeString_encode _ h2, h3]

theorem encode_decode (bs : Bytes) (r : Record) (h : decodeRecord bs = some r) :
    encodeRecord r = bs ∧ recordSize r ≤ maxPayload ∧ r.inRange := by
  have core : encodeRecord r = bs ∧ r.inRange := by
    unfold decodeRecord at h
    split at h
    · cases h
    · cases bs with
      | nil => cases h
      | cons tag body =>
        simp only at h
        split at h
        · rename_i rec hb
          cases h
          unfold decodeBody at hb
          by_cases t : tag = 0x10
          · rw [ite_eq_left t] at hb
            simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
              Option.some.injEq] at hb
            obtain ⟨rfl, rfl⟩ := hb; subst_vars; exact ⟨rfl, trivial⟩
          rw [ite_eq_right t] at hb
          clear t
          by_cases t : tag = 0x11
          · rw [ite_eq_left t] at hb
            simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
              Option.some.injEq] at hb
            obtain ⟨⟨k, r⟩, h1, rfl, rfl⟩ := hb
            have e1 := (decodeString_sound _ _ _ h1).1
            subst_vars; exact ⟨by simp [encodeRecord], trivial⟩
          rw [ite_eq_right t] at hb
          clear t
          by_cases t : tag = 0x12
          · rw [ite_eq_left t] at hb
            simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
              Option.some.injEq] at hb
            obtain ⟨⟨k, r⟩, h1, rfl, rfl⟩ := hb
            have e1 := (decodeString_sound _ _ _ h1).1
            subst_vars; exact ⟨by simp [encodeRecord], trivial⟩
          rw [ite_eq_right t] at hb
          clear t
          by_cases t : tag = 0x13
          · rw [ite_eq_left t] at hb
            simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
              Option.some.injEq] at hb
            obtain ⟨⟨k, r1⟩, h1, ⟨v, r2⟩, h2, rfl, rfl⟩ := hb
            have e1 := (decodeString_sound _ _ _ h1).1
            have e2 := (decodeOptString_sound _ _ _ h2).1
            subst_vars; exact ⟨by simp [encodeRecord], trivial⟩
          rw [ite_eq_right t] at hb
          clear t
          by_cases t : tag = 0x14
          · rw [ite_eq_left t] at hb
            simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
              Option.some.injEq] at hb
            obtain ⟨⟨n, r1⟩, h1, ⟨k, r2⟩, h2, ⟨v, r3⟩, h3, rfl, rfl⟩ := hb
            have e1 := decodeU64_sound _ _ _ h1
            have e2 := (decodeString_sound _ _ _ h2).1
            have e3 := (decodeOptString_sound _ _ _ h3).1
            subst_vars; exact ⟨by simp [encodeRecord], trivial⟩
          rw [ite_eq_right t] at hb
          clear t
          by_cases t : tag = 0x15
          · rw [ite_eq_left t] at hb
            simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
              Option.some.injEq] at hb
            obtain ⟨⟨n, r⟩, h1, rfl, rfl⟩ := hb
            have e1 := decodeU64_sound _ _ _ h1
            subst_vars; exact ⟨by simp [encodeRecord], trivial⟩
          rw [ite_eq_right t] at hb
          clear t
          by_cases t : tag = 0x16
          · rw [ite_eq_left t] at hb
            simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
              Option.some.injEq] at hb
            obtain ⟨⟨a, r1⟩, h1, ⟨b, r2⟩, h2, ⟨k, r3⟩, h3, rfl, rfl⟩ := hb
            have e1 := decodeU64_sound _ _ _ h1
            have e2 := decodeU64_sound _ _ _ h2
            have e3 := (decodeString_sound _ _ _ h3).1
            subst_vars; exact ⟨by simp [encodeRecord], trivial⟩
          rw [ite_eq_right t] at hb
          clear t
          by_cases t : tag = 0x17
          · rw [ite_eq_left t] at hb
            simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
              Option.some.injEq] at hb
            obtain ⟨⟨e, r1⟩, h1, ⟨k, r2⟩, h2, rfl, rfl⟩ := hb
            have e1 := decodeU64_sound _ _ _ h1
            have e2 := (decodeString_sound _ _ _ h2).1
            subst_vars; exact ⟨by simp [encodeRecord], trivial⟩
          rw [ite_eq_right t] at hb
          clear t
          by_cases t : tag = 0x18
          · rw [ite_eq_left t] at hb
            simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
              Option.some.injEq] at hb
            obtain ⟨⟨e, r⟩, h1, rfl, rfl⟩ := hb
            have e1 := decodeU64_sound _ _ _ h1
            subst_vars; exact ⟨by simp [encodeRecord], trivial⟩
          rw [ite_eq_right t] at hb
          clear t
          by_cases t : tag = 0x19
          · rw [ite_eq_left t] at hb
            simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
              Option.some.injEq] at hb
            obtain ⟨⟨o, r1⟩, h1, ⟨a, r2⟩, h2, ⟨x, r3⟩, h3, rfl, rfl⟩ := hb
            have e1 := decodeU64_sound _ _ _ h1
            have e2 := (decodeString_sound _ _ _ h2).1
            have e3 := decodeTs_sound _ _ _ h3
            have e4 := e3.1
            exact ⟨by simp only at e1 e2 e4; subst_vars; simp [encodeRecord], e3.2⟩
          rw [ite_eq_right t] at hb
          clear t
          by_cases t : tag = 0x1A
          · rw [ite_eq_left t] at hb
            simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
              Option.some.injEq] at hb
            obtain ⟨⟨c, r⟩, h1, rfl, rfl⟩ := hb
            have e1 := decodeU64_sound _ _ _ h1
            subst_vars; exact ⟨by simp [encodeRecord], trivial⟩
          rw [ite_eq_right t] at hb
          clear t
          by_cases t : tag = 0x1B
          · rw [ite_eq_left t] at hb
            simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
              Option.some.injEq] at hb
            obtain ⟨⟨o, r1⟩, h1, ⟨a, r2⟩, h2, ⟨x, r3⟩, h3, rfl, rfl⟩ := hb
            have e1 := decodeU64_sound _ _ _ h1
            have e2 := (decodeString_sound _ _ _ h2).1
            have e3 := decodeTs_sound _ _ _ h3
            have e4 := e3.1
            exact ⟨by simp only at e1 e2 e4; subst_vars; simp [encodeRecord], e3.2⟩
          rw [ite_eq_right t] at hb
          cases hb
        · cases h
  refine ⟨core.1, ?_, core.2⟩
  rw [← encodeRecord_length, core.1]
  unfold decodeRecord at h
  split at h
  · cases h
  · omega

theorem encodable_iff_decodes (r : Record) :
    decodeRecord (encodeRecord r) = some r ↔ recordSize r ≤ maxPayload ∧ r.inRange :=
  ⟨fun h => (encode_decode _ _ h).2, fun h => decode_encode r h.1 h.2⟩

theorem tsFits_of_range (t : Timestamp) (low : minTime ≤ t) (high : t ≤ maxTime) :
    tsFits t = true := by
  simp only [tsFits, beq_iff_eq]
  exact Int64.toInt_ofInt_of_le low (Int.lt_of_le_of_lt high (by decide))

theorem inRange_of_expiryFits (o : Op KindName) (h : expiryFits o = true) :
    (Record.op o).inRange := by
  cases o with
  | acquireClaim _ _ x =>
    have := of_decide_eq_true h
    exact tsFits_of_range x this.1 this.2
  | transferClaim _ _ x =>
    have := of_decide_eq_true h
    exact tsFits_of_range x this.1 this.2
  | _ => trivial

theorem v1_payload_refused (w : GraphStoreSpec.WriteOp) :
    decodeRecord (GraphBridge.encodeGraphOp w) = none := by
  unfold decodeRecord
  split
  · rfl
  · cases w <;> simp [GraphBridge.encodeGraphOp, decodeBody]

theorem v2_payload_undecodable_in_v1 (r : Record) :
    GraphBridge.decodeGraphOp (encodeRecord r) = none := by
  rcases r with _ | o
  · simp [encodeRecord, GraphBridge.decodeGraphOp, GraphBridge.decodeGraphOpRest]
  · cases o <;> simp [encodeRecord, GraphBridge.decodeGraphOp, GraphBridge.decodeGraphOpRest]

theorem trailing_bytes_refused (r : Record) (extra : Bytes) (h : extra ≠ []) :
    decodeRecord (encodeRecord r ++ extra) ≠ some r := by
  intro hd
  have := (encode_decode _ _ hd).1
  exact h (by simpa using this)

theorem recordHeader_real (e : EventLogSpec.Event) :
    (EventLogSpec.encodeRecord e).length = recordHeaderBytes + e.payload.length := by
  simp [EventLogSpec.encodeRecord, EventLogSpec.encodeU64_length, EventLogSpec.encodeI64_length,
    EventLogSpec.encodeU32_length, recordHeaderBytes]
  omega

theorem genesis_frame_fits_iff (e₁ e₂ : EventLogSpec.Event)
    (first : e₁.payload = encodeRecord .genesis) :
    (EventLogSpec.frameBody [e₁, e₂]).length ≤ EventLogSpec.maxFrameLen ↔
      e₂.payload.length ≤ maxPayload := by
  have h1 := recordHeader_real e₁
  have h2 := recordHeader_real e₂
  have h3 := maxPayload_value
  have h4 : e₁.payload.length = 1 := by rw [first]; rfl
  have h5 : EventLogSpec.maxFrameLen = 16777216 := rfl
  simp only [EventLogSpec.frameBody, EventLogSpec.encodeRecords, List.length_append,
    List.append_nil, EventLogSpec.encodeU32_length, h1, h2, h3, h4, h5, recordHeaderBytes]
  omega

end RevisedAlgebra
