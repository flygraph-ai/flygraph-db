import GraphBridge
import R1Rules
set_option linter.unusedSimpArgs false

namespace RevisedAlgebra

open GraphBridge (encodeString decodeString encodeOptString decodeOptString encodeTs decodeTs
  strBytes strFits optStrFits tsFits u32Max decodeString_encode decodeString_sound
  decodeOptString_encode decodeOptString_sound decodeTs_encode decodeTs_sound)

abbrev Bytes := List UInt8

inductive Record where
  | genesis
  | op (o : Op UserKind)
  deriving DecidableEq, Repr

def encodeRecord : Record → Bytes
  | .genesis => [0x10]
  | .op (.addKind k) => 0x11 :: encodeString k.name
  | .op (.retireKind k) => 0x12 :: encodeString k.name
  | .op (.labelNode n k v) => 0x13 :: encodeString n ++ encodeString k.name ++ encodeOptString v
  | .op (.retireNode n) => 0x14 :: encodeString n
  | .op (.linkEdge e a b k) =>
    0x15 :: encodeString e ++ encodeString a ++ encodeString b ++ encodeString k.name
  | .op (.retireEdge e a b) => 0x16 :: encodeString e ++ encodeString a ++ encodeString b
  | .op (.acquireClaim n h x c) =>
    0x17 :: encodeString n ++ encodeString h ++ encodeTs x ++ encodeString c
  | .op (.retireClaim c) => 0x18 :: encodeString c
  | .op (.transferClaim o h x c) =>
    0x19 :: encodeString o ++ encodeString h ++ encodeTs x ++ encodeString c

abbrev Parser (α : Type) := Bytes → Option (α × Bytes)

def decodeKind : Parser UserKind := fun bs =>
  (decodeString bs).bind fun p => (UserKind.parse p.1).map fun k => (k, p.2)

def decodeBody (tag : UInt8) (r : Bytes) : Option (Record × Bytes) :=
  if tag = 0x10 then some (.genesis, r)
  else if tag = 0x11 then (decodeKind r).map fun p => (.op (.addKind p.1), p.2)
  else if tag = 0x12 then (decodeKind r).map fun p => (.op (.retireKind p.1), p.2)
  else if tag = 0x13 then
    (decodeString r).bind fun n => (decodeKind n.2).bind fun k => (decodeOptString k.2).map fun v =>
      (.op (.labelNode n.1 k.1 v.1), v.2)
  else if tag = 0x14 then (decodeString r).map fun p => (.op (.retireNode p.1), p.2)
  else if tag = 0x15 then
    (decodeString r).bind fun e => (decodeString e.2).bind fun a => (decodeString a.2).bind fun b =>
      (decodeKind b.2).map fun k => (.op (.linkEdge e.1 a.1 b.1 k.1), k.2)
  else if tag = 0x16 then
    (decodeString r).bind fun e => (decodeString e.2).bind fun a => (decodeString a.2).map fun b =>
      (.op (.retireEdge e.1 a.1 b.1), b.2)
  else if tag = 0x17 then
    (decodeString r).bind fun n => (decodeString n.2).bind fun h => (decodeTs h.2).bind fun x =>
      (decodeString x.2).map fun c => (.op (.acquireClaim n.1 h.1 x.1 c.1), c.2)
  else if tag = 0x18 then (decodeString r).map fun p => (.op (.retireClaim p.1), p.2)
  else if tag = 0x19 then
    (decodeString r).bind fun o => (decodeString o.2).bind fun h => (decodeTs h.2).bind fun x =>
      (decodeString x.2).map fun c => (.op (.transferClaim o.1 h.1 x.1 c.1), c.2)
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
  | .op (.acquireClaim _ _ x _) => tsFits x = true
  | .op (.transferClaim _ _ x _) => tsFits x = true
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
        encodeTs_length] <;> omega

theorem parse_name (k : UserKind) : UserKind.parse k.name = some k := by
  simp [UserKind.parse, k.ok]

theorem parse_some (s : String) (k : UserKind) (h : UserKind.parse s = some k) : k.name = s := by
  unfold UserKind.parse at h
  split at h
  · cases h; rfl
  · cases h

theorem textFits (s : String) (n : Nat) (hn : n ≤ maxPayload) (h : textSize s ≤ n) :
    strFits s = true := by
  have := maxPayload_value
  simp only [strFits, decide_eq_true_eq, strBytes_length, u32Max]
  unfold textSize at h
  omega

theorem decodeKind_encode (k : UserKind) (h : strFits k.name = true) (rest : Bytes) :
    decodeKind (encodeString k.name ++ rest) = some (k, rest) := by
  simp [decodeKind, decodeString_encode _ h, parse_name]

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
      have h1 := fit k.name (by simp [recordSize, opSize])
      have := decodeKind_encode k h1 []
      simp only [List.append_nil] at this
      simp [encodeRecord, decodeBody, this]
    | retireKind k =>
      have h1 := fit k.name (by simp [recordSize, opSize])
      have := decodeKind_encode k h1 []
      simp only [List.append_nil] at this
      simp [encodeRecord, decodeBody, this]
    | labelNode n k v =>
      have h1 := fit n (by simp [recordSize, opSize]; omega)
      have h2 := fit k.name (by simp [recordSize, opSize]; omega)
      have h3 := decodeOptString_encode v (fitv v (by simp [recordSize, opSize])) []
      simp only [List.append_nil] at h3
      simp [encodeRecord, decodeBody, decodeString_encode _ h1, decodeKind_encode _ h2, h3]
    | retireNode n =>
      have h1 := decodeString_encode n (fit n (by simp [recordSize, opSize])) []
      simp only [List.append_nil] at h1
      simp [encodeRecord, decodeBody, h1]
    | linkEdge e a b k =>
      have h1 := fit e (by simp [recordSize, opSize]; omega)
      have h2 := fit a (by simp [recordSize, opSize]; omega)
      have h3 := fit b (by simp [recordSize, opSize]; omega)
      have h4 := decodeKind_encode k (fit k.name (by simp [recordSize, opSize])) []
      simp only [List.append_nil] at h4
      simp [encodeRecord, decodeBody, decodeString_encode _ h1, decodeString_encode _ h2,
        decodeString_encode _ h3, h4]
    | retireEdge e a b =>
      have h1 := fit e (by simp [recordSize, opSize]; omega)
      have h2 := fit a (by simp [recordSize, opSize]; omega)
      have h3 := decodeString_encode b (fit b (by simp [recordSize, opSize])) []
      simp only [List.append_nil] at h3
      simp [encodeRecord, decodeBody, decodeString_encode _ h1, decodeString_encode _ h2, h3]
    | acquireClaim n h x c =>
      have h1 := fit n (by simp [recordSize, opSize]; omega)
      have h2 := fit h (by simp [recordSize, opSize]; omega)
      have h3 := decodeString_encode c (fit c (by simp [recordSize, opSize])) []
      simp only [List.append_nil] at h3
      simp [encodeRecord, decodeBody, decodeString_encode _ h1, decodeString_encode _ h2,
        decodeTs_encode x range, h3]
    | retireClaim c =>
      have h1 := decodeString_encode c (fit c (by simp [recordSize, opSize])) []
      simp only [List.append_nil] at h1
      simp [encodeRecord, decodeBody, h1]
    | transferClaim o h x c =>
      have h1 := fit o (by simp [recordSize, opSize]; omega)
      have h2 := fit h (by simp [recordSize, opSize]; omega)
      have h3 := decodeString_encode c (fit c (by simp [recordSize, opSize])) []
      simp only [List.append_nil] at h3
      simp [encodeRecord, decodeBody, decodeString_encode _ h1, decodeString_encode _ h2,
        decodeTs_encode x range, h3]

theorem decodeKind_sound (bs : Bytes) (k : UserKind) (rest : Bytes)
    (h : decodeKind bs = some (k, rest)) : bs = encodeString k.name ++ rest := by
  simp only [decodeKind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨s, r⟩, h1, k', h2, rfl, rfl⟩ := h
  rw [parse_some _ _ h2]
  exact (decodeString_sound _ _ _ h1).1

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
          repeat' split at hb
          all_goals
            simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
              Option.some.injEq, reduceCtorEq] at hb
          · obtain ⟨rfl, rfl⟩ := hb; subst_vars; exact ⟨rfl, trivial⟩
          · obtain ⟨⟨k, r⟩, h1, rfl, rfl⟩ := hb
            have e1 := decodeKind_sound _ _ _ h1
            subst_vars; exact ⟨by simp [encodeRecord], trivial⟩
          · obtain ⟨⟨k, r⟩, h1, rfl, rfl⟩ := hb
            have e1 := decodeKind_sound _ _ _ h1
            subst_vars; exact ⟨by simp [encodeRecord], trivial⟩
          · obtain ⟨⟨n, r1⟩, h1, ⟨k, r2⟩, h2, ⟨v, r3⟩, h3, rfl, rfl⟩ := hb
            have e1 := (decodeString_sound _ _ _ h1).1
            have e2 := decodeKind_sound _ _ _ h2
            have e3 := (decodeOptString_sound _ _ _ h3).1
            subst_vars; exact ⟨by simp [encodeRecord], trivial⟩
          · obtain ⟨⟨k, r⟩, h1, rfl, rfl⟩ := hb
            have e1 := (decodeString_sound _ _ _ h1).1
            subst_vars; exact ⟨by simp [encodeRecord], trivial⟩
          · obtain ⟨⟨e, r1⟩, h1, ⟨a, r2⟩, h2, ⟨b, r3⟩, h3, ⟨k, r4⟩, h4, rfl, rfl⟩ := hb
            have e1 := (decodeString_sound _ _ _ h1).1
            have e2 := (decodeString_sound _ _ _ h2).1
            have e3 := (decodeString_sound _ _ _ h3).1
            have e4 := decodeKind_sound _ _ _ h4
            subst_vars; exact ⟨by simp [encodeRecord], trivial⟩
          · obtain ⟨⟨e, r1⟩, h1, ⟨a, r2⟩, h2, ⟨b, r3⟩, h3, rfl, rfl⟩ := hb
            have e1 := (decodeString_sound _ _ _ h1).1
            have e2 := (decodeString_sound _ _ _ h2).1
            have e3 := (decodeString_sound _ _ _ h3).1
            subst_vars; exact ⟨by simp [encodeRecord], trivial⟩
          · obtain ⟨⟨e, r1⟩, h1, ⟨a, r2⟩, h2, ⟨x, r3⟩, h3, ⟨k, r4⟩, h4, rfl, rfl⟩ := hb
            have e1 := (decodeString_sound _ _ _ h1).1
            have e2 := (decodeString_sound _ _ _ h2).1
            have e3 := decodeTs_sound _ _ _ h3
            have e4 := (decodeString_sound _ _ _ h4).1
            have e5 := e3.1
            exact ⟨by simp only at e1 e2 e4 e5; subst_vars; simp [encodeRecord], e3.2⟩
          · obtain ⟨⟨k, r⟩, h1, rfl, rfl⟩ := hb
            have e1 := (decodeString_sound _ _ _ h1).1
            subst_vars; exact ⟨by simp [encodeRecord], trivial⟩
          · obtain ⟨⟨e, r1⟩, h1, ⟨a, r2⟩, h2, ⟨x, r3⟩, h3, ⟨k, r4⟩, h4, rfl, rfl⟩ := hb
            have e1 := (decodeString_sound _ _ _ h1).1
            have e2 := (decodeString_sound _ _ _ h2).1
            have e3 := decodeTs_sound _ _ _ h3
            have e4 := (decodeString_sound _ _ _ h4).1
            have e5 := e3.1
            exact ⟨by simp only at e1 e2 e4 e5; subst_vars; simp [encodeRecord], e3.2⟩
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
