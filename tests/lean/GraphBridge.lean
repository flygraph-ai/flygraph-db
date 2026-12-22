import Reader
import FlygraphCore

set_option maxRecDepth 100000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

namespace GraphBridge

open EventLogSpec
open GraphStoreSpec

def u32Max : Nat := 4294967296

def u64Max : Nat := 2 ^ 64

def strBytes (s : String) : Bytes :=
  s.toUTF8.data.toList

def strFits (s : String) : Bool :=
  decide ((strBytes s).length < u32Max)

def natFits (n : Nat) : Bool :=
  decide (n < u64Max)

def tsFits (t : Timestamp) : Bool :=
  t.toInt64.toInt == t

theorem strBytes_toByteArray (s : String) : (strBytes s).toByteArray = s.toUTF8 := by
  apply ByteArray.ext
  simp [strBytes, List.data_toByteArray]

theorem string_fromUTF8_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  unfold String.fromUTF8? String.toUTF8 String.fromUTF8
  simp [s.isValidUTF8]

theorem nat_toUInt64_toNat (n : Nat) (h : n < u64Max) : n.toUInt64.toNat = n := by
  rw [Nat.toUInt64, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

theorem ts_roundtrip (t : Timestamp) (h : tsFits t = true) : t.toInt64.toInt = t := by
  simpa [tsFits] using h

theorem pack_toNat (b0 b1 b2 b3 : UInt8) :
    (packU32 b0 b1 b2 b3).toNat =
      b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 := by
  simp [packU32, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.shiftLeft_eq]
  have ha0 : b0.toNat < 256 := b0.toNat_lt
  have ha1 : b1.toNat < 256 := b1.toNat_lt
  have ha2 : b2.toNat < 256 := b2.toNat_lt
  have ha3 : b3.toNat < 256 := b3.toNat_lt
  have hmod1 : b1.toNat * 256 % 4294967296 = b1.toNat * 256 := Nat.mod_eq_of_lt (by omega)
  have hmod2 : b2.toNat * 65536 % 4294967296 = b2.toNat * 65536 := Nat.mod_eq_of_lt (by omega)
  have hmod3 : b3.toNat * 16777216 % 4294967296 = b3.toNat * 16777216 := Nat.mod_eq_of_lt (by omega)
  rw [hmod1, hmod2, hmod3]
  have h01 : b0.toNat ||| b1.toNat * 256 = b0.toNat + b1.toNat * 256 := by
    have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (b := b0.toNat) (a := b1.toNat) ha0
    simpa [Nat.shiftLeft_eq, Nat.or_comm, Nat.add_comm] using this.symm
  have h012a : b0.toNat + b1.toNat * 256 < 65536 := by omega
  have h012 : (b0.toNat ||| b1.toNat * 256) ||| b2.toNat * 65536 =
      b0.toNat + b1.toNat * 256 + b2.toNat * 65536 := by
    rw [h01]
    have := Nat.shiftLeft_add_eq_or_of_lt (i := 16) (b := b0.toNat + b1.toNat * 256) (a := b2.toNat)
      h012a
    simpa [Nat.shiftLeft_eq, Nat.or_comm, Nat.add_comm, Nat.add_assoc] using this.symm
  have h0123a : b0.toNat + b1.toNat * 256 + b2.toNat * 65536 < 16777216 := by omega
  have h0123 :
      ((b0.toNat ||| b1.toNat * 256) ||| b2.toNat * 65536) ||| b3.toNat * 16777216 =
        b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 := by
    rw [h012]
    have := Nat.shiftLeft_add_eq_or_of_lt (i := 24)
      (b := b0.toNat + b1.toNat * 256 + b2.toNat * 65536) (a := b3.toNat) h0123a
    simpa [Nat.shiftLeft_eq, Nat.or_comm, Nat.add_comm, Nat.add_assoc] using this.symm
  rw [h0123]

theorem pack_bytes (b0 b1 b2 b3 : UInt8) :
    (packU32 b0 b1 b2 b3).toUInt8 = b0 ∧
      ((packU32 b0 b1 b2 b3) >>> 8).toUInt8 = b1 ∧
        ((packU32 b0 b1 b2 b3) >>> 16).toUInt8 = b2 ∧
          ((packU32 b0 b1 b2 b3) >>> 24).toUInt8 = b3 := by
  have ht := pack_toNat b0 b1 b2 b3
  have h0 : b0.toNat < 256 := b0.toNat_lt
  have h1 : b1.toNat < 256 := b1.toNat_lt
  have h2 : b2.toNat < 256 := b2.toNat_lt
  have h3 : b3.toNat < 256 := b3.toNat_lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply UInt8.toNat_inj.mp
    simp [UInt32.toNat_toUInt8, ht]
    omega
  · apply UInt8.toNat_inj.mp
    simp [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, ht]
    omega
  · apply UInt8.toNat_inj.mp
    simp [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, ht]
    omega
  · apply UInt8.toNat_inj.mp
    simp [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, ht]
    omega

theorem u64_join_toNat (lo hi : UInt32) :
    (lo.toUInt64 ||| (hi.toUInt64 <<< 32)).toNat = lo.toNat + hi.toNat * 4294967296 := by
  simp [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, Nat.shiftLeft_eq]
  have hlo : lo.toNat < 4294967296 := lo.toNat_lt
  have hhi : hi.toNat < 4294967296 := hi.toNat_lt
  have hmod : hi.toNat * 4294967296 % 18446744073709551616 = hi.toNat * 4294967296 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  have := Nat.shiftLeft_add_eq_or_of_lt (i := 32) (b := lo.toNat) (a := hi.toNat) hlo
  simpa [Nat.shiftLeft_eq, Nat.or_comm, Nat.add_comm] using this.symm

theorem u64_lo (lo hi : UInt32) :
    (lo.toUInt64 ||| (hi.toUInt64 <<< 32)).toUInt32 = lo := by
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32, u64_join_toNat]
  have : lo.toNat < 4294967296 := lo.toNat_lt
  omega

theorem u64_hi (lo hi : UInt32) :
    ((lo.toUInt64 ||| (hi.toUInt64 <<< 32)) >>> 32).toUInt32 = hi := by
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, u64_join_toNat]
  simp [Nat.shiftRight_eq_div_pow]
  have hlo : lo.toNat < 4294967296 := lo.toNat_lt
  have hhi : hi.toNat < 4294967296 := hi.toNat_lt
  have hdiv : (lo.toNat + hi.toNat * 4294967296) / 4294967296 = hi.toNat := by
    rw [Nat.add_mul_div_right _ _ (by decide)]
    simp [Nat.div_eq_of_lt hlo]
  have hmod : hi.toNat % 4294967296 = hi.toNat := Nat.mod_eq_of_lt hhi
  omega

theorem decodeU32_sound (bs : Bytes) (n : UInt32) (rest : Bytes)
    (h : decodeU32 bs = some (n, rest)) :
    bs = encodeU32 n ++ rest := by
  match bs with
  | b0 :: b1 :: b2 :: b3 :: rest' =>
    simp [decodeU32] at h
    cases h
    rename_i hn hr
    subst hn
    subst hr
    have hb := pack_bytes b0 b1 b2 b3
    simp [encodeU32, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
  | [] =>
    simp [decodeU32] at h
  | [_] =>
    simp [decodeU32] at h
  | [_, _] =>
    simp [decodeU32] at h
  | [_, _, _] =>
    simp [decodeU32] at h

theorem decodeU64_sound (bs : Bytes) (n : UInt64) (rest : Bytes)
    (h : decodeU64 bs = some (n, rest)) :
    bs = encodeU64 n ++ rest := by
  unfold decodeU64 at h
  cases h32 : decodeU32 bs with
  | none =>
    simp [h32] at h
  | some p =>
    rcases p with ⟨lo, mid⟩
    simp [h32] at h
    cases h32' : decodeU32 mid with
    | none =>
      simp [h32'] at h
    | some q =>
      rcases q with ⟨hi, rest'⟩
      simp [h32'] at h
      cases h
      rename_i hn hr
      have hbs := decodeU32_sound bs lo mid h32
      have hmid := decodeU32_sound mid hi rest' h32'
      have hlo : n.toUInt32 = lo := by
        rw [← hn]
        exact u64_lo lo hi
      have hhi : (n >>> 32).toUInt32 = hi := by
        rw [← hn]
        exact u64_hi lo hi
      simp [encodeU64, hbs, hmid, ← hr, List.append_assoc, hlo, hhi]

theorem takeBytes_sound (n : Nat) (bs taken rest : Bytes)
    (h : takeBytes n bs = some (taken, rest)) :
    bs = taken ++ rest ∧ taken.length = n := by
  induction n generalizing bs taken rest with
  | zero =>
    simp [takeBytes] at h
    cases h
    rename_i htaken hbs
    subst htaken
    subst hbs
    simp
  | succ n ih =>
    match bs with
    | [] =>
      simp [takeBytes] at h
    | b :: bs' =>
      simp [takeBytes] at h
      cases ht : takeBytes n bs' with
      | none =>
        simp [ht] at h
      | some p =>
        rcases p with ⟨taken', rest'⟩
        simp [ht] at h
        cases h
        rename_i htaken hrest
        subst htaken
        subst hrest
        have ih' := ih bs' taken' rest' ht
        simp [ih'.1, ih'.2]

def encodeNat (n : Nat) : Bytes :=
  encodeU64 n.toUInt64

def decodeNat (bs : Bytes) : Option (Nat × Bytes) :=
  match decodeU64 bs with
  | none => none
  | some (u, rest) => some (u.toNat, rest)

theorem decodeNat_encode (n : Nat) (h : n < u64Max) (rest : Bytes) :
    decodeNat (encodeNat n ++ rest) = some (n, rest) := by
  simp [decodeNat, encodeNat, decodeU64_encode, nat_toUInt64_toNat n h]

theorem decodeNat_sound (bs : Bytes) (n : Nat) (rest : Bytes)
    (h : decodeNat bs = some (n, rest)) :
    bs = encodeNat n ++ rest ∧ n < u64Max := by
  unfold decodeNat at h
  cases h64 : decodeU64 bs with
  | none =>
    simp [h64] at h
  | some p =>
    rcases p with ⟨u, rest'⟩
    simp [h64] at h
    cases h
    rename_i hn hr
    subst hn
    subst hr
    have hbs := decodeU64_sound bs u rest' h64
    refine ⟨?_, ?_⟩
    · simp [encodeNat, hbs]
    · simpa [u64Max] using u.toNat_lt

def encodeTs (t : Timestamp) : Bytes :=
  encodeI64 t.toInt64

def decodeTs (bs : Bytes) : Option (Timestamp × Bytes) :=
  match decodeI64 bs with
  | none => none
  | some (v, rest) => some (v.toInt, rest)

theorem decodeTs_encode (t : Timestamp) (h : tsFits t = true) (rest : Bytes) :
    decodeTs (encodeTs t ++ rest) = some (t, rest) := by
  simp [decodeTs, encodeTs, decodeI64_encode, ts_roundtrip t h]

theorem decodeI64_sound (bs : Bytes) (n : Int64) (rest : Bytes)
    (h : decodeI64 bs = some (n, rest)) :
    bs = encodeI64 n ++ rest := by
  unfold decodeI64 at h
  cases h64 : decodeU64 bs with
  | none =>
    simp [h64] at h
  | some p =>
    rcases p with ⟨u, rest'⟩
    simp [h64] at h
    cases h
    rename_i hn hr
    subst hn
    subst hr
    have hbs := decodeU64_sound bs u rest' h64
    simp [encodeI64, hbs, int64_roundtrip]

theorem decodeTs_sound (bs : Bytes) (t : Timestamp) (rest : Bytes)
    (h : decodeTs bs = some (t, rest)) :
    bs = encodeTs t ++ rest ∧ tsFits t = true := by
  unfold decodeTs at h
  cases hi : decodeI64 bs with
  | none =>
    simp [hi] at h
  | some p =>
    rcases p with ⟨v, rest'⟩
    simp [hi] at h
    cases h
    rename_i ht hr
    subst ht
    subst hr
    have hbs := decodeI64_sound bs v rest' hi
    refine ⟨?_, ?_⟩
    · simp [encodeTs, hbs]
    · simp [tsFits, int64_roundtrip]

def encodeString (s : String) : Bytes :=
  encodeU32 (strBytes s).length.toUInt32 ++ strBytes s

def decodeString (bs : Bytes) : Option (String × Bytes) :=
  match decodeU32 bs with
  | none => none
  | some (n, rest) =>
    match takeBytes n.toNat rest with
    | none => none
    | some (raw, rest') =>
      match String.fromUTF8? raw.toByteArray with
      | none => none
      | some s => some (s, rest')

theorem decodeString_encode (s : String) (h : strFits s = true) (rest : Bytes) :
    decodeString (encodeString s ++ rest) = some (s, rest) := by
  have hlen : (strBytes s).length < u32Max := of_decide_eq_true (by simpa [strFits] using h)
  unfold decodeString encodeString
  rw [List.append_assoc]
  rw [decodeU32_encode]
  simp [nat_toUInt32_toNat _ hlen, takeBytes_append, strBytes_toByteArray]
  rw [show s.toByteArray = s.toUTF8 from rfl, string_fromUTF8_toUTF8 s]

theorem decodeString_sound (bs : Bytes) (s : String) (rest : Bytes)
    (h : decodeString bs = some (s, rest)) :
    bs = encodeString s ++ rest ∧ strFits s = true := by
  unfold decodeString at h
  cases h32 : decodeU32 bs with
  | none =>
    simp [h32] at h
  | some p =>
    rcases p with ⟨n, afterLen⟩
    simp [h32] at h
    cases htake : takeBytes n.toNat afterLen with
    | none =>
      simp [htake] at h
    | some q =>
      rcases q with ⟨raw, afterRaw⟩
      simp [htake] at h
      cases hutf : String.fromUTF8? raw.toByteArray with
      | none =>
        simp [hutf] at h
      | some s' =>
        simp [hutf] at h
        cases h
        rename_i hs hr
        subst hs
        subst hr
        have hbs := decodeU32_sound bs n afterLen h32
        have htake' := takeBytes_sound n.toNat afterLen raw afterRaw htake
        have hraw : raw.toByteArray = s'.toUTF8 := by
          have hsome : String.fromUTF8? raw.toByteArray = some s' := hutf
          unfold String.fromUTF8? String.fromUTF8 at hsome
          split at hsome
          · cases hsome
            rfl
          · cases hsome
        have hbytes : raw = strBytes s' := by
          have hd := congrArg ByteArray.data (hraw.trans (strBytes_toByteArray s').symm)
          have := congrArg Array.toList hd
          simpa [strBytes] using this
        have hlen : raw.length = n.toNat := htake'.2
        have hfit : (strBytes s').length < u32Max := by
          have hnlt : n.toNat < u32Max := by
            simpa [u32Max] using n.toNat_lt
          rw [← hbytes, hlen]
          exact hnlt
        refine ⟨?_, by simp [strFits, hfit]⟩
        have hn : n = (strBytes s').length.toUInt32 := by
          apply UInt32.toNat_inj.mp
          have hlt : (strBytes s').length < 4294967296 := by
            simpa [u32Max] using hfit
          simp [nat_toUInt32_toNat _ hlt, ← hlen, hbytes]
        simp [encodeString, hbs, htake'.1, hbytes, hn]

def encodeOptString : Option String → Bytes
  | none => [0]
  | some s => 1 :: encodeString s

def decodeOptString : Bytes → Option (Option String × Bytes)
  | [] => none
  | tag :: rest =>
    if tag == 0 then
      some (none, rest)
    else if tag == 1 then
      match decodeString rest with
      | none => none
      | some (s, rest') => some (some s, rest')
    else
      none

def optStrFits : Option String → Bool
  | none => true
  | some s => strFits s

theorem decodeOptString_encode (v : Option String) (h : optStrFits v = true) (rest : Bytes) :
    decodeOptString (encodeOptString v ++ rest) = some (v, rest) := by
  cases v with
  | none =>
    simp [decodeOptString, encodeOptString]
  | some s =>
    simp [optStrFits] at h
    simp [decodeOptString, encodeOptString, decodeString_encode s h rest]

theorem decodeOptString_sound (bs : Bytes) (v : Option String) (rest : Bytes)
    (h : decodeOptString bs = some (v, rest)) :
    bs = encodeOptString v ++ rest ∧ optStrFits v = true := by
  match bs with
  | [] =>
    simp [decodeOptString] at h
  | tag :: rest0 =>
    simp [decodeOptString] at h
    split at h
    · cases h
      simp_all [encodeOptString, optStrFits]
    · split at h
      · cases hs : decodeString rest0 with
        | none =>
          simp [hs] at h
        | some p =>
          rcases p with ⟨s, rest'⟩
          simp [hs] at h
          cases h
          rename_i hv hr
          subst hv
          subst hr
          have hsnd := decodeString_sound rest0 s rest' hs
          simp_all [encodeOptString, optStrFits]
      · cases h

def encodeAction : VocabAction → Bytes
  | .add => [0]
  | .retire => [1]

def decodeAction : Bytes → Option (VocabAction × Bytes)
  | [] => none
  | tag :: rest =>
    if tag == 0 then some (.add, rest)
    else if tag == 1 then some (.retire, rest)
    else none

theorem decodeAction_encode (a : VocabAction) (rest : Bytes) :
    decodeAction (encodeAction a ++ rest) = some (a, rest) := by
  cases a <;> simp [decodeAction, encodeAction]

theorem decodeAction_sound (bs : Bytes) (a : VocabAction) (rest : Bytes)
    (h : decodeAction bs = some (a, rest)) :
    bs = encodeAction a ++ rest := by
  match bs with
  | [] =>
    simp [decodeAction] at h
  | tag :: rest0 =>
    simp [decodeAction] at h
    split at h
    · cases h
      simp_all [encodeAction]
    · split at h
      · cases h
        simp_all [encodeAction]
      · cases h

def encodeEventRow (r : EventRow) : Bytes :=
  encodeNat r.eventId ++ encodeTs r.recordedAt

def decodeEventRow (bs : Bytes) : Option (EventRow × Bytes) :=
  match decodeNat bs with
  | none => none
  | some (eventId, r1) =>
    match decodeTs r1 with
    | none => none
    | some (recordedAt, r2) => some ({ eventId, recordedAt }, r2)

def eventRowFits (r : EventRow) : Bool :=
  natFits r.eventId && tsFits r.recordedAt

theorem decodeEventRow_encode (r : EventRow) (h : eventRowFits r = true) (rest : Bytes) :
    decodeEventRow (encodeEventRow r ++ rest) = some (r, rest) := by
  simp [eventRowFits, Bool.and_eq_true] at h
  have hid : r.eventId < u64Max := of_decide_eq_true (by simpa [natFits] using h.1)
  unfold decodeEventRow encodeEventRow
  rw [List.append_assoc, decodeNat_encode r.eventId hid]
  simp [decodeTs_encode r.recordedAt h.2]

theorem decodeEventRow_sound (bs : Bytes) (r : EventRow) (rest : Bytes)
    (h : decodeEventRow bs = some (r, rest)) :
    bs = encodeEventRow r ++ rest ∧ eventRowFits r = true := by
  unfold decodeEventRow at h
  cases hn : decodeNat bs with
  | none =>
    simp [hn] at h
  | some p =>
    rcases p with ⟨eventId, r1⟩
    simp [hn] at h
    cases ht : decodeTs r1 with
    | none =>
      simp [ht] at h
    | some q =>
      rcases q with ⟨recordedAt, r2⟩
      simp [ht] at h
      cases h
      rename_i hid hts
      subst hid
      subst hts
      have h1 := decodeNat_sound bs eventId r1 hn
      have h2 := decodeTs_sound r1 recordedAt r2 ht
      refine ⟨?_, ?_⟩
      · simp [encodeEventRow, h1.1, h2.1, List.append_assoc]
      · simp [eventRowFits, natFits, h1.2, h2.2]

def encodeVocabRow (r : VocabRow) : Bytes :=
  encodeNat r.eventId ++ encodeString r.kind ++ encodeAction r.action ++ encodeNat r.version

def decodeVocabRow (bs : Bytes) : Option (VocabRow × Bytes) :=
  match decodeNat bs with
  | none => none
  | some (eventId, r1) =>
    match decodeString r1 with
    | none => none
    | some (kind, r2) =>
      match decodeAction r2 with
      | none => none
      | some (action, r3) =>
        match decodeNat r3 with
        | none => none
        | some (version, r4) => some ({ eventId, kind, action, version }, r4)

def vocabRowFits (r : VocabRow) : Bool :=
  natFits r.eventId && strFits r.kind && natFits r.version

theorem decodeVocabRow_encode (r : VocabRow) (h : vocabRowFits r = true) (rest : Bytes) :
    decodeVocabRow (encodeVocabRow r ++ rest) = some (r, rest) := by
  simp [vocabRowFits, Bool.and_eq_true] at h
  have hid : r.eventId < u64Max := of_decide_eq_true (by simpa [natFits] using h.1.1)
  have hv : r.version < u64Max := of_decide_eq_true (by simpa [natFits] using h.2)
  unfold decodeVocabRow encodeVocabRow
  rw [List.append_assoc, List.append_assoc, List.append_assoc, decodeNat_encode r.eventId hid]
  simp [decodeString_encode r.kind h.1.2, decodeAction_encode, decodeNat_encode r.version hv]

theorem decodeVocabRow_sound (bs : Bytes) (r : VocabRow) (rest : Bytes)
    (h : decodeVocabRow bs = some (r, rest)) :
    bs = encodeVocabRow r ++ rest ∧ vocabRowFits r = true := by
  unfold decodeVocabRow at h
  cases h1 : decodeNat bs with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨eventId, r1⟩
    simp [h1] at h
    cases h2 : decodeString r1 with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨kind, r2⟩
      simp [h2] at h
      cases h3 : decodeAction r2 with
      | none => simp [h3] at h
      | some p3 =>
        rcases p3 with ⟨action, r3⟩
        simp [h3] at h
        cases h4 : decodeNat r3 with
        | none => simp [h4] at h
        | some p4 =>
          rcases p4 with ⟨version, r4⟩
          simp [h4] at h
          cases h
          rename_i hrEq hrest
          subst hrEq
          subst hrest
          have s1 := decodeNat_sound bs eventId r1 h1
          have s2 := decodeString_sound r1 kind r2 h2
          have s3 := decodeAction_sound r2 action r3 h3
          have s4 := decodeNat_sound r3 version r4 h4
          refine ⟨?_, ?_⟩
          · simp [encodeVocabRow, s1.1, s2.1, s3, s4.1, List.append_assoc]
          · simp [vocabRowFits, natFits, s1.2, s2.2, s4.2]

def encodeNodeRow (r : NodeRow) : Bytes :=
  encodeNat r.eventId ++ encodeString r.nodeId ++ encodeString r.kind ++ encodeOptString r.value

def decodeNodeRow (bs : Bytes) : Option (NodeRow × Bytes) :=
  match decodeNat bs with
  | none => none
  | some (eventId, r1) =>
    match decodeString r1 with
    | none => none
    | some (nodeId, r2) =>
      match decodeString r2 with
      | none => none
      | some (kind, r3) =>
        match decodeOptString r3 with
        | none => none
        | some (value, r4) => some ({ eventId, nodeId, kind, value }, r4)

def nodeRowFits (r : NodeRow) : Bool :=
  natFits r.eventId && strFits r.nodeId && strFits r.kind && optStrFits r.value

theorem decodeNodeRow_encode (r : NodeRow) (h : nodeRowFits r = true) (rest : Bytes) :
    decodeNodeRow (encodeNodeRow r ++ rest) = some (r, rest) := by
  simp [nodeRowFits, Bool.and_eq_true] at h
  have hid : r.eventId < u64Max := of_decide_eq_true (by simpa [natFits] using h.1.1.1)
  unfold decodeNodeRow encodeNodeRow
  rw [List.append_assoc, List.append_assoc, List.append_assoc, decodeNat_encode r.eventId hid]
  simp [decodeString_encode r.nodeId h.1.1.2, decodeString_encode r.kind h.1.2,
    decodeOptString_encode r.value h.2]

theorem decodeNodeRow_sound (bs : Bytes) (r : NodeRow) (rest : Bytes)
    (h : decodeNodeRow bs = some (r, rest)) :
    bs = encodeNodeRow r ++ rest ∧ nodeRowFits r = true := by
  unfold decodeNodeRow at h
  cases h1 : decodeNat bs with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨eventId, r1⟩
    simp [h1] at h
    cases h2 : decodeString r1 with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨nodeId, r2⟩
      simp [h2] at h
      cases h3 : decodeString r2 with
      | none => simp [h3] at h
      | some p3 =>
        rcases p3 with ⟨kind, r3⟩
        simp [h3] at h
        cases h4 : decodeOptString r3 with
        | none => simp [h4] at h
        | some p4 =>
          rcases p4 with ⟨value, r4⟩
          simp [h4] at h
          cases h
          rename_i hrEq hrest
          subst hrEq
          subst hrest
          have s1 := decodeNat_sound bs eventId r1 h1
          have s2 := decodeString_sound r1 nodeId r2 h2
          have s3 := decodeString_sound r2 kind r3 h3
          have s4 := decodeOptString_sound r3 value r4 h4
          refine ⟨?_, ?_⟩
          · simp [encodeNodeRow, s1.1, s2.1, s3.1, s4.1, List.append_assoc]
          · simp [nodeRowFits, natFits, s1.2, s2.2, s3.2, s4.2]

def encodeEdgeRow (r : EdgeRow) : Bytes :=
  encodeNat r.eventId ++ encodeString r.edgeId ++ encodeString r.srcNodeId ++
    encodeString r.dstNodeId ++ encodeString r.kind

def decodeEdgeRow (bs : Bytes) : Option (EdgeRow × Bytes) :=
  match decodeNat bs with
  | none => none
  | some (eventId, r1) =>
    match decodeString r1 with
    | none => none
    | some (edgeId, r2) =>
      match decodeString r2 with
      | none => none
      | some (srcNodeId, r3) =>
        match decodeString r3 with
        | none => none
        | some (dstNodeId, r4) =>
          match decodeString r4 with
          | none => none
          | some (kind, r5) => some ({ eventId, edgeId, srcNodeId, dstNodeId, kind }, r5)

def edgeRowFits (r : EdgeRow) : Bool :=
  natFits r.eventId && strFits r.edgeId && strFits r.srcNodeId && strFits r.dstNodeId &&
    strFits r.kind

theorem decodeEdgeRow_encode (r : EdgeRow) (h : edgeRowFits r = true) (rest : Bytes) :
    decodeEdgeRow (encodeEdgeRow r ++ rest) = some (r, rest) := by
  simp [edgeRowFits, Bool.and_eq_true] at h
  have hid : r.eventId < u64Max := of_decide_eq_true (by simpa [natFits] using h.1.1.1.1)
  unfold decodeEdgeRow encodeEdgeRow
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
    decodeNat_encode r.eventId hid]
  simp [decodeString_encode r.edgeId h.1.1.1.2, decodeString_encode r.srcNodeId h.1.1.2,
    decodeString_encode r.dstNodeId h.1.2, decodeString_encode r.kind h.2]

theorem decodeEdgeRow_sound (bs : Bytes) (r : EdgeRow) (rest : Bytes)
    (h : decodeEdgeRow bs = some (r, rest)) :
    bs = encodeEdgeRow r ++ rest ∧ edgeRowFits r = true := by
  unfold decodeEdgeRow at h
  cases h1 : decodeNat bs with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨eventId, r1⟩
    simp [h1] at h
    cases h2 : decodeString r1 with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨edgeId, r2⟩
      simp [h2] at h
      cases h3 : decodeString r2 with
      | none => simp [h3] at h
      | some p3 =>
        rcases p3 with ⟨srcNodeId, r3⟩
        simp [h3] at h
        cases h4 : decodeString r3 with
        | none => simp [h4] at h
        | some p4 =>
          rcases p4 with ⟨dstNodeId, r4⟩
          simp [h4] at h
          cases h5 : decodeString r4 with
          | none => simp [h5] at h
          | some p5 =>
            rcases p5 with ⟨kind, r5⟩
            simp [h5] at h
            cases h
            rename_i hrEq hrest
            subst hrEq
            subst hrest
            have s1 := decodeNat_sound bs eventId r1 h1
            have s2 := decodeString_sound r1 edgeId r2 h2
            have s3 := decodeString_sound r2 srcNodeId r3 h3
            have s4 := decodeString_sound r3 dstNodeId r4 h4
            have s5 := decodeString_sound r4 kind r5 h5
            refine ⟨?_, ?_⟩
            · simp [encodeEdgeRow, s1.1, s2.1, s3.1, s4.1, s5.1, List.append_assoc]
            · simp [edgeRowFits, natFits, s1.2, s2.2, s3.2, s4.2, s5.2]

def encodeClaimRow (r : ClaimRow) : Bytes :=
  encodeNat r.eventId ++ encodeString r.claimId ++ encodeString r.nodeId ++ encodeString r.holder ++
    encodeString r.kind ++ encodeTs r.expiresAt

def decodeClaimRow (bs : Bytes) : Option (ClaimRow × Bytes) :=
  match decodeNat bs with
  | none => none
  | some (eventId, r1) =>
    match decodeString r1 with
    | none => none
    | some (claimId, r2) =>
      match decodeString r2 with
      | none => none
      | some (nodeId, r3) =>
        match decodeString r3 with
        | none => none
        | some (holder, r4) =>
          match decodeString r4 with
          | none => none
          | some (kind, r5) =>
            match decodeTs r5 with
            | none => none
            | some (expiresAt, r6) =>
              some ({ eventId, claimId, nodeId, holder, kind, expiresAt }, r6)

def claimRowFits (r : ClaimRow) : Bool :=
  natFits r.eventId && strFits r.claimId && strFits r.nodeId && strFits r.holder && strFits r.kind &&
    tsFits r.expiresAt

theorem decodeClaimRow_encode (r : ClaimRow) (h : claimRowFits r = true) (rest : Bytes) :
    decodeClaimRow (encodeClaimRow r ++ rest) = some (r, rest) := by
  simp [claimRowFits, Bool.and_eq_true] at h
  have hid : r.eventId < u64Max := of_decide_eq_true (by simpa [natFits] using h.1.1.1.1.1)
  unfold decodeClaimRow encodeClaimRow
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
    decodeNat_encode r.eventId hid]
  simp [decodeString_encode r.claimId h.1.1.1.1.2, decodeString_encode r.nodeId h.1.1.1.2,
    decodeString_encode r.holder h.1.1.2, decodeString_encode r.kind h.1.2, decodeTs_encode r.expiresAt h.2]

theorem decodeClaimRow_sound (bs : Bytes) (r : ClaimRow) (rest : Bytes)
    (h : decodeClaimRow bs = some (r, rest)) :
    bs = encodeClaimRow r ++ rest ∧ claimRowFits r = true := by
  unfold decodeClaimRow at h
  cases h1 : decodeNat bs with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨eventId, r1⟩
    simp [h1] at h
    cases h2 : decodeString r1 with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨claimId, r2⟩
      simp [h2] at h
      cases h3 : decodeString r2 with
      | none => simp [h3] at h
      | some p3 =>
        rcases p3 with ⟨nodeId, r3⟩
        simp [h3] at h
        cases h4 : decodeString r3 with
        | none => simp [h4] at h
        | some p4 =>
          rcases p4 with ⟨holder, r4⟩
          simp [h4] at h
          cases h5 : decodeString r4 with
          | none => simp [h5] at h
          | some p5 =>
            rcases p5 with ⟨kind, r5⟩
            simp [h5] at h
            cases h6 : decodeTs r5 with
            | none => simp [h6] at h
            | some p6 =>
              rcases p6 with ⟨expiresAt, r6⟩
              simp [h6] at h
              cases h
              rename_i hrEq hrest
              subst hrEq
              subst hrest
              have s1 := decodeNat_sound bs eventId r1 h1
              have s2 := decodeString_sound r1 claimId r2 h2
              have s3 := decodeString_sound r2 nodeId r3 h3
              have s4 := decodeString_sound r3 holder r4 h4
              have s5 := decodeString_sound r4 kind r5 h5
              have s6 := decodeTs_sound r5 expiresAt r6 h6
              refine ⟨?_, ?_⟩
              · simp [encodeClaimRow, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, List.append_assoc]
              · simp [claimRowFits, natFits, s1.2, s2.2, s3.2, s4.2, s5.2, s6.2]

def encodeListItems {α : Type} (enc : α → Bytes) : List α → Bytes
  | [] => []
  | x :: xs => enc x ++ encodeListItems enc xs

def encodeList {α : Type} (enc : α → Bytes) (xs : List α) : Bytes :=
  encodeU32 xs.length.toUInt32 ++ encodeListItems enc xs

def decodeListFuel {α : Type} (dec : Bytes → Option (α × Bytes)) :
    Nat → Bytes → Option (List α × Bytes)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    match dec bs with
    | none => none
    | some (x, rest) =>
      match decodeListFuel dec n rest with
      | none => none
      | some (xs, rest') => some (x :: xs, rest')

def decodeList {α : Type} (dec : Bytes → Option (α × Bytes)) (bs : Bytes) :
    Option (List α × Bytes) :=
  match decodeU32 bs with
  | none => none
  | some (n, rest) => decodeListFuel dec n.toNat rest

def listFits {α : Type} (fit : α → Bool) (xs : List α) : Bool :=
  decide (xs.length < u32Max) && xs.all fit

theorem decodeListFuel_encode {α : Type} (enc : α → Bytes) (dec : Bytes → Option (α × Bytes))
    (xs : List α) (rest : Bytes)
    (hdec : ∀ x ∈ xs, ∀ r, dec (enc x ++ r) = some (x, r)) :
    decodeListFuel dec xs.length (encodeListItems enc xs ++ rest) = some (xs, rest) := by
  induction xs generalizing rest with
  | nil =>
    simp [encodeListItems, decodeListFuel]
  | cons x xs ih =>
    have hx :
        dec (enc x ++ (encodeListItems enc xs ++ rest)) =
          some (x, encodeListItems enc xs ++ rest) :=
      hdec x (by simp) _
    have hxs : ∀ y ∈ xs, ∀ r, dec (enc y ++ r) = some (y, r) := by
      intro y hy r
      exact hdec y (by simp [hy]) r
    simp [encodeListItems, decodeListFuel, List.append_assoc, hx, ih rest hxs]

theorem decodeList_encode {α : Type} (enc : α → Bytes) (dec : Bytes → Option (α × Bytes))
    (fit : α → Bool) (xs : List α) (rest : Bytes)
    (hfit : listFits fit xs = true)
    (hdec : ∀ x, fit x = true → ∀ r, dec (enc x ++ r) = some (x, r)) :
    decodeList dec (encodeList enc xs ++ rest) = some (xs, rest) := by
  simp [listFits, Bool.and_eq_true] at hfit
  have hlen : xs.length < u32Max := hfit.1
  have hall : ∀ x ∈ xs, fit x = true := by
    simpa [List.all_eq_true] using hfit.2
  unfold decodeList encodeList
  rw [List.append_assoc, decodeU32_encode]
  simp [nat_toUInt32_toNat _ hlen]
  exact decodeListFuel_encode enc dec xs rest (fun x hx r => hdec x (hall x hx) r)

theorem decodeListFuel_sound {α : Type} (enc : α → Bytes) (dec : Bytes → Option (α × Bytes))
    (fit : α → Bool) (n : Nat) (bs : Bytes) (xs : List α) (rest : Bytes)
    (hsound : ∀ b x r, dec b = some (x, r) → b = enc x ++ r ∧ fit x = true)
    (h : decodeListFuel dec n bs = some (xs, rest)) :
    bs = encodeListItems enc xs ++ rest ∧ xs.length = n ∧ ∀ x ∈ xs, fit x = true := by
  induction n generalizing bs xs rest with
  | zero =>
    simp [decodeListFuel] at h
    cases h
    rename_i hxs hbs
    subst hxs
    subst hbs
    simp [encodeListItems]
  | succ n ih =>
    simp [decodeListFuel] at h
    cases hd : dec bs with
    | none =>
      simp [hd] at h
    | some p =>
      rcases p with ⟨x, rest1⟩
      simp [hd] at h
      cases hf : decodeListFuel dec n rest1 with
      | none =>
        simp [hf] at h
      | some q =>
        rcases q with ⟨xs', rest'⟩
        simp [hf] at h
        cases h
        rename_i hxs hrest
        subst hxs
        subst hrest
        have hs := hsound bs x rest1 hd
        have ih' := ih rest1 xs' rest' hf
        refine ⟨?_, ?_, ?_⟩
        · simp [encodeListItems, hs.1, ih'.1, List.append_assoc]
        · simp [ih'.2.1]
        · intro y hy
          simp at hy
          cases hy with
          | inl heq =>
            subst heq
            exact hs.2
          | inr hin =>
            exact ih'.2.2 y hin

theorem decodeList_sound {α : Type} (enc : α → Bytes) (dec : Bytes → Option (α × Bytes))
    (fit : α → Bool) (bs : Bytes) (xs : List α) (rest : Bytes)
    (hsound : ∀ b x r, dec b = some (x, r) → b = enc x ++ r ∧ fit x = true)
    (h : decodeList dec bs = some (xs, rest)) :
    bs = encodeList enc xs ++ rest ∧ listFits fit xs = true := by
  unfold decodeList at h
  cases h32 : decodeU32 bs with
  | none =>
    simp [h32] at h
  | some p =>
    rcases p with ⟨n, after⟩
    simp [h32] at h
    have hbs := decodeU32_sound bs n after h32
    have hf := decodeListFuel_sound enc dec fit n.toNat after xs rest hsound h
    have hlen : xs.length = n.toNat := hf.2.1
    have hfitLen : xs.length < u32Max := by
      have : n.toNat < u32Max := by
        simpa [u32Max] using n.toNat_lt
      simpa [hlen] using this
    refine ⟨?_, ?_⟩
    · have hn : n = xs.length.toUInt32 := by
        apply UInt32.toNat_inj.mp
        have hlt : xs.length < 4294967296 := by
          simpa [u32Max] using hfitLen
        simp [nat_toUInt32_toNat _ hlt, hlen]
      simp [encodeList, hbs, hf.1, hn]
    · simp [listFits, Bool.and_eq_true, List.all_eq_true, hfitLen]
      exact hf.2.2

def encodeGraphOp : WriteOp → Bytes
  | .addKind k => 0 :: encodeString k
  | .retireKind k => 1 :: encodeString k
  | .recordNode nid k val => 2 :: (encodeString nid ++ encodeString k ++ encodeOptString val)
  | .recordEdge eid src dst k =>
    3 :: (encodeString eid ++ encodeString src ++ encodeString dst ++ encodeString k)
  | .acquireClaim nid holder exp cid =>
    4 :: (encodeString nid ++ encodeString holder ++ encodeTs exp ++ encodeString cid)
  | .retireClaim cid => 5 :: encodeString cid
  | .transferClaim oldCid newHolder newExp newCid =>
    6 :: (encodeString oldCid ++ encodeString newHolder ++ encodeTs newExp ++ encodeString newCid)

def decodeGraphOpRest : Bytes → Option (WriteOp × Bytes)
  | [] => none
  | tag :: rest =>
    if tag == 0 then
      match decodeString rest with
      | some (k, r) => some (.addKind k, r)
      | none => none
    else if tag == 1 then
      match decodeString rest with
      | some (k, r) => some (.retireKind k, r)
      | none => none
    else if tag == 2 then
      match decodeString rest with
      | none => none
      | some (nid, r1) =>
        match decodeString r1 with
        | none => none
        | some (k, r2) =>
          match decodeOptString r2 with
          | none => none
          | some (val, r3) => some (.recordNode nid k val, r3)
    else if tag == 3 then
      match decodeString rest with
      | none => none
      | some (eid, r1) =>
        match decodeString r1 with
        | none => none
        | some (src, r2) =>
          match decodeString r2 with
          | none => none
          | some (dst, r3) =>
            match decodeString r3 with
            | none => none
            | some (k, r4) => some (.recordEdge eid src dst k, r4)
    else if tag == 4 then
      match decodeString rest with
      | none => none
      | some (nid, r1) =>
        match decodeString r1 with
        | none => none
        | some (holder, r2) =>
          match decodeTs r2 with
          | none => none
          | some (exp, r3) =>
            match decodeString r3 with
            | none => none
            | some (cid, r4) => some (.acquireClaim nid holder exp cid, r4)
    else if tag == 5 then
      match decodeString rest with
      | some (cid, r) => some (.retireClaim cid, r)
      | none => none
    else if tag == 6 then
      match decodeString rest with
      | none => none
      | some (oldCid, r1) =>
        match decodeString r1 with
        | none => none
        | some (newHolder, r2) =>
          match decodeTs r2 with
          | none => none
          | some (newExp, r3) =>
            match decodeString r3 with
            | none => none
            | some (newCid, r4) => some (.transferClaim oldCid newHolder newExp newCid, r4)
    else
      none

def decodeGraphOp (bs : Bytes) : Option WriteOp :=
  match decodeGraphOpRest bs with
  | some (op, []) => some op
  | _ => none

def opFits : WriteOp → Bool
  | .addKind k => strFits k
  | .retireKind k => strFits k
  | .recordNode nid k val => strFits nid && strFits k && optStrFits val
  | .recordEdge eid src dst k => strFits eid && strFits src && strFits dst && strFits k
  | .acquireClaim nid holder exp cid => strFits nid && strFits holder && tsFits exp && strFits cid
  | .retireClaim cid => strFits cid
  | .transferClaim oldCid newHolder newExp newCid =>
    strFits oldCid && strFits newHolder && tsFits newExp && strFits newCid

theorem decodeGraphOpRest_encode (op : WriteOp) (h : opFits op = true) (rest : Bytes) :
    decodeGraphOpRest (encodeGraphOp op ++ rest) = some (op, rest) := by
  cases op with
  | addKind k =>
    simp [opFits] at h
    simp [encodeGraphOp, decodeGraphOpRest, decodeString_encode k h rest]
  | retireKind k =>
    simp [opFits] at h
    simp [encodeGraphOp, decodeGraphOpRest, decodeString_encode k h rest]
  | recordNode nid k val =>
    simp [opFits, Bool.and_eq_true] at h
    simp [encodeGraphOp, decodeGraphOpRest, List.append_assoc]
    rw [decodeString_encode nid h.1.1]
    simp [decodeString_encode k h.1.2, decodeOptString_encode val h.2]
  | recordEdge eid src dst k =>
    simp [opFits, Bool.and_eq_true] at h
    simp [encodeGraphOp, decodeGraphOpRest, List.append_assoc]
    rw [decodeString_encode eid h.1.1.1]
    simp [decodeString_encode src h.1.1.2, decodeString_encode dst h.1.2, decodeString_encode k h.2]
  | acquireClaim nid holder exp cid =>
    simp [opFits, Bool.and_eq_true] at h
    simp [encodeGraphOp, decodeGraphOpRest, List.append_assoc]
    rw [decodeString_encode nid h.1.1.1]
    simp [decodeString_encode holder h.1.1.2, decodeTs_encode exp h.1.2, decodeString_encode cid h.2]
  | retireClaim cid =>
    simp [opFits] at h
    simp [encodeGraphOp, decodeGraphOpRest, decodeString_encode cid h rest]
  | transferClaim oldCid newHolder newExp newCid =>
    simp [opFits, Bool.and_eq_true] at h
    simp [encodeGraphOp, decodeGraphOpRest, List.append_assoc]
    rw [decodeString_encode oldCid h.1.1.1]
    simp [decodeString_encode newHolder h.1.1.2, decodeTs_encode newExp h.1.2,
      decodeString_encode newCid h.2]

theorem op_codec_roundtrip (op : WriteOp) (h : opFits op = true) :
    decodeGraphOp (encodeGraphOp op) = some op := by
  have hdec := decodeGraphOpRest_encode op h []
  simp [decodeGraphOp, List.append_nil] at hdec
  simp [decodeGraphOp, hdec]

theorem decodeGraphOpRest_sound (bs : Bytes) (op : WriteOp) (rest : Bytes)
    (h : decodeGraphOpRest bs = some (op, rest)) :
    bs = encodeGraphOp op ++ rest ∧ opFits op = true := by
  match bs with
  | [] =>
    simp [decodeGraphOpRest] at h
  | tag :: rest0 =>
    simp [decodeGraphOpRest] at h
    split at h
    · cases hs : decodeString rest0 with
      | none => simp [hs] at h
      | some p =>
        rcases p with ⟨k, r⟩
        simp [hs] at h
        cases h
        rename_i hop hr
        subst hop
        subst hr
        have hsnd := decodeString_sound rest0 k r hs
        simp_all [encodeGraphOp, opFits, hsnd.1, hsnd.2]
    · split at h
      · cases hs : decodeString rest0 with
        | none => simp [hs] at h
        | some p =>
          rcases p with ⟨k, r⟩
          simp [hs] at h
          cases h
          rename_i hop hr
          subst hop
          subst hr
          have hsnd := decodeString_sound rest0 k r hs
          simp_all [encodeGraphOp, opFits, hsnd.1, hsnd.2]
      · split at h
        · cases h1 : decodeString rest0 with
          | none => simp [h1] at h
          | some p1 =>
            rcases p1 with ⟨nid, r1⟩
            simp [h1] at h
            cases h2 : decodeString r1 with
            | none => simp [h2] at h
            | some p2 =>
              rcases p2 with ⟨k, r2⟩
              simp [h2] at h
              cases h3 : decodeOptString r2 with
              | none => simp [h3] at h
              | some p3 =>
                rcases p3 with ⟨val, r3⟩
                simp [h3] at h
                cases h
                rename_i hop hr
                subst hop
                subst hr
                have s1 := decodeString_sound rest0 nid r1 h1
                have s2 := decodeString_sound r1 k r2 h2
                have s3 := decodeOptString_sound r2 val r3 h3
                simp_all [encodeGraphOp, opFits, s1.1, s2.1, s3.1, s1.2, s2.2, s3.2, List.append_assoc]
        · split at h
          · cases h1 : decodeString rest0 with
            | none => simp [h1] at h
            | some p1 =>
              rcases p1 with ⟨eid, r1⟩
              simp [h1] at h
              cases h2 : decodeString r1 with
              | none => simp [h2] at h
              | some p2 =>
                rcases p2 with ⟨src, r2⟩
                simp [h2] at h
                cases h3 : decodeString r2 with
                | none => simp [h3] at h
                | some p3 =>
                  rcases p3 with ⟨dst, r3⟩
                  simp [h3] at h
                  cases h4 : decodeString r3 with
                  | none => simp [h4] at h
                  | some p4 =>
                    rcases p4 with ⟨k, r4⟩
                    simp [h4] at h
                    cases h
                    rename_i hop hr
                    subst hop
                    subst hr
                    have s1 := decodeString_sound rest0 eid r1 h1
                    have s2 := decodeString_sound r1 src r2 h2
                    have s3 := decodeString_sound r2 dst r3 h3
                    have s4 := decodeString_sound r3 k r4 h4
                    simp_all [encodeGraphOp, opFits, s1.1, s2.1, s3.1, s4.1, s1.2, s2.2, s3.2, s4.2,
                      List.append_assoc]
          · split at h
            · cases h1 : decodeString rest0 with
              | none => simp [h1] at h
              | some p1 =>
                rcases p1 with ⟨nid, r1⟩
                simp [h1] at h
                cases h2 : decodeString r1 with
                | none => simp [h2] at h
                | some p2 =>
                  rcases p2 with ⟨holder, r2⟩
                  simp [h2] at h
                  cases h3 : decodeTs r2 with
                  | none => simp [h3] at h
                  | some p3 =>
                    rcases p3 with ⟨exp, r3⟩
                    simp [h3] at h
                    cases h4 : decodeString r3 with
                    | none => simp [h4] at h
                    | some p4 =>
                      rcases p4 with ⟨cid, r4⟩
                      simp [h4] at h
                      cases h
                      rename_i hop hr
                      subst hop
                      subst hr
                      have s1 := decodeString_sound rest0 nid r1 h1
                      have s2 := decodeString_sound r1 holder r2 h2
                      have s3 := decodeTs_sound r2 exp r3 h3
                      have s4 := decodeString_sound r3 cid r4 h4
                      simp_all [encodeGraphOp, opFits, s1.1, s2.1, s3.1, s4.1, s1.2, s2.2, s3.2, s4.2,
                        List.append_assoc]
            · split at h
              · cases hs : decodeString rest0 with
                | none => simp [hs] at h
                | some p =>
                  rcases p with ⟨cid, r⟩
                  simp [hs] at h
                  cases h
                  rename_i hop hr
                  subst hop
                  subst hr
                  have hsnd := decodeString_sound rest0 cid r hs
                  simp_all [encodeGraphOp, opFits, hsnd.1, hsnd.2]
              · split at h
                · cases h1 : decodeString rest0 with
                  | none => simp [h1] at h
                  | some p1 =>
                    rcases p1 with ⟨oldCid, r1⟩
                    simp [h1] at h
                    cases h2 : decodeString r1 with
                    | none => simp [h2] at h
                    | some p2 =>
                      rcases p2 with ⟨newHolder, r2⟩
                      simp [h2] at h
                      cases h3 : decodeTs r2 with
                      | none => simp [h3] at h
                      | some p3 =>
                        rcases p3 with ⟨newExp, r3⟩
                        simp [h3] at h
                        cases h4 : decodeString r3 with
                        | none => simp [h4] at h
                        | some p4 =>
                          rcases p4 with ⟨newCid, r4⟩
                          simp [h4] at h
                          cases h
                          rename_i hop hr
                          subst hop
                          subst hr
                          have s1 := decodeString_sound rest0 oldCid r1 h1
                          have s2 := decodeString_sound r1 newHolder r2 h2
                          have s3 := decodeTs_sound r2 newExp r3 h3
                          have s4 := decodeString_sound r3 newCid r4 h4
                          simp_all [encodeGraphOp, opFits, s1.1, s2.1, s3.1, s4.1, s1.2, s2.2, s3.2,
                            s4.2, List.append_assoc]
                · cases h

theorem decodeGraphOp_sound (bs : Bytes) (op : WriteOp) (h : decodeGraphOp bs = some op) :
    bs = encodeGraphOp op ∧ opFits op = true := by
  unfold decodeGraphOp at h
  cases hr : decodeGraphOpRest bs with
  | none =>
    simp [hr] at h
  | some p =>
    rcases p with ⟨op', rest⟩
    simp [hr] at h
    cases rest with
    | nil =>
      simp at h
      cases h
      have hs := decodeGraphOpRest_sound bs op [] hr
      simpa using hs
    | cons b rest' =>
      simp at h

theorem encodeGraphOp_prefix_free (op op' : WriteOp) (rest : Bytes)
    (hfit : opFits op = true) (hfit' : opFits op' = true)
    (heq : encodeGraphOp op = encodeGraphOp op' ++ rest) :
    rest = [] ∧ op = op' := by
  have hL := decodeGraphOpRest_encode op hfit []
  have hR := decodeGraphOpRest_encode op' hfit' rest
  simp [List.append_nil] at hL
  rw [heq] at hL
  rw [hL] at hR
  cases hR
  exact ⟨rfl, rfl⟩

theorem op_codec_rejects_malformed :
    decodeGraphOp [] = none ∧
      decodeGraphOp [7] = none ∧
        (∀ op extra, opFits op = true → extra ≠ [] →
          decodeGraphOp (encodeGraphOp op ++ extra) = none) ∧
          (∀ op op' k, opFits op = true →
            k < (encodeGraphOp op).length →
              decodeGraphOp ((encodeGraphOp op).take k) = some op' → False) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [decodeGraphOp, decodeGraphOpRest]
  · simp [decodeGraphOp, decodeGraphOpRest]
  · intro op extra hfit hextra
    have hdec := decodeGraphOpRest_encode op hfit extra
    simp [decodeGraphOp, hdec, hextra]
  · intro op op' k hfit hk hdec
    have hs := decodeGraphOp_sound _ op' hdec
    have hfit' := hs.2
    have htake : encodeGraphOp op =
        (encodeGraphOp op).take k ++ (encodeGraphOp op).drop k :=
      (List.take_append_drop k (encodeGraphOp op)).symm
    have heq : encodeGraphOp op = encodeGraphOp op' ++ (encodeGraphOp op).drop k := by
      simpa [hs.1] using htake
    have hp := encodeGraphOp_prefix_free op op' ((encodeGraphOp op).drop k) hfit hfit' heq
    have hpos : 0 < ((encodeGraphOp op).drop k).length := by
      simp [List.length_drop]
      omega
    exact (List.ne_nil_of_length_pos hpos) hp.1

def eventIdsFromNewest : Nat → List EventRow → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, e :: rest => (e.eventId == n + 1) && eventIdsFromNewest n rest

def consecutiveEventIds (events : List EventRow) : Bool :=
  eventIdsFromNewest events.length events

def graphStateFits (s : GraphState) : Bool :=
  consecutiveEventIds s.events &&
    listFits eventRowFits s.events &&
      listFits vocabRowFits s.vocab &&
        listFits nodeRowFits s.nodes &&
          listFits edgeRowFits s.edges &&
            listFits claimRowFits s.claims

def encodeGraphState (s : GraphState) : Bytes :=
  encodeList encodeEventRow s.events ++
    encodeList encodeVocabRow s.vocab ++
      encodeList encodeNodeRow s.nodes ++
        encodeList encodeEdgeRow s.edges ++
          encodeList encodeClaimRow s.claims

def decodeGraphState (bs : Bytes) : Option GraphState :=
  match decodeList decodeEventRow bs with
  | none => none
  | some (events, r1) =>
    match decodeList decodeVocabRow r1 with
    | none => none
    | some (vocab, r2) =>
      match decodeList decodeNodeRow r2 with
      | none => none
      | some (nodes, r3) =>
        match decodeList decodeEdgeRow r3 with
        | none => none
        | some (edges, r4) =>
          match decodeList decodeClaimRow r4 with
          | none => none
          | some (claims, r5) =>
            if r5.isEmpty && consecutiveEventIds events then
              some { events, vocab, nodes, edges, claims }
            else
              none

theorem eventIdsFromNewest_succ (n : Nat) (e : EventRow) (rest : List EventRow) :
    eventIdsFromNewest (n + 1) (e :: rest) =
      ((e.eventId == n + 1) && eventIdsFromNewest n rest) :=
  rfl

theorem consecutiveEventIds_nil : consecutiveEventIds [] = true :=
  rfl

theorem consecutiveEventIds_cons (e : EventRow) (rest : List EventRow) :
    consecutiveEventIds (e :: rest) =
      ((e.eventId == rest.length + 1) && consecutiveEventIds rest) := by
  simp [consecutiveEventIds, eventIdsFromNewest_succ]

theorem consecutiveEventIds_cons_iff (e : EventRow) (rest : List EventRow) :
    consecutiveEventIds (e :: rest) = true ↔
      e.eventId = rest.length + 1 ∧ consecutiveEventIds rest = true := by
  simp [consecutiveEventIds_cons, Bool.and_eq_true, beq_iff_eq]

theorem consecutiveEventIds_lastEventId (s : GraphState)
    (h : consecutiveEventIds s.events = true) :
    s.lastEventId = s.events.length := by
  cases he : s.events with
  | nil =>
    simp [GraphState.lastEventId, he]
  | cons e rest =>
    have hc : consecutiveEventIds (e :: rest) = true := by
      simpa [he] using h
    have hid := (consecutiveEventIds_cons_iff e rest).mp hc
    simp [GraphState.lastEventId, he, hid.1]

theorem consecutiveEventIds_prepend (s : GraphState) (ev : EventRow)
    (h : consecutiveEventIds s.events = true)
    (hid : ev.eventId = s.events.length + 1) :
    consecutiveEventIds (ev :: s.events) = true := by
  simp [consecutiveEventIds_cons, hid, h]

theorem snapshot_codec_roundtrip (s : GraphState) (h : graphStateFits s = true) :
    decodeGraphState (encodeGraphState s) = some s := by
  simp [graphStateFits, Bool.and_eq_true] at h
  unfold decodeGraphState encodeGraphState
  simp [List.append_assoc]
  rw [decodeList_encode encodeEventRow decodeEventRow eventRowFits s.events _ h.1.1.1.1.2
    (fun x hx r => decodeEventRow_encode x hx r)]
  simp
  rw [decodeList_encode encodeVocabRow decodeVocabRow vocabRowFits s.vocab _ h.1.1.1.2
    (fun x hx r => decodeVocabRow_encode x hx r)]
  simp
  rw [decodeList_encode encodeNodeRow decodeNodeRow nodeRowFits s.nodes _ h.1.1.2
    (fun x hx r => decodeNodeRow_encode x hx r)]
  simp
  rw [decodeList_encode encodeEdgeRow decodeEdgeRow edgeRowFits s.edges _ h.1.2
    (fun x hx r => decodeEdgeRow_encode x hx r)]
  simp
  rw [← List.append_nil (encodeList encodeClaimRow s.claims)]
  rw [decodeList_encode encodeClaimRow decodeClaimRow claimRowFits s.claims [] h.2
    (fun x hx r => decodeClaimRow_encode x hx r)]
  simp [h.1.1.1.1.1]

theorem decodeGraphState_sound (bs : Bytes) (s : GraphState)
    (h : decodeGraphState bs = some s) :
    bs = encodeGraphState s ∧ graphStateFits s = true := by
  unfold decodeGraphState at h
  cases he : decodeList decodeEventRow bs with
  | none =>
    simp [he] at h
  | some pe =>
    rcases pe with ⟨events, r1⟩
    simp [he] at h
    cases hv : decodeList decodeVocabRow r1 with
    | none =>
      simp [hv] at h
    | some pv =>
      rcases pv with ⟨vocab, r2⟩
      simp [hv] at h
      cases hn : decodeList decodeNodeRow r2 with
      | none =>
        simp [hn] at h
      | some pn =>
        rcases pn with ⟨nodes, r3⟩
        simp [hn] at h
        cases hg : decodeList decodeEdgeRow r3 with
        | none =>
          simp [hg] at h
        | some pg =>
          rcases pg with ⟨edges, r4⟩
          simp [hg] at h
          cases hc : decodeList decodeClaimRow r4 with
          | none =>
            simp [hc] at h
          | some pc =>
            rcases pc with ⟨claims, r5⟩
            simp [hc] at h
            cases h
            rename_i hok hs
            subst hs
            have hnil : r5 = [] := hok.1
            have hcons : consecutiveEventIds events = true := hok.2
            subst hnil
            have se := decodeList_sound encodeEventRow decodeEventRow eventRowFits bs events r1
              (fun b x r hx => decodeEventRow_sound b x r hx) he
            have sv := decodeList_sound encodeVocabRow decodeVocabRow vocabRowFits r1 vocab r2
              (fun b x r hx => decodeVocabRow_sound b x r hx) hv
            have sn := decodeList_sound encodeNodeRow decodeNodeRow nodeRowFits r2 nodes r3
              (fun b x r hx => decodeNodeRow_sound b x r hx) hn
            have sg := decodeList_sound encodeEdgeRow decodeEdgeRow edgeRowFits r3 edges r4
              (fun b x r hx => decodeEdgeRow_sound b x r hx) hg
            have sc := decodeList_sound encodeClaimRow decodeClaimRow claimRowFits r4 claims []
              (fun b x r hx => decodeClaimRow_sound b x r hx) hc
            refine ⟨?_, ?_⟩
            · simp [encodeGraphState, se.1, sv.1, sn.1, sg.1, sc.1, List.append_assoc]
            · simp [graphStateFits, hcons, se.2, sv.2, sn.2, sg.2, sc.2]

theorem decodeGraphState_encode_append (s : GraphState) (extra : Bytes)
    (h : graphStateFits s = true) :
    decodeGraphState (encodeGraphState s ++ extra) =
      if extra.isEmpty then some s else none := by
  simp [graphStateFits, Bool.and_eq_true] at h
  unfold decodeGraphState encodeGraphState
  simp [List.append_assoc]
  rw [decodeList_encode encodeEventRow decodeEventRow eventRowFits s.events _ h.1.1.1.1.2
    (fun x hx r => decodeEventRow_encode x hx r)]
  simp
  rw [decodeList_encode encodeVocabRow decodeVocabRow vocabRowFits s.vocab _ h.1.1.1.2
    (fun x hx r => decodeVocabRow_encode x hx r)]
  simp
  rw [decodeList_encode encodeNodeRow decodeNodeRow nodeRowFits s.nodes _ h.1.1.2
    (fun x hx r => decodeNodeRow_encode x hx r)]
  simp
  rw [decodeList_encode encodeEdgeRow decodeEdgeRow edgeRowFits s.edges _ h.1.2
    (fun x hx r => decodeEdgeRow_encode x hx r)]
  simp
  rw [decodeList_encode encodeClaimRow decodeClaimRow claimRowFits s.claims extra h.2
    (fun x hx r => decodeClaimRow_encode x hx r)]
  simp [h.1.1.1.1.1]

theorem snapshot_codec_rejects_malformed (s : GraphState) (h : graphStateFits s = true) :
    decodeGraphState [] = none ∧
      (∀ extra, extra ≠ [] → decodeGraphState (encodeGraphState s ++ extra) = none) ∧
        (∀ k, k < (encodeGraphState s).length →
          decodeGraphState ((encodeGraphState s).take k) = none) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [decodeGraphState, decodeList, decodeU32]
  · intro extra hextra
    have hempty : extra.isEmpty = false := by
      cases extra with
      | nil =>
        cases hextra rfl
      | cons _ _ =>
        rfl
    simp [decodeGraphState_encode_append s extra h, hempty]
  · intro k hk
    cases hdec : decodeGraphState ((encodeGraphState s).take k) with
    | none =>
      rfl
    | some s' =>
      have hs := decodeGraphState_sound _ s' hdec
      have hdrop : (encodeGraphState s).drop k ≠ [] := by
        have hpos : 0 < ((encodeGraphState s).drop k).length := by
          simp [List.length_drop]
          omega
        exact List.ne_nil_of_length_pos hpos
      have heq :
          encodeGraphState s =
            encodeGraphState s' ++ (encodeGraphState s).drop k := by
        have happ := List.take_append_drop k (encodeGraphState s)
        simpa [hs.1] using happ.symm
      have hnone :
          decodeGraphState (encodeGraphState s' ++ (encodeGraphState s).drop k) = none := by
        have hempty : ((encodeGraphState s).drop k).isEmpty = false := by
          cases hdrop' : (encodeGraphState s).drop k with
          | nil =>
            cases hdrop hdrop'
          | cons _ _ =>
            rfl
        simp [decodeGraphState_encode_append s' ((encodeGraphState s).drop k) hs.2, hempty]
      have hrt := snapshot_codec_roundtrip s h
      rw [heq, hnone] at hrt
      cases hrt

def implicitGenesis (t0 : Int64) : GraphState :=
  GraphState.init t0.toInt

def applyPayload (s : GraphState) (e : Event) : GraphState :=
  match decodeGraphOp e.payload with
  | none => s
  | some op =>
    match step s e.timestamp.toInt op with
    | .ok (_, s') => s'
    | .error _ => s

def projectGraphState (t0 : Int64) (events : List Event) : GraphState :=
  events.foldl applyPayload (implicitGenesis t0)

theorem implicitGenesis_consecutive (t0 : Int64) :
    consecutiveEventIds (implicitGenesis t0).events = true := by
  simp [implicitGenesis, GraphState.init, consecutiveEventIds, eventIdsFromNewest]

theorem step_preserves_consecutive (s s' : GraphState) (now : Timestamp) (op : WriteOp)
    (eid : EventId) (hc : consecutiveEventIds s.events = true)
    (h : step s now op = .ok (eid, s')) :
    consecutiveEventIds s'.events = true := by
  have hid := GraphStoreSpec.step_event_id_and_clock s s' now op eid h
  have hlast := consecutiveEventIds_lastEventId s hc
  have hev : (nextEvent s now).eventId = s.events.length + 1 := by
    simp [nextEvent, hlast]
  rw [hid.2]
  exact consecutiveEventIds_prepend s (nextEvent s now) hc hev

theorem applyPayload_preserves_consecutive (s : GraphState) (e : Event)
    (h : consecutiveEventIds s.events = true) :
    consecutiveEventIds (applyPayload s e).events = true := by
  unfold applyPayload
  cases hd : decodeGraphOp e.payload with
  | none =>
    simpa [hd] using h
  | some op =>
    cases hs : step s e.timestamp.toInt op with
    | error err =>
      simpa [hd, hs] using h
    | ok p =>
      rcases p with ⟨eid, s'⟩
      simpa [hd, hs] using step_preserves_consecutive s s' e.timestamp.toInt op eid h hs

theorem foldl_applyPayload_preserves_consecutive (s : GraphState) (events : List Event)
    (h : consecutiveEventIds s.events = true) :
    consecutiveEventIds (events.foldl applyPayload s).events = true := by
  induction events generalizing s with
  | nil =>
    simpa using h
  | cons e rest ih =>
    simp [List.foldl]
    exact ih (applyPayload s e) (applyPayload_preserves_consecutive s e h)

theorem projectGraphState_consecutive (t0 : Int64) (events : List Event) :
    consecutiveEventIds (projectGraphState t0 events).events = true :=
  foldl_applyPayload_preserves_consecutive (implicitGenesis t0) events
    (implicitGenesis_consecutive t0)

theorem decodeGraphState_rejects_nonconsecutive (bs : Bytes) (s : GraphState)
    (h : decodeGraphState bs = some s) :
    consecutiveEventIds s.events = true := by
  have hs := decodeGraphState_sound bs s h
  simp [graphStateFits, Bool.and_eq_true] at hs
  exact hs.2.1.1.1.1.1

theorem snapshot_codec_rejects_nonconsecutive (s : GraphState)
    (hlists :
      listFits eventRowFits s.events = true ∧
        listFits vocabRowFits s.vocab = true ∧
          listFits nodeRowFits s.nodes = true ∧
            listFits edgeRowFits s.edges = true ∧
              listFits claimRowFits s.claims = true)
    (hids : consecutiveEventIds s.events = false) :
    decodeGraphState (encodeGraphState s) = none := by
  unfold decodeGraphState encodeGraphState
  simp [List.append_assoc]
  rw [decodeList_encode encodeEventRow decodeEventRow eventRowFits s.events _ hlists.1
    (fun x hx r => decodeEventRow_encode x hx r)]
  simp
  rw [decodeList_encode encodeVocabRow decodeVocabRow vocabRowFits s.vocab _ hlists.2.1
    (fun x hx r => decodeVocabRow_encode x hx r)]
  simp
  rw [decodeList_encode encodeNodeRow decodeNodeRow nodeRowFits s.nodes _ hlists.2.2.1
    (fun x hx r => decodeNodeRow_encode x hx r)]
  simp
  rw [decodeList_encode encodeEdgeRow decodeEdgeRow edgeRowFits s.edges _ hlists.2.2.2.1
    (fun x hx r => decodeEdgeRow_encode x hx r)]
  simp
  rw [← List.append_nil (encodeList encodeClaimRow s.claims)]
  rw [decodeList_encode encodeClaimRow decodeClaimRow claimRowFits s.claims [] hlists.2.2.2.2
    (fun x hx r => decodeClaimRow_encode x hx r)]
  simp [hids]

def projectGraphQueries (s : GraphState) (now : Timestamp) :
    List Kind × List NodeRow × List EdgeRow × List ClaimRow :=
  (s.activeVocabulary, s.activeNodes, s.activeEdges, s.activeClaims now)

structure TimedOp where
  timestamp : Int64
  op : WriteOp
  deriving DecidableEq, Repr

def replayCore (s : GraphState) : List TimedOp → GraphState
  | [] => s
  | t :: rest =>
    match step s t.timestamp.toInt t.op with
    | .ok (_, s') => replayCore s' rest
    | .error _ => replayCore s rest

theorem replayCore_preserves_consecutive (s : GraphState) (ops : List TimedOp)
    (h : consecutiveEventIds s.events = true) :
    consecutiveEventIds (replayCore s ops).events = true := by
  induction ops generalizing s with
  | nil =>
    simpa [replayCore] using h
  | cons t rest ih =>
    cases hs : step s t.timestamp.toInt t.op with
    | error err =>
      simpa [replayCore, hs] using ih s h
    | ok p =>
      rcases p with ⟨eid, s'⟩
      have hs' := step_preserves_consecutive s s' t.timestamp.toInt t.op eid h hs
      simpa [replayCore, hs] using ih s' hs'

def opsSucceed : GraphState → List TimedOp → Bool
  | _, [] => true
  | s, t :: rest =>
    opFits t.op &&
      match step s t.timestamp.toInt t.op with
      | .ok (_, s') => opsSucceed s' rest
      | .error _ => false

def appendOps : LogState → List TimedOp → Except LogError LogState
  | s, [] => .ok s
  | s, t :: rest =>
    match stepAppendBatch s [{ timestamp := t.timestamp, payload := encodeGraphOp t.op }] with
    | .error err => .error err
    | .ok s' => appendOps s' rest

def payloadsMatch : List Event → List TimedOp → Bool
  | [], [] => true
  | e :: es, t :: ts =>
    e.payload == encodeGraphOp t.op && e.timestamp == t.timestamp && payloadsMatch es ts
  | _, _ => false

theorem fold_encoded_events (s : GraphState) (events : List Event) (ops : List TimedOp)
    (hm : payloadsMatch events ops = true)
    (hok : opsSucceed s ops = true) :
    events.foldl applyPayload s = replayCore s ops := by
  induction ops generalizing s events with
  | nil =>
    cases events with
    | nil => simp [replayCore]
    | cons e es => simp [payloadsMatch] at hm
  | cons t rest ih =>
    cases events with
    | nil => simp [payloadsMatch] at hm
    | cons e es =>
      simp [payloadsMatch, Bool.and_eq_true] at hm
      simp [opsSucceed, Bool.and_eq_true] at hok
      have happ : applyPayload s e = replayCore s [t] := by
        simp [applyPayload, hm.1.1, hm.1.2, op_codec_roundtrip t.op hok.1]
        cases hs : step s t.timestamp.toInt t.op with
        | error err =>
          simp [hs] at hok
        | ok p =>
          simp [replayCore, hs]
      have hok' : opsSucceed (replayCore s [t]) rest = true := by
        cases hs : step s t.timestamp.toInt t.op with
        | error err =>
          simp [hs] at hok
        | ok p =>
          simpa [replayCore, hs] using hok.2
      have ih' := ih (replayCore s [t]) es hm.2 hok'
      simp [List.foldl, happ]
      cases hs : step s t.timestamp.toInt t.op with
      | error err =>
        simp [hs] at hok
      | ok p =>
        simpa [replayCore, hs] using ih'

theorem assignSeqs_singleton (next : UInt64) (inp : Input) :
    assignSeqs next [inp] = [{ seq := next, timestamp := inp.timestamp, payload := inp.payload }] := by
  simp [assignSeqs]
  cases succSeq next <;> simp

theorem appendOps_payloads (s s' : LogState) (ops : List TimedOp)
    (h : appendOps s ops = .ok s') :
    ∃ extra, s'.events = s.events ++ extra ∧ payloadsMatch extra ops = true := by
  induction ops generalizing s s' with
  | nil =>
    simp [appendOps] at h
    cases h
    exact ⟨[], by simp, by simp [payloadsMatch]⟩
  | cons t rest ih =>
    simp [appendOps] at h
    cases hs : stepAppendBatch s [{ timestamp := t.timestamp, payload := encodeGraphOp t.op }] with
    | error err =>
      simp [hs] at h
    | ok s1 =>
      simp [hs] at h
      have happ := stepAppendBatch_append_only s s1
        [{ timestamp := t.timestamp, payload := encodeGraphOp t.op }] hs
      rcases happ with ⟨_, next, _, hevents⟩
      have ih' := ih s1 s' h
      rcases ih' with ⟨extra, hev1, hm1⟩
      refine ⟨assignSeqs next [{ timestamp := t.timestamp, payload := encodeGraphOp t.op }] ++ extra,
        ?_, ?_⟩
      · simp [hev1, hevents, List.append_assoc]
      · simp [assignSeqs_singleton, payloadsMatch, hm1]

theorem appendOps_wellFormed (s s' : LogState) (ops : List TimedOp)
    (hw : wellFormed s = true)
    (h : appendOps s ops = .ok s') :
    wellFormed s' = true := by
  induction ops generalizing s s' with
  | nil =>
    simp [appendOps] at h
    cases h
    exact hw
  | cons t rest ih =>
    simp [appendOps] at h
    cases hs : stepAppendBatch s [{ timestamp := t.timestamp, payload := encodeGraphOp t.op }] with
    | error err =>
      simp [hs] at h
    | ok s1 =>
      simp [hs] at h
      exact ih s1 s' (stepAppendBatch_preserves_wellFormed s s1 _ hw hs) h

theorem wellFormed_timestamps (s : LogState) (hw : wellFormed s = true) :
    timestampsNondec none s.events = true := by
  simp [wellFormed] at hw
  exact hw.2

theorem appendOps_lastSeq (s s' : LogState) (ops : List TimedOp)
    (hw : wellFormed s = true)
    (h : appendOps s ops = .ok s') :
    s'.lastSeq.toNat = s.lastSeq.toNat + ops.length := by
  induction ops generalizing s s' with
  | nil =>
    simp [appendOps] at h
    cases h
    simp
  | cons t rest ih =>
    simp [appendOps] at h
    cases hs : stepAppendBatch s [{ timestamp := t.timestamp, payload := encodeGraphOp t.op }] with
    | error err =>
      simp [hs] at h
    | ok s1 =>
      simp [hs] at h
      have happ := stepAppendBatch_append_only s s1
        [{ timestamp := t.timestamp, payload := encodeGraphOp t.op }] hs
      rcases happ with ⟨_, next, hnext, hevents⟩
      have hseq : s1.lastSeq = next := by
        simp [LogState.lastSeq, hevents, assignSeqs_singleton]
      have hstep : next.toNat = s.lastSeq.toNat + 1 := by
        cases hlast : s.events.getLast? with
        | none =>
          simp [LogState.nextSeq, hlast] at hnext
          cases hnext
          simp [LogState.lastSeq, hlast]
          have hnz : s.firstSeq ≠ 0 := by
            simp [wellFormed] at hw
            exact hw.1.1.1
          have hpred : s.firstSeq - 1 ≠ seqMax := by
            intro heq
            have hsum : s.firstSeq - 1 + 1 = seqMax + 1 := congrArg (fun x => x + 1) heq
            have hzero : seqMax + 1 = 0 := by
              decide
            have : s.firstSeq = 0 := by
              simpa [u64_sub_one_add_one, hzero] using hsum
            exact hnz this
          have hlt : (s.firstSeq - 1).toNat + 1 < 18446744073709551616 := by
            have hneq : (s.firstSeq - 1).toNat ≠ 18446744073709551615 := by
              intro heq
              apply hpred
              exact UInt64.toNat_inj.mp (by simpa [seqMax] using heq)
            have := (s.firstSeq - 1).toNat_lt
            omega
          have hsum := congrArg UInt64.toNat (u64_sub_one_add_one s.firstSeq)
          rw [UInt64.toNat_add] at hsum
          have hmod : ((s.firstSeq - 1).toNat + UInt64.toNat 1) % (2 ^ 64) =
              (s.firstSeq - 1).toNat + 1 := by
            have hone : UInt64.toNat 1 = 1 := by decide
            rw [hone, Nat.mod_eq_of_lt hlt]
          rw [hmod] at hsum
          exact hsum.symm
        | some e =>
          simp [LogState.nextSeq, hlast] at hnext
          simp [LogState.lastSeq, hlast]
          have hsucc : succSeq e.seq = some next := by
            simpa [LogState.nextSeq, hlast] using hnext
          have hne : e.seq ≠ seqMax := by
            intro heq
            simp [succSeq, heq] at hsucc
          have hn : next = e.seq + 1 := by
            simp [succSeq] at hsucc
            cases hsucc
            rename_i _ heq
            exact heq.symm
          have hlt : e.seq.toNat + 1 < 18446744073709551616 := by
            have := e.seq.toNat_lt
            have hneq : e.seq.toNat ≠ 18446744073709551615 := by
              intro heq
              apply hne
              exact UInt64.toNat_inj.mp (by simpa [seqMax] using heq)
            omega
          rw [hn, UInt64.toNat_add]
          have hone : UInt64.toNat 1 = 1 := by decide
          rw [hone, Nat.mod_eq_of_lt hlt]
      have hw1 := stepAppendBatch_preserves_wellFormed s s1 _ hw hs
      have ih' := ih s1 s' hw1 h
      calc
        s'.lastSeq.toNat = s1.lastSeq.toNat + rest.length := ih'
        _ = next.toNat + rest.length := by rw [hseq]
        _ = (s.lastSeq.toNat + 1) + rest.length := by rw [hstep]
        _ = s.lastSeq.toNat + (rest.length + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 rest.length]

theorem log_replay_refines_core (t0 : Int64) (ops : List TimedOp) (flat : LogState)
    (hok : opsSucceed (implicitGenesis t0) ops = true)
    (happ : appendOps emptyState ops = .ok flat) :
    projectGraphState t0 flat.events = replayCore (implicitGenesis t0) ops ∧
      projectGraphQueries (projectGraphState t0 flat.events) (flat.lastTimestamp.getD t0).toInt =
        projectGraphQueries (replayCore (implicitGenesis t0) ops)
          (flat.lastTimestamp.getD t0).toInt := by
  have hp := appendOps_payloads emptyState flat ops happ
  rcases hp with ⟨extra, hevents, hm⟩
  have hempty : emptyState.events = [] := by
    simp [emptyState, LogState.events]
  have hm' : payloadsMatch flat.events ops = true := by
    simpa [hevents, hempty] using hm
  have hfold := fold_encoded_events (implicitGenesis t0) flat.events ops hm' hok
  refine ⟨?_, ?_⟩
  · simpa [projectGraphState] using hfold
  · simp [projectGraphQueries, projectGraphState, hfold]

theorem empty_log_implicit_genesis (t0 : Int64) :
    projectGraphState t0 [] = GraphState.init t0.toInt ∧
      (GraphState.init t0.toInt).lastEventId = 1 ∧
        emptyState.lastSeq = 0 := by
  simp [projectGraphState, implicitGenesis, emptyState, LogState.lastSeq, LogState.events,
    GraphState.lastEventId, GraphState.init]

theorem payloadsMatch_length (events : List Event) (ops : List TimedOp)
    (h : payloadsMatch events ops = true) :
    events.length = ops.length := by
  induction ops generalizing events with
  | nil =>
    cases events <;> simp [payloadsMatch] at h ⊢
  | cons t rest ih =>
    cases events with
    | nil =>
      simp [payloadsMatch] at h
    | cons e es =>
      simp [payloadsMatch] at h
      simp [ih es h.2]

theorem replayCore_lastEventId (s : GraphState) (ops : List TimedOp)
    (hok : opsSucceed s ops = true) :
    (replayCore s ops).lastEventId = s.lastEventId + ops.length := by
  induction ops generalizing s with
  | nil =>
    simp [replayCore]
  | cons t rest ih =>
    simp [opsSucceed, Bool.and_eq_true] at hok
    cases hs : step s t.timestamp.toInt t.op with
    | error err =>
      simp [hs] at hok
    | ok p =>
      rcases p with ⟨eid, s'⟩
      have hid := GraphStoreSpec.step_event_id_and_clock s s' t.timestamp.toInt t.op eid hs
      have hlast : s'.lastEventId = s.lastEventId + 1 := by
        simp [GraphState.lastEventId, hid.2, nextEvent]
      simp [replayCore, hs]
      have ih' := ih s' (by simpa [hs] using hok.2)
      calc
        (replayCore s' rest).lastEventId = s'.lastEventId + rest.length := ih'
        _ = (s.lastEventId + 1) + rest.length := by rw [hlast]
        _ = s.lastEventId + (rest.length + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 rest.length]

theorem clock_and_seq_alignment (t0 : Int64) (ops : List TimedOp) (flat : LogState)
    (hok : opsSucceed (implicitGenesis t0) ops = true)
    (happ : appendOps emptyState ops = .ok flat) :
    projectGraphState t0 flat.events = replayCore (implicitGenesis t0) ops ∧
      flat.events.length = ops.length ∧
        (replayCore (implicitGenesis t0) ops).lastEventId = ops.length + 1 ∧
          timestampsNondec none flat.events = true ∧
            flat.lastSeq.toNat = ops.length ∧
              (ops = [] → flat.lastSeq = 0) := by
  have hfold := log_replay_refines_core t0 ops flat hok happ
  have hp := appendOps_payloads emptyState flat ops happ
  rcases hp with ⟨extra, hevents, hm⟩
  have hlen : extra.length = ops.length := payloadsMatch_length extra ops hm
  have hempty : emptyState.events = [] := by
    simp [emptyState, LogState.events]
  have hinit : (implicitGenesis t0).lastEventId = 1 := by
    simp [implicitGenesis, GraphState.init, GraphState.lastEventId]
  have hwf := appendOps_wellFormed emptyState flat ops empty_wellFormed happ
  have hseq := appendOps_lastSeq emptyState flat ops empty_wellFormed happ
  have hemptySeq : emptyState.lastSeq.toNat = 0 := by
    decide
  refine ⟨hfold.1, ?_, ?_, wellFormed_timestamps flat hwf, ?_, ?_⟩
  · simp [hevents, hempty, hlen]
  · have hlast := replayCore_lastEventId (implicitGenesis t0) ops hok
    simpa [hinit, Nat.add_comm] using hlast
  · simpa [hemptySeq] using hseq
  · intro hemptyOps
    have : flat.lastSeq.toNat = 0 := by
      simpa [hemptyOps, hemptySeq] using hseq
    exact UInt64.toNat_inj.mp (by simp [this])

theorem snapshot_plus_tail_refines_core (states : List LogState) (throughSeq : UInt64)
    (t0 : Int64)
    (hne : states ≠ [])
    (hsort : sortSegments (states.map encodedFile) = states.map encodedFile)
    (hseq : ∀ s ∈ states, s.firstSeq ≠ 0)
    (hok : ∀ s ∈ states, batchChainOk (some s.firstSeq) none s.batches = true)
    (hw : ∀ s ∈ states, wellFormed s = true)
    (hchain : chainOk states = true)
    (hle : throughSeq.toNat ≤ (flattenStates states).lastSeq.toNat)
    (hstateFits :
      graphStateFits
          (List.foldl applyPayload (implicitGenesis t0)
            (prefixThrough (flattenStates states).events throughSeq)) =
        true)
    (hfit :
      (encodeGraphState
          (List.foldl applyPayload (implicitGenesis t0)
            (prefixThrough (flattenStates states).events throughSeq))).length ≤
        maxSnapshotLen) :
    let flat := flattenStates states
    let folded := List.foldl applyPayload (implicitGenesis t0) (prefixThrough flat.events throughSeq)
    let snap : Snapshot := { throughSeq, payload := encodeGraphState folded }
    decodeSnapshot (encodeSnapshot snap) = .ok snap ∧
      decodeGraphState snap.payload = some folded ∧
        (match readAfterSegments (states.map encodedFile) throughSeq (unboundedLimit flat) with
          | .ok tail =>
            List.foldl applyPayload folded tail =
              projectGraphState t0 flat.events
          | .error _ => False) := by
  let flat := flattenStates states
  let folded := List.foldl applyPayload (implicitGenesis t0) (prefixThrough flat.events throughSeq)
  let snap : Snapshot := { throughSeq, payload := encodeGraphState folded }
  have hpart := snapshot_tail_partition states throughSeq hne hsort hseq hok hw hchain hle
  have hround := snapshot_roundtrip snap hfit
  have hdec := snapshot_codec_roundtrip folded hstateFits
  refine ⟨hround, hdec, ?_⟩
  have hread := hpart.2.2
  simp [flat, hread]
  have hfold := foldl_prefix_tail applyPayload (implicitGenesis t0) flat.events throughSeq hpart.1
  simpa [projectGraphState, folded] using hfold.symm

theorem reader_graph_projection_consistent (maxSegmentBytes : Nat) (ops : List HandleOp)
    (t0 : Int64) :
    let world := runHandleOps (emptyHandleWorld maxSegmentBytes) ops
    (∀ idx reader,
        getReader world.readers idx = some reader →
          readerInv reader) ∧
      (∀ idx reader events,
          getReader world.readers idx = some reader →
            canonicalEvents world = .ok events →
              refreshReaderDisk reader world.store world.extras = .ok reader →
                isPrefixEvents reader.observed events = true ∧
                  projectGraphState t0 reader.observed =
                    projectGraphState t0 (events.take reader.observed.length)) := by
  have hlin := multi_handle_linearizability maxSegmentBytes ops
  refine ⟨hlin.1, ?_⟩
  intro idx reader events hget hcan href
  have hp := hlin.2.2.1 idx reader events hget hcan href
  refine ⟨hp.1, ?_⟩
  rw [hp.2]
  simp

end GraphBridge



