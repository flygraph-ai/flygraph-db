import EventLog
set_option linter.unusedSimpArgs false

namespace RevisedLog

open EventLogSpec

def headerPrefixV (version : UInt32) (firstSeq : UInt64) : Bytes :=
  magicBytes ++ encodeU32 version ++ encodeU32 0 ++ encodeU64 firstSeq ++ encodeU32 0

def encodeHeaderV (version : UInt32) (h : Header) : Bytes :=
  let pre := headerPrefixV version h.firstSeq
  pre ++ encodeU32 (crc32c pre)

def headerVersion (bs : Bytes) : Option UInt32 := (decodeU32 (bs.drop 8)).map Prod.fst

def decodeHeaderV (version : UInt32) (bs : Bytes) : Except LogError (Header × Bytes) :=
  if bs.length < headerLen then .error .corruptHeader
  else if bs.take 8 ≠ magicBytes then .error .corruptHeader
  else if headerVersion bs ≠ some version then .error .badVersion
  else
    match decodeU64 (bs.drop 16) with
    | none => .error .corruptHeader
    | some (firstSeq, _) =>
      if firstSeq = 0 ∨ bs.take headerLen ≠ encodeHeaderV version ⟨firstSeq⟩ then
        .error .corruptHeader
      else .ok (⟨firstSeq⟩, bs.drop headerLen)

theorem encodeHeaderV_one (h : Header) : encodeHeaderV 1 h = encodeHeader h := rfl

theorem encodeHeaderV_length (v : UInt32) (h : Header) : (encodeHeaderV v h).length = 32 := by
  simp [encodeHeaderV, headerPrefixV, magicBytes, encodeU32_length, encodeU64_length]

theorem encodeHeaderV_take8 (v : UInt32) (h : Header) (rest : Bytes) :
    (encodeHeaderV v h ++ rest).take 8 = magicBytes := by
  simp [encodeHeaderV, headerPrefixV, magicBytes, encodeU32, encodeU64, List.take]

theorem encodeHeaderV_drop8 (v : UInt32) (h : Header) (rest : Bytes) :
    (encodeHeaderV v h ++ rest).drop 8 =
      encodeU32 v ++ (encodeU32 0 ++ encodeU64 h.firstSeq ++ encodeU32 0 ++
        encodeU32 (crc32c (headerPrefixV v h.firstSeq)) ++ rest) := by
  simp [encodeHeaderV, headerPrefixV, magicBytes, List.append_assoc]

theorem encodeHeaderV_drop16 (v : UInt32) (h : Header) (rest : Bytes) :
    (encodeHeaderV v h ++ rest).drop 16 =
      encodeU64 h.firstSeq ++ (encodeU32 0 ++
        encodeU32 (crc32c (headerPrefixV v h.firstSeq)) ++ rest) := by
  have : (encodeHeaderV v h ++ rest).drop 16 = ((encodeHeaderV v h ++ rest).drop 8).drop 8 := by
    rw [List.drop_drop]
  rw [this, encodeHeaderV_drop8]
  simp [encodeU32, List.append_assoc]

theorem headerVersion_encode (v : UInt32) (h : Header) (rest : Bytes) :
    headerVersion (encodeHeaderV v h ++ rest) = some v := by
  simp only [headerVersion, encodeHeaderV_drop8, decodeU32_encode, Option.map_some]

theorem header_roundtripV (v : UInt32) (h : Header) (hne : h.firstSeq ≠ 0) (rest : Bytes) :
    decodeHeaderV v (encodeHeaderV v h ++ rest) = .ok (h, rest) := by
  have hl : ¬ (encodeHeaderV v h ++ rest).length < headerLen := by
    simp [encodeHeaderV_length, headerLen]
  have ht : (encodeHeaderV v h ++ rest).take headerLen = encodeHeaderV v h := by
    simp [headerLen, encodeHeaderV_length, List.take_left]
  have hd : (encodeHeaderV v h ++ rest).drop headerLen = rest := by
    simp [headerLen, encodeHeaderV_length, List.drop_left]
  unfold decodeHeaderV
  rw [ite_eq_right hl]
  simp [encodeHeaderV_take8, headerVersion_encode, encodeHeaderV_drop16, decodeU64_encode, ht, hd,
    hne]

theorem wrong_version_refused (v w : UInt32) (h : Header) (rest : Bytes) (hne : v ≠ w) :
    decodeHeaderV v (encodeHeaderV w h ++ rest) = .error .badVersion := by
  have hl : ¬ (encodeHeaderV w h ++ rest).length < headerLen := by
    simp [encodeHeaderV_length, headerLen]
  have : ¬ w = v := fun e => hne e.symm
  unfold decodeHeaderV
  rw [ite_eq_right hl]
  simp [encodeHeaderV_take8, headerVersion_encode, this]

theorem header_soundV (v : UInt32) (bs rest : Bytes) (h : Header)
    (ok : decodeHeaderV v bs = .ok (h, rest)) : bs = encodeHeaderV v h ++ rest := by
  unfold decodeHeaderV at ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok
  · cases ok
  · rename_i hc
    have hc := (not_or.mp hc).2
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    rw [← Classical.not_not.mp hc, List.take_append_drop]

theorem today_refuses_other_version (v : UInt32) (h : Header) (rest : Bytes) (hne : v ≠ 1) :
    decodeHeader (encodeHeaderV v h ++ rest) = .error .badVersion := by
  have hl : ¬ (encodeHeaderV v h ++ rest).length < headerLen := by
    simp [encodeHeaderV_length, headerLen]
  have ht : (encodeHeaderV v h ++ rest).take headerLen = encodeHeaderV v h ++ [] := by
    simp [headerLen, encodeHeaderV_length, List.take_left]
  have hv : (v != 1) = true := by simpa using hne
  unfold decodeHeader
  rw [ite_eq_right hl]
  simp only [ht, encodeHeaderV_take8, encodeHeaderV_drop8, decodeU32_encode, hv]
  simp

theorem today_segment_refuses_other_version (v : UInt32) (h : Header) (rest : Bytes)
    (hne : v ≠ 1) :
    decodeSegment (encodeHeaderV v h ++ rest) = .error .badVersion ∧
      repairSegment (encodeHeaderV v h ++ rest) = .error .badVersion := by
  simp [decodeSegment, repairSegment, today_refuses_other_version v h rest hne]

end RevisedLog
