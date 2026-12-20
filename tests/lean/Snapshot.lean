import Segments

set_option maxRecDepth 100000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace EventLogSpec

def snapshotMagic : Bytes := [0x46, 0x4C, 0x59, 0x47, 0x5F, 0x53, 0x4E, 0x50]

def snapshotHeaderLen : Nat := 32

def snapshotTrailerLen : Nat := 4

def maxSnapshotLen : Nat := 268435456

def snapshotFileName : String := "snapshot.fgsnap"

def snapshotTmpFileName : String := "snapshot.fgsnap.tmp"

inductive SnapshotError where
  | corruptSnapshot
  | log (err : LogError)
  deriving DecidableEq, Repr

structure Snapshot where
  throughSeq : UInt64
  payload : Bytes
  deriving DecidableEq, Repr

structure SnapshotStore where
  log : SegmentedLog
  snapshot : Option Bytes
  tmp : Option Bytes
  deriving DecidableEq, Repr

structure SnapshotDisk where
  published : Option Bytes
  tmp : Option Bytes
  deriving DecidableEq, Repr

inductive CrashPoint where
  | beforeWrite
  | afterTmpWrite
  | afterTmpSync
  | afterRename
  | afterDirSync
  deriving DecidableEq, Repr

def snapshotHeaderPrefix (throughSeq : UInt64) (payloadLen : UInt32) : Bytes :=
  snapshotMagic ++ encodeU32 1 ++ encodeU32 0 ++ encodeU64 throughSeq ++ encodeU32 payloadLen

def encodeSnapshotHeader (throughSeq : UInt64) (payloadLen : UInt32) : Bytes :=
  let pre := snapshotHeaderPrefix throughSeq payloadLen
  pre ++ encodeU32 (crc32c pre)

def encodeSnapshot (s : Snapshot) : Bytes :=
  let hdr := encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32
  let body := hdr ++ s.payload
  body ++ encodeU32 (crc32c body)

def decodeSnapshotHeader (bs : Bytes) : Except SnapshotError (UInt64 × UInt32 × Bytes) :=
  if bs.length < snapshotHeaderLen then
    .error .corruptSnapshot
  else
    let hdr := bs.take snapshotHeaderLen
    let rest := bs.drop snapshotHeaderLen
    if hdr.take 8 != snapshotMagic then
      .error .corruptSnapshot
    else
      match decodeU32 (hdr.drop 8) with
      | none => .error .corruptSnapshot
      | some (ver, afterVer) =>
        if ver != 1 then
          .error .corruptSnapshot
        else
          match decodeU32 afterVer with
          | none => .error .corruptSnapshot
          | some (flags, afterFlags) =>
            if flags != 0 then
              .error .corruptSnapshot
            else
              match decodeU64 afterFlags with
              | none => .error .corruptSnapshot
              | some (throughSeq, afterSeq) =>
                match decodeU32 afterSeq with
                | none => .error .corruptSnapshot
                | some (payloadLen, afterLen) =>
                  match decodeU32 afterLen with
                  | none => .error .corruptSnapshot
                  | some (crc, leftover) =>
                    if leftover != [] then
                      .error .corruptSnapshot
                    else if crc != crc32c (hdr.take 28) then
                      .error .corruptSnapshot
                    else if payloadLen.toNat > maxSnapshotLen then
                      .error .corruptSnapshot
                    else
                      .ok (throughSeq, payloadLen, rest)

def decodeSnapshot (bs : Bytes) : Except SnapshotError Snapshot :=
  match decodeSnapshotHeader bs with
  | .error err => .error err
  | .ok (throughSeq, payloadLen, rest) =>
    if bs.length != snapshotHeaderLen + payloadLen.toNat + snapshotTrailerLen then
      .error .corruptSnapshot
    else
      match takeBytes payloadLen.toNat rest with
      | none => .error .corruptSnapshot
      | some (payload, trailer) =>
        match decodeU32 trailer with
        | none => .error .corruptSnapshot
        | some (crc, leftover) =>
          if leftover != [] then
            .error .corruptSnapshot
          else if crc != crc32c (bs.take snapshotHeaderLen ++ payload) then
            .error .corruptSnapshot
          else
            .ok { throughSeq, payload }

def validateSnapshot (snap : Snapshot) (lastSeq : UInt64) : Except SnapshotError Snapshot :=
  if lastSeq.toNat < snap.throughSeq.toNat then
    .error .corruptSnapshot
  else
    .ok snap

def loadSnapshot (snapBytes : Option Bytes) (lastSeq : UInt64) :
    Except SnapshotError (Option Snapshot) :=
  match snapBytes with
  | none => .ok none
  | some bs =>
    match decodeSnapshot bs with
    | .error err => .error err
    | .ok snap =>
      match validateSnapshot snap lastSeq with
      | .error err => .error err
      | .ok valid => .ok (some valid)

def writeSnapshot (lastSeq : UInt64) (snap : Snapshot) : Except SnapshotError Bytes :=
  if lastSeq.toNat < snap.throughSeq.toNat then
    .error .corruptSnapshot
  else if snap.payload.length > maxSnapshotLen then
    .error .corruptSnapshot
  else
    .ok (encodeSnapshot snap)

def prefixThrough (events : List Event) (throughSeq : UInt64) : List Event :=
  events.filter fun e => e.seq.toNat ≤ throughSeq.toNat

def tailThrough (events : List Event) (throughSeq : UInt64) : List Event :=
  events.filter fun e => throughSeq.toNat < e.seq.toNat

def unboundedLimit (flat : LogState) : Nat :=
  flat.events.length

def replayPlan (files : List SegmentFile) (snapBytes : Option Bytes) :
    Except SnapshotError (Option Snapshot × List Event) :=
  match decodeSegments files with
  | .error err => .error (.log err)
  | .ok flat =>
    match loadSnapshot snapBytes flat.lastSeq with
    | .error err => .error err
    | .ok none =>
      match readAfterSegments files 0 (unboundedLimit flat) with
      | .error err => .error (.log err)
      | .ok tail => .ok (none, tail)
    | .ok (some snap) =>
      match readAfterSegments files snap.throughSeq (unboundedLimit flat) with
      | .error err => .error (.log err)
      | .ok tail => .ok (some snap, tail)

def emptySnapshotStore (maxSegmentBytes : Nat) : SnapshotStore :=
  { log := emptySegmentedLog maxSegmentBytes, snapshot := none, tmp := none }

def storeFiles (store : SnapshotStore) : List SegmentFile :=
  segmentFiles store.log

def saveSnapshot (store : SnapshotStore) (throughSeq : UInt64) (payload : Bytes) :
    Except SnapshotError SnapshotStore :=
  match decodeSegments (storeFiles store) with
  | .error err => .error (.log err)
  | .ok flat =>
    match writeSnapshot flat.lastSeq { throughSeq, payload } with
    | .error err => .error err
    | .ok bytes => .ok { store with snapshot := some bytes, tmp := none }

def deleteSnapshot (store : SnapshotStore) : SnapshotStore :=
  { store with snapshot := none, tmp := none }

def beginSave (store : SnapshotStore) (bytes : Bytes) : SnapshotStore :=
  { store with tmp := some bytes }

def crashBeforeRename (store : SnapshotStore) : SnapshotStore :=
  { store with tmp := none }

def commitSave (store : SnapshotStore) : SnapshotStore :=
  match store.tmp with
  | none => store
  | some bytes => { store with snapshot := some bytes, tmp := none }

def crashVisible (disk : SnapshotDisk) (newBytes : Bytes) : CrashPoint → Option Bytes
  | .beforeWrite => disk.published
  | .afterTmpWrite => disk.published
  | .afterTmpSync => disk.published
  | .afterRename => some newBytes
  | .afterDirSync => some newBytes

def snapshotAcceptable (bs : Bytes) (lastSeq : UInt64) : Bool :=
  match loadSnapshot (some bs) lastSeq with
  | .ok (some _) => true
  | _ => false

def repairSnapshot (snapBytes : Option Bytes) (lastSeq : UInt64) : Option Bytes :=
  match snapBytes with
  | none => none
  | some bs =>
    if snapshotAcceptable bs lastSeq then some bs else none

def repairSnapshotStore (store : SnapshotStore) :
    Except SnapshotError SnapshotStore :=
  match repairSegments (storeFiles store) with
  | .error err => .error (.log err)
  | .ok (files, _) =>
    match files.getLast? with
    | none => .error (.log .corruptHeader)
    | some active =>
      let log := { store.log with closed := files.dropLast, active }
      match decodeSegments files with
      | .error err => .error (.log err)
      | .ok flat =>
        .ok
          { log
            snapshot := repairSnapshot store.snapshot flat.lastSeq
            tmp := none }

def bumpCrc (n : UInt32) : UInt32 :=
  n + 1

theorem snapshotMagic_length : snapshotMagic.length = 8 := rfl

theorem snapshotHeaderPrefix_length (throughSeq : UInt64) (payloadLen : UInt32) :
    (snapshotHeaderPrefix throughSeq payloadLen).length = 28 := by
  simp [snapshotHeaderPrefix, snapshotMagic, encodeU32_length, encodeU64_length]

theorem encodeSnapshotHeader_length (throughSeq : UInt64) (payloadLen : UInt32) :
    (encodeSnapshotHeader throughSeq payloadLen).length = 32 := by
  simp [encodeSnapshotHeader, snapshotHeaderPrefix_length, encodeU32_length]

theorem encodeSnapshot_length (s : Snapshot) :
    (encodeSnapshot s).length = 36 + s.payload.length := by
  simp [encodeSnapshot, encodeSnapshotHeader_length, encodeU32_length]
  omega

theorem snapshotHeaderPrefix_take28 (throughSeq : UInt64) (payloadLen : UInt32) :
    (encodeSnapshotHeader throughSeq payloadLen).take 28 =
      snapshotHeaderPrefix throughSeq payloadLen := by
  simp [encodeSnapshotHeader, snapshotHeaderPrefix_length, List.take_left]

theorem encodeSnapshotHeader_take8 (throughSeq : UInt64) (payloadLen : UInt32) :
    (encodeSnapshotHeader throughSeq payloadLen).take 8 = snapshotMagic := by
  simp [encodeSnapshotHeader, snapshotHeaderPrefix, snapshotMagic, encodeU32, encodeU64, List.take]

theorem encodeSnapshotHeader_expand (throughSeq : UInt64) (payloadLen : UInt32) :
    encodeSnapshotHeader throughSeq payloadLen =
      snapshotMagic ++ encodeU32 1 ++ encodeU32 0 ++ encodeU64 throughSeq ++
        encodeU32 payloadLen ++
          encodeU32 (crc32c (snapshotHeaderPrefix throughSeq payloadLen)) := by
  simp [encodeSnapshotHeader, snapshotHeaderPrefix, List.append_assoc]

theorem drop8_encodeSnapshotHeader (throughSeq : UInt64) (payloadLen : UInt32) :
    (encodeSnapshotHeader throughSeq payloadLen).drop 8 =
      encodeU32 1 ++ encodeU32 0 ++ encodeU64 throughSeq ++ encodeU32 payloadLen ++
        encodeU32 (crc32c (snapshotHeaderPrefix throughSeq payloadLen)) := by
  rw [encodeSnapshotHeader_expand]
  simp [snapshotMagic]

theorem take_snapshot_header_append (throughSeq : UInt64) (payloadLen : UInt32) (rest : Bytes) :
    (encodeSnapshotHeader throughSeq payloadLen ++ rest).take snapshotHeaderLen =
      encodeSnapshotHeader throughSeq payloadLen := by
  simp [snapshotHeaderLen, encodeSnapshotHeader_length, List.take_left]

theorem drop_snapshot_header_append (throughSeq : UInt64) (payloadLen : UInt32) (rest : Bytes) :
    (encodeSnapshotHeader throughSeq payloadLen ++ rest).drop snapshotHeaderLen = rest := by
  simp [snapshotHeaderLen, encodeSnapshotHeader_length, List.drop_left]

theorem snapshot_header_roundtrip (throughSeq : UInt64) (payloadLen : UInt32)
    (hfit : payloadLen.toNat ≤ maxSnapshotLen) (rest : Bytes) :
    decodeSnapshotHeader (encodeSnapshotHeader throughSeq payloadLen ++ rest) =
      .ok (throughSeq, payloadLen, rest) := by
  have hlen :
      ¬ (encodeSnapshotHeader throughSeq payloadLen ++ rest).length < snapshotHeaderLen := by
    simp [encodeSnapshotHeader_length, snapshotHeaderLen]
  unfold decodeSnapshotHeader
  simp [hlen, take_snapshot_header_append, drop_snapshot_header_append,
    encodeSnapshotHeader_take8]
  rw [drop8_encodeSnapshotHeader]
  simp [List.append_assoc, decodeU32_encode, decodeU64_encode]
  have hlen32 : ¬ 32 + rest.length < 32 := by omega
  have hcrc :
      (encodeSnapshotHeader throughSeq payloadLen).take 28 =
        snapshotHeaderPrefix throughSeq payloadLen :=
    snapshotHeaderPrefix_take28 throughSeq payloadLen
  have hdec :
      decodeU32 (encodeU32 (crc32c (snapshotHeaderPrefix throughSeq payloadLen))) =
        some (crc32c (snapshotHeaderPrefix throughSeq payloadLen), []) := by
    simpa using decodeU32_encode (crc32c (snapshotHeaderPrefix throughSeq payloadLen)) []
  have hnle : ¬ payloadLen.toNat > maxSnapshotLen := Nat.not_lt.mpr hfit
  simp [encodeSnapshotHeader_length, snapshotHeaderLen, hlen32, hcrc, hdec, hnle]

theorem payload_len_toUInt32 (s : Snapshot) (hfit : s.payload.length ≤ maxSnapshotLen) :
    s.payload.length.toUInt32.toNat = s.payload.length := by
  have hlt : s.payload.length < 4294967296 := by
    have : maxSnapshotLen < 4294967296 := by decide
    omega
  exact nat_toUInt32_toNat s.payload.length hlt

theorem encodeSnapshot_expand (s : Snapshot) :
    encodeSnapshot s =
      encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload ++
        encodeU32
          (crc32c
            (encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload)) := by
  simp [encodeSnapshot, List.append_assoc]

theorem decodeSnapshot_short (bs : Bytes) (h : bs.length < snapshotHeaderLen) :
    decodeSnapshot bs = .error .corruptSnapshot := by
  simp [decodeSnapshot, decodeSnapshotHeader, h]

theorem decodeSnapshot_len_mismatch (bs : Bytes) (throughSeq : UInt64) (payloadLen : UInt32)
    (rest : Bytes)
    (hh : decodeSnapshotHeader bs = .ok (throughSeq, payloadLen, rest))
    (hlen : bs.length ≠ snapshotHeaderLen + payloadLen.toNat + snapshotTrailerLen) :
    decodeSnapshot bs = .error .corruptSnapshot := by
  unfold decodeSnapshot
  simp [hh, hlen]

theorem decodeSnapshot_ok_of (bs payload trailer : Bytes) (throughSeq : UInt64)
    (payloadLen : UInt32) (rest : Bytes) (crc : UInt32)
    (hh : decodeSnapshotHeader bs = .ok (throughSeq, payloadLen, rest))
    (hlen : bs.length = snapshotHeaderLen + payloadLen.toNat + snapshotTrailerLen)
    (htake : takeBytes payloadLen.toNat rest = some (payload, trailer))
    (hdec : decodeU32 trailer = some (crc, []))
    (hcrc : crc = crc32c (bs.take snapshotHeaderLen ++ payload)) :
    decodeSnapshot bs = .ok { throughSeq, payload } := by
  have hne : ¬ bs.length ≠ snapshotHeaderLen + payloadLen.toNat + snapshotTrailerLen := by
    simp [hlen]
  unfold decodeSnapshot
  simp [hh, hne, htake, hdec, hcrc]

theorem decodeSnapshot_crc_mismatch (bs payload trailer : Bytes) (throughSeq : UInt64)
    (payloadLen : UInt32) (rest : Bytes) (crc : UInt32)
    (hh : decodeSnapshotHeader bs = .ok (throughSeq, payloadLen, rest))
    (hlen : bs.length = snapshotHeaderLen + payloadLen.toNat + snapshotTrailerLen)
    (htake : takeBytes payloadLen.toNat rest = some (payload, trailer))
    (hdec : decodeU32 trailer = some (crc, []))
    (hcrc : crc ≠ crc32c (bs.take snapshotHeaderLen ++ payload)) :
    decodeSnapshot bs = .error .corruptSnapshot := by
  have hne : ¬ bs.length ≠ snapshotHeaderLen + payloadLen.toNat + snapshotTrailerLen := by
    simp [hlen]
  unfold decodeSnapshot
  simp [hh, hne, htake, hdec, hcrc]

theorem snapshot_roundtrip (s : Snapshot) (hfit : s.payload.length ≤ maxSnapshotLen) :
    decodeSnapshot (encodeSnapshot s) = .ok s := by
  have hlen32 : s.payload.length.toUInt32.toNat = s.payload.length :=
    payload_len_toUInt32 s hfit
  have hfit32 : s.payload.length.toUInt32.toNat ≤ maxSnapshotLen := by
    simpa [hlen32] using hfit
  let rest :=
    s.payload ++
      encodeU32
        (crc32c (encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload))
  have hhdr :=
    snapshot_header_roundtrip s.throughSeq s.payload.length.toUInt32 hfit32 rest
  have htake :
      takeBytes s.payload.length rest =
        some
          (s.payload,
            encodeU32
              (crc32c
                (encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload))) :=
    takeBytes_append s.payload
      (encodeU32
        (crc32c (encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload)))
  have henc : encodeSnapshot s =
      encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ rest := by
    simp [encodeSnapshot_expand, rest, List.append_assoc]
  have hlenEq :
      (encodeSnapshot s).length =
        snapshotHeaderLen + s.payload.length.toUInt32.toNat + snapshotTrailerLen := by
    simp [encodeSnapshot_length, snapshotHeaderLen, snapshotTrailerLen, hlen32]
    omega
  have hbody :
      (encodeSnapshot s).take snapshotHeaderLen ++ s.payload =
        encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload := by
    simp [encodeSnapshot, snapshotHeaderLen, encodeSnapshotHeader_length, List.take_left]
  have hdecCrc :
      decodeU32
          (encodeU32
            (crc32c
              (encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload))) =
        some
          (crc32c
              (encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload),
            []) := by
    simpa using
      decodeU32_encode
        (crc32c (encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload)) []
  have htake' :
      takeBytes s.payload.length.toUInt32.toNat rest =
        some
          (s.payload,
            encodeU32
              (crc32c
                (encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload))) := by
    simpa [hlen32] using htake
  have hhdr' :
      decodeSnapshotHeader (encodeSnapshot s) =
        .ok (s.throughSeq, s.payload.length.toUInt32, rest) := by
    simpa [henc] using hhdr
  have hcrc :
      crc32c (encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload) =
        crc32c ((encodeSnapshot s).take snapshotHeaderLen ++ s.payload) := by
    simp [hbody]
  exact
    decodeSnapshot_ok_of (encodeSnapshot s) s.payload
      (encodeU32
        (crc32c (encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload)))
      s.throughSeq s.payload.length.toUInt32 rest
      (crc32c (encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload)) hhdr'
      hlenEq htake' hdecCrc hcrc.symm

theorem uint32_succ_ne (n : UInt32) : n + 1 ≠ n := by
  intro h
  have hnat : (n + 1).toNat = n.toNat := congrArg UInt32.toNat h
  simp [UInt32.toNat_add] at hnat
  have hn : n.toNat < 4294967296 := n.toNat_lt
  by_cases hlt : n.toNat + 1 < 4294967296
  · have hmod : (n.toNat + 1) % 4294967296 = n.toNat + 1 := Nat.mod_eq_of_lt hlt
    omega
  · have heq : n.toNat + 1 = 4294967296 := by omega
    have hmod : (n.toNat + 1) % 4294967296 = 0 := by
      rw [heq]
    omega

theorem bumpCrc_ne (n : UInt32) : bumpCrc n ≠ n :=
  uint32_succ_ne n

theorem encodeSnapshot_drop8 (s : Snapshot) :
    (encodeSnapshot s).drop 8 =
      encodeU32 1 ++ encodeU32 0 ++ encodeU64 s.throughSeq ++
        encodeU32 s.payload.length.toUInt32 ++
          encodeU32 (crc32c (snapshotHeaderPrefix s.throughSeq s.payload.length.toUInt32)) ++
            s.payload ++
              encodeU32
                (crc32c
                  (encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload)) := by
  rw [encodeSnapshot_expand, encodeSnapshotHeader_expand]
  simp [snapshotMagic, List.append_assoc]

theorem encodeSnapshot_drop12 (s : Snapshot) :
    (encodeSnapshot s).drop 12 =
      encodeU32 0 ++ encodeU64 s.throughSeq ++ encodeU32 s.payload.length.toUInt32 ++
        encodeU32 (crc32c (snapshotHeaderPrefix s.throughSeq s.payload.length.toUInt32)) ++
          s.payload ++
            encodeU32
              (crc32c
                (encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload)) := by
  have h : (encodeSnapshot s).drop 12 = ((encodeSnapshot s).drop 8).drop 4 := by
    simp [List.drop_drop]
  rw [h, encodeSnapshot_drop8]
  simp [encodeU32, List.append_assoc]

theorem encodeSnapshot_drop16 (s : Snapshot) :
    (encodeSnapshot s).drop 16 =
      encodeU64 s.throughSeq ++ encodeU32 s.payload.length.toUInt32 ++
        encodeU32 (crc32c (snapshotHeaderPrefix s.throughSeq s.payload.length.toUInt32)) ++
          s.payload ++
            encodeU32
              (crc32c
                (encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload)) := by
  have h : (encodeSnapshot s).drop 16 = ((encodeSnapshot s).drop 12).drop 4 := by
    simp [List.drop_drop]
  rw [h, encodeSnapshot_drop12]
  simp [encodeU32, List.append_assoc]

def corruptMagic (s : Snapshot) : Bytes :=
  [0x00, 0x4C, 0x59, 0x47, 0x5F, 0x53, 0x4E, 0x50] ++ (encodeSnapshot s).drop 8

def corruptVersion (s : Snapshot) : Bytes :=
  snapshotMagic ++ encodeU32 2 ++ (encodeSnapshot s).drop 12

def corruptFlags (s : Snapshot) : Bytes :=
  snapshotMagic ++ encodeU32 1 ++ encodeU32 1 ++ (encodeSnapshot s).drop 16

def corruptHeaderCrc (s : Snapshot) : Bytes :=
  (encodeSnapshot s).take 28 ++
    encodeU32 (bumpCrc (crc32c (snapshotHeaderPrefix s.throughSeq s.payload.length.toUInt32))) ++
      (encodeSnapshot s).drop 32

def corruptPayloadCrc (s : Snapshot) : Bytes :=
  (encodeSnapshot s).take ((encodeSnapshot s).length - 4) ++
    encodeU32
      (bumpCrc
        (crc32c (encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload)))

theorem corruptMagic_length (s : Snapshot) :
    (corruptMagic s).length = (encodeSnapshot s).length := by
  have h : 8 ≤ (encodeSnapshot s).length := by
    simp [encodeSnapshot_length]
    omega
  simp [corruptMagic, List.length_append, List.length_drop, snapshotMagic_length]
  omega

theorem decodeSnapshot_corruptMagic (s : Snapshot) :
    decodeSnapshot (corruptMagic s) = .error .corruptSnapshot := by
  have hlen : ¬ (corruptMagic s).length < snapshotHeaderLen := by
    simp [corruptMagic_length, encodeSnapshot_length, snapshotHeaderLen]
    omega
  have htake : (corruptMagic s).take snapshotHeaderLen =
      [0x00, 0x4C, 0x59, 0x47, 0x5F, 0x53, 0x4E, 0x50] ++
        ((encodeSnapshot s).drop 8).take 24 := by
    simp [corruptMagic, snapshotHeaderLen]
  have hmagic : ((corruptMagic s).take snapshotHeaderLen).take 8 ≠ snapshotMagic := by
    simp [htake, snapshotMagic]
  unfold decodeSnapshot decodeSnapshotHeader
  simp [hlen, hmagic]

theorem decodeSnapshot_corruptVersion (s : Snapshot) :
    decodeSnapshot (corruptVersion s) = .error .corruptSnapshot := by
  have hlenBytes : (corruptVersion s).length = (encodeSnapshot s).length := by
    have h : 12 ≤ (encodeSnapshot s).length := by
      simp [encodeSnapshot_length]
      omega
    simp [corruptVersion, snapshotMagic, encodeU32_length, List.length_append, List.length_drop]
    omega
  have hlen : ¬ (corruptVersion s).length < snapshotHeaderLen := by
    simp [hlenBytes, encodeSnapshot_length, snapshotHeaderLen]
    omega
  have htake :
      (corruptVersion s).take snapshotHeaderLen =
        snapshotMagic ++ encodeU32 2 ++ ((encodeSnapshot s).drop 12).take 20 := by
    simp [corruptVersion, snapshotHeaderLen, snapshotMagic, encodeU32]
  have hmagic : ((corruptVersion s).take snapshotHeaderLen).take 8 = snapshotMagic := by
    simp [htake, snapshotMagic]
  have hdrop :
      ((corruptVersion s).take snapshotHeaderLen).drop 8 =
        encodeU32 2 ++ ((encodeSnapshot s).drop 12).take 20 := by
    simp [htake, snapshotMagic]
  unfold decodeSnapshot decodeSnapshotHeader
  simp [hlen, hmagic, hdrop, decodeU32_encode]

theorem decodeSnapshot_corruptFlags (s : Snapshot) :
    decodeSnapshot (corruptFlags s) = .error .corruptSnapshot := by
  have hlenBytes : (corruptFlags s).length = (encodeSnapshot s).length := by
    have h : 16 ≤ (encodeSnapshot s).length := by
      simp [encodeSnapshot_length]
      omega
    simp [corruptFlags, snapshotMagic, encodeU32_length, List.length_append, List.length_drop]
    omega
  have hlen : ¬ (corruptFlags s).length < snapshotHeaderLen := by
    simp [hlenBytes, encodeSnapshot_length, snapshotHeaderLen]
    omega
  have htake :
      (corruptFlags s).take snapshotHeaderLen =
        snapshotMagic ++ encodeU32 1 ++ encodeU32 1 ++ ((encodeSnapshot s).drop 16).take 16 := by
    simp [corruptFlags, snapshotHeaderLen, snapshotMagic, encodeU32]
  have hmagic : ((corruptFlags s).take snapshotHeaderLen).take 8 = snapshotMagic := by
    simp [htake, snapshotMagic]
  have hdrop :
      ((corruptFlags s).take snapshotHeaderLen).drop 8 =
        encodeU32 1 ++ encodeU32 1 ++ ((encodeSnapshot s).drop 16).take 16 := by
    simp [htake, snapshotMagic]
  unfold decodeSnapshot decodeSnapshotHeader
  simp [hlen, hmagic, hdrop, decodeU32_encode]

theorem encodeSnapshot_take28 (s : Snapshot) :
    (encodeSnapshot s).take 28 = snapshotHeaderPrefix s.throughSeq s.payload.length.toUInt32 := by
  simp [encodeSnapshot, encodeSnapshotHeader, snapshotHeaderPrefix_length, List.take_append_of_le_length,
    List.take_left]

theorem corruptHeaderCrc_length (s : Snapshot) :
    (corruptHeaderCrc s).length = (encodeSnapshot s).length := by
  have h28 : 28 ≤ (encodeSnapshot s).length := by
    simp [encodeSnapshot_length]
    omega
  have h32 : 32 ≤ (encodeSnapshot s).length := by
    simp [encodeSnapshot_length]
    omega
  simp [corruptHeaderCrc, encodeU32_length, List.length_append, List.length_take, List.length_drop]
  omega

theorem decodeSnapshot_corruptHeaderCrc (s : Snapshot)
    (hfit : s.payload.length ≤ maxSnapshotLen) :
    decodeSnapshot (corruptHeaderCrc s) = .error .corruptSnapshot := by
  have hlen : ¬ (corruptHeaderCrc s).length < snapshotHeaderLen := by
    simp [corruptHeaderCrc_length, encodeSnapshot_length, snapshotHeaderLen]
    omega
  have htake32 :
      (corruptHeaderCrc s).take snapshotHeaderLen =
        snapshotHeaderPrefix s.throughSeq s.payload.length.toUInt32 ++
          encodeU32
            (bumpCrc (crc32c (snapshotHeaderPrefix s.throughSeq s.payload.length.toUInt32))) := by
    have htake28 : (encodeSnapshot s).take 28 =
        snapshotHeaderPrefix s.throughSeq s.payload.length.toUInt32 :=
      encodeSnapshot_take28 s
    have hpref :
        ((encodeSnapshot s).take 28 ++
            encodeU32
              (bumpCrc
                (crc32c (snapshotHeaderPrefix s.throughSeq s.payload.length.toUInt32)))).length =
          32 := by
      have h28 : 28 ≤ (encodeSnapshot s).length := by
        simp [encodeSnapshot_length]
        omega
      simp [encodeU32_length, List.length_append, List.length_take, h28]
    have h32le : 32 ≤ (corruptHeaderCrc s).length := by
      simp [corruptHeaderCrc_length, encodeSnapshot_length]
      omega
    calc
      (corruptHeaderCrc s).take snapshotHeaderLen =
          (((encodeSnapshot s).take 28 ++
                encodeU32
                  (bumpCrc
                    (crc32c (snapshotHeaderPrefix s.throughSeq s.payload.length.toUInt32)))) ++
              (encodeSnapshot s).drop 32).take 32 := by
        simp [corruptHeaderCrc, snapshotHeaderLen, List.append_assoc]
      _ = (encodeSnapshot s).take 28 ++
            encodeU32
              (bumpCrc (crc32c (snapshotHeaderPrefix s.throughSeq s.payload.length.toUInt32))) := by
        rw [← hpref]
        exact List.take_left
      _ = snapshotHeaderPrefix s.throughSeq s.payload.length.toUInt32 ++
            encodeU32
              (bumpCrc (crc32c (snapshotHeaderPrefix s.throughSeq s.payload.length.toUInt32))) := by
        simp [htake28]
  have hmagic : ((corruptHeaderCrc s).take snapshotHeaderLen).take 8 = snapshotMagic := by
    simp [htake32, snapshotHeaderPrefix, snapshotMagic, encodeU32, encodeU64]
  have hdrop8 :
      ((corruptHeaderCrc s).take snapshotHeaderLen).drop 8 =
        encodeU32 1 ++ encodeU32 0 ++ encodeU64 s.throughSeq ++
          encodeU32 s.payload.length.toUInt32 ++
            encodeU32
              (bumpCrc (crc32c (snapshotHeaderPrefix s.throughSeq s.payload.length.toUInt32))) := by
    simp [htake32, snapshotHeaderPrefix, snapshotMagic]
  have htake28 :
      ((corruptHeaderCrc s).take snapshotHeaderLen).take 28 =
        snapshotHeaderPrefix s.throughSeq s.payload.length.toUInt32 := by
    simp [htake32, snapshotHeaderPrefix_length, List.take_left]
  have hne :
      bumpCrc (crc32c (snapshotHeaderPrefix s.throughSeq s.payload.length.toUInt32)) ≠
        crc32c (snapshotHeaderPrefix s.throughSeq s.payload.length.toUInt32) :=
    bumpCrc_ne _
  have hlen32 : s.payload.length.toUInt32.toNat = s.payload.length :=
    payload_len_toUInt32 s hfit
  have hnle : ¬ s.payload.length.toUInt32.toNat > maxSnapshotLen := by
    simpa [hlen32] using Nat.not_lt.mpr hfit
  have hhdr : decodeSnapshotHeader (corruptHeaderCrc s) = .error .corruptSnapshot := by
    unfold decodeSnapshotHeader
    simp [hlen, hmagic]
    rw [hdrop8]
    simp [List.append_assoc, decodeU32_encode, decodeU64_encode]
    rw [htake28]
    have hdec :
        decodeU32
            (encodeU32
              (bumpCrc (crc32c (snapshotHeaderPrefix s.throughSeq s.payload.length.toUInt32)))) =
          some
            (bumpCrc (crc32c (snapshotHeaderPrefix s.throughSeq s.payload.length.toUInt32)), []) := by
      simpa using
        decodeU32_encode
          (bumpCrc (crc32c (snapshotHeaderPrefix s.throughSeq s.payload.length.toUInt32))) []
    rw [hdec]
    simp [hne]
  simp [decodeSnapshot, hhdr]

theorem encodeSnapshot_drop_trailer (s : Snapshot) :
    (encodeSnapshot s).take ((encodeSnapshot s).length - 4) =
      encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload := by
  let body := encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload
  have henc : encodeSnapshot s = body ++ encodeU32 (crc32c body) := by
    simp [encodeSnapshot, body, List.append_assoc]
  have hlen : (encodeSnapshot s).length - 4 = body.length := by
    simp [henc, encodeU32_length]
  rw [henc]
  have : (body ++ encodeU32 (crc32c body)).length - 4 = body.length := by
    simp [encodeU32_length]
  rw [this, List.take_left]

theorem corruptPayloadCrc_length (s : Snapshot) :
    (corruptPayloadCrc s).length = (encodeSnapshot s).length := by
  have h4 : 4 ≤ (encodeSnapshot s).length := by
    simp [encodeSnapshot_length]
    omega
  simp [corruptPayloadCrc, encodeU32_length, List.length_append, List.length_take]
  omega

theorem decodeSnapshot_corruptPayloadCrc (s : Snapshot)
    (hfit : s.payload.length ≤ maxSnapshotLen) :
    decodeSnapshot (corruptPayloadCrc s) = .error .corruptSnapshot := by
  have hlen32 : s.payload.length.toUInt32.toNat = s.payload.length :=
    payload_len_toUInt32 s hfit
  have hfit32 : s.payload.length.toUInt32.toNat ≤ maxSnapshotLen := by
    simpa [hlen32] using hfit
  let crc :=
    crc32c (encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload)
  have hbytes :
      corruptPayloadCrc s =
        encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload ++
          encodeU32 (bumpCrc crc) := by
    simp [corruptPayloadCrc, encodeSnapshot_drop_trailer, crc, List.append_assoc]
  let rest := s.payload ++ encodeU32 (bumpCrc crc)
  have hhdr :=
    snapshot_header_roundtrip s.throughSeq s.payload.length.toUInt32 hfit32 rest
  have htake :
      takeBytes s.payload.length rest = some (s.payload, encodeU32 (bumpCrc crc)) :=
    takeBytes_append s.payload (encodeU32 (bumpCrc crc))
  have henc :
      corruptPayloadCrc s =
        encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ rest := by
    simp [hbytes, rest, List.append_assoc]
  have hlenEq :
      (corruptPayloadCrc s).length =
        snapshotHeaderLen + s.payload.length.toUInt32.toNat + snapshotTrailerLen := by
    simp [corruptPayloadCrc_length, encodeSnapshot_length, snapshotHeaderLen, snapshotTrailerLen,
      hlen32]
    omega
  have hbody :
      (corruptPayloadCrc s).take snapshotHeaderLen ++ s.payload =
        encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload := by
    simp [hbytes, snapshotHeaderLen, encodeSnapshotHeader_length, List.take_left]
  have hdecCrc :
      decodeU32 (encodeU32 (bumpCrc crc)) = some (bumpCrc crc, []) := by
    simpa using decodeU32_encode (bumpCrc crc) []
  have hne : bumpCrc crc ≠ crc := bumpCrc_ne crc
  have htake' :
      takeBytes s.payload.length.toUInt32.toNat rest =
        some (s.payload, encodeU32 (bumpCrc crc)) := by
    simpa [hlen32] using htake
  have hhdr' :
      decodeSnapshotHeader (corruptPayloadCrc s) =
        .ok (s.throughSeq, s.payload.length.toUInt32, rest) := by
    simpa [henc] using hhdr
  have hcrc :
      bumpCrc crc ≠ crc32c ((corruptPayloadCrc s).take snapshotHeaderLen ++ s.payload) := by
    simpa [hbody, crc] using hne
  exact
    decodeSnapshot_crc_mismatch (corruptPayloadCrc s) s.payload (encodeU32 (bumpCrc crc))
      s.throughSeq s.payload.length.toUInt32 rest (bumpCrc crc) hhdr' hlenEq htake' hdecCrc hcrc

theorem encodeSnapshot_take_header (s : Snapshot) (k : Nat) (hk : snapshotHeaderLen ≤ k) :
    ((encodeSnapshot s).take k).take snapshotHeaderLen =
      encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 := by
  have hmin : min snapshotHeaderLen k = snapshotHeaderLen := Nat.min_eq_left hk
  have henc :
      encodeSnapshot s =
        encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++
          (s.payload ++
            encodeU32
              (crc32c
                (encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload))) := by
    simp [encodeSnapshot_expand, List.append_assoc]
  rw [List.take_take, hmin, henc]
  simp [snapshotHeaderLen, encodeSnapshotHeader_length, List.take_left]

theorem encodeSnapshot_take_append (s : Snapshot) (k : Nat) (hk : snapshotHeaderLen ≤ k) :
    (encodeSnapshot s).take k =
      encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++
        ((encodeSnapshot s).drop snapshotHeaderLen).take (k - snapshotHeaderLen) := by
  have henc :
      encodeSnapshot s =
        encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++
          (encodeSnapshot s).drop snapshotHeaderLen := by
    simp [encodeSnapshot, snapshotHeaderLen, encodeSnapshotHeader_length]
  conv =>
    lhs
    rw [henc]
  rw [List.take_append]
  have hlenHdr :
      (encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32).length = snapshotHeaderLen := by
    simp [encodeSnapshotHeader_length, snapshotHeaderLen]
  have htakeHdr :
      (encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32).take k =
        encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 :=
    List.take_of_length_le (by simp [hlenHdr, hk])
  simp [hlenHdr, htakeHdr]

theorem decodeSnapshot_truncated_encode (s : Snapshot) (hfit : s.payload.length ≤ maxSnapshotLen)
    (k : Nat) (hk : k < (encodeSnapshot s).length) :
    decodeSnapshot ((encodeSnapshot s).take k) = .error .corruptSnapshot := by
  by_cases hshort : k < snapshotHeaderLen
  · have : ((encodeSnapshot s).take k).length < snapshotHeaderLen := by
      have : k ≤ (encodeSnapshot s).length := Nat.le_of_lt hk
      simp [List.length_take, this]
      omega
    exact decodeSnapshot_short _ this
  · have hge : snapshotHeaderLen ≤ k := Nat.le_of_not_gt hshort
    have hlen32 : s.payload.length.toUInt32.toNat = s.payload.length :=
      payload_len_toUInt32 s hfit
    have hfit32 : s.payload.length.toUInt32.toNat ≤ maxSnapshotLen := by
      simpa [hlen32] using hfit
    have henc := encodeSnapshot_take_append s k hge
    have hhdr :=
      snapshot_header_roundtrip s.throughSeq s.payload.length.toUInt32 hfit32
        (((encodeSnapshot s).drop snapshotHeaderLen).take (k - snapshotHeaderLen))
    have hlenTake : ((encodeSnapshot s).take k).length = k := by
      have : k ≤ (encodeSnapshot s).length := Nat.le_of_lt hk
      simp [List.length_take, this]
    have hne :
        ((encodeSnapshot s).take k).length ≠
          snapshotHeaderLen + s.payload.length.toUInt32.toNat + snapshotTrailerLen := by
      have hfull :
          snapshotHeaderLen + s.payload.length.toUInt32.toNat + snapshotTrailerLen =
            (encodeSnapshot s).length := by
        simp [encodeSnapshot_length, snapshotHeaderLen, snapshotTrailerLen, hlen32]
        omega
      have h36 : snapshotHeaderLen + snapshotTrailerLen = 36 := by
        decide
      simp [hlenTake, hlen32, h36]
      have : (encodeSnapshot s).length = 36 + s.payload.length := encodeSnapshot_length s
      omega
    have hhdr' :
        decodeSnapshotHeader ((encodeSnapshot s).take k) =
          .ok
            (s.throughSeq, s.payload.length.toUInt32,
              ((encodeSnapshot s).drop snapshotHeaderLen).take (k - snapshotHeaderLen)) := by
      simpa [henc] using hhdr
    exact decodeSnapshot_len_mismatch _ _ _ _ hhdr' hne

theorem decodeSnapshot_trailing (s : Snapshot) (extra : Bytes)
    (hfit : s.payload.length ≤ maxSnapshotLen) (hne : extra ≠ []) :
    decodeSnapshot (encodeSnapshot s ++ extra) = .error .corruptSnapshot := by
  have hlen32 : s.payload.length.toUInt32.toNat = s.payload.length :=
    payload_len_toUInt32 s hfit
  have hfit32 : s.payload.length.toUInt32.toNat ≤ maxSnapshotLen := by
    simpa [hlen32] using hfit
  let rest :=
    s.payload ++
      encodeU32
        (crc32c (encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ s.payload)) ++
        extra
  have hhdr :=
    snapshot_header_roundtrip s.throughSeq s.payload.length.toUInt32 hfit32 rest
  have henc :
      encodeSnapshot s ++ extra =
        encodeSnapshotHeader s.throughSeq s.payload.length.toUInt32 ++ rest := by
    simp [encodeSnapshot_expand, rest, List.append_assoc]
  have hlenNe :
      (encodeSnapshot s ++ extra).length ≠
        snapshotHeaderLen + s.payload.length.toUInt32.toNat + snapshotTrailerLen := by
    have hextra : extra.length ≠ 0 := by
      intro hz
      exact hne (List.eq_nil_of_length_eq_zero hz)
    simp [encodeSnapshot_length, snapshotHeaderLen, snapshotTrailerLen, hlen32]
    omega
  have hhdr' :
      decodeSnapshotHeader (encodeSnapshot s ++ extra) =
        .ok (s.throughSeq, s.payload.length.toUInt32, rest) := by
    simpa [henc] using hhdr
  exact decodeSnapshot_len_mismatch _ _ _ _ hhdr' hlenNe

theorem snapshot_corruption_and_truncation_rejected (s : Snapshot)
    (hfit : s.payload.length ≤ maxSnapshotLen) :
    (∀ k, k < (encodeSnapshot s).length →
        decodeSnapshot ((encodeSnapshot s).take k) = .error .corruptSnapshot) ∧
      (∀ extra, extra ≠ [] →
        decodeSnapshot (encodeSnapshot s ++ extra) = .error .corruptSnapshot) ∧
        decodeSnapshot (corruptMagic s) = .error .corruptSnapshot ∧
          decodeSnapshot (corruptVersion s) = .error .corruptSnapshot ∧
            decodeSnapshot (corruptFlags s) = .error .corruptSnapshot ∧
              decodeSnapshot (corruptHeaderCrc s) = .error .corruptSnapshot ∧
                decodeSnapshot (corruptPayloadCrc s) = .error .corruptSnapshot := by
  refine ⟨?_, ?_, decodeSnapshot_corruptMagic s, decodeSnapshot_corruptVersion s,
    decodeSnapshot_corruptFlags s, decodeSnapshot_corruptHeaderCrc s hfit,
    decodeSnapshot_corruptPayloadCrc s hfit⟩
  · intro k hk
    exact decodeSnapshot_truncated_encode s hfit k hk
  · intro extra hne
    exact decodeSnapshot_trailing s extra hfit hne

theorem seqsFrom_all_gt (expected : UInt64) (events : List Event) (throughSeq : UInt64)
    (hseq : seqsFrom expected events = true)
    (hgt : throughSeq.toNat < expected.toNat) :
    ∀ e ∈ events, throughSeq.toNat < e.seq.toNat := by
  intro e he
  have := seqsFrom_le_last expected events e hseq he
  omega

theorem seqsFrom_cons_rest (expected : UInt64) (e x : Event) (xs : List Event)
    (h : seqsFrom expected (e :: x :: xs) = true) :
    e.seq = expected ∧ seqsFrom (expected + 1) (x :: xs) = true := by
  have hhead : e.seq = expected := seqsFrom_head_seq expected e (x :: xs) h
  simp [seqsFrom] at h
  have hne : expected ≠ seqMax := by
    intro heq
    simp [succSeq, heq] at h
  have hsucc : succSeq expected = some (expected + 1) := by
    simp [succSeq, hne]
  simp [hsucc] at h
  refine ⟨hhead, ?_⟩
  simpa [seqsFrom] using h.2

theorem prefixThrough_of_gt (events : List Event) (throughSeq : UInt64)
    (h : ∀ e ∈ events, throughSeq.toNat < e.seq.toNat) :
    prefixThrough events throughSeq = [] := by
  induction events with
  | nil =>
    simp [prefixThrough]
  | cons e rest ih =>
    have hgt : throughSeq.toNat < e.seq.toNat := h e (by simp)
    have hn : ¬ e.seq.toNat ≤ throughSeq.toNat := by omega
    have hforall : ∀ ev ∈ rest, throughSeq.toNat < ev.seq.toNat :=
      fun ev hev => h ev (List.mem_cons_of_mem _ hev)
    have hrest : prefixThrough rest throughSeq = [] := ih hforall
    have hdec : decide (e.seq.toNat ≤ throughSeq.toNat) = false := decide_eq_false hn
    simpa [prefixThrough, List.filter_cons, hdec] using hrest

theorem tailThrough_of_gt (events : List Event) (throughSeq : UInt64)
    (h : ∀ e ∈ events, throughSeq.toNat < e.seq.toNat) :
    tailThrough events throughSeq = events := by
  induction events with
  | nil =>
    simp [tailThrough]
  | cons e rest ih =>
    have hgt : throughSeq.toNat < e.seq.toNat := h e (by simp)
    have hforall : ∀ ev ∈ rest, throughSeq.toNat < ev.seq.toNat :=
      fun ev hev => h ev (List.mem_cons_of_mem _ hev)
    have hrest : tailThrough rest throughSeq = rest := ih hforall
    have hdec : decide (throughSeq.toNat < e.seq.toNat) = true := decide_eq_true hgt
    simpa [tailThrough, List.filter_cons, hdec] using congrArg (List.cons e) hrest

theorem prefix_tail_partition_seqs (expected : UInt64) (events : List Event) (throughSeq : UInt64)
    (hseq : seqsFrom expected events = true) :
    events = prefixThrough events throughSeq ++ tailThrough events throughSeq := by
  induction events generalizing expected with
  | nil =>
    simp [prefixThrough, tailThrough]
  | cons e rest ih =>
    have hhead : e.seq = expected := seqsFrom_head_seq expected e rest hseq
    by_cases hle : e.seq.toNat ≤ throughSeq.toNat
    · have hpref : prefixThrough (e :: rest) throughSeq = e :: prefixThrough rest throughSeq := by
        simp [prefixThrough, hle]
      have htail : tailThrough (e :: rest) throughSeq = tailThrough rest throughSeq := by
        have hn : ¬ throughSeq.toNat < e.seq.toNat := by omega
        simp [tailThrough, hn]
      cases rest with
      | nil =>
        simp [prefixThrough, tailThrough, hle]
      | cons x xs =>
        have hrest := (seqsFrom_cons_rest expected e x xs hseq).2
        have hih := ih (expected + 1) hrest
        rw [hpref, htail]
        exact congrArg (List.cons e) hih
    · have hgt : throughSeq.toNat < expected.toNat := by
        have : ¬ e.seq.toNat ≤ throughSeq.toNat := hle
        simp [hhead] at this
        omega
      have hall := seqsFrom_all_gt expected (e :: rest) throughSeq hseq hgt
      have hpref := prefixThrough_of_gt (e :: rest) throughSeq hall
      have htail := tailThrough_of_gt (e :: rest) throughSeq hall
      simp [hpref, htail]

theorem take_filter_length (events : List Event) (throughSeq : UInt64) :
    (tailThrough events throughSeq).take events.length = tailThrough events throughSeq := by
  unfold tailThrough
  apply List.take_of_length_le
  exact List.length_filter_le (fun e => decide (throughSeq.toNat < e.seq.toNat)) events

theorem c1ReadAfter_unbounded (s : LogState) (throughSeq : UInt64) :
    c1ReadAfter s throughSeq s.events.length = tailThrough s.events throughSeq := by
  simp [c1ReadAfter]
  exact take_filter_length s.events throughSeq

theorem snapshot_tail_partition (states : List LogState) (throughSeq : UInt64)
    (hne : states ≠ [])
    (hsort : sortSegments (states.map encodedFile) = states.map encodedFile)
    (hseq : ∀ s ∈ states, s.firstSeq ≠ 0)
    (hok : ∀ s ∈ states, batchChainOk (some s.firstSeq) none s.batches = true)
    (hw : ∀ s ∈ states, wellFormed s = true)
    (hchain : chainOk states = true)
    (hle : throughSeq.toNat ≤ (flattenStates states).lastSeq.toNat) :
    (flattenStates states).events =
        prefixThrough (flattenStates states).events throughSeq ++
          tailThrough (flattenStates states).events throughSeq ∧
      tailThrough (flattenStates states).events throughSeq =
        c1ReadAfter (flattenStates states) throughSeq (unboundedLimit (flattenStates states)) ∧
        readAfterSegments (states.map encodedFile) throughSeq
            (unboundedLimit (flattenStates states)) =
          .ok (tailThrough (flattenStates states).events throughSeq) := by
  have hwf : wellFormed (flattenStates states) = true := by
    cases states with
    | nil => exact (hne rfl).elim
    | cons s rest => exact wellFormed_flatten_cons s rest hw hchain
  have hseqs : seqsFrom (flattenStates states).firstSeq (flattenStates states).events = true :=
    (wellFormed_seq (flattenStates states) hwf).2.1
  have hpart :=
    prefix_tail_partition_seqs (flattenStates states).firstSeq (flattenStates states).events
      throughSeq hseqs
  have htail := c1ReadAfter_unbounded (flattenStates states) throughSeq
  have href :=
    cross_segment_readAfter_refinement states throughSeq (unboundedLimit (flattenStates states))
      hne hsort hseq hok hw hchain
  refine ⟨hpart, ?_, ?_⟩
  · simpa [unboundedLimit] using htail.symm
  · rw [href]
    simp [unboundedLimit, htail]

theorem foldl_prefix_tail {α : Type} (apply : α → Event → α) (init : α)
    (events : List Event) (throughSeq : UInt64)
    (hpart : events = prefixThrough events throughSeq ++ tailThrough events throughSeq) :
    List.foldl apply init events =
      List.foldl apply (List.foldl apply init (prefixThrough events throughSeq))
        (tailThrough events throughSeq) := by
  conv =>
    lhs
    rw [hpart]
  exact List.foldl_append

theorem parametric_fold_refinement {α : Type} (states : List LogState) (throughSeq : UInt64)
    (init : α) (apply : α → Event → α) (encode : α → Bytes) (decode : Bytes → Option α)
    (hcodec : ∀ x, decode (encode x) = some x)
    (hne : states ≠ [])
    (hsort : sortSegments (states.map encodedFile) = states.map encodedFile)
    (hseq : ∀ s ∈ states, s.firstSeq ≠ 0)
    (hok : ∀ s ∈ states, batchChainOk (some s.firstSeq) none s.batches = true)
    (hw : ∀ s ∈ states, wellFormed s = true)
    (hchain : chainOk states = true)
    (hle : throughSeq.toNat ≤ (flattenStates states).lastSeq.toNat)
    (hfit :
      (encode
          (List.foldl apply init
            (prefixThrough (flattenStates states).events throughSeq))).length ≤
        maxSnapshotLen) :
    let flat := flattenStates states
    let folded := List.foldl apply init (prefixThrough flat.events throughSeq)
    let snap : Snapshot := { throughSeq, payload := encode folded }
    decodeSnapshot (encodeSnapshot snap) = .ok snap ∧
      decode snap.payload = some folded ∧
        (match readAfterSegments (states.map encodedFile) throughSeq (unboundedLimit flat) with
          | .ok tail => List.foldl apply folded tail = List.foldl apply init flat.events
          | .error _ => False) := by
  let flat := flattenStates states
  let folded := List.foldl apply init (prefixThrough flat.events throughSeq)
  let snap : Snapshot := { throughSeq, payload := encode folded }
  have hpart :=
    snapshot_tail_partition states throughSeq hne hsort hseq hok hw hchain hle
  have hround := snapshot_roundtrip snap hfit
  have hdec : decode snap.payload = some folded := hcodec folded
  refine ⟨hround, hdec, ?_⟩
  have hread := hpart.2.2
  simp [flat, hread]
  have hfold := foldl_prefix_tail apply init flat.events throughSeq hpart.1
  simpa [folded] using hfold.symm

theorem snapshot_ahead_of_log_rejected (snap : Snapshot) (lastSeq : UInt64)
    (hfit : snap.payload.length ≤ maxSnapshotLen)
    (hahead : lastSeq.toNat < snap.throughSeq.toNat) :
    validateSnapshot snap lastSeq = .error .corruptSnapshot ∧
      loadSnapshot (some (encodeSnapshot snap)) lastSeq = .error .corruptSnapshot ∧
        writeSnapshot lastSeq snap = .error .corruptSnapshot := by
  have hval : validateSnapshot snap lastSeq = .error .corruptSnapshot := by
    simp [validateSnapshot, hahead]
  have hdec := snapshot_roundtrip snap hfit
  have hload : loadSnapshot (some (encodeSnapshot snap)) lastSeq = .error .corruptSnapshot := by
    simp [loadSnapshot, hdec, hval]
  have hwrite : writeSnapshot lastSeq snap = .error .corruptSnapshot := by
    simp [writeSnapshot, hahead]
  exact ⟨hval, hload, hwrite⟩

theorem saveSnapshot_preserves_files (store store' : SnapshotStore) (throughSeq : UInt64)
    (payload : Bytes) (h : saveSnapshot store throughSeq payload = .ok store') :
    storeFiles store' = storeFiles store ∧
      decodeSegments (storeFiles store') = decodeSegments (storeFiles store) := by
  unfold saveSnapshot at h
  cases hdec : decodeSegments (storeFiles store) with
  | error err =>
    simp [hdec] at h
  | ok flat =>
    cases hwr : writeSnapshot flat.lastSeq { throughSeq, payload } with
    | error err =>
      simp [hdec, hwr] at h
    | ok bytes =>
      simp [hdec, hwr] at h
      cases h
      constructor
      · simp [storeFiles]
      · simpa [storeFiles] using hdec

theorem deleteSnapshot_preserves_files (store : SnapshotStore) :
    storeFiles (deleteSnapshot store) = storeFiles store ∧
      decodeSegments (storeFiles (deleteSnapshot store)) =
        decodeSegments (storeFiles store) := by
  simp [deleteSnapshot, storeFiles]

theorem beginSave_preserves_files (store : SnapshotStore) (bytes : Bytes) :
    storeFiles (beginSave store bytes) = storeFiles store ∧
      decodeSegments (storeFiles (beginSave store bytes)) =
        decodeSegments (storeFiles store) := by
  simp [beginSave, storeFiles]

theorem snapshot_never_mutates_log (store store' : SnapshotStore) (throughSeq : UInt64)
    (payload : Bytes) (h : saveSnapshot store throughSeq payload = .ok store') :
    storeFiles store' = storeFiles store ∧
      decodeSegments (storeFiles store') = decodeSegments (storeFiles store) ∧
        storeFiles (deleteSnapshot store) = storeFiles store ∧
          decodeSegments (storeFiles (deleteSnapshot store)) =
            decodeSegments (storeFiles store) ∧
            storeFiles (beginSave store (encodeSnapshot { throughSeq, payload })) =
              storeFiles store := by
  have hs := saveSnapshot_preserves_files store store' throughSeq payload h
  have hd := deleteSnapshot_preserves_files store
  have hb := beginSave_preserves_files store (encodeSnapshot { throughSeq, payload })
  exact ⟨hs.1, hs.2, hd.1, hd.2, hb.1⟩

theorem crashVisible_old_or_new (disk : SnapshotDisk) (newBytes : Bytes) (phase : CrashPoint) :
    crashVisible disk newBytes phase = disk.published ∨
      crashVisible disk newBytes phase = some newBytes := by
  cases phase <;> simp [crashVisible]

theorem crashVisible_before_rename (disk : SnapshotDisk) (newBytes : Bytes)
    (phase : CrashPoint)
    (h : phase = .beforeWrite ∨ phase = .afterTmpWrite ∨ phase = .afterTmpSync) :
    crashVisible disk newBytes phase = disk.published := by
  cases h with
  | inl h1 => simp [h1, crashVisible]
  | inr h2 =>
    cases h2 with
    | inl h3 => simp [h3, crashVisible]
    | inr h4 => simp [h4, crashVisible]

theorem crashVisible_after_rename (disk : SnapshotDisk) (newBytes : Bytes)
    (phase : CrashPoint)
    (h : phase = .afterRename ∨ phase = .afterDirSync) :
    crashVisible disk newBytes phase = some newBytes := by
  cases h with
  | inl h1 => simp [h1, crashVisible]
  | inr h2 => simp [h2, crashVisible]

theorem snapshot_atomic_replace_preserves_validity (oldSnap newSnap : Snapshot)
    (hold : oldSnap.payload.length ≤ maxSnapshotLen)
    (hnew : newSnap.payload.length ≤ maxSnapshotLen)
    (disk : SnapshotDisk)
    (hpub : disk.published = some (encodeSnapshot oldSnap))
    (phase : CrashPoint) :
    (crashVisible disk (encodeSnapshot newSnap) phase = some (encodeSnapshot oldSnap) ∧
        decodeSnapshot (encodeSnapshot oldSnap) = .ok oldSnap) ∨
      (crashVisible disk (encodeSnapshot newSnap) phase = some (encodeSnapshot newSnap) ∧
        decodeSnapshot (encodeSnapshot newSnap) = .ok newSnap) := by
  have holdDec := snapshot_roundtrip oldSnap hold
  have hnewDec := snapshot_roundtrip newSnap hnew
  cases phase with
  | beforeWrite =>
    left
    simp [crashVisible, hpub, holdDec]
  | afterTmpWrite =>
    left
    simp [crashVisible, hpub, holdDec]
  | afterTmpSync =>
    left
    simp [crashVisible, hpub, holdDec]
  | afterRename =>
    right
    simp [crashVisible, hnewDec]
  | afterDirSync =>
    right
    simp [crashVisible, hnewDec]

theorem repairSnapshot_none (lastSeq : UInt64) : repairSnapshot none lastSeq = none := rfl

theorem repairSnapshot_keeps_valid (bs : Bytes) (lastSeq : UInt64)
    (h : snapshotAcceptable bs lastSeq = true) :
    repairSnapshot (some bs) lastSeq = some bs := by
  simp [repairSnapshot, h]

theorem repairSnapshot_drops_bad (bs : Bytes) (lastSeq : UInt64)
    (h : snapshotAcceptable bs lastSeq = false) :
    repairSnapshot (some bs) lastSeq = none := by
  simp [repairSnapshot, h]

theorem snapshotAcceptable_corrupt (bs : Bytes) (lastSeq : UInt64)
    (h : decodeSnapshot bs = .error .corruptSnapshot) :
    snapshotAcceptable bs lastSeq = false := by
  simp [snapshotAcceptable, loadSnapshot, h]

theorem snapshotAcceptable_ahead (snap : Snapshot) (lastSeq : UInt64)
    (hfit : snap.payload.length ≤ maxSnapshotLen)
    (hahead : lastSeq.toNat < snap.throughSeq.toNat) :
    snapshotAcceptable (encodeSnapshot snap) lastSeq = false := by
  have := snapshot_ahead_of_log_rejected snap lastSeq hfit hahead
  simp [snapshotAcceptable, this.2.1]

theorem repairSegments_ok_files (files files' : List SegmentFile) (opened : List OpenSegment)
    (h : repairSegments files = .ok (files', opened)) :
    files' ≠ [] := by
  unfold repairSegments at h
  cases hord : sortSegments files with
  | nil =>
    simp [hord] at h
  | cons f rest =>
    have hlast : (f :: rest).getLast? = some ((f :: rest).getLast (by simp)) :=
      List.getLast?_eq_some_getLast (by simp)
    simp [hord, hlast] at h
    cases hc : repairClosed (f :: rest).dropLast with
    | error err =>
      simp [hc] at h
    | ok closedOpened =>
      cases hr : repairNamedActive ((f :: rest).getLast (by simp)) with
      | error err =>
        simp [hc, hr] at h
      | ok pair =>
        simp [hc, hr] at h
        cases hchain : chainOk (statesOf (closedOpened ++ [pair.2])) with
        | false =>
          simp [hchain] at h
        | true =>
          simp [hchain] at h
          cases h
          rename_i hfiles _
          rw [← hfiles]
          exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)

theorem dropLast_append_getLast_eq {α : Type} (xs : List α) (h : xs ≠ []) :
    xs.dropLast ++ [xs.getLast h] = xs := by
  induction xs with
  | nil =>
    cases h rfl
  | cons a as ih =>
    cases as with
    | nil =>
      simp
    | cons b bs =>
      have hne : b :: bs ≠ [] := by simp
      simp [List.dropLast, List.getLast_cons hne]
      exact ih hne

theorem repair_cleans_bad_snapshot_preserves_log (store : SnapshotStore)
    (files : List SegmentFile) (opened : List OpenSegment) (flat : LogState)
    (hrep : repairSegments (storeFiles store) = .ok (files, opened))
    (hdec : decodeSegments files = .ok flat)
    (hbad :
      store.snapshot = none ∨
        ∃ bs, store.snapshot = some bs ∧ snapshotAcceptable bs flat.lastSeq = false) :
    ∃ store',
      repairSnapshotStore store = .ok store' ∧
        storeFiles store' = files ∧
          decodeSegments (storeFiles store') = .ok flat ∧
            store'.snapshot = none ∧ store'.tmp = none := by
  have hne : files ≠ [] := repairSegments_ok_files (storeFiles store) files opened hrep
  have hlast : files.getLast? = some (files.getLast hne) :=
    List.getLast?_eq_some_getLast hne
  have hrebuild : files.dropLast ++ [files.getLast hne] = files :=
    dropLast_append_getLast_eq files hne
  let log' : SegmentedLog :=
    { store.log with closed := files.dropLast, active := files.getLast hne }
  cases hbad with
  | inl hnone =>
    let store' : SnapshotStore := { log := log', snapshot := none, tmp := none }
    refine ⟨store', ?_, ?_, ?_, ?_, ?_⟩
    · simp [repairSnapshotStore, hrep, hdec, hlast, store', log', repairSnapshot, hnone]
    · simp [store', log', storeFiles, segmentFiles, hrebuild]
    · simp [store', log', storeFiles, segmentFiles, hrebuild, hdec]
    · simp [store']
    · simp [store']
  | inr hex =>
    rcases hex with ⟨bs, hbs, hacc⟩
    let store' : SnapshotStore := { log := log', snapshot := none, tmp := none }
    refine ⟨store', ?_, ?_, ?_, ?_, ?_⟩
    · simp [repairSnapshotStore, hrep, hdec, hlast, store', log', repairSnapshot, hbs, hacc]
    · simp [store', log', storeFiles, segmentFiles, hrebuild]
    · simp [store', log', storeFiles, segmentFiles, hrebuild, hdec]
    · simp [store']
    · simp [store']

end EventLogSpec
