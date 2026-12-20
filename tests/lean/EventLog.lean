set_option maxRecDepth 100000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

namespace EventLogSpec

abbrev Bytes := List UInt8

def crc32cPoly : UInt32 := 0x82F63B78

def crc32cBit (c : UInt32) : UInt32 :=
  if c &&& 1 == 1 then (c >>> 1) ^^^ crc32cPoly else c >>> 1

def crc32cBits : Nat → UInt32 → UInt32
  | 0, c => c
  | n + 1, c => crc32cBits n (crc32cBit c)

def crc32cByte (crc : UInt32) (b : UInt8) : UInt32 :=
  crc32cBits 8 (crc ^^^ b.toUInt32)

def crc32cUpdate (crc : UInt32) : Bytes → UInt32
  | [] => crc
  | b :: rest => crc32cUpdate (crc32cByte crc b) rest

def crc32c (bs : Bytes) : UInt32 :=
  crc32cUpdate 0xFFFFFFFF bs ^^^ 0xFFFFFFFF

def maxFrameLen : Nat := 16777216

def headerLen : Nat := 32

def magicBytes : Bytes := [0x46, 0x4C, 0x59, 0x47, 0x5F, 0x4C, 0x4F, 0x47]

def packU32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

theorem pack_u32_toLe (n : UInt32) :
    packU32 n.toUInt8 (n >>> 8).toUInt8 (n >>> 16).toUInt8 (n >>> 24).toUInt8 = n := by
  apply UInt32.toNat_inj.mp
  simp [packU32, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
        UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
        Nat.shiftLeft_eq]
  have hn : n.toNat < 4294967296 := n.toNat_lt
  let a0 := n.toNat % 256
  let a1 := n.toNat / 256 % 256
  let a2 := n.toNat / 65536 % 256
  let a3 := n.toNat / 16777216 % 256
  change a0 ||| a1 * 256 % 4294967296 ||| a2 * 65536 % 4294967296 ||| a3 * 16777216 % 4294967296 = n.toNat
  have ha0 : a0 < 256 := Nat.mod_lt _ (by decide)
  have ha1 : a1 < 256 := Nat.mod_lt _ (by decide)
  have ha2 : a2 < 256 := Nat.mod_lt _ (by decide)
  have ha3 : a3 < 256 := Nat.mod_lt _ (by decide)
  have hmod1 : a1 * 256 % 4294967296 = a1 * 256 := Nat.mod_eq_of_lt (by omega)
  have hmod2 : a2 * 65536 % 4294967296 = a2 * 65536 := Nat.mod_eq_of_lt (by omega)
  have hmod3 : a3 * 16777216 % 4294967296 = a3 * 16777216 := Nat.mod_eq_of_lt (by omega)
  rw [hmod1, hmod2, hmod3]
  have h01 : a0 ||| a1 * 256 = a0 + a1 * 256 := by
    have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (b := a0) (a := a1) ha0
    simpa [Nat.shiftLeft_eq, Nat.or_comm, Nat.add_comm] using this.symm
  have h012a : a0 + a1 * 256 < 65536 := by omega
  have h012 : (a0 ||| a1 * 256) ||| a2 * 65536 = a0 + a1 * 256 + a2 * 65536 := by
    rw [h01]
    have := Nat.shiftLeft_add_eq_or_of_lt (i := 16) (b := a0 + a1 * 256) (a := a2) h012a
    simpa [Nat.shiftLeft_eq, Nat.or_comm, Nat.add_comm, Nat.add_assoc] using this.symm
  have h0123a : a0 + a1 * 256 + a2 * 65536 < 16777216 := by omega
  have h0123 : ((a0 ||| a1 * 256) ||| a2 * 65536) ||| a3 * 16777216 =
      a0 + a1 * 256 + a2 * 65536 + a3 * 16777216 := by
    rw [h012]
    have := Nat.shiftLeft_add_eq_or_of_lt (i := 24) (b := a0 + a1 * 256 + a2 * 65536) (a := a3) h0123a
    simpa [Nat.shiftLeft_eq, Nat.or_comm, Nat.add_comm, Nat.add_assoc] using this.symm
  rw [h0123]
  have hdiv1 : n.toNat / 256 / 256 = n.toNat / 65536 := Nat.div_div_eq_div_mul n.toNat 256 256
  have hdiv2 : n.toNat / 65536 / 256 = n.toNat / 16777216 := Nat.div_div_eq_div_mul n.toNat 65536 256
  have hdiv3 : n.toNat / 16777216 / 256 = n.toNat / 4294967296 := Nat.div_div_eq_div_mul n.toNat 16777216 256
  have htop : n.toNat / 4294967296 = 0 := Nat.div_eq_of_lt hn
  have e1 := Nat.mod_add_div n.toNat 256
  have e2 := Nat.mod_add_div (n.toNat / 256) 256
  have e3 := Nat.mod_add_div (n.toNat / 65536) 256
  have e4 := Nat.mod_add_div (n.toNat / 16777216) 256
  change n.toNat % 256 + n.toNat / 256 % 256 * 256 + n.toNat / 65536 % 256 * 65536 +
      n.toNat / 16777216 % 256 * 16777216 = n.toNat
  omega

theorem u64_from_u32 (n : UInt64) :
    n.toUInt32.toUInt64 ||| ((n >>> 32).toUInt32.toUInt64 <<< 32) = n := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32,
        UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hn : n.toNat < 18446744073709551616 := n.toNat_lt
  have hprod : 4294967296 * 4294967296 = 18446744073709551616 := by decide
  have hhi : n.toNat / 4294967296 < 4294967296 := Nat.div_lt_of_lt_mul (by omega)
  have hhimod : n.toNat / 4294967296 % 4294967296 = n.toNat / 4294967296 :=
    Nat.mod_eq_of_lt hhi
  rw [hhimod]
  have hlo : n.toNat % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  have hmod : (n.toNat / 4294967296 * 4294967296) % 18446744073709551616 =
      n.toNat / 4294967296 * 4294967296 := by
    apply Nat.mod_eq_of_lt
    omega
  rw [hmod]
  have hor : n.toNat % 4294967296 ||| n.toNat / 4294967296 * 4294967296 =
      n.toNat % 4294967296 + n.toNat / 4294967296 * 4294967296 := by
    have := Nat.shiftLeft_add_eq_or_of_lt (i := 32) (b := n.toNat % 4294967296)
      (a := n.toNat / 4294967296) hlo
    simpa [Nat.shiftLeft_eq, Nat.or_comm, Nat.add_comm] using this.symm
  rw [hor]
  simpa [Nat.mul_comm] using Nat.mod_add_div n.toNat 4294967296

def encodeU32 (n : UInt32) : Bytes :=
  [n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8]

def decodeU32 : Bytes → Option (UInt32 × Bytes)
  | b0 :: b1 :: b2 :: b3 :: rest => some (packU32 b0 b1 b2 b3, rest)
  | _ => none

theorem decodeU32_encode (n : UInt32) (rest : Bytes) :
    decodeU32 (encodeU32 n ++ rest) = some (n, rest) := by
  simp [decodeU32, encodeU32, pack_u32_toLe]

def encodeU64 (n : UInt64) : Bytes :=
  encodeU32 n.toUInt32 ++ encodeU32 (n >>> 32).toUInt32

def decodeU64 (bs : Bytes) : Option (UInt64 × Bytes) :=
  match decodeU32 bs with
  | none => none
  | some (lo, rest) =>
    match decodeU32 rest with
    | none => none
    | some (hi, rest') => some (lo.toUInt64 ||| (hi.toUInt64 <<< 32), rest')

theorem decodeU64_encode (n : UInt64) (rest : Bytes) :
    decodeU64 (encodeU64 n ++ rest) = some (n, rest) := by
  unfold decodeU64 encodeU64
  rw [List.append_assoc]
  simp only [encodeU32, List.cons_append, List.nil_append, decodeU32, pack_u32_toLe]
  exact congrArg (fun x => some (x, rest)) (u64_from_u32 n)

def encodeI64 (n : Int64) : Bytes :=
  encodeU64 n.toUInt64

def decodeI64 (bs : Bytes) : Option (Int64 × Bytes) :=
  match decodeU64 bs with
  | none => none
  | some (u, rest) => some (u.toInt64, rest)

theorem int64_roundtrip (n : Int64) : n.toUInt64.toInt64 = n := rfl

theorem decodeI64_encode (n : Int64) (rest : Bytes) :
    decodeI64 (encodeI64 n ++ rest) = some (n, rest) := by
  unfold decodeI64 encodeI64
  rw [decodeU64_encode]
  simp [int64_roundtrip]

def takeBytes : Nat → Bytes → Option (Bytes × Bytes)
  | 0, bs => some ([], bs)
  | _ + 1, [] => none
  | n + 1, b :: rest =>
    match takeBytes n rest with
    | some (taken, rest') => some (b :: taken, rest')
    | none => none

theorem takeBytes_append (xs ys : Bytes) :
    takeBytes xs.length (xs ++ ys) = some (xs, ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.length, List.cons_append, takeBytes, ih]

theorem encodeU32_length (n : UInt32) : (encodeU32 n).length = 4 := rfl

theorem encodeU64_length (n : UInt64) : (encodeU64 n).length = 8 := by
  simp [encodeU64, encodeU32_length]

theorem encodeI64_length (n : Int64) : (encodeI64 n).length = 8 :=
  encodeU64_length n.toUInt64

inductive LogError where
  | emptyBatch
  | clockRewind
  | frameTooLarge
  | seqGap
  | corruptHeader
  | badVersion
  | corruptBody
  deriving DecidableEq, Repr

structure Header where
  firstSeq : UInt64
  deriving DecidableEq, Repr

structure Event where
  seq : UInt64
  timestamp : Int64
  payload : Bytes
  deriving DecidableEq, Repr

structure Input where
  timestamp : Int64
  payload : Bytes
  deriving DecidableEq, Repr

structure LogState where
  firstSeq : UInt64
  batches : List (List Event)
  deriving DecidableEq, Repr

def LogState.events (s : LogState) : List Event :=
  s.batches.flatten

def LogState.lastSeq (s : LogState) : UInt64 :=
  match s.events.getLast? with
  | some e => e.seq
  | none => s.firstSeq - 1

def LogState.lastTimestamp (s : LogState) : Option Int64 :=
  s.events.getLast?.map (·.timestamp)

def seqMax : UInt64 := 18446744073709551615

def succSeq (s : UInt64) : Option UInt64 :=
  if s == seqMax then none else some (s + 1)

def LogState.nextSeq (s : LogState) : Option UInt64 :=
  match s.events.getLast? with
  | some e => succSeq e.seq
  | none => some s.firstSeq

def seqStart (s : LogState) : Nat :=
  match s.events.getLast? with
  | some e => e.seq.toNat + 1
  | none => s.firstSeq.toNat

def seqFits (s : LogState) (n : Nat) : Bool :=
  let start := seqStart s
  decide (1 ≤ start ∧ start + n ≤ 18446744073709551616)

def headerPrefix (firstSeq : UInt64) : Bytes :=
  magicBytes ++ encodeU32 1 ++ encodeU32 0 ++ encodeU64 firstSeq ++ encodeU32 0

def encodeHeader (h : Header) : Bytes :=
  let pre := headerPrefix h.firstSeq
  pre ++ encodeU32 (crc32c pre)

theorem headerPrefix_length (firstSeq : UInt64) : (headerPrefix firstSeq).length = 28 := by
  simp [headerPrefix, magicBytes, encodeU32_length, encodeU64_length]

theorem encodeHeader_length (h : Header) : (encodeHeader h).length = 32 := by
  simp [encodeHeader, headerPrefix_length, encodeU32_length]

def decodeHeader (bs : Bytes) : Except LogError (Header × Bytes) :=
  if bs.length < headerLen then
    .error .corruptHeader
  else
    let hdr := bs.take headerLen
    let rest := bs.drop headerLen
    if hdr.take 8 != magicBytes then
      .error .corruptHeader
    else
      match decodeU32 (hdr.drop 8) with
      | none => .error .corruptHeader
      | some (ver, afterVer) =>
        if ver != 1 then
          .error .badVersion
        else
          match decodeU32 afterVer with
          | none => .error .corruptHeader
          | some (flags, afterFlags) =>
            if flags != 0 then
              .error .corruptHeader
            else
              match decodeU64 afterFlags with
              | none => .error .corruptHeader
              | some (firstSeq, afterSeq) =>
                if firstSeq == 0 then
                  .error .corruptHeader
                else
                  match decodeU32 afterSeq with
                  | none => .error .corruptHeader
                  | some (reserved, afterRes) =>
                    if reserved != 0 then
                      .error .corruptHeader
                    else
                      match decodeU32 afterRes with
                      | none => .error .corruptHeader
                      | some (crc, leftover) =>
                        if leftover != [] then
                          .error .corruptHeader
                        else if crc != crc32c (hdr.take 28) then
                          .error .corruptHeader
                        else
                          .ok ({ firstSeq }, rest)

def encodeRecord (e : Event) : Bytes :=
  encodeU64 e.seq ++ encodeI64 e.timestamp ++ encodeU32 e.payload.length.toUInt32 ++ e.payload

def decodeRecord (bs : Bytes) : Option (Event × Bytes) :=
  match decodeU64 bs with
  | none => none
  | some (seq, r1) =>
    match decodeI64 r1 with
    | none => none
    | some (timestamp, r2) =>
      match decodeU32 r2 with
      | none => none
      | some (plen, r3) =>
        match takeBytes plen.toNat r3 with
        | none => none
        | some (payload, rest) => some ({ seq, timestamp, payload }, rest)

def encodeRecords : List Event → Bytes
  | [] => []
  | e :: rest => encodeRecord e ++ encodeRecords rest

def decodeRecords : Nat → Bytes → Option (List Event × Bytes)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    match decodeRecord bs with
    | none => none
    | some (e, rest) =>
      match decodeRecords n rest with
      | none => none
      | some (es, rest') => some (e :: es, rest')

def timestampsOk : Option Int64 → List Int64 → Bool
  | _, [] => true
  | none, t :: rest => timestampsOk (some t) rest
  | some last, t :: rest =>
    if t.toInt < last.toInt then false else timestampsOk (some t) rest

def batchTimestampsOk (last : Option Int64) (inputs : List Input) : Bool :=
  timestampsOk last (inputs.map (·.timestamp))

def seqsOk : Option UInt64 → List Event → Bool
  | _, [] => true
  | none, _ :: _ => false
  | some expected, e :: rest =>
    e.seq == expected &&
      match rest with
      | [] => true
      | _ :: _ =>
        match succSeq expected with
        | none => false
        | some next => seqsOk (some next) rest

def assignSeqs (next : UInt64) : List Input → List Event
  | [] => []
  | inp :: rest =>
    { seq := next, timestamp := inp.timestamp, payload := inp.payload } ::
      match succSeq next with
      | none => assignSeqs next rest
      | some n => assignSeqs n rest

def frameBody (events : List Event) : Bytes :=
  encodeU32 events.length.toUInt32 ++ encodeRecords events

def encodeFrame (events : List Event) : Bytes :=
  let body := frameBody events
  let len := body.length.toUInt32
  let crc := crc32c (encodeU32 len ++ body)
  encodeU32 len ++ encodeU32 crc ++ body

def decodeFrameBody (expectedSeq : Option UInt64) (lastTs : Option Int64) (body : Bytes) :
    Except LogError (List Event) :=
  match decodeU32 body with
  | none => .error .corruptBody
  | some (count, rest) =>
    if count == 0 then
      .error .corruptBody
    else
      match decodeRecords count.toNat rest with
      | none => .error .corruptBody
      | some (events, leftover) =>
        if leftover != [] then
          .error .corruptBody
        else if events.length != count.toNat then
          .error .corruptBody
        else if expectedSeq == none || expectedSeq == some 0 || !seqsOk expectedSeq events then
          .error .seqGap
        else if !timestampsOk lastTs (events.map (·.timestamp)) then
          .error .clockRewind
        else
          .ok events

inductive FrameRead where
  | eof
  | torn
  | bad (err : LogError)
  | got (events : List Event) (rest : Bytes)

def readFrame (expectedSeq : Option UInt64) (lastTs : Option Int64) (bs : Bytes) : FrameRead :=
  if bs.isEmpty then
    .eof
  else
    match decodeU32 bs with
    | none => .torn
    | some (len, afterLen) =>
      if len.toNat < 4 || len.toNat > maxFrameLen then
        .torn
      else
        match decodeU32 afterLen with
        | none => .torn
        | some (crc, afterCrc) =>
          match takeBytes len.toNat afterCrc with
          | none => .torn
          | some (body, rest) =>
            if crc != crc32c (encodeU32 len ++ body) then
              .torn
            else
              match decodeFrameBody expectedSeq lastTs body with
              | .error err => .bad err
              | .ok events => .got events rest

def lastTsAfter (lastTs : Option Int64) (events : List Event) : Option Int64 :=
  match events.getLast? with
  | some e => some e.timestamp
  | none => lastTs

def nextSeqAfter (expected : Option UInt64) (events : List Event) : Option UInt64 :=
  match events.getLast? with
  | some e => succSeq e.seq
  | none => expected

def decodeFramesFuel (fuel : Nat) (expectedSeq : Option UInt64)
    (lastTs : Option Int64) (bs : Bytes) : Except LogError (List (List Event)) :=
  match fuel with
  | 0 => if bs.isEmpty then .ok [] else .error .corruptBody
  | fuel + 1 =>
    match readFrame expectedSeq lastTs bs with
    | .eof => .ok []
    | .torn => .error .corruptBody
    | .bad err => .error err
    | .got events rest =>
      match decodeFramesFuel fuel (nextSeqAfter expectedSeq events)
          (lastTsAfter lastTs events) rest with
      | .error err => .error err
      | .ok batches => .ok (events :: batches)

def decodeFrames (expectedSeq : Option UInt64) (lastTs : Option Int64)
    (bs : Bytes) : Except LogError (List (List Event)) :=
  decodeFramesFuel (bs.length + 1) expectedSeq lastTs bs

def decodeSegment (bs : Bytes) : Except LogError LogState :=
  match decodeHeader bs with
  | .error err => .error err
  | .ok (h, rest) =>
    if h.firstSeq == 0 then
      .error .corruptHeader
    else
      match decodeFrames (some h.firstSeq) none rest with
      | .error err => .error err
      | .ok batches => .ok { firstSeq := h.firstSeq, batches }

def repairFramesFuel (fuel : Nat) (expectedSeq : Option UInt64)
    (lastTs : Option Int64) (bs : Bytes) : Except LogError (List (List Event) × Nat) :=
  match fuel with
  | 0 => .ok ([], 0)
  | fuel + 1 =>
    match readFrame expectedSeq lastTs bs with
    | .eof => .ok ([], 0)
    | .torn => .ok ([], 0)
    | .bad err => .error err
    | .got events rest =>
      match repairFramesFuel fuel (nextSeqAfter expectedSeq events)
          (lastTsAfter lastTs events) rest with
      | .error err => .error err
      | .ok (batches, consumed) =>
        .ok (events :: batches, bs.length - rest.length + consumed)

def repairSegment (bs : Bytes) : Except LogError (LogState × Nat) :=
  match decodeHeader bs with
  | .error err => .error err
  | .ok (h, rest) =>
    if h.firstSeq == 0 then
      .error .corruptHeader
    else
      match repairFramesFuel (rest.length + 1) (some h.firstSeq) none rest with
      | .error err => .error err
      | .ok (batches, consumed) =>
        .ok ({ firstSeq := h.firstSeq, batches }, headerLen + consumed)

def encodeBatches : List (List Event) → Bytes
  | [] => []
  | b :: rest => encodeFrame b ++ encodeBatches rest

def encodeSegment (s : LogState) : Bytes :=
  encodeHeader { firstSeq := s.firstSeq } ++ encodeBatches s.batches

def emptyState : LogState :=
  { firstSeq := 1, batches := [] }

def payloadFits (inputs : List Input) : Bool :=
  inputs.all fun inp => inp.payload.length < 4294967296

def frameLenOf (events : List Event) : Nat :=
  (frameBody events).length

def stepAppendBatch (s : LogState) (inputs : List Input) : Except LogError LogState :=
  if inputs.isEmpty then
    .error .emptyBatch
  else if !payloadFits inputs then
    .error .frameTooLarge
  else if !batchTimestampsOk s.lastTimestamp inputs then
    .error .clockRewind
  else if !seqFits s inputs.length then
    .error .seqGap
  else
    match s.nextSeq with
    | none => .error .seqGap
    | some next =>
      let events := assignSeqs next inputs
      if frameLenOf events > maxFrameLen then
        .error .frameTooLarge
      else
        .ok { s with batches := s.batches ++ [events] }

def timestampsNondec : Option Int64 → List Event → Bool
  | _, [] => true
  | none, e :: rest => timestampsNondec (some e.timestamp) rest
  | some last, e :: rest =>
    if e.timestamp.toInt < last.toInt then false else timestampsNondec (some e.timestamp) rest

def seqsFrom : UInt64 → List Event → Bool
  | _, [] => true
  | expected, e :: rest =>
    e.seq == expected &&
      match rest with
      | [] => true
      | _ :: _ =>
        match succSeq expected with
        | none => false
        | some next => seqsFrom next rest

def batchesNonempty : List (List Event) → Bool
  | [] => true
  | b :: rest => !b.isEmpty && batchesNonempty rest

def wellFormed (s : LogState) : Bool :=
  s.firstSeq != 0 &&
    batchesNonempty s.batches &&
    seqsFrom s.firstSeq s.events &&
    timestampsNondec none s.events

theorem crc32c_test_vector :
    crc32c [0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39] = 0xE3069283 := by
  decide

theorem empty_wellFormed : wellFormed emptyState = true := by
  decide

theorem stepAppendBatch_empty_fails (s : LogState) :
    stepAppendBatch s [] = .error .emptyBatch := by
  simp [stepAppendBatch]

theorem stepAppendBatch_append_only (s s' : LogState) (inputs : List Input)
    (h : stepAppendBatch s inputs = .ok s') :
    s'.firstSeq = s.firstSeq ∧
      ∃ next, s.nextSeq = some next ∧ s'.events = s.events ++ assignSeqs next inputs := by
  unfold stepAppendBatch at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · dsimp at h
            split at h
            · cases h
            · cases h
              refine ⟨rfl, _, ‹s.nextSeq = some _›, ?_⟩
              simp [LogState.events, List.flatten_append]

theorem timestampsOk_rewind (last : Int64) (t : Int64) (rest : List Int64)
    (h : t.toInt < last.toInt) :
    timestampsOk (some last) (t :: rest) = false := by
  simp [timestampsOk, h]

theorem stepAppendBatch_clock_rewind_fails (s : LogState) (inp : Input) (rest : List Input)
    (last : Int64)
    (hlast : s.lastTimestamp = some last)
    (hrew : inp.timestamp.toInt < last.toInt)
    (hne : payloadFits (inp :: rest) = true) :
    stepAppendBatch s (inp :: rest) = .error .clockRewind := by
  have hts : batchTimestampsOk s.lastTimestamp (inp :: rest) = false := by
    simp [batchTimestampsOk, hlast, timestampsOk_rewind last inp.timestamp _ hrew]
  simp [stepAppendBatch, hne, hts]

theorem header_truncation_fails (bs : Bytes) (h : bs.length < headerLen) :
    decodeHeader bs = .error .corruptHeader := by
  simp [decodeHeader, h]

theorem take_header_append (h : Header) (rest : Bytes) :
    (encodeHeader h ++ rest).take headerLen = encodeHeader h := by
  simp [headerLen, encodeHeader_length, List.take_left]

theorem drop_header_append (h : Header) (rest : Bytes) :
    (encodeHeader h ++ rest).drop headerLen = rest := by
  simp [headerLen, encodeHeader_length, List.drop_left]

theorem encodeHeader_take8 (h : Header) : (encodeHeader h).take 8 = magicBytes := by
  simp [encodeHeader, headerPrefix, magicBytes, encodeU32, encodeU64, List.take]

theorem encodeHeader_expand (h : Header) :
    encodeHeader h =
      magicBytes ++ encodeU32 1 ++ encodeU32 0 ++ encodeU64 h.firstSeq ++ encodeU32 0 ++
        encodeU32 (crc32c (headerPrefix h.firstSeq)) := by
  simp [encodeHeader, headerPrefix, List.append_assoc]

theorem drop8_encodeHeader (h : Header) :
    (encodeHeader h).drop 8 =
      encodeU32 1 ++ encodeU32 0 ++ encodeU64 h.firstSeq ++ encodeU32 0 ++
        encodeU32 (crc32c (headerPrefix h.firstSeq)) := by
  rw [encodeHeader_expand]
  simp [magicBytes]

theorem header_roundtrip (h : Header) (hne : h.firstSeq ≠ 0) (rest : Bytes) :
    decodeHeader (encodeHeader h ++ rest) = .ok (h, rest) := by
  have hlen : ¬ (encodeHeader h ++ rest).length < headerLen := by
    simp [encodeHeader_length, headerLen]
  unfold decodeHeader
  simp [hlen, take_header_append, drop_header_append, encodeHeader_take8]
  rw [drop8_encodeHeader]
  simp [List.append_assoc, decodeU32_encode, decodeU64_encode]
  have hlen32 : ¬ 32 + rest.length < 32 := by omega
  have hcrc : (encodeHeader h).take 28 = headerPrefix h.firstSeq := by
    simp [encodeHeader, headerPrefix_length, List.take_left]
  have hdec : decodeU32 (encodeU32 (crc32c (headerPrefix h.firstSeq))) =
      some (crc32c (headerPrefix h.firstSeq), []) := by
    simpa using decodeU32_encode (crc32c (headerPrefix h.firstSeq)) []
  simp [encodeHeader_length, headerLen, hlen32, hne, hcrc, hdec]

theorem nat_toUInt32_toNat (n : Nat) (h : n < 4294967296) : n.toUInt32.toNat = n := by
  rw [Nat.toUInt32, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

theorem decodeRecord_encode (e : Event) (hp : e.payload.length < 4294967296) (rest : Bytes) :
    decodeRecord (encodeRecord e ++ rest) = some (e, rest) := by
  unfold decodeRecord encodeRecord
  rw [List.append_assoc, List.append_assoc, List.append_assoc]
  rw [decodeU64_encode]
  simp
  rw [decodeI64_encode]
  simp
  rw [decodeU32_encode]
  simp
  have hmod : e.payload.length % 4294967296 = e.payload.length := Nat.mod_eq_of_lt hp
  simp [hmod, takeBytes_append]

def payloadsFitEvents : List Event → Bool
  | [] => true
  | e :: rest => decide (e.payload.length < 4294967296) && payloadsFitEvents rest

theorem decodeRecords_encode (events : List Event) (hp : payloadsFitEvents events = true)
    (rest : Bytes) :
    decodeRecords events.length (encodeRecords events ++ rest) = some (events, rest) := by
  induction events generalizing rest with
  | nil =>
    simp [decodeRecords, encodeRecords]
  | cons e es ih =>
    simp [payloadsFitEvents] at hp
    simp [encodeRecords, decodeRecords, List.length, List.append_assoc,
          decodeRecord_encode e hp.1]
    rw [ih hp.2 rest]

theorem frameBody_length_ge (events : List Event) : 4 ≤ (frameBody events).length := by
  simp [frameBody, encodeU32_length]

theorem encodeU32_ne_nil (n : UInt32) : encodeU32 n ≠ [] := by
  simp [encodeU32]

theorem encodeFrame_ne_nil (events : List Event) (rest : Bytes) :
    encodeFrame events ++ rest ≠ [] := by
  simp [encodeFrame, encodeU32]

theorem encodeFrame_decode_body (expectedSeq : Option UInt64) (lastTs : Option Int64)
    (events : List Event)
    (hmax : (frameBody events).length ≤ maxFrameLen)
    (rest : Bytes) :
    readFrame expectedSeq lastTs (encodeFrame events ++ rest) =
      match decodeFrameBody expectedSeq lastTs (frameBody events) with
      | .error err => .bad err
      | .ok evs => .got evs rest := by
  have hlenlt : (frameBody events).length < 4294967296 := by
    have : maxFrameLen = 16777216 := rfl
    omega
  have hmod : (frameBody events).length % 4294967296 = (frameBody events).length :=
    Nat.mod_eq_of_lt hlenlt
  have hge : 4 ≤ (frameBody events).length := frameBody_length_ge events
  have hne : encodeFrame events ++ rest ≠ [] := encodeFrame_ne_nil events rest
  have hempty : (encodeFrame events ++ rest).isEmpty = false := by
    simp [hne]
  unfold readFrame encodeFrame
  have hnotempty :
      ¬ (encodeU32 (frameBody events).length.toUInt32 = [] ∧
          encodeU32 (crc32c (encodeU32 (frameBody events).length.toUInt32 ++ frameBody events)) = [] ∧
            frameBody events = [] ∧ rest = []) := by
    simp [encodeU32]
  simp [hnotempty]
  rw [decodeU32_encode]
  simp
  have hbounds :
      ¬ ((frameBody events).length % 4294967296 < 4 ∨
          maxFrameLen < (frameBody events).length % 4294967296) := by
    simp [hmod]
    omega
  simp [hmod]
  have hbounds' : ¬ ((frameBody events).length < 4 ∨ maxFrameLen < (frameBody events).length) := by
    omega
  simp [hbounds']
  rw [decodeU32_encode]
  simp
  simp [takeBytes_append]

theorem decodeFrameBody_encode (expectedSeq : Option UInt64) (lastTs : Option Int64)
    (events : List Event)
    (hp : payloadsFitEvents events = true)
    (hne : events ≠ [])
    (hseq : seqsOk expectedSeq events = true)
    (hseqn : expectedSeq ≠ none)
    (hseq0 : expectedSeq ≠ some 0)
    (hts : timestampsOk lastTs (events.map (·.timestamp)) = true)
    (hmax : (frameBody events).length ≤ maxFrameLen) :
    decodeFrameBody expectedSeq lastTs (frameBody events) = .ok events := by
  have hrecLen : ∀ evs : List Event, evs.length ≤ (encodeRecords evs).length := by
    intro evs
    induction evs with
    | nil => simp [encodeRecords]
    | cons e es ih =>
      simp [encodeRecords, encodeRecord, encodeU64_length, encodeI64_length, encodeU32_length]
      omega
  have hlenlt : events.length < 4294967296 := by
    have hbody : (frameBody events).length = 4 + (encodeRecords events).length := by
      simp [frameBody, encodeU32_length]
    have := hrecLen events
    have : maxFrameLen = 16777216 := rfl
    omega
  have hmod : events.length % 4294967296 = events.length := Nat.mod_eq_of_lt hlenlt
  have hcount : events.length.toUInt32 ≠ 0 := by
    intro hz
    have : events.length.toUInt32.toNat = 0 := by simp [hz]
    have : events.length = 0 := by
      rw [← nat_toUInt32_toNat events.length hlenlt]
      exact this
    exact hne (List.eq_nil_of_length_eq_zero this)
  unfold decodeFrameBody frameBody
  rw [decodeU32_encode]
  simp [hcount]
  simp [hmod]
  have hrecs : decodeRecords events.length (encodeRecords events) = some (events, []) := by
    simpa using decodeRecords_encode events hp []
  simp [hrecs, hseq, hseqn, hseq0, hts]

theorem frame_roundtrip (expectedSeq : Option UInt64) (lastTs : Option Int64)
    (events : List Event)
    (hp : payloadsFitEvents events = true)
    (hne : events ≠ [])
    (hseq : seqsOk expectedSeq events = true)
    (hseqn : expectedSeq ≠ none)
    (hseq0 : expectedSeq ≠ some 0)
    (hts : timestampsOk lastTs (events.map (·.timestamp)) = true)
    (hmax : (frameBody events).length ≤ maxFrameLen)
    (rest : Bytes) :
    readFrame expectedSeq lastTs (encodeFrame events ++ rest) = .got events rest := by
  rw [encodeFrame_decode_body expectedSeq lastTs events hmax rest]
  simp [decodeFrameBody_encode expectedSeq lastTs events hp hne hseq hseqn hseq0 hts hmax]

def batchOk (seq : Option UInt64) (ts : Option Int64) (b : List Event) : Bool :=
  seq != none &&
    seq != some 0 &&
    payloadsFitEvents b &&
    !b.isEmpty &&
    seqsOk seq b &&
    timestampsOk ts (b.map (·.timestamp)) &&
    decide ((frameBody b).length ≤ maxFrameLen)

def batchChainOk : Option UInt64 → Option Int64 → List (List Event) → Bool
  | _, _, [] => true
  | seq, ts, b :: rest =>
    batchOk seq ts b && batchChainOk (nextSeqAfter seq b) (lastTsAfter ts b) rest

theorem encodeBatches_length_ge (batches : List (List Event)) :
    batches.length ≤ (encodeBatches batches).length := by
  induction batches with
  | nil => simp [encodeBatches]
  | cons b bs ih =>
    simp [encodeBatches, encodeFrame, encodeU32_length]
    omega

theorem decodeFramesFuel_encode (seq : Option UInt64) (ts : Option Int64)
    (batches : List (List Event)) (fuel : Nat)
    (hok : batchChainOk seq ts batches = true)
    (hfuel : batches.length < fuel) :
    decodeFramesFuel fuel seq ts (encodeBatches batches) = .ok batches := by
  induction batches generalizing seq ts fuel with
  | nil =>
    cases fuel with
    | zero =>
      simp [decodeFramesFuel, encodeBatches]
    | succ fuel =>
      simp [decodeFramesFuel, encodeBatches, readFrame]
  | cons b bs ih =>
    cases fuel with
    | zero =>
      simp at hfuel
    | succ fuel =>
      simp [batchChainOk] at hok
      have hbatch : batchOk seq ts b = true := hok.1
      have hrest : batchChainOk (nextSeqAfter seq b) (lastTsAfter ts b) bs = true := hok.2
      simp [batchOk] at hbatch
      have hseqn : seq ≠ none := by
        have := hbatch.1.1.1.1.1.1
        simpa using this
      have hseq0 : seq ≠ some 0 := by
        have := hbatch.1.1.1.1.1.2
        simpa using this
      have hp : payloadsFitEvents b = true := hbatch.1.1.1.1.2
      have hbne : b ≠ [] := by
        have := hbatch.1.1.1.2
        simpa using this
      have hseqb : seqsOk seq b = true := hbatch.1.1.2
      have htsb : timestampsOk ts (b.map (·.timestamp)) = true := hbatch.1.2
      have hmax : (frameBody b).length ≤ maxFrameLen := hbatch.2
      have hread :=
        frame_roundtrip seq ts b hp hbne hseqb hseqn hseq0 htsb hmax (encodeBatches bs)
      have hfuel' : bs.length < fuel := by
        simp [List.length] at hfuel
        omega
      simp [decodeFramesFuel, encodeBatches, hread]
      rw [ih (nextSeqAfter seq b) (lastTsAfter ts b) fuel hrest hfuel']

theorem decodeFrames_encode (seq : Option UInt64) (ts : Option Int64)
    (batches : List (List Event))
    (hok : batchChainOk seq ts batches = true) :
    decodeFrames seq ts (encodeBatches batches) = .ok batches := by
  unfold decodeFrames
  apply decodeFramesFuel_encode
  · exact hok
  · have := encodeBatches_length_ge batches
    omega

theorem segment_roundtrip (s : LogState)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true) :
    decodeSegment (encodeSegment s) = .ok s := by
  have hh := header_roundtrip { firstSeq := s.firstSeq } hseq (encodeBatches s.batches)
  simp [decodeSegment, encodeSegment, hh, hseq,
    decodeFrames_encode (some s.firstSeq) none s.batches hok]

theorem flatten_append_singleton (batches : List (List Event)) (b : List Event) :
    (batches ++ [b]).flatten = batches.flatten ++ b := by
  induction batches with
  | nil => simp
  | cons x xs ih => simp [List.flatten, ih, List.append_assoc]

theorem assignSeqs_length (next : UInt64) (inputs : List Input) :
    (assignSeqs next inputs).length = inputs.length := by
  induction inputs generalizing next with
  | nil => rfl
  | cons inp rest ih =>
    cases hsucc : succSeq next with
    | none => simp [assignSeqs, hsucc, ih]
    | some n => simp [assignSeqs, hsucc, ih]

def assignFits (next : UInt64) (n : Nat) : Bool :=
  decide (n = 0 ∨ next.toNat + n ≤ 18446744073709551616)

theorem succSeq_of_lt (next : UInt64) (h : next.toNat + 1 ≤ 18446744073709551616)
    (hlt : next.toNat < 18446744073709551615) :
    succSeq next = some (next + 1) := by
  have hne : next ≠ seqMax := by
    intro heq
    have : next.toNat = 18446744073709551615 := by
      simp [seqMax] at heq
      simp [heq]
    omega
  simp [succSeq, hne]

theorem assignSeqs_seqsOk (next : UInt64) (inputs : List Input)
    (hfit : assignFits next inputs.length = true) :
    seqsOk (some next) (assignSeqs next inputs) = true := by
  induction inputs generalizing next with
  | nil => simp [assignSeqs, seqsOk]
  | cons inp rest ih =>
    simp [assignFits] at hfit
    cases rest with
    | nil =>
      cases hsucc : succSeq next <;> simp [assignSeqs, seqsOk, hsucc]
    | cons inp2 rest2 =>
      have hlt : next.toNat < 18446744073709551615 := by
        simp [List.length] at hfit
        omega
      have hsucc := succSeq_of_lt next (by omega) hlt
      have hfit' : assignFits (next + 1) (inp2 :: rest2).length = true := by
        simp [assignFits, List.length] at hfit ⊢
        have : (next + 1).toNat = next.toNat + 1 := by
          simp [UInt64.toNat_add]
          omega
        omega
      have ih' := ih (next + 1) hfit'
      unfold assignSeqs seqsOk
      simp [hsucc]
      exact ih'

theorem assignSeqs_timestamps (next : UInt64) (inputs : List Input) :
    (assignSeqs next inputs).map (·.timestamp) = inputs.map (·.timestamp) := by
  induction inputs generalizing next with
  | nil => rfl
  | cons inp rest ih =>
    cases hsucc : succSeq next with
    | none => simp [assignSeqs, hsucc, ih]
    | some n => simp [assignSeqs, hsucc, ih]

theorem seqsOk_eq_seqsFrom (expected : UInt64) (events : List Event) :
    seqsOk (some expected) events = seqsFrom expected events := by
  induction events generalizing expected with
  | nil => rfl
  | cons e es ih =>
    cases es with
    | nil => simp [seqsOk, seqsFrom]
    | cons e2 es2 =>
      cases hsucc : succSeq expected with
      | none => simp [seqsOk, seqsFrom, hsucc]
      | some next =>
        cases es2 with
        | nil => simp [seqsOk, seqsFrom, hsucc]
        | cons e3 es3 =>
          simp [seqsOk, seqsFrom, hsucc]
          have hih := ih next
          simp [seqsOk, seqsFrom] at hih
          simp [hih]

theorem timestampsOk_eq_nondec (last : Option Int64) (events : List Event) :
    timestampsOk last (events.map (·.timestamp)) = timestampsNondec last events := by
  induction events generalizing last with
  | nil => rfl
  | cons e es ih =>
    cases last with
    | none => simp [timestampsOk, timestampsNondec, ih]
    | some t =>
      simp [timestampsOk, timestampsNondec, ih]

def lastTsOf (last : Option Int64) (events : List Event) : Option Int64 :=
  match events.getLast? with
  | some e => some e.timestamp
  | none => last

theorem timestampsNondec_append (last : Option Int64) (xs ys : List Event) :
    timestampsNondec last (xs ++ ys) =
      (timestampsNondec last xs && timestampsNondec (lastTsOf last xs) ys) := by
  induction xs generalizing last with
  | nil =>
    cases ys <;> simp [timestampsNondec, lastTsOf]
  | cons x xs ih =>
    have hlast : lastTsOf last (x :: xs) = lastTsOf (some x.timestamp) xs := by
      cases xs <;> simp [lastTsOf, List.getLast?]
    cases last with
    | none =>
      simp [timestampsNondec, hlast]
      exact ih (some x.timestamp)
    | some t =>
      by_cases hlt : x.timestamp.toInt < t.toInt
      · simp [timestampsNondec, hlt, hlast]
      · simp [timestampsNondec, hlt, hlast]
        exact ih (some x.timestamp)

theorem lastTimestamp_eq (s : LogState) :
    s.lastTimestamp = lastTsOf none s.events := by
  simp [LogState.lastTimestamp, lastTsOf]
  cases s.events.getLast? <;> simp

theorem u64_sub_one_add_one (x : UInt64) : x - 1 + 1 = x := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_add, UInt64.toNat_sub]

def nextAfterList (expected : UInt64) (xs : List Event) : Option UInt64 :=
  match xs.getLast? with
  | none => some expected
  | some e => succSeq e.seq

theorem flatten_length (batches : List (List Event)) :
    batches.flatten.length = (batches.map List.length).sum := by
  induction batches with
  | nil => simp
  | cons b bs ih => simp [List.flatten, ih]

theorem seqsFrom_cons_ne (expected : UInt64) (e : Event) (rest : List Event)
    (h : e.seq ≠ expected) :
    seqsFrom expected (e :: rest) = false := by
  cases rest <;> simp [seqsFrom, h]

theorem seqsFrom_append (expected : UInt64) (xs ys : List Event) :
    seqsFrom expected (xs ++ ys) =
      (seqsFrom expected xs &&
        match nextAfterList expected xs with
        | none => ys.isEmpty
        | some n => seqsFrom n ys) := by
  induction xs generalizing expected ys with
  | nil =>
    simp [seqsFrom, nextAfterList]
  | cons e es ih =>
    by_cases hseq : e.seq = expected
    · subst hseq
      cases es with
      | nil =>
        cases ys with
        | nil =>
          simp [seqsFrom, nextAfterList]
          cases succSeq e.seq <;> simp
        | cons y ys =>
          simp [seqsFrom, nextAfterList]
      | cons e2 es2 =>
        have happ : (e :: e2 :: es2) ++ ys = e :: ((e2 :: es2) ++ ys) := rfl
        rw [happ]
        simp [seqsFrom]
        cases hsucc : succSeq e.seq with
        | none =>
          simp [nextAfterList, List.getLast?_cons_cons]
        | some n =>
          have hih := ih n ys
          simp [seqsFrom] at hih
          simp [hih, nextAfterList, List.getLast?_cons_cons]
          cases es2 with
          | nil => simp [seqsFrom, List.getLast?]
          | cons head tail =>
            simp [List.getLast?]
    · have hleft : seqsFrom expected (e :: es) = false := seqsFrom_cons_ne expected e es hseq
      have hright : seqsFrom expected (e :: (es ++ ys)) = false :=
        seqsFrom_cons_ne expected e (es ++ ys) hseq
      simp [hleft, hright]

theorem batchesNonempty_append_one (batches : List (List Event)) (b : List Event)
    (hb : batchesNonempty batches = true) (hne : b ≠ []) :
    batchesNonempty (batches ++ [b]) = true := by
  induction batches with
  | nil => simp [batchesNonempty, hne]
  | cons x xs ih =>
    simp [batchesNonempty] at hb ⊢
    exact ⟨hb.1, ih hb.2⟩

theorem nextSeq_eq_nextAfterList (s : LogState) :
    s.nextSeq = nextAfterList s.firstSeq s.events := by
  cases h : s.events.getLast? with
  | none =>
    have : s.events = [] := List.getLast?_eq_none_iff.mp h
    simp [LogState.nextSeq, nextAfterList, this]
  | some e =>
    simp [LogState.nextSeq, nextAfterList, h]

theorem assignFits_of_seqFits (s : LogState) (next : UInt64) (n : Nat)
    (hnext : s.nextSeq = some next)
    (hfit : seqFits s n = true) :
    assignFits next n = true := by
  simp [seqFits, seqStart] at hfit
  simp [assignFits]
  cases hlast : s.events.getLast? with
  | none =>
    simp [LogState.nextSeq, hlast] at hnext
    cases hnext
    simp [hlast] at hfit
    omega
  | some e =>
    simp [LogState.nextSeq, hlast] at hnext
    simp [hlast] at hfit
    cases hsucc : succSeq e.seq with
    | none =>
      simp [hsucc] at hnext
    | some nseq =>
      simp [hsucc] at hnext
      cases hnext
      have hne : e.seq ≠ seqMax := by
        intro heq
        simp [succSeq, heq] at hsucc
      have hsucc' : next = e.seq + 1 := by
        simp [succSeq, hne] at hsucc
        exact hsucc.symm
      have : next.toNat = e.seq.toNat + 1 := by
        have hlt : e.seq.toNat < 18446744073709551615 := by
          have hmax : e.seq.toNat ≤ 18446744073709551615 := by
            have := UInt64.toNat_lt e.seq
            omega
          have hne' : e.seq.toNat ≠ 18446744073709551615 := by
            intro heq
            apply hne
            apply UInt64.toNat_inj.mp
            simp [seqMax, heq]
          omega
        simp [hsucc', UInt64.toNat_add]
        omega
      omega

theorem stepAppendBatch_preserves_wellFormed (s s' : LogState) (inputs : List Input)
    (hw : wellFormed s = true)
    (h : stepAppendBatch s inputs = .ok s') :
    wellFormed s' = true := by
  have happ := stepAppendBatch_append_only s s' inputs h
  rcases happ with ⟨_, next, hnext, hevents⟩
  have hne : inputs ≠ [] := by
    intro hnil
    subst hnil
    simp [stepAppendBatch] at h
  have hbatch : assignSeqs next inputs ≠ [] := by
    intro hz
    have : (assignSeqs next inputs).length = 0 := by simp [hz]
    simp [assignSeqs_length] at this
    exact hne this
  have hokTs : batchTimestampsOk s.lastTimestamp inputs = true := by
    unfold stepAppendBatch at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · simp_all
  have hfit : seqFits s inputs.length = true := by
    unfold stepAppendBatch at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · simp_all
  unfold stepAppendBatch at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · dsimp at h
            split at h
            · cases h
            · cases h
              have hsame : some next = s.nextSeq := hnext.symm
              rw [‹s.nextSeq = some _›] at hsame
              cases hsame
              have hw' := hw
              simp [wellFormed, Bool.and_eq_true, bne_iff_ne] at hw ⊢
              refine ⟨⟨⟨hw.1.1.1, ?_⟩, ?_⟩, ?_⟩
              · exact batchesNonempty_append_one s.batches (assignSeqs next inputs) hw.1.1.2 hbatch
              · have hseqNew : seqsFrom next (assignSeqs next inputs) = true := by
                  have hfits := assignFits_of_seqFits s next inputs.length hnext hfit
                  simpa [seqsOk_eq_seqsFrom] using assignSeqs_seqsOk next inputs hfits
                have hjoin : nextAfterList s.firstSeq s.events = some next := by
                  rw [← nextSeq_eq_nextAfterList, hnext]
                rw [hevents, seqsFrom_append, hw.1.2, hjoin]
                simpa using hseqNew
              · have htsNew :
                    timestampsNondec s.lastTimestamp (assignSeqs next inputs) = true := by
                  rw [← timestampsOk_eq_nondec, assignSeqs_timestamps]
                  simpa [batchTimestampsOk] using hokTs
                rw [hevents, timestampsNondec_append, hw.2, ← lastTimestamp_eq]
                simp [htsNew]

theorem open_idempotent (s : LogState)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true) :
    decodeSegment (encodeSegment s) = .ok s :=
  segment_roundtrip s hseq hok

def encodeFrameLen (events : List Event) : Nat :=
  (encodeFrame events).length

theorem encodeFrame_length (events : List Event) :
    (encodeFrame events).length = 8 + (frameBody events).length := by
  simp [encodeFrame, encodeU32_length]
  omega

theorem take_encodeFrame_lt (events : List Event) (rest : Bytes) (k : Nat)
    (hk : k < (encodeFrame events).length) :
    (encodeFrame events ++ rest).take k = (encodeFrame events).take k := by
  exact List.take_append_of_le_length (Nat.le_of_lt hk)

theorem take_append_ge (xs ys : Bytes) (k : Nat) (hk : xs.length ≤ k) :
    (xs ++ ys).take k = xs ++ ys.take (k - xs.length) := by
  rw [List.take_append, List.take_of_length_le hk]

theorem decodeU32_encode_prefix (n : UInt32) (rest : Bytes) (k : Nat)
    (hk : 4 ≤ k) :
    decodeU32 ((encodeU32 n ++ rest).take k) =
      some (n, rest.take (k - 4)) := by
  have hlen : (encodeU32 n).length ≤ k := by
    simp [encodeU32_length]
    exact hk
  rw [take_append_ge (encodeU32 n) rest k hlen, encodeU32_length, decodeU32_encode]

theorem takeBytes_short (n : Nat) (bs : Bytes) (h : bs.length < n) :
    takeBytes n bs = none := by
  induction n generalizing bs with
  | zero =>
    cases h
  | succ n ih =>
    cases bs with
    | nil => simp [takeBytes]
    | cons b rest =>
      simp [takeBytes]
      have : rest.length < n := by
        simp [List.length] at h
        omega
      simp [ih rest this]

theorem readFrame_truncated_encode (expectedSeq : Option UInt64) (lastTs : Option Int64)
    (events : List Event) (k : Nat)
    (hmax : (frameBody events).length ≤ maxFrameLen)
    (hk : k < (encodeFrame events).length) :
    readFrame expectedSeq lastTs ((encodeFrame events).take k) = .eof ∨
      readFrame expectedSeq lastTs ((encodeFrame events).take k) = .torn := by
  by_cases hempty : ((encodeFrame events).take k).isEmpty
  · left
    simp [readFrame, hempty]
  · right
    unfold readFrame
    simp [hempty]
    by_cases hk4 : k < 4
    · have : ((encodeFrame events).take k).length < 4 := by
        simp [List.length_take, encodeFrame_length]
        omega
      cases hbs : (encodeFrame events).take k with
      | nil =>
        simp [hbs] at hempty
      | cons a t =>
        cases t with
        | nil => simp [decodeU32]
        | cons b t2 =>
          cases t2 with
          | nil => simp [decodeU32]
          | cons c t3 =>
            cases t3 with
            | nil => simp [decodeU32]
            | cons d rest =>
              simp [hbs, List.length] at this
              omega
    · have hk4' : 4 ≤ k := Nat.le_of_not_gt hk4
      have henc : encodeFrame events =
          encodeU32 (frameBody events).length.toUInt32 ++
            (encodeU32 (crc32c (encodeU32 (frameBody events).length.toUInt32 ++ frameBody events)) ++
              frameBody events) := by
        simp [encodeFrame, List.append_assoc]
      rw [henc]
      rw [decodeU32_encode_prefix _ _ k hk4']
      have hlenlt : (frameBody events).length < 4294967296 := by
        have : maxFrameLen = 16777216 := rfl
        omega
      have hmod : (frameBody events).length.toUInt32.toNat = (frameBody events).length :=
        nat_toUInt32_toNat _ hlenlt
      have hge : 4 ≤ (frameBody events).length := frameBody_length_ge events
      have hbounds :
          ¬ ((frameBody events).length.toUInt32.toNat < 4 ∨
              maxFrameLen < (frameBody events).length.toUInt32.toNat) := by
        simp [hmod]
        omega
      simp [hbounds]
      by_cases hk8 : k < 8
      · have hshort : ((encodeU32 (crc32c (encodeU32 (frameBody events).length.toUInt32 ++ frameBody events)) ++
            frameBody events).take (k - 4)).length < 4 := by
          simp [List.length_take, encodeU32_length]
          omega
        cases hrest : (encodeU32 (crc32c (encodeU32 (frameBody events).length.toUInt32 ++ frameBody events)) ++
            frameBody events).take (k - 4) with
        | nil => simp [decodeU32]
        | cons a t =>
          cases t with
          | nil => simp [decodeU32]
          | cons b t2 =>
            cases t2 with
            | nil => simp [decodeU32]
            | cons c t3 =>
              cases t3 with
              | nil => simp [decodeU32]
              | cons d rest =>
                simp [hrest, List.length] at hshort
                omega
      · have hk8' : 8 ≤ k := Nat.le_of_not_gt hk8
        have hlen2 : (encodeU32 (crc32c (encodeU32 (frameBody events).length.toUInt32 ++ frameBody events))).length ≤
            k - 4 := by
          simp [encodeU32_length]
          omega
        rw [take_append_ge _ _ (k - 4) hlen2, encodeU32_length, decodeU32_encode]
        simp
        have hbodyShort : ((frameBody events).take (k - 8)).length < (frameBody events).length := by
          have hk' : k < 8 + (frameBody events).length := by
            simpa [encodeFrame_length] using hk
          simp [List.length_take]
          omega
        have htakeNone :
            takeBytes (frameBody events).length.toUInt32.toNat ((frameBody events).take (k - 8)) = none := by
          apply takeBytes_short
          simpa [hmod] using hbodyShort
        have hk88 : k - 4 - 4 = k - 8 := by omega
        have hmodNat : (frameBody events).length % 4294967296 = (frameBody events).length := by
          simpa using hmod
        intro _ _
        rw [hk88, hmodNat]
        have hnone : takeBytes (frameBody events).length ((frameBody events).take (k - 8)) = none := by
          simpa [hmod] using htakeNone
        rw [hnone]

def batchPrefix : List (List Event) → List (List Event) → Prop
  | [], _ => True
  | _ :: _, [] => False
  | b :: bs, c :: cs => b = c ∧ batchPrefix bs cs

theorem batchPrefix_nil (bs : List (List Event)) : batchPrefix [] bs := trivial

theorem batchPrefix_cons (b : List Event) (bs cs : List (List Event))
    (h : batchPrefix bs cs) : batchPrefix (b :: bs) (b :: cs) :=
  ⟨rfl, h⟩

theorem repairFramesFuel_take
    (seq : Option UInt64) (ts : Option Int64) (batches : List (List Event)) (fuel k : Nat)
    (hok : batchChainOk seq ts batches = true)
    (hk : k ≤ (encodeBatches batches).length)
    (hfuel : k < fuel) :
    ∃ pref consumed,
      repairFramesFuel fuel seq ts ((encodeBatches batches).take k) = .ok (pref, consumed) ∧
        batchPrefix pref batches := by
  induction batches generalizing seq ts fuel k with
  | nil =>
    refine ⟨[], 0, ?_, trivial⟩
    cases fuel with
    | zero =>
      simp [repairFramesFuel, encodeBatches]
    | succ fuel =>
      simp [encodeBatches, repairFramesFuel, readFrame]
  | cons b bs ih =>
    simp [batchChainOk] at hok
    have hbatch : batchOk seq ts b = true := hok.1
    have hrest : batchChainOk (nextSeqAfter seq b) (lastTsAfter ts b) bs = true := hok.2
    simp [batchOk] at hbatch
    have hseqn : seq ≠ none := by
      have := hbatch.1.1.1.1.1.1
      simpa using this
    have hseq0 : seq ≠ some 0 := by
      have := hbatch.1.1.1.1.1.2
      simpa using this
    have hp : payloadsFitEvents b = true := hbatch.1.1.1.1.2
    have hbne : b ≠ [] := by
      have := hbatch.1.1.1.2
      simpa using this
    have hseqb : seqsOk seq b = true := hbatch.1.1.2
    have htsb : timestampsOk ts (b.map (·.timestamp)) = true := hbatch.1.2
    have hmax : (frameBody b).length ≤ maxFrameLen := hbatch.2
    cases fuel with
    | zero =>
      simp at hfuel
    | succ fuel =>
      by_cases hlt : k < (encodeFrame b).length
      · have htake : (encodeBatches (b :: bs)).take k = (encodeFrame b).take k := by
          simp [encodeBatches]
          exact List.take_append_of_le_length (Nat.le_of_lt hlt)
        have hread := readFrame_truncated_encode seq ts b k hmax hlt
        cases hread with
        | inl heof =>
          refine ⟨[], 0, ?_, batchPrefix_nil _⟩
          simp [repairFramesFuel, htake, heof]
        | inr htorn =>
          refine ⟨[], 0, ?_, batchPrefix_nil _⟩
          simp [repairFramesFuel, htake, htorn]
      · have hge : (encodeFrame b).length ≤ k := Nat.le_of_not_gt hlt
        have htake :
            (encodeBatches (b :: bs)).take k =
              encodeFrame b ++ (encodeBatches bs).take (k - (encodeFrame b).length) := by
          simpa [encodeBatches] using
            take_append_ge (encodeFrame b) (encodeBatches bs) k hge
        have hread :=
          frame_roundtrip seq ts b hp hbne hseqb hseqn hseq0 htsb hmax
            ((encodeBatches bs).take (k - (encodeFrame b).length))
        have hkbs : k - (encodeFrame b).length ≤ (encodeBatches bs).length := by
          simp [encodeBatches] at hk
          omega
        have hfuel' : k - (encodeFrame b).length < fuel := by
          have : 0 < (encodeFrame b).length := by
            simp [encodeFrame_length]
            omega
          omega
        rcases ih (nextSeqAfter seq b) (lastTsAfter ts b) fuel
            (k - (encodeFrame b).length) hrest hkbs hfuel' with ⟨pref, consumed, hdec, hpref⟩
        refine ⟨b :: pref, ((encodeBatches (b :: bs)).take k).length -
            ((encodeBatches bs).take (k - (encodeFrame b).length)).length + consumed, ?_,
          batchPrefix_cons b pref bs hpref⟩
        simp [repairFramesFuel, htake, hread, hdec]

theorem repair_prefix_recovery (s : LogState)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true)
    (k : Nat)
    (hk1 : headerLen ≤ k)
    (hk2 : k ≤ (encodeSegment s).length) :
    ∃ pref validLen,
      repairSegment ((encodeSegment s).take k) =
        .ok ({ firstSeq := s.firstSeq, batches := pref }, validLen) ∧
      batchPrefix pref s.batches := by
  have htake :
      (encodeSegment s).take k =
        encodeHeader { firstSeq := s.firstSeq } ++ (encodeBatches s.batches).take (k - 32) := by
    have hlen : (encodeHeader { firstSeq := s.firstSeq }).length ≤ k := by
      simp [encodeHeader_length, headerLen] at hk1 ⊢
      exact hk1
    simpa [encodeSegment, encodeHeader_length] using
      take_append_ge (encodeHeader { firstSeq := s.firstSeq }) (encodeBatches s.batches) k hlen
  have hh :=
    header_roundtrip { firstSeq := s.firstSeq } hseq ((encodeBatches s.batches).take (k - 32))
  have hkbs : k - 32 ≤ (encodeBatches s.batches).length := by
    simp [encodeSegment, encodeHeader_length] at hk2
    omega
  have hfuel : k - 32 < ((encodeBatches s.batches).take (k - 32)).length + 1 := by
    simp [List.length_take]
    omega
  rcases repairFramesFuel_take (some s.firstSeq) none s.batches
      (((encodeBatches s.batches).take (k - 32)).length + 1) (k - 32) hok hkbs hfuel with
    ⟨pref, consumed, hdec, hpref⟩
  refine ⟨pref, headerLen + consumed, ?_, hpref⟩
  have hlenTake : ((encodeBatches s.batches).take (k - 32)).length = k - 32 := by
    simp [List.length_take, hkbs]
  rw [hlenTake] at hdec
  simp [repairSegment, htake, hh, hseq, hlenTake, hdec]

theorem decodeRecords_succ_ne_nil (n : Nat) (bs : Bytes) (evs : List Event) (rest : Bytes)
    (h : decodeRecords (n + 1) bs = some (evs, rest)) :
    evs ≠ [] := by
  intro hz
  subst hz
  cases hrec : decodeRecord bs with
  | none =>
    simp [decodeRecords, hrec] at h
  | some p =>
    rcases p with ⟨e, rest1⟩
    cases htail : decodeRecords n rest1 with
    | none =>
      simp [decodeRecords, hrec, htail] at h
    | some q =>
      simp [decodeRecords, hrec, htail] at h

theorem decodeFrameBody_ok_props (expectedSeq : Option UInt64) (lastTs : Option Int64)
    (body : Bytes) (events : List Event)
    (h : decodeFrameBody expectedSeq lastTs body = .ok events) :
    events ≠ [] ∧
      (∃ seq, expectedSeq = some seq ∧ seq ≠ 0 ∧ seqsFrom seq events = true) ∧
      timestampsNondec lastTs events = true := by
  unfold decodeFrameBody at h
  cases hdec : decodeU32 body with
  | none =>
    simp [hdec] at h
  | some p =>
    rcases p with ⟨count, rest⟩
    simp [hdec] at h
    by_cases hcz : count = 0
    · simp [hcz] at h
    · simp [hcz] at h
      cases hrecs : decodeRecords count.toNat rest with
      | none =>
        simp [hrecs] at h
      | some q =>
        rcases q with ⟨evs, leftover⟩
        simp [hrecs] at h
        by_cases hleft : leftover = []
        · simp [hleft] at h
          by_cases hlen : evs.length = count.toNat
          · simp [hlen] at h
            split at h
            · cases h
            · rename_i hseqPass
              split at h
              · cases h
              · rename_i htsPass
                cases h
                have hcount0 : count.toNat ≠ 0 := by
                  intro hz
                  apply hcz
                  apply UInt32.toNat_inj.mp
                  simpa using hz
                have hne : events ≠ [] := by
                  cases hc : count.toNat with
                  | zero =>
                    exact (hcount0 hc).elim
                  | succ n =>
                    exact decodeRecords_succ_ne_nil n rest events leftover (by simpa [hc] using hrecs)
                have hseqok : seqsOk expectedSeq events = true := by
                  simp at hseqPass
                  exact hseqPass.2
                have hseqn : expectedSeq ≠ none := by
                  simp at hseqPass
                  exact hseqPass.1.1
                have hseq0 : expectedSeq ≠ some 0 := by
                  simp at hseqPass
                  exact hseqPass.1.2
                have hts : timestampsOk lastTs (events.map (·.timestamp)) = true := by
                  simpa using htsPass
                cases expectedSeq with
                | none => cases hseqn rfl
                | some seq =>
                  refine ⟨hne, ⟨seq, rfl, ?_, ?_⟩, ?_⟩
                  · intro hz
                    exact hseq0 (by simp [hz])
                  · simpa [seqsOk_eq_seqsFrom] using hseqok
                  · simpa [timestampsOk_eq_nondec] using hts
          · simp [hlen] at h
        · simp [hleft] at h

def batchSeqsOk : Option UInt64 → List (List Event) → Bool
  | _, [] => true
  | none, _ :: _ => false
  | some expected, b :: rest =>
    seqsFrom expected b && batchSeqsOk (nextSeqAfter (some expected) b) rest

def batchTsOk : Option Int64 → List (List Event) → Bool
  | _, [] => true
  | ts, b :: rest =>
    timestampsNondec ts b && batchTsOk (lastTsAfter ts b) rest

theorem batchesNonempty_of_all (batches : List (List Event))
    (h : ∀ b ∈ batches, b ≠ []) :
    batchesNonempty batches = true := by
  induction batches with
  | nil => simp [batchesNonempty]
  | cons b bs ih =>
    simp [batchesNonempty]
    exact ⟨by simpa using h b (by simp), ih (fun x hx => h x (by simp [hx]))⟩

theorem nextSeqAfter_some (expected : UInt64) (b : List Event) :
    nextSeqAfter (some expected) b = nextAfterList expected b := by
  unfold nextSeqAfter nextAfterList
  cases b.getLast? <;> rfl

theorem seqsFrom_of_batchSeqsOk (expected : UInt64) (batches : List (List Event))
    (h : batchSeqsOk (some expected) batches = true) :
    seqsFrom expected batches.flatten = true := by
  induction batches generalizing expected with
  | nil => simp [seqsFrom]
  | cons b bs ih =>
    simp [batchSeqsOk] at h
    have hb : seqsFrom expected b = true := h.1
    have hrest : batchSeqsOk (nextSeqAfter (some expected) b) bs = true := h.2
    rw [nextSeqAfter_some] at hrest
    simp [List.flatten, seqsFrom_append, hb]
    cases hnext : nextAfterList expected b with
    | none =>
      simp [hnext] at hrest
      cases bs with
      | nil => simp
      | cons _ _ => simp [batchSeqsOk] at hrest
    | some n =>
      simp [hnext] at hrest
      exact ih n hrest

theorem timestamps_of_batchTsOk (ts : Option Int64) (batches : List (List Event))
    (h : batchTsOk ts batches = true) :
    timestampsNondec ts batches.flatten = true := by
  induction batches generalizing ts with
  | nil =>
    cases ts <;> simp [timestampsNondec]
  | cons b bs ih =>
    simp [batchTsOk] at h
    have hb := h.1
    have hs := ih (lastTsAfter ts b) h.2
    have hlast : lastTsOf ts b = lastTsAfter ts b := by
      cases b with
      | nil => simp [lastTsOf, lastTsAfter]
      | cons e es =>
        simp [lastTsOf, lastTsAfter, List.getLast?]
    simp [List.flatten]
    rw [timestampsNondec_append, hb, hlast, hs]
    simp

theorem readFrame_got_props (seq : Option UInt64) (ts : Option Int64) (bs : Bytes)
    (events : List Event) (rest : Bytes)
    (h : readFrame seq ts bs = .got events rest) :
    events ≠ [] ∧
      (∃ n, seq = some n ∧ n ≠ 0 ∧ seqsFrom n events = true) ∧
      timestampsNondec ts events = true := by
  unfold readFrame at h
  by_cases hempty : bs.isEmpty
  · simp [hempty] at h
  · simp [hempty] at h
    cases hlen : decodeU32 bs with
    | none =>
      simp [hlen] at h
    | some p =>
      rcases p with ⟨len, afterLen⟩
      simp [hlen] at h
      by_cases hbounds : len.toNat < 4 ∨ len.toNat > maxFrameLen
      · simp [hbounds] at h
      · simp [hbounds] at h
        cases hcrc : decodeU32 afterLen with
        | none =>
          simp [hcrc] at h
        | some q =>
          rcases q with ⟨crc, afterCrc⟩
          simp [hcrc] at h
          cases htake : takeBytes len.toNat afterCrc with
          | none =>
            simp [htake] at h
          | some r =>
            rcases r with ⟨body, rest'⟩
            simp [htake] at h
            by_cases hbad : crc = crc32c (encodeU32 len ++ body)
            · simp [hbad] at h
              cases hbody : decodeFrameBody seq ts body with
              | error err =>
                simp [hbody] at h
              | ok evs =>
                simp [hbody] at h
                cases h
                rename_i heq _
                subst heq
                exact decodeFrameBody_ok_props seq ts body evs hbody
            · simp [hbad] at h

theorem decodeFramesFuel_ok_props (fuel : Nat) (seq : Option UInt64)
    (ts : Option Int64) (bs : Bytes) (batches : List (List Event))
    (h : decodeFramesFuel fuel seq ts bs = .ok batches) :
    batchesNonempty batches = true ∧
      batchSeqsOk seq batches = true ∧
      batchTsOk ts batches = true := by
  induction fuel generalizing seq ts bs batches with
  | zero =>
    simp [decodeFramesFuel] at h
    split at h
    · cases h
      simp [batchesNonempty, batchSeqsOk, batchTsOk]
    · cases h
  | succ fuel ih =>
    simp [decodeFramesFuel] at h
    cases hread : readFrame seq ts bs with
    | eof =>
      simp [hread] at h
      cases h
      simp [batchesNonempty, batchSeqsOk, batchTsOk]
    | torn =>
      simp [hread] at h
    | bad err =>
      simp [hread] at h
    | got events rest =>
      simp [hread] at h
      cases hrest : decodeFramesFuel fuel (nextSeqAfter seq events) (lastTsAfter ts events) rest with
      | error err =>
        simp [hrest] at h
      | ok more =>
        simp [hrest] at h
        cases h
        have hprops := readFrame_got_props seq ts bs events rest hread
        have hmore := ih (nextSeqAfter seq events) (lastTsAfter ts events) rest more hrest
        rcases hprops.2.1 with ⟨n, hseq, _, hfrom⟩
        subst hseq
        refine ⟨?_, ?_, ?_⟩
        · simp [batchesNonempty]
          exact ⟨by simpa using hprops.1, hmore.1⟩
        · simp [batchSeqsOk, hfrom, hmore.2.1]
        · simp [batchTsOk, hprops.2.2, hmore.2.2]

theorem repairFramesFuel_ok_props (fuel : Nat) (seq : Option UInt64)
    (ts : Option Int64) (bs : Bytes) (batches : List (List Event)) (consumed : Nat)
    (h : repairFramesFuel fuel seq ts bs = .ok (batches, consumed)) :
    batchesNonempty batches = true ∧
      batchSeqsOk seq batches = true ∧
      batchTsOk ts batches = true := by
  induction fuel generalizing seq ts bs batches consumed with
  | zero =>
    unfold repairFramesFuel at h
    cases h
    simp [batchesNonempty, batchSeqsOk, batchTsOk]
  | succ fuel ih =>
    simp [repairFramesFuel] at h
    cases hread : readFrame seq ts bs with
    | eof =>
      rw [hread] at h
      cases h
      simp [batchesNonempty, batchSeqsOk, batchTsOk]
    | torn =>
      rw [hread] at h
      cases h
      simp [batchesNonempty, batchSeqsOk, batchTsOk]
    | bad err =>
      rw [hread] at h
      cases h
    | got events rest =>
      rw [hread] at h
      dsimp at h
      cases hrest : repairFramesFuel fuel (nextSeqAfter seq events) (lastTsAfter ts events) rest with
      | error err =>
        rw [hrest] at h
        cases h
      | ok pair =>
        rcases pair with ⟨more, consumed'⟩
        rw [hrest] at h
        cases h
        have hprops := readFrame_got_props seq ts bs events rest hread
        have hmore := ih (nextSeqAfter seq events) (lastTsAfter ts events) rest more consumed' hrest
        rcases hprops.2.1 with ⟨n, hseq, _, hfrom⟩
        subst hseq
        refine ⟨?_, ?_, ?_⟩
        · simp [batchesNonempty]
          exact ⟨by simpa using hprops.1, hmore.1⟩
        · simp [batchSeqsOk, hfrom, hmore.2.1]
        · simp [batchTsOk, hprops.2.2, hmore.2.2]

theorem seqFits_empty_max :
    seqFits { firstSeq := 18446744073709551615, batches := [] } 1 = true := by
  decide

theorem seqFits_after_max_fails :
    seqFits
        { firstSeq := 1
          batches := [[{ seq := 18446744073709551615, timestamp := 0, payload := [] }]] }
        1 =
      false := by
  decide

theorem stepAppendBatch_overflow_fails (s : LogState) (inputs : List Input)
    (hne : inputs ≠ [])
    (hfit : payloadFits inputs = true)
    (hts : batchTimestampsOk s.lastTimestamp inputs = true)
    (hov : seqFits s inputs.length = false) :
    stepAppendBatch s inputs = .error .seqGap := by
  have hempty : inputs.isEmpty = false := by
    cases inputs with
    | nil => exact (hne rfl).elim
    | cons _ _ => rfl
  simp [stepAppendBatch, hempty, hfit, hts, hov]

theorem recovered_segment_wellFormed (bs : Bytes) (s : LogState)
    (h : decodeSegment bs = .ok s) :
    wellFormed s = true := by
  unfold decodeSegment at h
  cases hdec : decodeHeader bs with
  | error err =>
    simp [hdec] at h
  | ok p =>
    rcases p with ⟨hdr, rest⟩
    simp [hdec] at h
    split at h
    · cases h
    · rename_i hnz
      cases hframes : decodeFrames (some hdr.firstSeq) none rest with
      | error err =>
        simp [hframes] at h
      | ok batches =>
        simp [hframes] at h
        cases h
        have hprops :=
          decodeFramesFuel_ok_props (rest.length + 1) (some hdr.firstSeq) none rest batches
            (by simpa [decodeFrames] using hframes)
        have hseq := seqsFrom_of_batchSeqsOk hdr.firstSeq batches hprops.2.1
        have hts := timestamps_of_batchTsOk none batches hprops.2.2
        simp [wellFormed, LogState.events]
        exact ⟨⟨⟨by simpa using hnz, hprops.1⟩, hseq⟩, hts⟩

theorem repaired_segment_wellFormed (bs : Bytes) (s : LogState) (validLen : Nat)
    (h : repairSegment bs = .ok (s, validLen)) :
    wellFormed s = true := by
  unfold repairSegment at h
  cases hdec : decodeHeader bs with
  | error err =>
    simp [hdec] at h
  | ok p =>
    rcases p with ⟨hdr, rest⟩
    simp [hdec] at h
    split at h
    · cases h
    · rename_i hnz
      cases hframes : repairFramesFuel (rest.length + 1) (some hdr.firstSeq) none rest with
      | error err =>
        simp [hframes] at h
      | ok pair =>
        rcases pair with ⟨batches, consumed⟩
        simp [hframes] at h
        cases h
        subst s
        have hprops :=
          repairFramesFuel_ok_props (rest.length + 1) (some hdr.firstSeq) none rest batches consumed
            hframes
        have hseq := seqsFrom_of_batchSeqsOk hdr.firstSeq batches hprops.2.1
        have hts := timestamps_of_batchTsOk none batches hprops.2.2
        simp [wellFormed, LogState.events]
        exact ⟨⟨⟨by simpa using hnz, hprops.1⟩, hseq⟩, hts⟩

def batchBoundary : List (List Event) → Nat → Prop
  | _, 0 => True
  | [], _ + 1 => False
  | b :: bs, k + 1 =>
    k + 1 = (encodeFrame b).length ∨
      ((encodeFrame b).length ≤ k + 1 ∧ batchBoundary bs (k + 1 - (encodeFrame b).length))

theorem decodeFramesFuel_strict_trunc
    (seq : Option UInt64) (ts : Option Int64) (batches : List (List Event)) (fuel k : Nat)
    (hok : batchChainOk seq ts batches = true)
    (hk : k ≤ (encodeBatches batches).length)
    (hfuel : k < fuel)
    (hnot : ¬ batchBoundary batches k) :
    decodeFramesFuel fuel seq ts ((encodeBatches batches).take k) = .error .corruptBody := by
  induction batches generalizing seq ts fuel k with
  | nil =>
    cases k with
    | zero =>
      exact (hnot trivial).elim
    | succ k =>
      simp [encodeBatches] at hk
  | cons b bs ih =>
    simp [batchChainOk] at hok
    have hbatch : batchOk seq ts b = true := hok.1
    have hrest : batchChainOk (nextSeqAfter seq b) (lastTsAfter ts b) bs = true := hok.2
    simp [batchOk] at hbatch
    have hseqn : seq ≠ none := by
      have := hbatch.1.1.1.1.1.1
      simpa using this
    have hseq0 : seq ≠ some 0 := by
      have := hbatch.1.1.1.1.1.2
      simpa using this
    have hp : payloadsFitEvents b = true := hbatch.1.1.1.1.2
    have hbne : b ≠ [] := by
      have := hbatch.1.1.1.2
      simpa using this
    have hseqb : seqsOk seq b = true := hbatch.1.1.2
    have htsb : timestampsOk ts (b.map (·.timestamp)) = true := hbatch.1.2
    have hmax : (frameBody b).length ≤ maxFrameLen := hbatch.2
    cases fuel with
    | zero =>
      simp at hfuel
    | succ fuel =>
      by_cases hlt : k < (encodeFrame b).length
      · have htake : (encodeBatches (b :: bs)).take k = (encodeFrame b).take k := by
          simp [encodeBatches]
          exact List.take_append_of_le_length (Nat.le_of_lt hlt)
        have hread := readFrame_truncated_encode seq ts b k hmax hlt
        cases hread with
        | inl heof =>
          have hempty : ((encodeFrame b).take k) = [] := by
            cases hbs : (encodeFrame b).take k with
            | nil => rfl
            | cons x xs =>
              simp [readFrame, hbs] at heof
              cases hdec : decodeU32 (x :: xs) with
              | none =>
                simp [hdec] at heof
              | some p =>
                simp [hdec] at heof
                split at heof
                · cases heof
                · cases hcrc : decodeU32 p.2 with
                  | none =>
                    simp [hcrc] at heof
                  | some q =>
                    simp [hcrc] at heof
                    cases htb : takeBytes p.1.toNat q.2 with
                    | none =>
                      simp [htb] at heof
                    | some r =>
                      simp [htb] at heof
                      split at heof
                      · cases hbody : decodeFrameBody seq ts r.1 <;> simp [hbody] at heof
                      · cases heof
          have hk0 : k = 0 := by
            have hlen : ((encodeFrame b).take k).length = min k (encodeFrame b).length :=
              List.length_take
            simp [hempty] at hlen
            have hpos : 0 < (encodeFrame b).length := by
              simp [encodeFrame_length]
              omega
            omega
          subst hk0
          exact (hnot trivial).elim
        | inr htorn =>
          simp [decodeFramesFuel, htake, htorn]
      · have hge : (encodeFrame b).length ≤ k := Nat.le_of_not_gt hlt
        have hneLen : k ≠ (encodeFrame b).length := by
          intro heq
          apply hnot
          cases k with
          | zero =>
            have : (encodeFrame b).length = 0 := heq.symm
            simp [encodeFrame_length] at this
          | succ k =>
            simp [batchBoundary, heq]
        have hgt : (encodeFrame b).length < k := Nat.lt_of_le_of_ne hge (Ne.symm hneLen)
        have htake :
            (encodeBatches (b :: bs)).take k =
              encodeFrame b ++ (encodeBatches bs).take (k - (encodeFrame b).length) := by
          simpa [encodeBatches] using
            take_append_ge (encodeFrame b) (encodeBatches bs) k hge
        have hread :=
          frame_roundtrip seq ts b hp hbne hseqb hseqn hseq0 htsb hmax
            ((encodeBatches bs).take (k - (encodeFrame b).length))
        have hkbs : k - (encodeFrame b).length ≤ (encodeBatches bs).length := by
          simp [encodeBatches] at hk
          omega
        have hfuel' : k - (encodeFrame b).length < fuel := by
          have : 0 < (encodeFrame b).length := by
            simp [encodeFrame_length]
            omega
          omega
        have hnot' : ¬ batchBoundary bs (k - (encodeFrame b).length) := by
          intro hb
          apply hnot
          cases k with
          | zero =>
            simp at hgt
          | succ k =>
            simp [batchBoundary]
            exact Or.inr ⟨hge, hb⟩
        have := ih (nextSeqAfter seq b) (lastTsAfter ts b) fuel
          (k - (encodeFrame b).length) hrest hkbs hfuel' hnot'
        simp [decodeFramesFuel, htake, hread, this]

theorem open_truncation_fails (s : LogState)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true)
    (k : Nat)
    (hk1 : headerLen ≤ k)
    (hk2 : k < (encodeSegment s).length)
    (hnot : ¬ batchBoundary s.batches (k - 32)) :
    decodeSegment ((encodeSegment s).take k) = .error .corruptBody := by
  have htake :
      (encodeSegment s).take k =
        encodeHeader { firstSeq := s.firstSeq } ++ (encodeBatches s.batches).take (k - 32) := by
    have hlen : (encodeHeader { firstSeq := s.firstSeq }).length ≤ k := by
      simp [encodeHeader_length, headerLen] at hk1 ⊢
      exact hk1
    simpa [encodeSegment, encodeHeader_length] using
      take_append_ge (encodeHeader { firstSeq := s.firstSeq }) (encodeBatches s.batches) k hlen
  have hh :=
    header_roundtrip { firstSeq := s.firstSeq } hseq ((encodeBatches s.batches).take (k - 32))
  have hkbs : k - 32 ≤ (encodeBatches s.batches).length := by
    simp [encodeSegment, encodeHeader_length] at hk2
    omega
  have hlenTake : ((encodeBatches s.batches).take (k - 32)).length = k - 32 := by
    simp [List.length_take, hkbs]
  have hfuel : k - 32 < ((encodeBatches s.batches).take (k - 32)).length + 1 := by
    simp [hlenTake]
  have hdec :=
    decodeFramesFuel_strict_trunc (some s.firstSeq) none s.batches
      (((encodeBatches s.batches).take (k - 32)).length + 1) (k - 32) hok hkbs hfuel hnot
  rw [hlenTake] at hdec
  simp [decodeSegment, htake, hh, hseq, decodeFrames, hlenTake, hdec]

theorem seqsOk_max_wrap_fails :
    seqsOk (some 18446744073709551615)
        [{ seq := 18446744073709551615, timestamp := 0, payload := [] },
          { seq := 0, timestamp := 1, payload := [] }] =
      false := by
  decide

theorem decodeFrameBody_max_wrap_fails :
    decodeFrameBody (some 18446744073709551615) none
        (frameBody
          [{ seq := 18446744073709551615, timestamp := 0, payload := [] },
            { seq := 0, timestamp := 1, payload := [] }]) =
      .error .seqGap := by
  rfl

theorem repairFramesFuel_encode (seq : Option UInt64) (ts : Option Int64)
    (batches : List (List Event)) (fuel : Nat)
    (hok : batchChainOk seq ts batches = true)
    (hfuel : batches.length < fuel) :
    repairFramesFuel fuel seq ts (encodeBatches batches) =
      .ok (batches, (encodeBatches batches).length) := by
  induction batches generalizing seq ts fuel with
  | nil =>
    cases fuel with
    | zero =>
      simp [repairFramesFuel, encodeBatches]
    | succ fuel =>
      simp [repairFramesFuel, encodeBatches, readFrame]
  | cons b bs ih =>
    cases fuel with
    | zero =>
      simp at hfuel
    | succ fuel =>
      simp [batchChainOk] at hok
      have hbatch : batchOk seq ts b = true := hok.1
      have hrest : batchChainOk (nextSeqAfter seq b) (lastTsAfter ts b) bs = true := hok.2
      simp [batchOk] at hbatch
      have hseqn : seq ≠ none := by
        have := hbatch.1.1.1.1.1.1
        simpa using this
      have hseq0 : seq ≠ some 0 := by
        have := hbatch.1.1.1.1.1.2
        simpa using this
      have hp : payloadsFitEvents b = true := hbatch.1.1.1.1.2
      have hbne : b ≠ [] := by
        have := hbatch.1.1.1.2
        simpa using this
      have hseqb : seqsOk seq b = true := hbatch.1.1.2
      have htsb : timestampsOk ts (b.map (·.timestamp)) = true := hbatch.1.2
      have hmax : (frameBody b).length ≤ maxFrameLen := hbatch.2
      have hread :=
        frame_roundtrip seq ts b hp hbne hseqb hseqn hseq0 htsb hmax (encodeBatches bs)
      have hfuel' : bs.length < fuel := by
        simp [List.length] at hfuel
        omega
      have ih' := ih (nextSeqAfter seq b) (lastTsAfter ts b) fuel hrest hfuel'
      simp [repairFramesFuel, encodeBatches, hread, ih']
      try omega

theorem repair_clean_noop (s : LogState)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true) :
    repairSegment (encodeSegment s) = .ok (s, (encodeSegment s).length) := by
  have hh := header_roundtrip { firstSeq := s.firstSeq } hseq (encodeBatches s.batches)
  have hfuel : s.batches.length < (encodeBatches s.batches).length + 1 := by
    have := encodeBatches_length_ge s.batches
    omega
  have hrepair :=
    repairFramesFuel_encode (some s.firstSeq) none s.batches
      ((encodeBatches s.batches).length + 1) hok hfuel
  simp [repairSegment, encodeSegment, hh, hseq, hrepair, encodeHeader_length, headerLen]
  try omega

theorem decode_segment_ends_at_max :
    decodeSegment
        (encodeSegment
          { firstSeq := 18446744073709551615
            batches := [[{ seq := 18446744073709551615, timestamp := 0, payload := [] }]] }) =
      .ok
        { firstSeq := 18446744073709551615
          batches := [[{ seq := 18446744073709551615, timestamp := 0, payload := [] }]] } := by
  rfl

end EventLogSpec
