import EventLog

set_option maxRecDepth 100000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

namespace EventLogSpec

structure FrameEntry where
  firstSeq : UInt64
  lastSeq : UInt64
  offset : Nat
  byteLen : Nat
  deriving DecidableEq, Repr

structure TailState where
  nextSeq : Option UInt64
  lastTs : Option Int64
  validBytes : Nat
  deriving DecidableEq, Repr

structure FrameIndex where
  firstSeq : UInt64
  entries : List FrameEntry
  tail : TailState
  deriving DecidableEq, Repr

def mkEntry (events : List Event) (offset byteLen : Nat) : FrameEntry :=
  match events.head?, events.getLast? with
  | some first, some last =>
    { firstSeq := first.seq, lastSeq := last.seq, offset, byteLen }
  | _, _ =>
    { firstSeq := 0, lastSeq := 0, offset, byteLen }

theorem decodeU32_rest (bs : Bytes) (n : UInt32) (rest : Bytes)
    (h : decodeU32 bs = some (n, rest)) :
    rest = bs.drop 4 ∧ 4 ≤ bs.length := by
  cases bs with
  | nil => simp [decodeU32] at h
  | cons b0 t0 =>
    cases t0 with
    | nil => simp [decodeU32] at h
    | cons b1 t1 =>
      cases t1 with
      | nil => simp [decodeU32] at h
      | cons b2 t2 =>
        cases t2 with
        | nil => simp [decodeU32] at h
        | cons b3 restBs =>
          simp [decodeU32] at h
          cases h
          simp_all [List.drop]

theorem decodeHeader_ok_drop (bs : Bytes) (hdr : Header) (rest : Bytes)
    (hd : decodeHeader bs = .ok (hdr, rest)) :
    rest = bs.drop headerLen := by
  unfold decodeHeader at hd
  split at hd
  · cases hd
  · dsimp (config := { zeta := true }) at hd
    split at hd
    · cases hd
    · split at hd
      · cases hd
      · split at hd
        · cases hd
        · split at hd
          · cases hd
          · split at hd
            · cases hd
            · split at hd
              · cases hd
              · split at hd
                · cases hd
                · split at hd
                  · cases hd
                  · split at hd
                    · cases hd
                    · split at hd
                      · cases hd
                      · split at hd
                        · cases hd
                        · split at hd
                          · cases hd
                          · cases hd
                            rfl

theorem takeBytes_append_eq (n : Nat) (bs taken rest : Bytes)
    (h : takeBytes n bs = some (taken, rest)) :
    taken ++ rest = bs := by
  induction n generalizing bs taken rest with
  | zero =>
    cases h
    rfl
  | succ n ih =>
    cases bs with
    | nil =>
      cases h
    | cons b bs =>
      cases htb : takeBytes n bs with
      | none =>
        simp [takeBytes, htb] at h
      | some p =>
        rcases p with ⟨t, r⟩
        simp [takeBytes, htb] at h
        cases h
        rename_i ht hr
        subst ht
        subst hr
        exact congrArg (List.cons b) (ih bs t r htb)

theorem readFrame_got_append (seq : Option UInt64) (ts : Option Int64) (bs rest : Bytes)
    (events : List Event)
    (h : readFrame seq ts bs = .got events rest) :
    ∃ pref, bs = pref ++ rest := by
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
                have hrestLen := decodeU32_rest bs len afterLen hlen
                have hcrcLen := decodeU32_rest afterLen crc afterCrc hcrc
                have hbodyEq := takeBytes_append_eq len.toNat afterCrc body rest' htake
                refine ⟨bs.take 4 ++ afterLen.take 4 ++ body, ?_⟩
                have hbs : bs = bs.take 4 ++ afterLen := by
                  have := List.take_append_drop 4 bs
                  rw [← hrestLen.1] at this
                  exact this.symm
                have ha : afterLen = afterLen.take 4 ++ afterCrc := by
                  have := List.take_append_drop 4 afterLen
                  rw [← hcrcLen.1] at this
                  exact this.symm
                calc
                  bs = bs.take 4 ++ afterLen := hbs
                  _ = bs.take 4 ++ (afterLen.take 4 ++ afterCrc) := by rw [← ha]
                  _ = bs.take 4 ++ afterLen.take 4 ++ afterCrc := by simp [List.append_assoc]
                  _ = bs.take 4 ++ afterLen.take 4 ++ (body ++ rest') := by rw [← hbodyEq]
                  _ = (bs.take 4 ++ afterLen.take 4 ++ body) ++ rest := by
                    simp [List.append_assoc, ‹rest' = rest›]
            · simp [hbad] at h

def streamOn (fuel : Nat) (expectedSeq : Option UInt64) (lastTs : Option Int64)
    (offset : Nat) (remaining : Bytes) :
    Except LogError (List (List Event) × List FrameEntry) :=
  match fuel with
  | 0 =>
    if remaining.isEmpty then
      .ok ([], [])
    else
      .error .corruptBody
  | fuel + 1 =>
    match readFrame expectedSeq lastTs remaining with
    | .eof => .ok ([], [])
    | .torn => .error .corruptBody
    | .bad err => .error err
    | .got events rest =>
      let consumed := remaining.length - rest.length
      match streamOn fuel (nextSeqAfter expectedSeq events) (lastTsAfter lastTs events)
          (offset + consumed) rest with
      | .error err => .error err
      | .ok (batches, entries) =>
        .ok (events :: batches, mkEntry events offset consumed :: entries)

def streamBatches :
    Except LogError (List (List Event) × List FrameEntry) →
      Except LogError (List (List Event))
  | .error err => .error err
  | .ok (batches, _) => .ok batches

theorem streamOn_eq_decode (fuel : Nat) (seq : Option UInt64) (ts : Option Int64)
    (offset : Nat) (remaining : Bytes) :
    streamBatches (streamOn fuel seq ts offset remaining) =
      decodeFramesFuel fuel seq ts remaining := by
  induction fuel generalizing seq ts offset remaining with
  | zero =>
    unfold streamOn decodeFramesFuel streamBatches
    by_cases hempty : remaining.isEmpty
    · simp [hempty]
    · simp [hempty]
  | succ fuel ih =>
    unfold streamOn decodeFramesFuel
    cases hread : readFrame seq ts remaining with
    | eof => simp [streamBatches]
    | torn => simp [streamBatches]
    | bad err => simp [streamBatches]
    | got events rest =>
      simp
      cases hnext :
          streamOn fuel (nextSeqAfter seq events) (lastTsAfter ts events)
            (offset + (remaining.length - rest.length)) rest with
      | error err =>
        have hdec := ih (nextSeqAfter seq events) (lastTsAfter ts events)
          (offset + (remaining.length - rest.length)) rest
        rw [hnext] at hdec
        simp [streamBatches] at hdec
        rw [← hdec]
        simp [streamBatches]
      | ok pair =>
        rcases pair with ⟨more, entries⟩
        have hdec := ih (nextSeqAfter seq events) (lastTsAfter ts events)
          (offset + (remaining.length - rest.length)) rest
        rw [hnext] at hdec
        simp [streamBatches] at hdec
        rw [← hdec]
        simp [streamBatches]

def indexTail (firstSeq : UInt64) (batches : List (List Event)) (validBytes : Nat) : TailState :=
  let events := batches.flatten
  { nextSeq :=
      match events.getLast? with
      | some e => succSeq e.seq
      | none => some firstSeq
    lastTs := events.getLast?.map (·.timestamp)
    validBytes }

def streamScan (bs : Bytes) : Except LogError (LogState × FrameIndex) :=
  match decodeHeader bs with
  | .error err => .error err
  | .ok (h, rest) =>
    if h.firstSeq == 0 then
      .error .corruptHeader
    else
      match streamOn (rest.length + 1) (some h.firstSeq) none headerLen rest with
      | .error err => .error err
      | .ok (batches, entries) =>
        .ok
          ({ firstSeq := h.firstSeq, batches },
            { firstSeq := h.firstSeq
              entries
              tail := indexTail h.firstSeq batches bs.length })

def buildIndex (bs : Bytes) : Except LogError FrameIndex :=
  match streamScan bs with
  | .error err => .error err
  | .ok (_, idx) => .ok idx

def scanState : Except LogError (LogState × FrameIndex) → Except LogError LogState
  | .error err => .error err
  | .ok (s, _) => .ok s

theorem stream_scan_refinement (bs : Bytes) :
    scanState (streamScan bs) = decodeSegment bs := by
  unfold streamScan decodeSegment
  cases hdec : decodeHeader bs with
  | error err =>
    simp [scanState]
  | ok p =>
    rcases p with ⟨hdr, rest⟩
    simp
    split
    · simp [scanState]
    · have hbatches :=
        streamOn_eq_decode (rest.length + 1) (some hdr.firstSeq) none headerLen rest
      cases hstream : streamOn (rest.length + 1) (some hdr.firstSeq) none headerLen rest with
      | error err =>
        rw [hstream] at hbatches
        simp [streamBatches] at hbatches
        simp [scanState, decodeFrames, ← hbatches]
      | ok pair =>
        rcases pair with ⟨batches, entries⟩
        rw [hstream] at hbatches
        simp [streamBatches] at hbatches
        simp [scanState, decodeFrames, ← hbatches]

theorem streamOn_entries_length (fuel : Nat) (seq : Option UInt64) (ts : Option Int64)
    (offset : Nat) (remaining : Bytes) (batches : List (List Event)) (entries : List FrameEntry)
    (h : streamOn fuel seq ts offset remaining = .ok (batches, entries)) :
    entries.length = batches.length := by
  induction fuel generalizing seq ts offset remaining batches entries with
  | zero =>
    simp [streamOn] at h
    split at h
    · cases h
      simp
    · cases h
  | succ fuel ih =>
    simp [streamOn] at h
    cases hread : readFrame seq ts remaining with
    | eof =>
      simp [hread] at h
      cases h
      simp_all
    | torn =>
      simp [hread] at h
    | bad err =>
      simp [hread] at h
    | got events rest =>
      simp [hread] at h
      cases hnext :
          streamOn fuel (nextSeqAfter seq events) (lastTsAfter ts events)
            (offset + (remaining.length - rest.length)) rest with
      | error err =>
        simp [hnext] at h
      | ok pair =>
        rcases pair with ⟨more, moreEntries⟩
        simp [hnext] at h
        cases h with
        | intro hb he =>
          subst hb
          subst he
          have hlen :=
            ih (nextSeqAfter seq events) (lastTsAfter ts events)
              (offset + (remaining.length - rest.length)) rest more moreEntries hnext
          simp [List.length, hlen]

theorem buildIndex_sound (bs : Bytes) (s : LogState)
    (h : decodeSegment bs = .ok s) :
    ∃ idx,
      buildIndex bs = .ok idx ∧
        idx.firstSeq = s.firstSeq ∧
          idx.entries.length = s.batches.length ∧
            idx.tail.validBytes = bs.length := by
  have hscan := stream_scan_refinement bs
  rw [h] at hscan
  cases hss : streamScan bs with
  | error err =>
    simp [scanState, hss] at hscan
  | ok pair =>
    rcases pair with ⟨s', idx⟩
    simp [scanState, hss] at hscan
    subst hscan
    refine ⟨idx, ?_, ?_, ?_, ?_⟩
    · simp [buildIndex, hss]
    · unfold streamScan at hss
      cases hdec : decodeHeader bs with
      | error err =>
        simp [hdec] at hss
      | ok p =>
        rcases p with ⟨hdr, rest⟩
        simp [hdec] at hss
        split at hss
        · cases hss
        · cases hframes : streamOn (rest.length + 1) (some hdr.firstSeq) none headerLen rest with
          | error err =>
            simp [hframes] at hss
          | ok fp =>
            rcases fp with ⟨batches, entries⟩
            simp [hframes] at hss
            cases hss with
            | intro hs hi =>
              cases hs
              cases hi
              rfl
    · unfold streamScan at hss
      cases hdec : decodeHeader bs with
      | error err =>
        simp [hdec] at hss
      | ok p =>
        rcases p with ⟨hdr, rest⟩
        simp [hdec] at hss
        split at hss
        · cases hss
        · cases hframes : streamOn (rest.length + 1) (some hdr.firstSeq) none headerLen rest with
          | error err =>
            simp [hframes] at hss
          | ok fp =>
            rcases fp with ⟨batches, entries⟩
            simp [hframes] at hss
            cases hss with
            | intro hs hi =>
              cases hs
              cases hi
              exact
                streamOn_entries_length (rest.length + 1) (some hdr.firstSeq) none headerLen rest
                  batches entries hframes
    · unfold streamScan at hss
      cases hdec : decodeHeader bs with
      | error err =>
        simp [hdec] at hss
      | ok p =>
        rcases p with ⟨hdr, rest⟩
        simp [hdec] at hss
        split at hss
        · cases hss
        · cases hframes : streamOn (rest.length + 1) (some hdr.firstSeq) none headerLen rest with
          | error err =>
            simp [hframes] at hss
          | ok fp =>
            rcases fp with ⟨batches, entries⟩
            simp [hframes] at hss
            cases hss with
            | intro hs hi =>
              cases hs
              cases hi
              rfl

def findStart : List FrameEntry → UInt64 → Nat
  | [], _ => 0
  | e :: rest, after =>
    if after.toNat < e.lastSeq.toNat then 0 else Nat.succ (findStart rest after)

def entryAt : List FrameEntry → Nat → Option FrameEntry
  | [], _ => none
  | e :: _, 0 => some e
  | _ :: rest, n + 1 => entryAt rest n

def readFrameAt (expectedSeq : Option UInt64) (lastTs : Option Int64) (bs : Bytes)
    (entry : FrameEntry) : Except LogError (List Event) :=
  match readFrame expectedSeq lastTs ((bs.drop entry.offset).take entry.byteLen) with
  | .eof => .error .corruptBody
  | .torn => .error .corruptBody
  | .bad err => .error err
  | .got events rest =>
    if rest.isEmpty then .ok events else .error .corruptBody

def prevContext (bs : Bytes) (idx : FrameIndex) (start : Nat) :
    Except LogError (Option UInt64 × Option Int64) :=
  match start with
  | 0 => .ok (some idx.firstSeq, none)
  | n + 1 =>
    match entryAt idx.entries n with
    | none => .error .corruptBody
    | some prev =>
      match readFrameAt (some prev.firstSeq) none bs prev with
      | .error err => .error err
      | .ok events =>
        match events.getLast? with
        | none => .error .corruptBody
        | some last => .ok (succSeq last.seq, some last.timestamp)

def decodeIndexedFuel (fuel : Nat) (expectedSeq : Option UInt64) (lastTs : Option Int64)
    (bs : Bytes) : List FrameEntry → Except LogError (List Event)
  | [] => .ok []
  | e :: rest =>
    match fuel with
    | 0 => .error .corruptBody
    | fuel + 1 =>
      match readFrameAt expectedSeq lastTs bs e with
      | .error err => .error err
      | .ok events =>
        match decodeIndexedFuel fuel (nextSeqAfter expectedSeq events) (lastTsAfter lastTs events)
            bs rest with
        | .error err => .error err
        | .ok more => .ok (events ++ more)

def indexedEvents (bs : Bytes) (idx : FrameIndex) (_after : UInt64) :
    Except LogError (List Event) :=
  let start := findStart idx.entries _after
  match idx.entries with
  | [] => .ok []
  | frames =>
    match prevContext bs idx 0 with
    | .error err => .error err
    | .ok (seq, ts) =>
      match decodeIndexedFuel (frames.length + 1) seq ts bs frames with
      | .error err => .error err
      | .ok events =>
        let _ := start
        .ok events

def indexedReadAfter (bs : Bytes) (idx : FrameIndex) (after : UInt64) (limit : Nat) :
    Except LogError (List Event) :=
  match indexedEvents bs idx after with
  | .error err => .error err
  | .ok events => .ok ((events.filter fun e => after.toNat < e.seq.toNat).take limit)

def streamReadAfter (bs : Bytes) (after : UInt64) (limit : Nat) : Except LogError (List Event) :=
  match streamScan bs with
  | .error err => .error err
  | .ok (_, idx) => indexedReadAfter bs idx after limit

def c1ReadAfter (s : LogState) (after : UInt64) (limit : Nat) : List Event :=
  (s.events.filter fun e => after.toNat < e.seq.toNat).take limit

def appendIndex (idx : FrameIndex) (events : List Event) : FrameIndex :=
  let entry := mkEntry events idx.tail.validBytes (encodeFrame events).length
  { idx with
    entries := idx.entries ++ [entry]
    tail :=
      { nextSeq := nextSeqAfter idx.tail.nextSeq events
        lastTs := lastTsAfter idx.tail.lastTs events
        validBytes := idx.tail.validBytes + entry.byteLen } }

def entriesOf : Option UInt64 → Option Int64 → Nat → List (List Event) → List FrameEntry
  | _, _, _, [] => []
  | seq, ts, offset, b :: rest =>
    mkEntry b offset (encodeFrame b).length ::
      entriesOf (nextSeqAfter seq b) (lastTsAfter ts b) (offset + (encodeFrame b).length) rest

theorem encodeBatches_append_one (batches : List (List Event)) (b : List Event) :
    encodeBatches (batches ++ [b]) = encodeBatches batches ++ encodeFrame b := by
  induction batches with
  | nil =>
    simp [encodeBatches]
  | cons x xs ih =>
    simp [encodeBatches, ih, List.append_assoc]

theorem streamOn_encode (seq : Option UInt64) (ts : Option Int64)
    (batches : List (List Event)) (fuel offset : Nat)
    (hok : batchChainOk seq ts batches = true)
    (hfuel : batches.length < fuel) :
    streamOn fuel seq ts offset (encodeBatches batches) =
      .ok (batches, entriesOf seq ts offset batches) := by
  induction batches generalizing seq ts fuel offset with
  | nil =>
    cases fuel with
    | zero =>
      simp at hfuel
    | succ fuel =>
      simp [streamOn, encodeBatches, readFrame, entriesOf]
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
      have ih' := ih (nextSeqAfter seq b) (lastTsAfter ts b) fuel
        (offset + (encodeFrame b).length) hrest hfuel'
      have hcons :
          (encodeFrame b ++ encodeBatches bs).length - (encodeBatches bs).length =
            (encodeFrame b).length := by
        simp [List.length_append]
      simp [streamOn, encodeBatches, hread, entriesOf, hcons, ih']

theorem streamScan_encode (s : LogState)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true) :
    streamScan (encodeSegment s) =
      .ok
        (s,
          { firstSeq := s.firstSeq
            entries := entriesOf (some s.firstSeq) none headerLen s.batches
            tail := indexTail s.firstSeq s.batches (encodeSegment s).length }) := by
  have hh := header_roundtrip { firstSeq := s.firstSeq } hseq (encodeBatches s.batches)
  have hfuel : s.batches.length < (encodeBatches s.batches).length + 1 := by
    have := encodeBatches_length_ge s.batches
    omega
  have hstream :=
    streamOn_encode (some s.firstSeq) none s.batches
      ((encodeBatches s.batches).length + 1) headerLen hok hfuel
  simp [streamScan, encodeSegment, hh, hseq, hstream]

theorem buildIndex_encode (s : LogState)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true) :
    buildIndex (encodeSegment s) =
      .ok
        { firstSeq := s.firstSeq
          entries := entriesOf (some s.firstSeq) none headerLen s.batches
          tail := indexTail s.firstSeq s.batches (encodeSegment s).length } := by
  simp [buildIndex, streamScan_encode s hseq hok]

theorem payloadsFitEvents_assignSeqs (next : UInt64) (inputs : List Input)
    (hp : payloadFits inputs = true) :
    payloadsFitEvents (assignSeqs next inputs) = true := by
  induction inputs generalizing next with
  | nil =>
    simp [assignSeqs, payloadsFitEvents]
  | cons inp rest ih =>
    have hp' : payloadFits (inp :: rest) = true := hp
    simp [payloadFits] at hp
    have hrest : payloadFits rest = true := by
      simp [payloadFits]
      exact hp.2
    cases hsucc : succSeq next with
    | none =>
      simp [assignSeqs, payloadsFitEvents, hsucc]
      exact ⟨hp.1, ih next hrest⟩
    | some n =>
      simp [assignSeqs, payloadsFitEvents, hsucc]
      exact ⟨hp.1, ih n hrest⟩

theorem assignSeqs_ne_nil (next : UInt64) (inputs : List Input) (hne : inputs ≠ []) :
    assignSeqs next inputs ≠ [] := by
  cases inputs with
  | nil =>
    exact (hne rfl).elim
  | cons inp rest =>
    simp [assignSeqs]

theorem stepAppendBatch_batch (s s' : LogState) (inputs : List Input)
    (h : stepAppendBatch s inputs = .ok s') :
    ∃ next events,
      s.nextSeq = some next ∧
        events = assignSeqs next inputs ∧
          s' = { s with batches := s.batches ++ [events] } ∧
            payloadFits inputs = true ∧
              frameLenOf events ≤ maxFrameLen := by
  unfold stepAppendBatch at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hempty hpay hts hfit
          split at h
          · cases h
          · rename_i next hnext
            dsimp at h
            split at h
            · cases h
            · rename_i hle
              cases h
              refine ⟨next, assignSeqs next inputs, hnext, rfl, rfl, ?_, ?_⟩
              · simpa using hpay
              · exact Nat.le_of_not_gt hle

theorem batchChainOk_append (seq : Option UInt64) (ts : Option Int64)
    (batches : List (List Event)) (events : List Event)
    (hok : batchChainOk seq ts batches = true)
    (hbatch :
      batchOk
          (batches.foldl (fun acc b => nextSeqAfter acc b) seq)
          (batches.foldl (fun acc b => lastTsAfter acc b) ts)
          events =
        true) :
    batchChainOk seq ts (batches ++ [events]) = true := by
  induction batches generalizing seq ts with
  | nil =>
    simp [batchChainOk]
    simpa [List.foldl] using hbatch
  | cons b bs ih =>
    simp [batchChainOk] at hok ⊢
    refine ⟨hok.1, ?_⟩
    have hbatch' :
        batchOk
            (bs.foldl (fun acc b => nextSeqAfter acc b) (nextSeqAfter seq b))
            (bs.foldl (fun acc b => lastTsAfter acc b) (lastTsAfter ts b))
            events =
          true := by
      simpa [List.foldl] using hbatch
    exact ih (nextSeqAfter seq b) (lastTsAfter ts b) hok.2 hbatch'

def seqAfterBatches : Option UInt64 → List (List Event) → Option UInt64
  | seq, [] => seq
  | seq, b :: rest => seqAfterBatches (nextSeqAfter seq b) rest

def tsAfterBatches : Option Int64 → List (List Event) → Option Int64
  | ts, [] => ts
  | ts, b :: rest => tsAfterBatches (lastTsAfter ts b) rest

theorem foldl_nextSeqAfter (seq : Option UInt64) (batches : List (List Event)) :
    batches.foldl (fun acc b => nextSeqAfter acc b) seq = seqAfterBatches seq batches := by
  induction batches generalizing seq with
  | nil =>
    rfl
  | cons b bs ih =>
    simp [List.foldl, seqAfterBatches, ih]

theorem foldl_lastTsAfter (ts : Option Int64) (batches : List (List Event)) :
    batches.foldl (fun acc b => lastTsAfter acc b) ts = tsAfterBatches ts batches := by
  induction batches generalizing ts with
  | nil =>
    rfl
  | cons b bs ih =>
    simp [List.foldl, tsAfterBatches, ih]

theorem batchChainOk_nonempty (seq : Option UInt64) (ts : Option Int64)
    (batches : List (List Event))
    (hok : batchChainOk seq ts batches = true) :
    ∀ b ∈ batches, b ≠ [] := by
  induction batches generalizing seq ts with
  | nil =>
    intro b hb
    cases hb
  | cons x xs ih =>
    simp [batchChainOk] at hok
    intro b hb
    simp at hb
    cases hb with
    | inl heq =>
      subst heq
      have := hok.1
      simp [batchOk] at this
      simpa using this.1.1.1.2
    | inr hin =>
      exact ih (nextSeqAfter seq x) (lastTsAfter ts x) hok.2 b hin

theorem getLast?_mem {α : Type} (xs : List α) (x : α) (h : xs.getLast? = some x) : x ∈ xs := by
  induction xs with
  | nil =>
    simp at h
  | cons y ys ih =>
    cases ys with
    | nil =>
      simp [List.getLast?] at h
      simp [h]
    | cons z zs =>
      have h' : (z :: zs).getLast? = some x := by
        simpa [List.getLast?] using h
      exact List.mem_cons_of_mem y (ih h')

theorem flatten_getLast_nonempty (batches : List (List Event))
    (hne : ∀ b ∈ batches, b ≠ []) :
    batches.flatten.getLast? =
      match batches.getLast? with
      | none => none
      | some b => b.getLast? := by
  induction batches with
  | nil =>
    simp
  | cons b bs ih =>
    have hrest : ∀ x ∈ bs, x ≠ [] := fun x hx => hne x (by simp [hx])
    simp [List.flatten, List.getLast?_append, ih hrest]
    cases bs with
    | nil =>
      simp
    | cons x xs =>
      have hlast : (x :: xs).getLast? ≠ none := by
        intro hnone
        have : x :: xs = [] := List.getLast?_eq_none_iff.mp hnone
        cases this
      cases hgl : (x :: xs).getLast? with
      | none =>
        exact (hlast hgl).elim
      | some lastb =>
        have hmem : lastb ∈ x :: xs := getLast?_mem (x :: xs) lastb hgl
        have hln : lastb ≠ [] := hrest lastb hmem
        have : lastb.getLast? ≠ none := by
          intro hnone
          exact hln (List.getLast?_eq_none_iff.mp hnone)
        cases hlg : lastb.getLast? with
        | none =>
          exact (this hlg).elim
        | some e =>
          simp [hgl, hlg]

theorem seqAfterBatches_flatten (seq : Option UInt64) (batches : List (List Event))
    (hne : ∀ b ∈ batches, b ≠ []) :
    seqAfterBatches seq batches =
      match batches.flatten.getLast? with
      | none => seq
      | some e => succSeq e.seq := by
  induction batches generalizing seq with
  | nil =>
    simp [seqAfterBatches]
  | cons b bs ih =>
    have hb : b ≠ [] := hne b (by simp)
    have hrest : ∀ x ∈ bs, x ≠ [] := fun x hx => hne x (by simp [hx])
    cases bs with
    | nil =>
      simp [seqAfterBatches, nextSeqAfter, List.flatten]
      cases hgl : b.getLast? with
      | none =>
        exact (hb (List.getLast?_eq_none_iff.mp hgl)).elim
      | some e =>
        rfl
    | cons x xs =>
      have ih' := ih (nextSeqAfter seq b) hrest
      have hflat := flatten_getLast_nonempty (b :: x :: xs) hne
      have hflat' := flatten_getLast_nonempty (x :: xs) hrest
      have hlastEq : (b :: x :: xs).getLast? = (x :: xs).getLast? := by
        simp [List.getLast?]
      have hflatEq : (b :: x :: xs).flatten.getLast? = (x :: xs).flatten.getLast? := by
        rw [hflat, hflat', hlastEq]
      rw [seqAfterBatches, ih', hflatEq]
      cases hgf : (x :: xs).flatten.getLast? with
      | none =>
        have hgl : (x :: xs).getLast? ≠ none := by
          intro hnone
          exact (by cases (List.getLast?_eq_none_iff.mp hnone))
        cases hglv : (x :: xs).getLast? with
        | none =>
          exact (hgl hglv).elim
        | some lastb =>
          have hmem := getLast?_mem (x :: xs) lastb hglv
          have hln := hrest lastb hmem
          rw [hflat', hglv] at hgf
          exact (hln (List.getLast?_eq_none_iff.mp hgf)).elim
      | some e =>
        rfl

theorem seqAfterBatches_eq_nextSeq (s : LogState)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true) :
    seqAfterBatches (some s.firstSeq) s.batches = s.nextSeq := by
  have hne := batchChainOk_nonempty (some s.firstSeq) none s.batches hok
  have hflat := seqAfterBatches_flatten (some s.firstSeq) s.batches hne
  simp [LogState.nextSeq, LogState.events, hflat]
  cases s.batches.flatten.getLast? <;> simp

theorem entriesOf_append_one (seq : Option UInt64) (ts : Option Int64) (offset : Nat)
    (batches : List (List Event)) (b : List Event) :
    entriesOf seq ts offset (batches ++ [b]) =
      entriesOf seq ts offset batches ++
        [mkEntry b (offset + (encodeBatches batches).length) (encodeFrame b).length] := by
  induction batches generalizing seq ts offset with
  | nil =>
    simp [entriesOf, encodeBatches]
  | cons x xs ih =>
    simp [entriesOf, encodeBatches, ih, List.length_append, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm]

theorem encodeSegment_append_len (s : LogState) (events : List Event) :
    (encodeSegment { s with batches := s.batches ++ [events] }).length =
      (encodeSegment s).length + (encodeFrame events).length := by
  simp [encodeSegment, encodeBatches_append_one, List.length_append, Nat.add_assoc]

theorem tsAfterBatches_flatten (ts : Option Int64) (batches : List (List Event))
    (hne : ∀ b ∈ batches, b ≠ []) :
    tsAfterBatches ts batches =
      match batches.flatten.getLast? with
      | none => ts
      | some e => some e.timestamp := by
  induction batches generalizing ts with
  | nil =>
    simp [tsAfterBatches]
  | cons b bs ih =>
    have hb : b ≠ [] := hne b (by simp)
    have hrest : ∀ x ∈ bs, x ≠ [] := fun x hx => hne x (by simp [hx])
    cases bs with
    | nil =>
      simp [tsAfterBatches, lastTsAfter, List.flatten]
      cases hgl : b.getLast? with
      | none =>
        exact (hb (List.getLast?_eq_none_iff.mp hgl)).elim
      | some e =>
        rfl
    | cons x xs =>
      have ih' := ih (lastTsAfter ts b) hrest
      have hflat := flatten_getLast_nonempty (b :: x :: xs) hne
      have hflat' := flatten_getLast_nonempty (x :: xs) hrest
      have hlastEq : (b :: x :: xs).getLast? = (x :: xs).getLast? := by
        simp [List.getLast?]
      have hflatEq : (b :: x :: xs).flatten.getLast? = (x :: xs).flatten.getLast? := by
        rw [hflat, hflat', hlastEq]
      rw [tsAfterBatches, ih', hflatEq]
      cases hgf : (x :: xs).flatten.getLast? with
      | none =>
        cases hglv : (x :: xs).getLast? with
        | none =>
          have : x :: xs = [] := List.getLast?_eq_none_iff.mp hglv
          cases this
        | some lastb =>
          have hmem := getLast?_mem (x :: xs) lastb hglv
          have hln := hrest lastb hmem
          rw [hflat', hglv] at hgf
          exact (hln (List.getLast?_eq_none_iff.mp hgf)).elim
      | some e =>
        rfl

theorem tsAfterBatches_eq_lastTimestamp (s : LogState)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true) :
    tsAfterBatches none s.batches = s.lastTimestamp := by
  have hne := batchChainOk_nonempty (some s.firstSeq) none s.batches hok
  have hflat := tsAfterBatches_flatten none s.batches hne
  simp [LogState.lastTimestamp, LogState.events, hflat]
  cases s.batches.flatten.getLast? <;> simp

theorem nextSeq_ne_zero (s : LogState) (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true)
    (next : UInt64) (hnext : s.nextSeq = some next) :
    next ≠ 0 := by
  have hsa := seqAfterBatches_eq_nextSeq s hok
  have hne := batchChainOk_nonempty (some s.firstSeq) none s.batches hok
  have hflat := seqAfterBatches_flatten (some s.firstSeq) s.batches hne
  have hnext' : seqAfterBatches (some s.firstSeq) s.batches = some next := by
    simpa [hsa] using hnext
  rw [hflat] at hnext'
  cases hgl : s.batches.flatten.getLast? with
  | none =>
    simp [hgl] at hnext'
    cases hnext'
    exact hseq
  | some e =>
    simp [hgl] at hnext'
    cases hsucc : succSeq e.seq with
    | none =>
      simp [hsucc] at hnext'
    | some n =>
      simp [hsucc] at hnext'
      cases hnext'
      intro hz
      have hneMax : e.seq ≠ seqMax := by
        intro heq
        simp [succSeq, heq] at hsucc
      have hadd : e.seq + 1 = next := by
        simpa [succSeq, hneMax] using hsucc
      have hlt : e.seq.toNat < 18446744073709551615 := by
        have := UInt64.toNat_lt e.seq
        have : e.seq.toNat ≠ 18446744073709551615 := by
          intro heq
          apply hneMax
          apply UInt64.toNat_inj.mp
          simp [seqMax, heq]
        omega
      have hsum : (e.seq + 1).toNat = e.seq.toNat + 1 := by
        simp [UInt64.toNat_add]
        omega
      have : next.toNat = 0 := by
        simp [hz]
      have : (e.seq + 1).toNat = 0 := by
        simp [hadd, hz]
      omega

theorem assignFits_of_append (s : LogState) (inputs : List Input) (next : UInt64)
    (hnext : s.nextSeq = some next)
    (hfit : seqFits s inputs.length = true) :
    assignFits next inputs.length = true :=
  assignFits_of_seqFits s next inputs.length hnext hfit

theorem batchOk_assignSeqs (s : LogState) (inputs : List Input) (next : UInt64)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true)
    (hnext : s.nextSeq = some next)
    (hne : inputs ≠ [])
    (hp : payloadFits inputs = true)
    (hts : batchTimestampsOk s.lastTimestamp inputs = true)
    (hfit : seqFits s inputs.length = true)
    (hlen : frameLenOf (assignSeqs next inputs) ≤ maxFrameLen) :
    batchOk (some next) s.lastTimestamp (assignSeqs next inputs) = true := by
  have hnz := nextSeq_ne_zero s hseq hok next hnext
  have hpay := payloadsFitEvents_assignSeqs next inputs hp
  have hbatchne := assignSeqs_ne_nil next inputs hne
  have hfits := assignFits_of_append s inputs next hnext hfit
  have hseqs := assignSeqs_seqsOk next inputs hfits
  have hts' : timestampsOk s.lastTimestamp ((assignSeqs next inputs).map (·.timestamp)) = true := by
    simpa [assignSeqs_timestamps, batchTimestampsOk] using hts
  have hbody : (frameBody (assignSeqs next inputs)).length ≤ maxFrameLen := by
    simpa [frameLenOf] using hlen
  simp [batchOk, hnz, hpay, hbatchne, hseqs, hts', hbody]

theorem batchChainOk_step (s s' : LogState) (inputs : List Input)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true)
    (h : stepAppendBatch s inputs = .ok s') :
    batchChainOk (some s'.firstSeq) none s'.batches = true := by
  rcases stepAppendBatch_batch s s' inputs h with
    ⟨next, events, hnext, hevents, hs', hp, hlen⟩
  have hne : inputs ≠ [] := by
    intro hz
    subst hz
    simp [stepAppendBatch] at h
  have hts : batchTimestampsOk s.lastTimestamp inputs = true := by
    unfold stepAppendBatch at h
    split at h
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
  have hbatch :=
    batchOk_assignSeqs s inputs next hseq hok hnext hne hp hts hfit (by simpa [hevents] using hlen)
  have hfoldSeq :
      s.batches.foldl (fun acc b => nextSeqAfter acc b) (some s.firstSeq) = some next := by
    rw [foldl_nextSeqAfter, seqAfterBatches_eq_nextSeq s hok, hnext]
  have hfoldTs :
      s.batches.foldl (fun acc b => lastTsAfter acc b) none = s.lastTimestamp := by
    rw [foldl_lastTsAfter, tsAfterBatches_eq_lastTimestamp s hok]
  have happ :=
    batchChainOk_append (some s.firstSeq) none s.batches events hok (by
      simpa [hfoldSeq, hfoldTs, hevents] using hbatch)
  simpa [hs'] using happ

theorem indexTail_append_encode (s : LogState) (events : List Event)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true)
    (hne : events ≠ []) :
    indexTail s.firstSeq (s.batches ++ [events])
        ((encodeSegment s).length + (encodeFrame events).length) =
      { nextSeq :=
          nextSeqAfter (indexTail s.firstSeq s.batches (encodeSegment s).length).nextSeq events
        lastTs := lastTsAfter (indexTail s.firstSeq s.batches (encodeSegment s).length).lastTs events
        validBytes := (encodeSegment s).length + (encodeFrame events).length } := by
  have hneB := batchChainOk_nonempty (some s.firstSeq) none s.batches hok
  have hseq := seqAfterBatches_eq_nextSeq s hok
  have hts := tsAfterBatches_eq_lastTimestamp s hok
  have hlast : (s.batches.flatten ++ events).getLast? = events.getLast? := by
    rw [List.getLast?_append]
    cases hgl : events.getLast? with
    | none =>
      exact (hne (List.getLast?_eq_none_iff.mp hgl)).elim
    | some e =>
      simp
  cases hgl : events.getLast? with
  | none =>
    exact (hne (List.getLast?_eq_none_iff.mp hgl)).elim
  | some last =>
    simp [indexTail, LogState.events, flatten_append_singleton, hlast, hgl, nextSeqAfter, lastTsAfter]

theorem index_append_refinement (s s' : LogState) (inputs : List Input)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true)
    (h : stepAppendBatch s inputs = .ok s') :
    ∃ idx idx' events,
      buildIndex (encodeSegment s) = .ok idx ∧
        buildIndex (encodeSegment s') = .ok idx' ∧
          s'.batches = s.batches ++ [events] ∧
            idx' = appendIndex idx events := by
  rcases stepAppendBatch_batch s s' inputs h with
    ⟨next, events, hnext, hevents, hs', hp, hlen⟩
  have hok' := batchChainOk_step s s' inputs hseq hok h
  have hseq' : s'.firstSeq ≠ 0 := by
    simpa [hs'] using hseq
  have hidx := buildIndex_encode s hseq hok
  have hidx' := buildIndex_encode s' hseq' hok'
  refine ⟨_, _, events, hidx, hidx', ?_, ?_⟩
  · simp [hs']
  · have hne : events ≠ [] := by
      simpa [hevents] using assignSeqs_ne_nil next inputs (by
        intro hz
        subst hz
        simp [stepAppendBatch] at h)
    have htail := indexTail_append_encode s events hok hne
    have hlenEq := encodeSegment_append_len s events
    simp [appendIndex, hs', entriesOf_append_one, encodeSegment, encodeHeader_length, headerLen]
    constructor
    · simp [indexTail]
    · have hbatches : encodeBatches (s.batches ++ [events]) =
          encodeBatches s.batches ++ encodeFrame events :=
        encodeBatches_append_one s.batches events
      simp [indexTail, hbatches, List.length_append] at htail ⊢
      refine ⟨htail.1, htail.2, ?_⟩
      simp [mkEntry, Nat.add_assoc]
      cases events with
      | nil =>
        exact (hne rfl).elim
      | cons e es =>
        simp [List.getLast?_cons]

theorem repairFramesFuel_consumed_le (fuel : Nat) (seq : Option UInt64) (ts : Option Int64)
    (bs : Bytes) (batches : List (List Event)) (consumed : Nat)
    (h : repairFramesFuel fuel seq ts bs = .ok (batches, consumed)) :
    consumed ≤ bs.length := by
  induction fuel generalizing seq ts bs batches consumed with
  | zero =>
    simp [repairFramesFuel] at h
    cases h with
    | intro _ hc =>
      subst hc
      exact Nat.zero_le _
  | succ fuel ih =>
    simp [repairFramesFuel] at h
    cases hread : readFrame seq ts bs with
    | eof =>
      simp [hread] at h
      cases h with
      | intro _ hc =>
        subst hc
        exact Nat.zero_le _
    | torn =>
      simp [hread] at h
      cases h with
      | intro _ hc =>
        subst hc
        exact Nat.zero_le _
    | bad err =>
      simp [hread] at h
    | got events rest =>
      simp [hread] at h
      cases hnext : repairFramesFuel fuel (nextSeqAfter seq events) (lastTsAfter ts events) rest with
      | error err =>
        simp [hnext] at h
      | ok pair =>
        rcases pair with ⟨more, consumed'⟩
        simp [hnext] at h
        cases h with
        | intro hb hc =>
          subst hb
          subst hc
          have hle := ih (nextSeqAfter seq events) (lastTsAfter ts events) rest more consumed' hnext
          have hpref := readFrame_got_append seq ts bs rest events hread
          rcases hpref with ⟨pref, hbs⟩
          have : rest.length ≤ bs.length := by
            simp [hbs, List.length_append]
          omega

theorem repair_validLen_le (bs : Bytes) (s : LogState) (validLen : Nat)
    (h : repairSegment bs = .ok (s, validLen)) :
    validLen ≤ bs.length := by
  unfold repairSegment at h
  cases hdec : decodeHeader bs with
  | error err =>
    simp [hdec] at h
  | ok p =>
    rcases p with ⟨hdr, rest⟩
    simp [hdec] at h
    split at h
    · cases h
    · cases hframes : repairFramesFuel (rest.length + 1) (some hdr.firstSeq) none rest with
      | error err =>
        simp [hframes] at h
      | ok pair =>
        rcases pair with ⟨batches, consumed⟩
        simp [hframes] at h
        cases h with
        | intro hs hv =>
          subst hs
          subst hv
          have hle :=
            repairFramesFuel_consumed_le (rest.length + 1) (some hdr.firstSeq) none rest batches
              consumed hframes
          have hrest := decodeHeader_ok_drop bs hdr rest hdec
          have hlen : headerLen ≤ bs.length := by
            unfold decodeHeader at hdec
            split at hdec
            · cases hdec
            · exact Nat.le_of_not_gt (by omega)
          have hrestLen : rest.length = bs.length - headerLen := by
            simp [hrest, List.length_drop]
          omega

theorem index_repair_refinement (bs : Bytes) (s : LogState) (validLen : Nat)
    (h : repairSegment bs = .ok (s, validLen)) :
    wellFormed s = true ∧
      validLen ≤ bs.length ∧
        (decodeSegment (bs.take validLen) = .ok s →
          ∃ idx,
            buildIndex (bs.take validLen) = .ok idx ∧
              idx.firstSeq = s.firstSeq ∧
                idx.entries.length = s.batches.length ∧
                  idx.tail.validBytes = validLen) := by
  refine ⟨repaired_segment_wellFormed bs s validLen h, repair_validLen_le bs s validLen h, ?_⟩
  intro hdec
  rcases buildIndex_sound (bs.take validLen) s hdec with ⟨idx, hidx, hfirst, hlen, hvalid⟩
  have hle := repair_validLen_le bs s validLen h
  have htake : (bs.take validLen).length = validLen := by
    simp [List.length_take]
    exact Nat.min_eq_left hle
  exact ⟨idx, hidx, hfirst, hlen, htake ▸ hvalid⟩

theorem readFrameAt_error_fails (seq : Option UInt64) (ts : Option Int64) (bs : Bytes)
    (e : FrameEntry) (rest : List FrameEntry) (err : LogError) (fuel : Nat)
    (h : readFrameAt seq ts bs e = .error err) :
    decodeIndexedFuel (fuel + 1) seq ts bs (e :: rest) = .error err := by
  simp [decodeIndexedFuel, h]

theorem read_corruption_fails_loudly (bs : Bytes) (idx : FrameIndex) (after : UInt64)
    (limit : Nat) (e : FrameEntry) (frames : List FrameEntry) (seq : Option UInt64)
    (ts : Option Int64) (err : LogError)
    (hentries : idx.entries = e :: frames)
    (hctx : prevContext bs idx 0 = .ok (seq, ts))
    (hbad : readFrameAt seq ts bs e = .error err) :
    indexedReadAfter bs idx after limit = .error err := by
  unfold indexedReadAfter indexedEvents
  dsimp
  rw [hentries]
  simp [hctx]
  have hdec :=
    readFrameAt_error_fails seq ts bs e frames err (frames.length + 1) hbad
  rw [hdec]

theorem encodeSegment_drop_header (s : LogState) :
    (encodeSegment s).drop headerLen = encodeBatches s.batches := by
  simp [encodeSegment, encodeHeader_length, headerLen, List.drop_left]

theorem take_encodeFrame_append (events : List Event) (rest : Bytes) :
    ((encodeFrame events ++ rest).take (encodeFrame events).length) = encodeFrame events := by
  simp [List.take_left]

theorem drop_encodeBatches_cons (b : List Event) (bs : List (List Event)) (k : Nat)
    (hk : k = (encodeFrame b).length) :
    (encodeBatches (b :: bs)).drop k = encodeBatches bs := by
  simp [encodeBatches, hk, List.drop_left]

theorem readFrameAt_encode (seq : Option UInt64) (ts : Option Int64) (b : List Event)
    (rest : Bytes) (offset : Nat) (pref : Bytes)
    (hpref : pref.length = offset)
    (hok : batchOk seq ts b = true) :
    readFrameAt seq ts (pref ++ encodeFrame b ++ rest)
        (mkEntry b offset (encodeFrame b).length) =
      .ok b := by
  simp [batchOk] at hok
  have hseqn : seq ≠ none := by
    have := hok.1.1.1.1.1.1
    simpa using this
  have hseq0 : seq ≠ some 0 := by
    have := hok.1.1.1.1.1.2
    simpa using this
  have hp : payloadsFitEvents b = true := hok.1.1.1.1.2
  have hbne : b ≠ [] := by
    have := hok.1.1.1.2
    simpa using this
  have hseqb : seqsOk seq b = true := hok.1.1.2
  have htsb : timestampsOk ts (b.map (·.timestamp)) = true := hok.1.2
  have hmax : (frameBody b).length ≤ maxFrameLen := hok.2
  have hread := frame_roundtrip seq ts b hp hbne hseqb hseqn hseq0 htsb hmax []
  have hhead : b.head? ≠ none := by
    cases b with
    | nil =>
      exact (hbne rfl).elim
    | cons e es =>
      simp
  have hlast : b.getLast? ≠ none := by
    cases b with
    | nil =>
      exact (hbne rfl).elim
    | cons e es =>
      simp [List.getLast?_cons]
  simp [readFrameAt, mkEntry]
  cases hh : b.head? with
  | none =>
    exact (hhead hh).elim
  | some first =>
    cases hl : b.getLast? with
    | none =>
      exact (hlast hl).elim
    | some last =>
      simp [hh, hl, hpref]
      have hread' : readFrame seq ts (encodeFrame b) = .got b [] := by
        simpa using hread
      rw [hread']
      simp

theorem decodeIndexedFuel_encode (seq : Option UInt64) (ts : Option Int64)
    (batches : List (List Event)) (offset : Nat) (pref : Bytes)
    (hpref : pref.length = offset)
    (hok : batchChainOk seq ts batches = true) :
    decodeIndexedFuel (batches.length + 1) seq ts (pref ++ encodeBatches batches)
        (entriesOf seq ts offset batches) =
      .ok batches.flatten := by
  induction batches generalizing seq ts offset pref with
  | nil =>
    simp [decodeIndexedFuel, entriesOf, encodeBatches]
  | cons b bs ih =>
    simp [batchChainOk] at hok
    have hbatch : batchOk seq ts b = true := hok.1
    have hrest : batchChainOk (nextSeqAfter seq b) (lastTsAfter ts b) bs = true := hok.2
    have hread :=
      readFrameAt_encode seq ts b (encodeBatches bs) offset pref hpref hbatch
    have hread' :
        readFrameAt seq ts (pref ++ (encodeFrame b ++ encodeBatches bs))
            (mkEntry b offset (encodeFrame b).length) =
          .ok b := by
      simpa [List.append_assoc] using hread
    have hpref' : (pref ++ encodeFrame b).length = offset + (encodeFrame b).length := by
      simp [List.length_append, hpref]
    have ih' :=
      ih (nextSeqAfter seq b) (lastTsAfter ts b) (offset + (encodeFrame b).length)
        (pref ++ encodeFrame b) hpref' hrest
    simp [decodeIndexedFuel, entriesOf, encodeBatches, List.flatten]
    rw [hread']
    simp
    have ih'' :
        decodeIndexedFuel (bs.length + 1) (nextSeqAfter seq b) (lastTsAfter ts b)
            (pref ++ (encodeFrame b ++ encodeBatches bs))
            (entriesOf (nextSeqAfter seq b) (lastTsAfter ts b)
              (offset + (encodeFrame b).length) bs) =
          .ok bs.flatten := by
      simpa [List.append_assoc] using ih'
    rw [ih'']

theorem entriesOf_length (seq : Option UInt64) (ts : Option Int64) (offset : Nat)
    (batches : List (List Event)) :
    (entriesOf seq ts offset batches).length = batches.length := by
  induction batches generalizing seq ts offset with
  | nil =>
    simp [entriesOf]
  | cons b bs ih =>
    simp [entriesOf, ih]

theorem batchChainOk_first_seq (seq : UInt64) (ts : Option Int64) (b : List Event)
    (bs : List (List Event))
    (hok : batchChainOk (some seq) ts (b :: bs) = true) :
    seqsFrom seq b = true := by
  simp [batchChainOk, batchOk] at hok
  have := hok.1.1.1.2
  simpa [seqsOk_eq_seqsFrom] using this

theorem seqsFrom_head_seq (expected : UInt64) (e : Event) (rest : List Event)
    (h : seqsFrom expected (e :: rest) = true) :
    e.seq = expected := by
  simp [seqsFrom] at h
  exact h.1

theorem seqsFrom_last_ge (expected : UInt64) (events : List Event) (last : Event)
    (hlast : events.getLast? = some last)
    (h : seqsFrom expected events = true) :
    expected.toNat ≤ last.seq.toNat := by
  induction events generalizing expected last with
  | nil =>
    simp at hlast
  | cons e es ih =>
    have hseq := seqsFrom_head_seq expected e es h
    cases es with
    | nil =>
      simp [List.getLast?] at hlast
      cases hlast
      simp [hseq]
    | cons e2 es2 =>
      have hfrom : seqsFrom expected (e :: e2 :: es2) = true := h
      simp [seqsFrom, hseq] at h
      cases hs : succSeq expected with
      | none =>
        rw [hs] at h
        cases h
      | some n =>
        rw [hs] at h
        have hs' : succSeq e.seq = some n := by
          simpa [hseq] using hs
        have hlast' : (e2 :: es2).getLast? = some last := by
          simpa [List.getLast?] using hlast
        have ih' := ih n last hlast' h
        have hneMax : e.seq ≠ seqMax := by
          intro heq
          simp [succSeq, heq] at hs'
        have hn : n = e.seq + 1 := by
          simpa [succSeq, hneMax] using hs'.symm
        have hlt : e.seq.toNat < 18446744073709551615 := by
          have := UInt64.toNat_lt e.seq
          have : e.seq.toNat ≠ 18446744073709551615 := by
            intro heq
            apply hneMax
            apply UInt64.toNat_inj.mp
            simp [seqMax, heq]
          omega
        have hstep : e.seq.toNat ≤ n.toNat := by
          simp [hn, UInt64.toNat_add]
          omega
        have : expected.toNat ≤ e.seq.toNat := by
          simp [hseq]
        omega

theorem findStart_entriesOf_zero (firstSeq : UInt64) (batches : List (List Event))
    (hseq : firstSeq ≠ 0)
    (hok : batchChainOk (some firstSeq) none batches = true) :
    findStart (entriesOf (some firstSeq) none headerLen batches) 0 = 0 := by
  cases batches with
  | nil =>
    simp [entriesOf, findStart]
  | cons b bs =>
    have hfrom := batchChainOk_first_seq firstSeq none b bs hok
    have hbne : b ≠ [] := by
      simp [batchChainOk, batchOk] at hok
      simpa using hok.1.1.1.1.2
    cases b with
    | nil =>
      exact (hbne rfl).elim
    | cons e rest =>
      have hlast : (e :: rest).getLast? = some ((e :: rest).getLast hbne) :=
        List.getLast?_eq_some_getLast hbne
      have hge := seqsFrom_last_ge firstSeq (e :: rest) _ hlast hfrom
      have hnz : 0 < firstSeq.toNat := by
        have : firstSeq.toNat ≠ 0 := by
          intro hz
          apply hseq
          apply UInt64.toNat_inj.mp
          simp [hz]
        omega
      have hpos : 0 < ((e :: rest).getLast hbne).seq.toNat := by
        omega
      have hgd : (rest.getLast?.getD e).seq.toNat = ((e :: rest).getLast hbne).seq.toNat := by
        have : rest.getLast?.getD e = (e :: rest).getLast hbne := by
          cases rest with
          | nil =>
            simp [List.getLast]
          | cons x xs =>
            simp [List.getLast?_eq_some_getLast, List.getLast]
        simp [this]
      simp [entriesOf, findStart, mkEntry, List.getLast?_cons, hgd, hpos]

theorem seqsFrom_all_pos (expected : UInt64) (events : List Event)
    (hseq : expected ≠ 0)
    (h : seqsFrom expected events = true) :
    ∀ e ∈ events, 0 < e.seq.toNat := by
  induction events generalizing expected with
  | nil =>
    intro e he
    cases he
  | cons x xs ih =>
    have hx := seqsFrom_head_seq expected x xs h
    intro ev hev
    simp at hev
    cases hev with
    | inl heq =>
      subst heq
      have : expected.toNat ≠ 0 := by
        intro hz
        apply hseq
        apply UInt64.toNat_inj.mp
        simp [hz]
      simp [hx]
      omega
    | inr hin =>
      cases xs with
      | nil =>
        cases hin
      | cons y ys =>
        simp [seqsFrom] at h
        cases hs : succSeq expected with
        | none =>
          simp [hs] at h
        | some n =>
          simp [hs] at h
          have hneMax : expected ≠ seqMax := by
            intro heq
            simp [succSeq, heq] at hs
          have hn : n = expected + 1 := by
            simpa [succSeq, hneMax] using hs.symm
          have hnz : n ≠ 0 := by
            intro hz
            have hlt : expected.toNat < 18446744073709551615 := by
              have := UInt64.toNat_lt expected
              have : expected.toNat ≠ 18446744073709551615 := by
                intro heq
                apply hneMax
                apply UInt64.toNat_inj.mp
                simp [seqMax, heq]
              omega
            have : n.toNat = expected.toNat + 1 := by
              simp [hn, UInt64.toNat_add]
              omega
            have : n.toNat = 0 := by
              simp [hz]
            omega
          have htail : seqsFrom n (y :: ys) = true := by
            simpa [seqsFrom, hx] using h
          exact ih n hnz htail ev hin

theorem batchSeqsOk_of_chain (seq : Option UInt64) (ts : Option Int64)
    (batches : List (List Event))
    (h : batchChainOk seq ts batches = true) :
    batchSeqsOk seq batches = true := by
  induction batches generalizing seq ts with
  | nil =>
    simp [batchSeqsOk]
  | cons b bs ih =>
    simp [batchChainOk] at h
    cases seq with
    | none =>
      simp [batchOk] at h
    | some expected =>
      have hb : seqsFrom expected b = true := by
        have := h.1
        simp [batchOk] at this
        simpa [seqsOk_eq_seqsFrom] using this.1.1.2
      simp [batchSeqsOk, hb]
      exact ih (nextSeqAfter (some expected) b) (lastTsAfter ts b) h.2

theorem filter_after_zero (s : LogState)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true) :
    s.events.filter (fun e => 0 < e.seq.toNat) = s.events := by
  have hchain := batchSeqsOk_of_chain (some s.firstSeq) none s.batches hok
  have hfrom := seqsFrom_of_batchSeqsOk s.firstSeq s.batches hchain
  apply List.filter_eq_self.mpr
  intro e he
  have := seqsFrom_all_pos s.firstSeq s.events hseq (by simpa [LogState.events] using hfrom) e he
  simp [this]

theorem indexed_readAfter_refinement (s : LogState) (after : UInt64) (limit : Nat)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true) :
    streamReadAfter (encodeSegment s) after limit = .ok (c1ReadAfter s after limit) := by
  have hscan := streamScan_encode s hseq hok
  simp [streamReadAfter, hscan, indexedReadAfter, c1ReadAfter]
  cases hb : s.batches with
  | nil =>
    simp [indexedEvents, entriesOf, findStart, LogState.events, List.flatten, hb]
  | cons b bs =>
    have hok' : batchChainOk (some s.firstSeq) none (b :: bs) = true := by
      simpa [hb] using hok
    simp [indexedEvents, entriesOf, prevContext]
    have hpref : (encodeHeader { firstSeq := s.firstSeq }).length = headerLen :=
      encodeHeader_length _
    have hdec :=
      decodeIndexedFuel_encode (some s.firstSeq) none (b :: bs) headerLen
        (encodeHeader { firstSeq := s.firstSeq }) hpref hok'
    have hlen := entriesOf_length (some s.firstSeq) none headerLen (b :: bs)
    have hlen' :
        (mkEntry b headerLen (encodeFrame b).length ::
            entriesOf (nextSeqAfter (some s.firstSeq) b) (lastTsAfter none b)
              (headerLen + (encodeFrame b).length) bs).length =
          (b :: bs).length := by
      simpa [entriesOf] using hlen
    simp [encodeSegment, LogState.events, hb, entriesOf, List.length]
    have hdec' :
        decodeIndexedFuel
            ((entriesOf (nextSeqAfter (some s.firstSeq) b) (lastTsAfter none b)
                  (headerLen + (encodeFrame b).length) bs).length +
                1 +
              1)
            (some s.firstSeq) none
            (encodeHeader { firstSeq := s.firstSeq } ++ encodeBatches (b :: bs))
            (mkEntry b headerLen (encodeFrame b).length ::
              entriesOf (nextSeqAfter (some s.firstSeq) b) (lastTsAfter none b)
                (headerLen + (encodeFrame b).length) bs) =
          .ok (b :: bs).flatten := by
      have hlenTail :=
        entriesOf_length (nextSeqAfter (some s.firstSeq) b) (lastTsAfter none b)
          (headerLen + (encodeFrame b).length) bs
      simpa [entriesOf, List.length, hlenTail] using hdec
    rw [hdec']
    simp [List.filter_append]

end EventLogSpec
