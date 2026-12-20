import EventLog

set_option maxRecDepth 100000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

namespace EventLogSpec

structure FrameEntry where
  firstSeq : UInt64
  lastSeq : UInt64
  lastTs : Int64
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
    { firstSeq := first.seq, lastSeq := last.seq, lastTs := last.timestamp, offset, byteLen }
  | _, _ =>
    { firstSeq := 0, lastSeq := 0, lastTs := 0, offset, byteLen }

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

theorem readFrame_got_pref (seq : Option UInt64) (ts : Option Int64) (bs rest : Bytes)
    (events : List Event)
    (h : readFrame seq ts bs = .got events rest) :
    ∃ pref, bs = pref ++ rest ∧ 8 ≤ pref.length := by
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
                refine ⟨bs.take 4 ++ afterLen.take 4 ++ body, ?_, ?_⟩
                · have hbs : bs = bs.take 4 ++ afterLen := by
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
                · have h4 : (bs.take 4).length = 4 := by
                    simp [List.length_take, hrestLen.2]
                  have h4' : (afterLen.take 4).length = 4 := by
                    simp [List.length_take, hcrcLen.2]
                  simp [List.length_append, h4, h4']
                  omega
            · simp [hbad] at h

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

theorem mkEntry_lastSeq (b : List Event) (offset byteLen : Nat) (hne : b ≠ []) :
    (mkEntry b offset byteLen).lastSeq = (b.getLast hne).seq := by
  cases b with
  | nil =>
    exact (hne rfl).elim
  | cons e es =>
    cases es with
    | nil =>
      simp [mkEntry, List.getLast?_cons, List.getLast]
    | cons x xs =>
      have hlast : (e :: x :: xs).getLast hne = (x :: xs).getLast (by simp) := by
        simp [List.getLast]
      simp [mkEntry, List.getLast?_eq_some_getLast, hlast]

def entryMatchesBatch (e : FrameEntry) (b : List Event) : Bool :=
  match b.head?, b.getLast? with
  | some first, some last =>
    e.firstSeq == first.seq && e.lastSeq == last.seq && e.lastTs == last.timestamp
  | _, _ => false

def entriesMatchBatches : List FrameEntry → List (List Event) → Bool
  | [], [] => true
  | e :: es, b :: bs => entryMatchesBatch e b && entriesMatchBatches es bs
  | _, _ => false

def entriesOffsetsOk (offset : Nat) : List FrameEntry → Bool
  | [] => true
  | e :: rest =>
    e.offset == offset && decide (0 < e.byteLen) && entriesOffsetsOk (offset + e.byteLen) rest

def entriesByteSum : List FrameEntry → Nat
  | [] => 0
  | e :: rest => e.byteLen + entriesByteSum rest

def entriesSeqOk : Option UInt64 → List FrameEntry → Bool
  | _, [] => true
  | none, _ :: _ => false
  | some expected, e :: rest =>
    e.firstSeq == expected && decide (e.firstSeq.toNat ≤ e.lastSeq.toNat) &&
      entriesSeqOk (succSeq e.lastSeq) rest

theorem mkEntry_matches (b : List Event) (offset byteLen : Nat) (hne : b ≠ []) :
    entryMatchesBatch (mkEntry b offset byteLen) b = true := by
  cases b with
  | nil =>
    exact (hne rfl).elim
  | cons e es =>
    cases es with
    | nil =>
      simp [entryMatchesBatch, mkEntry, List.getLast?_cons]
    | cons x xs =>
      simp [entryMatchesBatch, mkEntry, List.getLast?_cons]

theorem readFrame_got_byteLen_pos (seq : Option UInt64) (ts : Option Int64) (bs rest : Bytes)
    (events : List Event)
    (h : readFrame seq ts bs = .got events rest) :
    0 < bs.length - rest.length := by
  rcases readFrame_got_pref seq ts bs rest events h with ⟨pref, hbs, hpref⟩
  have : rest.length ≤ bs.length := by
    simp [hbs, List.length_append]
  have : bs.length - rest.length = pref.length := by
    simp [hbs, List.length_append]
  omega

theorem streamOn_entries_sound (fuel : Nat) (seq : Option UInt64) (ts : Option Int64)
    (offset : Nat) (remaining : Bytes) (batches : List (List Event)) (entries : List FrameEntry)
    (h : streamOn fuel seq ts offset remaining = .ok (batches, entries)) :
    entriesMatchBatches entries batches = true ∧
      entriesOffsetsOk offset entries = true ∧
        offset + entriesByteSum entries = offset + remaining.length ∧
          entriesSeqOk seq entries = true := by
  induction fuel generalizing seq ts offset remaining batches entries with
  | zero =>
    simp [streamOn] at h
    split at h
    · cases h
      rename_i hempty
      subst hempty
      simp [entriesMatchBatches, entriesOffsetsOk, entriesByteSum, entriesSeqOk]
    · cases h
  | succ fuel ih =>
    simp [streamOn] at h
    cases hread : readFrame seq ts remaining with
    | eof =>
      simp [hread] at h
      cases h with
      | intro hb he =>
        subst hb
        subst he
        have hempty : remaining = [] := by
          unfold readFrame at hread
          split at hread
          · exact List.isEmpty_iff.mp ‹remaining.isEmpty = true›
          · cases hlen : decodeU32 remaining with
            | none =>
              simp [hlen] at hread
            | some p =>
              simp [hlen] at hread
              split at hread
              · cases hread
              · cases hcrc : decodeU32 p.2 with
                | none =>
                  simp [hcrc] at hread
                | some q =>
                  simp [hcrc] at hread
                  cases htake : takeBytes p.1.toNat q.2 with
                  | none =>
                    simp [htake] at hread
                  | some r =>
                    simp [htake] at hread
                    split at hread
                    · cases hbody : decodeFrameBody seq ts r.1 with
                      | error err =>
                        simp [hbody] at hread
                      | ok evs =>
                        simp [hbody] at hread
                    · cases hread
        subst hempty
        simp [entriesMatchBatches, entriesOffsetsOk, entriesByteSum, entriesSeqOk]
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
          have hprops := readFrame_got_props seq ts remaining events rest hread
          have hne : events ≠ [] := hprops.1
          have hpos := readFrame_got_byteLen_pos seq ts remaining rest events hread
          have ih' :=
            ih (nextSeqAfter seq events) (lastTsAfter ts events)
              (offset + (remaining.length - rest.length)) rest more moreEntries hnext
          have hmatch : entryMatchesBatch (mkEntry events offset (remaining.length - rest.length)) events =
              true :=
            mkEntry_matches events offset (remaining.length - rest.length) hne
          rcases hprops.2.1 with ⟨n, hseqn, _, hfrom⟩
          subst hseqn
          have hhead : events.head? ≠ none := by
            cases events with
            | nil =>
              exact (hne rfl).elim
            | cons _ _ =>
              simp
          have hfirst : (mkEntry events offset (remaining.length - rest.length)).firstSeq = n := by
            cases events with
            | nil =>
              exact (hne rfl).elim
            | cons e es =>
              have := seqsFrom_head_seq n e es hfrom
              cases hlast : (e :: es).getLast? with
              | none =>
                simp [List.getLast?_eq_none_iff] at hlast
              | some last =>
                simp [mkEntry, this, hlast]
          have hlastGe :
              n.toNat ≤ (mkEntry events offset (remaining.length - rest.length)).lastSeq.toNat := by
            have hlast : events.getLast? = some (events.getLast hne) :=
              List.getLast?_eq_some_getLast hne
            have := seqsFrom_last_ge n events (events.getLast hne) hlast hfrom
            have hml := mkEntry_lastSeq events offset (remaining.length - rest.length) hne
            simpa [hml] using this
          have hnextSeq :
              nextSeqAfter (some n) events =
                succSeq (mkEntry events offset (remaining.length - rest.length)).lastSeq := by
            have hml := mkEntry_lastSeq events offset (remaining.length - rest.length) hne
            have hlast : events.getLast? = some (events.getLast hne) :=
              List.getLast?_eq_some_getLast hne
            simp [nextSeqAfter, hlast, hml]
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp [entriesMatchBatches, hmatch, ih'.1]
          · cases hh : events.head? with
            | none =>
              exact (hhead hh).elim
            | some first =>
              cases hl : events.getLast? with
              | none =>
                have : events = [] := List.getLast?_eq_none_iff.mp hl
                exact (hne this).elim
              | some last =>
                simp [entriesOffsetsOk, mkEntry, hh, hl, hpos, ih'.2.1]
          · have hsum := ih'.2.2.1
            have hshort := readFrame_got_pref (some n) ts remaining rest events hread
            rcases hshort with ⟨pref, hbs, _⟩
            have hle : rest.length ≤ remaining.length := by
              simp [hbs, List.length_append]
            have hbyte :
                (mkEntry events offset (remaining.length - rest.length)).byteLen =
                  remaining.length - rest.length := by
              cases hh : events.head? with
              | none =>
                simp [mkEntry, hh]
              | some first =>
                cases hl : events.getLast? with
                | none =>
                  simp [mkEntry, hh, hl]
                | some last =>
                  simp [mkEntry, hh, hl]
            simp [entriesByteSum, hbyte]
            omega
          · simp [entriesSeqOk, hfirst, hlastGe]
            rw [← hnextSeq]
            exact ih'.2.2.2

theorem indexTail_eq_state (s : LogState) (validBytes : Nat) :
    indexTail s.firstSeq s.batches validBytes =
      { nextSeq := s.nextSeq, lastTs := s.lastTimestamp, validBytes } := by
  simp [indexTail, LogState.nextSeq, LogState.lastTimestamp, LogState.events]
  cases s.batches.flatten.getLast? <;> rfl

theorem buildIndex_sound (bs : Bytes) (s : LogState)
    (h : decodeSegment bs = .ok s) :
    ∃ idx,
      buildIndex bs = .ok idx ∧
        idx.firstSeq = s.firstSeq ∧
          idx.entries.length = s.batches.length ∧
            idx.tail.validBytes = bs.length ∧
              idx.tail.nextSeq = s.nextSeq ∧
                idx.tail.lastTs = s.lastTimestamp ∧
                  entriesMatchBatches idx.entries s.batches = true ∧
                    entriesOffsetsOk headerLen idx.entries = true ∧
                      headerLen + entriesByteSum idx.entries = bs.length ∧
                        entriesSeqOk (some s.firstSeq) idx.entries = true := by
  have hscan := stream_scan_refinement bs
  rw [h] at hscan
  cases hss : streamScan bs with
  | error err =>
    simp [scanState, hss] at hscan
  | ok pair =>
    rcases pair with ⟨s', idx⟩
    simp [scanState, hss] at hscan
    subst hscan
    refine ⟨idx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
              have htail := indexTail_eq_state { firstSeq := hdr.firstSeq, batches } bs.length
              simp [htail]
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
              have htail := indexTail_eq_state { firstSeq := hdr.firstSeq, batches } bs.length
              simp [htail]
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
              exact (streamOn_entries_sound (rest.length + 1) (some hdr.firstSeq) none headerLen rest
                batches entries hframes).1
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
              exact (streamOn_entries_sound (rest.length + 1) (some hdr.firstSeq) none headerLen rest
                batches entries hframes).2.1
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
              have hsound :=
                streamOn_entries_sound (rest.length + 1) (some hdr.firstSeq) none headerLen rest
                  batches entries hframes
              have hdrop := decodeHeader_ok_drop bs hdr rest hdec
              have hlen : headerLen ≤ bs.length := by
                unfold decodeHeader at hdec
                split at hdec
                · cases hdec
                · exact Nat.le_of_not_gt (by omega)
              have : rest.length = bs.length - headerLen := by
                simp [hdrop, List.length_drop]
              have hsum := hsound.2.2.1
              simp
              omega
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
              exact (streamOn_entries_sound (rest.length + 1) (some hdr.firstSeq) none headerLen rest
                batches entries hframes).2.2.2

def findStart : List FrameEntry → UInt64 → Nat
  | [], _ => 0
  | e :: rest, after =>
    if after.toNat < e.lastSeq.toNat then 0 else Nat.succ (findStart rest after)

def readFrameAt (expectedSeq : Option UInt64) (lastTs : Option Int64) (bs : Bytes)
    (entry : FrameEntry) : Except LogError (List Event) :=
  match readFrame expectedSeq lastTs ((bs.drop entry.offset).take entry.byteLen) with
  | .eof => .error .corruptBody
  | .torn => .error .corruptBody
  | .bad err => .error err
  | .got events rest =>
    if rest.isEmpty then .ok events else .error .corruptBody

def seekSeq (idx : FrameIndex) (start : Nat) : Option UInt64 :=
  match start with
  | 0 => some idx.firstSeq
  | n + 1 =>
    match idx.entries.drop n with
    | [] => none
    | e :: _ => succSeq e.lastSeq

def seekTs (idx : FrameIndex) (start : Nat) : Option Int64 :=
  match start with
  | 0 => none
  | n + 1 =>
    match idx.entries.drop n with
    | [] => none
    | e :: _ => some e.lastTs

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

def decodeIndexedTake (fuel : Nat) (expectedSeq : Option UInt64) (lastTs : Option Int64)
    (bs : Bytes) (after : UInt64) (limit : Nat) :
    List FrameEntry → Except LogError (List Event)
  | [] => .ok []
  | e :: rest =>
    if limit == 0 then
      .ok []
    else
      match fuel with
      | 0 => .error .corruptBody
      | fuel + 1 =>
        match readFrameAt expectedSeq lastTs bs e with
        | .error err => .error err
        | .ok events =>
          let kept := events.filter fun ev => after.toNat < ev.seq.toNat
          if limit ≤ kept.length then
            .ok (kept.take limit)
          else
            match decodeIndexedTake fuel (nextSeqAfter expectedSeq events)
                (lastTsAfter lastTs events) bs after (limit - kept.length) rest with
            | .error err => .error err
            | .ok more => .ok (kept ++ more)

def indexedEvents (bs : Bytes) (idx : FrameIndex) (after : UInt64) :
    Except LogError (List Event) :=
  let start := findStart idx.entries after
  let frames := idx.entries.drop start
  decodeIndexedFuel (frames.length + 1) (seekSeq idx start) (seekTs idx start) bs frames

def indexedReadAfter (bs : Bytes) (idx : FrameIndex) (after : UInt64) (limit : Nat) :
    Except LogError (List Event) :=
  let start := findStart idx.entries after
  let frames := idx.entries.drop start
  decodeIndexedTake (frames.length + 1) (seekSeq idx start) (seekTs idx start) bs after limit
    frames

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

theorem decodeHeader_ok_len (bs : Bytes) (hdr : Header) (rest : Bytes)
    (hd : decodeHeader bs = .ok (hdr, rest)) :
    headerLen ≤ bs.length := by
  unfold decodeHeader at hd
  split at hd
  · cases hd
  · exact Nat.le_of_not_gt (by omega)

theorem take_take_of_le (bs : Bytes) (n m : Nat) (h : n ≤ m) :
    (bs.take m).take n = bs.take n := by
  simp [List.take_take, Nat.min_eq_left h]

theorem drop_take_of_le (bs : Bytes) (n m : Nat) (_h : n ≤ m) :
    (bs.take m).drop n = (bs.drop n).take (m - n) := by
  simp [List.drop_take]

theorem decodeHeader_ok_take (bs : Bytes) (hdr : Header) (rest : Bytes) (n : Nat)
    (hd : decodeHeader bs = .ok (hdr, rest))
    (hn : headerLen ≤ n)
    (hle : n ≤ bs.length) :
    decodeHeader (bs.take n) = .ok (hdr, rest.take (n - headerLen)) := by
  have hlen := decodeHeader_ok_len bs hdr rest hd
  have hdrop := decodeHeader_ok_drop bs hdr rest hd
  have htakeLen : ¬ (bs.take n).length < headerLen := by
    simp [List.length_take, Nat.min_eq_left hle]
    omega
  have hhdr : (bs.take n).take headerLen = bs.take headerLen :=
    take_take_of_le bs headerLen n hn
  have hrest : (bs.take n).drop headerLen = rest.take (n - headerLen) := by
    rw [drop_take_of_le bs headerLen n hn, hdrop]
  unfold decodeHeader
  simp [htakeLen, hhdr, hrest]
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
                            simp_all

theorem decodeU32_append_pref (pref rest : Bytes) (n : UInt32) (after : Bytes)
    (h : decodeU32 pref = some (n, after)) :
    decodeU32 (pref ++ rest) = some (n, after ++ rest) := by
  have hrest := decodeU32_rest pref n after h
  cases pref with
  | nil =>
    simp [decodeU32] at h
  | cons b0 t0 =>
    cases t0 with
    | nil =>
      simp [decodeU32] at h
    | cons b1 t1 =>
      cases t1 with
      | nil =>
        simp [decodeU32] at h
      | cons b2 t2 =>
        cases t2 with
        | nil =>
          simp [decodeU32] at h
        | cons b3 restPref =>
          simp [decodeU32] at h
          cases h
          simp [decodeU32]
          exact ⟨‹packU32 b0 b1 b2 b3 = n›, ‹restPref = after›⟩

theorem takeBytes_length (n : Nat) (bs taken rest : Bytes)
    (h : takeBytes n bs = some (taken, rest)) :
    taken.length = n := by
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
        rename_i ht _
        subst ht
        simp [List.length, ih bs t r htb]

theorem readFrame_got_suffix (seq : Option UInt64) (ts : Option Int64)
    (pref rest extra : Bytes) (events : List Event)
    (hpref : 8 ≤ pref.length)
    (h : readFrame seq ts (pref ++ rest) = .got events rest) :
    readFrame seq ts (pref ++ extra) = .got events extra := by
  have hne : (pref ++ rest).isEmpty = false := by
    cases pref with
    | nil =>
      simp at hpref
    | cons b bs =>
      simp
  have hne' : (pref ++ extra).isEmpty = false := by
    cases pref with
    | nil =>
      simp at hpref
    | cons b bs =>
      simp
  unfold readFrame at h ⊢
  simp [hne] at h
  simp [hne']
  cases hlen : decodeU32 pref with
  | none =>
    have h4 : 4 ≤ pref.length := by omega
    cases pref with
    | nil =>
      simp at h4
    | cons b0 t0 =>
      cases t0 with
      | nil =>
        simp [List.length] at h4
      | cons b1 t1 =>
        cases t1 with
        | nil =>
          simp [List.length] at h4
        | cons b2 t2 =>
          cases t2 with
          | nil =>
            simp [List.length] at h4
          | cons b3 restPref =>
            simp [decodeU32] at hlen
  | some p =>
    rcases p with ⟨len, afterLen⟩
    have hlen' := decodeU32_append_pref pref rest len afterLen hlen
    have hlen'' := decodeU32_append_pref pref extra len afterLen hlen
    simp [hlen', hlen'']
    have hrestLen := decodeU32_rest pref len afterLen hlen
    have h4a : 4 ≤ afterLen.length := by
      have : pref.length = 4 + afterLen.length := by
        simp [hrestLen.1, List.length_drop]
        omega
      omega
    simp [hlen'] at h
    by_cases hbounds : len.toNat < 4 ∨ len.toNat > maxFrameLen
    · simp [hbounds] at h
    · simp [hbounds] at h ⊢
      cases hcrc : decodeU32 afterLen with
      | none =>
        cases afterLen with
        | nil =>
          simp at h4a
        | cons b0 t0 =>
          cases t0 with
          | nil =>
            simp [List.length] at h4a
          | cons b1 t1 =>
            cases t1 with
            | nil =>
              simp [List.length] at h4a
            | cons b2 t2 =>
              cases t2 with
              | nil =>
                simp [List.length] at h4a
              | cons b3 restCrc =>
                simp [decodeU32] at hcrc
      | some q =>
        rcases q with ⟨crc, afterCrc⟩
        have hcrc' := decodeU32_append_pref afterLen rest crc afterCrc hcrc
        have hcrc'' := decodeU32_append_pref afterLen extra crc afterCrc hcrc
        have hdrop : (pref ++ rest).drop 4 = afterLen ++ rest := by
          have := decodeU32_rest (pref ++ rest) len (afterLen ++ rest) hlen'
          simp [this.1]
        have hdrop' : (pref ++ extra).drop 4 = afterLen ++ extra := by
          have := decodeU32_rest (pref ++ extra) len (afterLen ++ extra) hlen''
          simp [this.1]
        simp [hdrop, hcrc'] at h
        simp [hdrop', hcrc'']
        cases htake : takeBytes len.toNat (afterCrc ++ rest) with
        | none =>
          simp [htake] at h
        | some r =>
          rcases r with ⟨body, leftover⟩
          simp [htake] at h
          by_cases hbad : crc = crc32c (encodeU32 len ++ body)
          · simp [hbad] at h
            cases hbody : decodeFrameBody seq ts body with
            | error err =>
              simp [hbody] at h
            | ok evs =>
              simp [hbody] at h
              cases h with
              | intro hevs hleft =>
                have hbodyEq :=
                  takeBytes_append_eq len.toNat (afterCrc ++ rest) body leftover htake
                have hbodyLen :=
                  takeBytes_length len.toNat (afterCrc ++ rest) body leftover htake
                have hafterCrc : afterCrc = body := by
                  have hcat : body ++ leftover = afterCrc ++ rest := hbodyEq
                  have hcat' : body ++ rest = afterCrc ++ rest := by
                    simpa [hleft] using hcat
                  exact (List.append_cancel_right hcat').symm
                have htake' : takeBytes len.toNat (afterCrc ++ extra) = some (body, extra) := by
                  rw [hafterCrc]
                  have := takeBytes_append body extra
                  simpa [hbodyLen] using this
                have hdropCrc : (afterLen ++ extra).drop 4 = afterCrc ++ extra := by
                  have := decodeU32_rest (afterLen ++ extra) crc (afterCrc ++ extra) hcrc''
                  simp [this.1]
                simp [hdropCrc, htake', hbad, hbody, hevs]
          · simp [hbad] at h

theorem readFrame_got_take (seq : Option UInt64) (ts : Option Int64) (bs rest : Bytes)
    (events : List Event) (k : Nat)
    (h : readFrame seq ts bs = .got events rest)
    (_hk : k ≤ rest.length) :
    readFrame seq ts (bs.take (bs.length - rest.length + k)) =
      .got events (rest.take k) := by
  rcases readFrame_got_pref seq ts bs rest events h with ⟨pref, hbs, hpref⟩
  have htake : bs.take (pref.length + k) = pref ++ rest.take k := by
    rw [hbs, List.take_append]
    have hle : pref.length ≤ pref.length + k := Nat.le_add_right _ _
    rw [List.take_of_length_le hle]
    simp [Nat.add_sub_cancel_left]
  have hlen : bs.length - rest.length = pref.length := by
    simp [hbs, List.length_append]
  rw [hlen, htake]
  have hread : readFrame seq ts (pref ++ rest) = .got events rest := by
    simpa [hbs] using h
  exact readFrame_got_suffix seq ts pref rest (rest.take k) events hpref hread

theorem decodeFramesFuel_nil (fuel : Nat) (seq : Option UInt64) (ts : Option Int64) :
    decodeFramesFuel (fuel + 1) seq ts [] = .ok [] := by
  simp [decodeFramesFuel, readFrame]

theorem decodeFramesFuel_of_le (fuel fuel' : Nat) (seq : Option UInt64) (ts : Option Int64)
    (bs : Bytes) (batches : List (List Event))
    (hle : fuel ≤ fuel')
    (h : decodeFramesFuel fuel seq ts bs = .ok batches) :
    decodeFramesFuel fuel' seq ts bs = .ok batches := by
  induction fuel generalizing fuel' seq ts bs batches with
  | zero =>
    simp [decodeFramesFuel] at h
    split at h
    · cases h
      rename_i hnil
      cases fuel' with
      | zero =>
        simp [decodeFramesFuel, hnil]
      | succ fuel' =>
        simp [decodeFramesFuel, readFrame, hnil]
    · cases h
  | succ fuel ih =>
    cases fuel' with
    | zero =>
      omega
    | succ fuel' =>
      simp [decodeFramesFuel] at h ⊢
      cases hread : readFrame seq ts bs with
      | eof =>
        simp [hread] at h ⊢
        exact h
      | torn =>
        simp [hread] at h
      | bad err =>
        simp [hread] at h
      | got events rest =>
        simp [hread] at h ⊢
        cases hrest : decodeFramesFuel fuel (nextSeqAfter seq events) (lastTsAfter ts events) rest with
        | error err =>
          simp [hrest] at h
        | ok more =>
          simp [hrest] at h
          have hle' : fuel ≤ fuel' := by omega
          have ih' :=
            ih fuel' (nextSeqAfter seq events) (lastTsAfter ts events) rest more hle' hrest
          simp [ih', h]

theorem decodeFramesFuel_take_repair (fuel : Nat) (seq : Option UInt64) (ts : Option Int64)
    (bs : Bytes) (batches : List (List Event)) (consumed : Nat)
    (h : repairFramesFuel fuel seq ts bs = .ok (batches, consumed)) :
    decodeFramesFuel (consumed + 1) seq ts (bs.take consumed) = .ok batches := by
  induction fuel generalizing seq ts bs batches consumed with
  | zero =>
    simp [repairFramesFuel] at h
    cases h with
    | intro hb hc =>
      subst hb
      subst hc
      simp [decodeFramesFuel, readFrame]
  | succ fuel ih =>
    simp [repairFramesFuel] at h
    cases hread : readFrame seq ts bs with
    | eof =>
      simp [hread] at h
      cases h with
      | intro hb hc =>
        subst hb
        subst hc
        simp [decodeFramesFuel, readFrame]
    | torn =>
      simp [hread] at h
      cases h with
      | intro hb hc =>
        subst hb
        subst hc
        simp [decodeFramesFuel, readFrame]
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
          have hle :=
            repairFramesFuel_consumed_le fuel (nextSeqAfter seq events) (lastTsAfter ts events)
              rest more consumed' hnext
          have htake :=
            readFrame_got_take seq ts bs rest events consumed' hread hle
          have ih' :=
            ih (nextSeqAfter seq events) (lastTsAfter ts events) rest more consumed' hnext
          have hpref := readFrame_got_pref seq ts bs rest events hread
          rcases hpref with ⟨pref, hbs, hprefLen⟩
          have hcons : bs.length - rest.length = pref.length := by
            simp [hbs, List.length_append]
          have hfuel : consumed' + 1 ≤ pref.length + consumed' := by
            omega
          have htake' :
              readFrame seq ts (bs.take (pref.length + consumed')) =
                .got events (rest.take consumed') := by
            simpa [hcons] using htake
          simp [decodeFramesFuel, hcons, htake']
          have hrest :=
            decodeFramesFuel_of_le (consumed' + 1) (pref.length + consumed')
              (nextSeqAfter seq events) (lastTsAfter ts events) (rest.take consumed') more hfuel ih'
          simp [hrest]

theorem repair_decode_take (bs : Bytes) (s : LogState) (validLen : Nat)
    (h : repairSegment bs = .ok (s, validLen)) :
    decodeSegment (bs.take validLen) = .ok s := by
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
        cases h with
        | intro hs hv =>
          subst hs
          subst hv
          have hrepair :
              repairSegment bs =
                .ok ({ firstSeq := hdr.firstSeq, batches }, headerLen + consumed) := by
            simp [repairSegment, hdec, hnz, hframes]
          have hle := repair_validLen_le bs { firstSeq := hdr.firstSeq, batches }
            (headerLen + consumed) hrepair
          have hn : headerLen ≤ headerLen + consumed := Nat.le_add_right _ _
          have hdecTake :=
            decodeHeader_ok_take bs hdr rest (headerLen + consumed) hdec hn hle
          have hdrop := decodeHeader_ok_drop bs hdr rest hdec
          have hrestTake : rest.take consumed = (bs.take (headerLen + consumed)).drop headerLen := by
            rw [drop_take_of_le bs headerLen (headerLen + consumed) hn]
            simp [hdrop]
          have hdecFrames :=
            decodeFramesFuel_take_repair (rest.length + 1) (some hdr.firstSeq) none rest batches
              consumed hframes
          have hcle :=
            repairFramesFuel_consumed_le (rest.length + 1) (some hdr.firstSeq) none rest batches
              consumed hframes
          have hmin : min consumed rest.length = consumed := Nat.min_eq_left hcle
          simp [decodeSegment, hdecTake, hnz, decodeFrames, ← hrestTake, hmin, hdecFrames]

theorem index_repair_refinement (bs : Bytes) (s : LogState) (validLen : Nat)
    (h : repairSegment bs = .ok (s, validLen)) :
    wellFormed s = true ∧
      validLen ≤ bs.length ∧
        decodeSegment (bs.take validLen) = .ok s ∧
          ∃ idx,
            buildIndex (bs.take validLen) = .ok idx ∧
              idx.firstSeq = s.firstSeq ∧
                idx.entries.length = s.batches.length ∧
                  idx.tail.validBytes = validLen := by
  have hdec := repair_decode_take bs s validLen h
  refine ⟨repaired_segment_wellFormed bs s validLen h, repair_validLen_le bs s validLen h, hdec, ?_⟩
  rcases buildIndex_sound (bs.take validLen) s hdec with
    ⟨idx, hidx, hfirst, hlen, hvalid, _, _, _, _, _, _⟩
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

theorem decodeIndexedTake_error_head (seq : Option UInt64) (ts : Option Int64) (bs : Bytes)
    (after : UInt64) (limit : Nat) (e : FrameEntry) (rest : List FrameEntry) (err : LogError)
    (fuel : Nat)
    (hlim : limit ≠ 0)
    (h : readFrameAt seq ts bs e = .error err) :
    decodeIndexedTake (fuel + 1) seq ts bs after limit (e :: rest) = .error err := by
  have hne : (limit == 0) = false := by
    simp [hlim]
  simp [decodeIndexedTake, hne, h]

def indexedContext (seq : Option UInt64) (ts : Option Int64) (bs : Bytes) :
    List FrameEntry → Except LogError (Option UInt64 × Option Int64)
  | [] => .ok (seq, ts)
  | e :: rest =>
    match readFrameAt seq ts bs e with
    | .error err => .error err
    | .ok events =>
      indexedContext (nextSeqAfter seq events) (lastTsAfter ts events) bs rest

theorem decodeIndexedTake_prefix_error (seq : Option UInt64) (ts : Option Int64) (bs : Bytes)
    (after : UInt64) (limit : Nat) (pref : List FrameEntry) (e : FrameEntry)
    (post : List FrameEntry) (events : List Event) (seq' : Option UInt64) (ts' : Option Int64)
    (err : LogError)
    (hlim : limit ≠ 0)
    (hdec : decodeIndexedFuel (pref.length + 1) seq ts bs pref = .ok events)
    (hshort : (events.filter fun ev => after.toNat < ev.seq.toNat).length < limit)
    (hctx : indexedContext seq ts bs pref = .ok (seq', ts'))
    (hbad : readFrameAt seq' ts' bs e = .error err) :
    decodeIndexedTake (pref.length + post.length + 2) seq ts bs after limit (pref ++ e :: post) =
      .error err := by
  induction pref generalizing seq ts limit events seq' ts' with
  | nil =>
    simp [decodeIndexedFuel] at hdec
    subst hdec
    simp [indexedContext] at hctx
    cases hctx with
    | intro hs ht =>
      subst hs
      subst ht
      have hne : (limit == 0) = false := by simp [hlim]
      simp [decodeIndexedTake, hne, hbad]
  | cons p ps ih =>
    simp [decodeIndexedFuel] at hdec
    cases hread : readFrameAt seq ts bs p with
    | error errp =>
      simp [hread] at hdec
    | ok evs =>
      simp [hread] at hdec
      cases hrest : decodeIndexedFuel (ps.length + 1) (nextSeqAfter seq evs)
          (lastTsAfter ts evs) bs ps with
      | error errp =>
        simp [hrest] at hdec
      | ok more =>
        simp [hrest] at hdec
        subst hdec
        simp [indexedContext, hread] at hctx
        have hkept :
            ((evs ++ more).filter fun ev => after.toNat < ev.seq.toNat).length =
              (evs.filter fun ev => after.toNat < ev.seq.toNat).length +
                (more.filter fun ev => after.toNat < ev.seq.toNat).length := by
          simp [List.filter_append, List.length_append]
        have hhead :
            (evs.filter fun ev => after.toNat < ev.seq.toNat).length < limit := by
          omega
        cases limit with
        | zero =>
          cases hlim rfl
        | succ limit =>
          have hne : ((limit + 1) == 0) = false := by simp
          have hge :
              ¬ limit + 1 ≤ (evs.filter fun ev => after.toNat < ev.seq.toNat).length := by
            omega
          have hshort' :
              (more.filter fun ev => after.toNat < ev.seq.toNat).length <
                limit + 1 - (evs.filter fun ev => after.toNat < ev.seq.toNat).length := by
            omega
          have hne' :
              (limit + 1 - (evs.filter fun ev => after.toNat < ev.seq.toNat).length) ≠ 0 := by
            omega
          have ih' :=
            ih (nextSeqAfter seq evs) (lastTsAfter ts evs)
              (limit + 1 - (evs.filter fun ev => after.toNat < ev.seq.toNat).length) more seq' ts'
              hne' hrest hshort' hctx hbad
          have hfuelEq : ps.length + 1 + post.length + 1 = ps.length + post.length + 2 := by
            omega
          simp [decodeIndexedTake, hne, hread, hge, hfuelEq, ih']

theorem read_corruption_fails_loudly (bs : Bytes) (idx : FrameIndex) (after : UInt64)
    (limit k : Nat) (e : FrameEntry) (pref post : List FrameEntry)
    (events : List Event) (seq : Option UInt64) (ts : Option Int64) (err : LogError)
    (hlim : limit ≠ 0)
    (_hk : k = findStart idx.entries after + pref.length)
    (hdrop : idx.entries.drop (findStart idx.entries after) = pref ++ e :: post)
    (hpref : decodeIndexedFuel (pref.length + 1) (seekSeq idx (findStart idx.entries after))
        (seekTs idx (findStart idx.entries after)) bs pref = .ok events)
    (hshort : (events.filter fun ev => after.toNat < ev.seq.toNat).length < limit)
    (hctx : indexedContext (seekSeq idx (findStart idx.entries after))
        (seekTs idx (findStart idx.entries after)) bs pref = .ok (seq, ts))
    (hbad : readFrameAt seq ts bs e = .error err) :
    indexedReadAfter bs idx after limit = .error err := by
  have htake :=
    decodeIndexedTake_prefix_error (seekSeq idx (findStart idx.entries after))
      (seekTs idx (findStart idx.entries after)) bs after limit pref e post events seq ts err hlim
      hpref hshort hctx hbad
  have hfuel :
      (pref ++ e :: post).length + 1 = pref.length + post.length + 2 := by
    simp [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hfuel' :
      pref.length + (post.length + 1) + 1 = pref.length + post.length + 2 := by
    omega
  simp [indexedReadAfter, hdrop, hfuel', htake]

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

theorem mkEntry_lastTs (b : List Event) (offset byteLen : Nat) (hne : b ≠ []) :
    (mkEntry b offset byteLen).lastTs = (b.getLast hne).timestamp := by
  cases b with
  | nil =>
    exact (hne rfl).elim
  | cons e es =>
    cases es with
    | nil =>
      simp [mkEntry, List.getLast?_cons, List.getLast]
    | cons x xs =>
      have hlast : (e :: x :: xs).getLast hne = (x :: xs).getLast (by simp) := by
        simp [List.getLast]
      simp [mkEntry, List.getLast?_eq_some_getLast, hlast]

theorem seqsFrom_mem_le_last (expected : UInt64) (events : List Event) (last ev : Event)
    (hlast : events.getLast? = some last)
    (h : seqsFrom expected events = true)
    (hev : ev ∈ events) :
    ev.seq.toNat ≤ last.seq.toNat := by
  induction events generalizing expected last ev with
  | nil =>
    cases hev
  | cons e es ih =>
    have hseq := seqsFrom_head_seq expected e es h
    cases es with
    | nil =>
      simp [List.getLast?] at hlast
      cases hlast
      simp at hev
      subst hev
      simp
    | cons e2 es2 =>
      simp [seqsFrom, hseq] at h
      cases hs : succSeq expected with
      | none =>
        simp [hs] at h
      | some n =>
        simp [hs] at h
        have hfrom' : seqsFrom n (e2 :: es2) = true := by
          simpa [seqsFrom] using h
        have hlast' : (e2 :: es2).getLast? = some last := by
          simpa [List.getLast?] using hlast
        simp at hev
        cases hev with
        | inl heq =>
          subst heq
          have hge := seqsFrom_last_ge n (e2 :: es2) last hlast' hfrom'
          have hneMax : ev.seq ≠ seqMax := by
            intro hmax
            have hs' : succSeq ev.seq = some n := by
              simpa [hseq] using hs
            simp [succSeq, hmax] at hs'
          have hn : n.toNat = ev.seq.toNat + 1 := by
            have hs' : succSeq ev.seq = some n := by
              simpa [hseq] using hs
            have hadd : n = ev.seq + 1 := by
              simpa [succSeq, hneMax] using hs'.symm
            have hlt : ev.seq.toNat < 18446744073709551615 := by
              have := UInt64.toNat_lt ev.seq
              have : ev.seq.toNat ≠ 18446744073709551615 := by
                intro hmax
                apply hneMax
                apply UInt64.toNat_inj.mp
                simp [seqMax, hmax]
              omega
            simp [hadd, UInt64.toNat_add]
            omega
          omega
        | inr hin =>
          exact ih n last ev hlast' hfrom' (List.mem_cons.mpr hin)

theorem decodeIndexedTake_encode (seq : Option UInt64) (ts : Option Int64)
    (batches : List (List Event)) (offset : Nat) (pref : Bytes) (after : UInt64) (limit : Nat)
    (hpref : pref.length = offset)
    (hok : batchChainOk seq ts batches = true) :
    decodeIndexedTake (batches.length + 1) seq ts (pref ++ encodeBatches batches) after limit
        (entriesOf seq ts offset batches) =
      .ok ((batches.flatten.filter fun e => after.toNat < e.seq.toNat).take limit) := by
  induction batches generalizing seq ts offset pref limit with
  | nil =>
    simp [decodeIndexedTake, entriesOf, encodeBatches]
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
    cases limit with
    | zero =>
      simp [decodeIndexedTake, entriesOf]
    | succ limit =>
      have hne : ((limit + 1) == 0) = false := by simp
      let kept := b.filter fun e => after.toNat < e.seq.toNat
      by_cases hge : limit + 1 ≤ kept.length
      · simp [decodeIndexedTake, entriesOf, encodeBatches, hne, hread', kept, hge, List.flatten,
          List.filter_append]
        have htake :
            (kept ++ bs.flatten.filter fun e => after.toNat < e.seq.toNat).take (limit + 1) =
              kept.take (limit + 1) := by
          rw [List.take_append]
          have hz : limit + 1 - kept.length = 0 := by omega
          simp [hz]
        simpa [kept] using htake.symm
      · have ih' :=
          ih (nextSeqAfter seq b) (lastTsAfter ts b) (offset + (encodeFrame b).length)
            (pref ++ encodeFrame b) (limit + 1 - kept.length) hpref' hrest
        have ih'' :
            decodeIndexedTake (bs.length + 1) (nextSeqAfter seq b) (lastTsAfter ts b)
                (pref ++ (encodeFrame b ++ encodeBatches bs)) after
                (limit + 1 - kept.length)
                (entriesOf (nextSeqAfter seq b) (lastTsAfter ts b)
                  (offset + (encodeFrame b).length) bs) =
              .ok
                ((bs.flatten.filter fun e => after.toNat < e.seq.toNat).take
                  (limit + 1 - kept.length)) := by
          simpa [List.append_assoc] using ih'
        simp [decodeIndexedTake, entriesOf, encodeBatches, hne, hread', kept, hge]
        rw [ih'']
        have hkept : kept.length ≤ limit + 1 := Nat.le_of_lt (Nat.lt_of_not_ge hge)
        simp [List.flatten, List.filter_append, List.take_append, kept, hge,
          List.take_of_length_le hkept]

theorem findStart_le (entries : List FrameEntry) (after : UInt64) :
    findStart entries after ≤ entries.length := by
  induction entries with
  | nil =>
    simp [findStart]
  | cons e rest ih =>
    simp [findStart]
    split
    · omega
    · exact Nat.succ_le_succ ih

def seekSeqFrom (seq0 : Option UInt64) (entries : List FrameEntry) (start : Nat) : Option UInt64 :=
  match start with
  | 0 => seq0
  | n + 1 =>
    match entries.drop n with
    | [] => none
    | e :: _ => succSeq e.lastSeq

def seekTsFrom (ts0 : Option Int64) (entries : List FrameEntry) (start : Nat) : Option Int64 :=
  match start with
  | 0 => ts0
  | n + 1 =>
    match entries.drop n with
    | [] => none
    | e :: _ => some e.lastTs

theorem seekSeqFrom_skip (seq0 : Option UInt64) (b : List Event) (rest : List FrameEntry)
    (offset byteLen start : Nat) (hbne : b ≠ []) :
    seekSeqFrom seq0 (mkEntry b offset byteLen :: rest) (start + 1) =
      seekSeqFrom (nextSeqAfter seq0 b) rest start := by
  cases start with
  | zero =>
    have hlast : b.getLast? = some (b.getLast hbne) := List.getLast?_eq_some_getLast hbne
    simp [seekSeqFrom, nextSeqAfter, mkEntry_lastSeq b offset byteLen hbne, hlast]
  | succ n =>
    simp [seekSeqFrom, List.drop]

theorem seekTsFrom_skip (ts0 : Option Int64) (b : List Event) (rest : List FrameEntry)
    (offset byteLen start : Nat) (hbne : b ≠ []) :
    seekTsFrom ts0 (mkEntry b offset byteLen :: rest) (start + 1) =
      seekTsFrom (lastTsAfter ts0 b) rest start := by
  cases start with
  | zero =>
    have hlast : b.getLast? = some (b.getLast hbne) := List.getLast?_eq_some_getLast hbne
    simp [seekTsFrom, lastTsAfter, mkEntry_lastTs b offset byteLen hbne, hlast]
  | succ n =>
    simp [seekTsFrom, List.drop]

theorem filter_skip_prefix (after : UInt64) (b : List Event) (rest : List Event)
    (h : ∀ e ∈ b, e.seq.toNat ≤ after.toNat) :
    ((b ++ rest).filter fun e => after.toNat < e.seq.toNat) =
      rest.filter fun e => after.toNat < e.seq.toNat := by
  have hnil : b.filter (fun e => after.toNat < e.seq.toNat) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    have := h e he
    simp
    omega
  simp [List.filter_append, hnil]

theorem indexed_readAfter_encode_seek (seq : Option UInt64) (ts : Option Int64)
    (batches : List (List Event)) (offset : Nat) (after : UInt64) (limit : Nat) (pref : Bytes)
    (hpref : pref.length = offset)
    (hok : batchChainOk seq ts batches = true) :
    decodeIndexedTake
        (((entriesOf seq ts offset batches).drop
            (findStart (entriesOf seq ts offset batches) after)).length +
          1)
        (seekSeqFrom seq (entriesOf seq ts offset batches)
          (findStart (entriesOf seq ts offset batches) after))
        (seekTsFrom ts (entriesOf seq ts offset batches)
          (findStart (entriesOf seq ts offset batches) after))
        (pref ++ encodeBatches batches) after limit
        ((entriesOf seq ts offset batches).drop
          (findStart (entriesOf seq ts offset batches) after)) =
      .ok ((batches.flatten.filter fun e => after.toNat < e.seq.toNat).take limit) := by
  induction batches generalizing seq ts offset pref after limit with
  | nil =>
    simp [entriesOf, findStart, decodeIndexedTake, encodeBatches]
  | cons b bs ih =>
    simp [batchChainOk] at hok
    have hbatch : batchOk seq ts b = true := hok.1
    have hrest : batchChainOk (nextSeqAfter seq b) (lastTsAfter ts b) bs = true := hok.2
    have hbne : b ≠ [] := by
      simp [batchOk] at hbatch
      simpa using hbatch.1.1.1.2
    cases seq with
    | none =>
      simp [batchOk] at hbatch
    | some expected0 =>
      have hfrom : seqsFrom expected0 b = true := by
        simp [batchOk] at hbatch
        simpa [seqsOk_eq_seqsFrom] using hbatch.1.1.2
      have hlast : b.getLast? = some (b.getLast hbne) := List.getLast?_eq_some_getLast hbne
      have hentryLast : (mkEntry b offset (encodeFrame b).length).lastSeq = (b.getLast hbne).seq :=
        mkEntry_lastSeq b offset (encodeFrame b).length hbne
      by_cases hhit : after.toNat < (mkEntry b offset (encodeFrame b).length).lastSeq.toNat
      · have hstart :
            findStart
                (mkEntry b offset (encodeFrame b).length ::
                  entriesOf (nextSeqAfter (some expected0) b) (lastTsAfter ts b)
                    (offset + (encodeFrame b).length) bs)
                after =
              0 := by
          simp [findStart, hhit]
        simp [entriesOf, hstart, seekSeqFrom, seekTsFrom]
        have hdec :=
          decodeIndexedTake_encode (some expected0) ts (b :: bs) offset pref after limit hpref
            (by simp [batchChainOk, hbatch, hrest])
        have hlenRest :=
          entriesOf_length (nextSeqAfter (some expected0) b) (lastTsAfter ts b)
            (offset + (encodeFrame b).length) bs
        simpa [entriesOf, hlenRest] using hdec
      · have hle : (b.getLast hbne).seq.toNat ≤ after.toNat := by
          have : ¬ after.toNat < (b.getLast hbne).seq.toNat := by
            simpa [hentryLast] using hhit
          omega
        have hall : ∀ e ∈ b, e.seq.toNat ≤ after.toNat := by
          intro e he
          have := seqsFrom_mem_le_last expected0 b (b.getLast hbne) e hlast hfrom he
          omega
        have hstart :
            findStart
                (mkEntry b offset (encodeFrame b).length ::
                  entriesOf (nextSeqAfter (some expected0) b) (lastTsAfter ts b)
                    (offset + (encodeFrame b).length) bs)
                after =
              findStart
                  (entriesOf (nextSeqAfter (some expected0) b) (lastTsAfter ts b)
                    (offset + (encodeFrame b).length) bs)
                  after +
                1 := by
          simp [findStart, hhit]
        have hpref' : (pref ++ encodeFrame b).length = offset + (encodeFrame b).length := by
          simp [List.length_append, hpref]
        have ih' :=
          ih (nextSeqAfter (some expected0) b) (lastTsAfter ts b)
            (offset + (encodeFrame b).length) after limit (pref ++ encodeFrame b) hpref' hrest
        have hseekSeq :=
          seekSeqFrom_skip (some expected0) b
            (entriesOf (nextSeqAfter (some expected0) b) (lastTsAfter ts b)
              (offset + (encodeFrame b).length) bs)
            offset (encodeFrame b).length
            (findStart
              (entriesOf (nextSeqAfter (some expected0) b) (lastTsAfter ts b)
                (offset + (encodeFrame b).length) bs)
              after)
            hbne
        have hseekTs :=
          seekTsFrom_skip ts b
            (entriesOf (nextSeqAfter (some expected0) b) (lastTsAfter ts b)
              (offset + (encodeFrame b).length) bs)
            offset (encodeFrame b).length
            (findStart
              (entriesOf (nextSeqAfter (some expected0) b) (lastTsAfter ts b)
                (offset + (encodeFrame b).length) bs)
              after)
            hbne
        have hdrop :
            (mkEntry b offset (encodeFrame b).length ::
                  entriesOf (nextSeqAfter (some expected0) b) (lastTsAfter ts b)
                    (offset + (encodeFrame b).length) bs).drop
                (findStart
                    (entriesOf (nextSeqAfter (some expected0) b) (lastTsAfter ts b)
                      (offset + (encodeFrame b).length) bs)
                    after +
                  1) =
              (entriesOf (nextSeqAfter (some expected0) b) (lastTsAfter ts b)
                  (offset + (encodeFrame b).length) bs).drop
                (findStart
                  (entriesOf (nextSeqAfter (some expected0) b) (lastTsAfter ts b)
                    (offset + (encodeFrame b).length) bs)
                  after) := by
          simp [List.drop]
        have hfilter := filter_skip_prefix after b bs.flatten hall
        have hbytes :
            pref ++ encodeBatches (b :: bs) = (pref ++ encodeFrame b) ++ encodeBatches bs := by
          simp [encodeBatches, List.append_assoc]
        simp [entriesOf, hstart, hdrop, hseekSeq, hseekTs, hbytes]
        have hflat :
            ((b :: bs).flatten.filter fun e => after.toNat < e.seq.toNat) =
              (bs.map fun batch => batch.filter fun e => after.toNat < e.seq.toNat).flatten := by
          have hmap :
              ∀ batches : List (List Event),
                (batches.flatten.filter fun e => after.toNat < e.seq.toNat) =
                  (batches.map fun batch => batch.filter fun e => after.toNat < e.seq.toNat).flatten := by
            intro batches
            induction batches with
            | nil =>
              simp
            | cons x xs ih =>
              simp [List.flatten, List.filter_append, ih]
          simp [List.flatten, hfilter, hmap bs]
        have hflat' :
            (b.filter fun e => after.toNat < e.seq.toNat) ++
                (bs.map fun batch => batch.filter fun e => after.toNat < e.seq.toNat).flatten =
              (bs.map fun batch => batch.filter fun e => after.toNat < e.seq.toNat).flatten := by
          have hnil : b.filter (fun e => after.toNat < e.seq.toNat) = [] := by
            have := filter_skip_prefix after b [] hall
            simpa using this
          simp [hnil]
        rw [hflat']
        simpa [List.append_assoc] using ih'

theorem seekSeq_congr (idx1 idx2 : FrameIndex) (start : Nat)
    (hf : idx1.firstSeq = idx2.firstSeq)
    (he : idx1.entries = idx2.entries) :
    seekSeq idx1 start = seekSeq idx2 start := by
  simp [seekSeq, hf, he]

theorem seekTs_congr (idx1 idx2 : FrameIndex) (start : Nat)
    (he : idx1.entries = idx2.entries) :
    seekTs idx1 start = seekTs idx2 start := by
  simp [seekTs, he]

theorem indexed_readAfter_refinement (s : LogState) (after : UInt64) (limit : Nat)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true) :
    streamReadAfter (encodeSegment s) after limit = .ok (c1ReadAfter s after limit) := by
  have hscan := streamScan_encode s hseq hok
  simp [streamReadAfter, indexedReadAfter, c1ReadAfter, encodeSegment]
  have hscan' :
      streamScan (encodeHeader { firstSeq := s.firstSeq } ++ encodeBatches s.batches) =
        .ok
          (s,
            { firstSeq := s.firstSeq
              entries := entriesOf (some s.firstSeq) none headerLen s.batches
              tail := indexTail s.firstSeq s.batches (encodeSegment s).length }) := by
    simpa [encodeSegment] using hscan
  rw [hscan']
  simp
  have hpref : (encodeHeader { firstSeq := s.firstSeq }).length = headerLen :=
    encodeHeader_length _
  have hseek :=
    indexed_readAfter_encode_seek (some s.firstSeq) none s.batches headerLen after limit
      (encodeHeader { firstSeq := s.firstSeq }) hpref hok
  have hlenDrop :
      ((entriesOf (some s.firstSeq) none headerLen s.batches).drop
            (findStart (entriesOf (some s.firstSeq) none headerLen s.batches) after)).length =
        (entriesOf (some s.firstSeq) none headerLen s.batches).length -
          findStart (entriesOf (some s.firstSeq) none headerLen s.batches) after := by
    simp [List.length_drop]
  have hseqFrom :
      seekSeq
          { firstSeq := s.firstSeq
            entries := entriesOf (some s.firstSeq) none headerLen s.batches
            tail := indexTail s.firstSeq s.batches (encodeSegment s).length }
          (findStart (entriesOf (some s.firstSeq) none headerLen s.batches) after) =
        seekSeqFrom (some s.firstSeq) (entriesOf (some s.firstSeq) none headerLen s.batches)
          (findStart (entriesOf (some s.firstSeq) none headerLen s.batches) after) := by
    cases findStart (entriesOf (some s.firstSeq) none headerLen s.batches) after <;> simp [seekSeq, seekSeqFrom]
  have htsFrom :
      seekTs
          { firstSeq := s.firstSeq
            entries := entriesOf (some s.firstSeq) none headerLen s.batches
            tail := indexTail s.firstSeq s.batches (encodeSegment s).length }
          (findStart (entriesOf (some s.firstSeq) none headerLen s.batches) after) =
        seekTsFrom none (entriesOf (some s.firstSeq) none headerLen s.batches)
          (findStart (entriesOf (some s.firstSeq) none headerLen s.batches) after) := by
    cases findStart (entriesOf (some s.firstSeq) none headerLen s.batches) after <;> simp [seekTs, seekTsFrom]
  rw [← hlenDrop, hseqFrom, htsFrom]
  have hflat :
      (s.batches.flatten.filter fun e => after.toNat < e.seq.toNat) =
        (s.batches.map fun batch => batch.filter fun e => after.toNat < e.seq.toNat).flatten := by
    induction s.batches with
    | nil =>
      simp
    | cons x xs ih =>
      simp [List.flatten, List.filter_append, ih]
  simpa [LogState.events, encodeSegment, hflat] using hseek

end EventLogSpec
