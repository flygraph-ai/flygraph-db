import Index

set_option maxRecDepth 100000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

namespace EventLogSpec

def lockFileName : String := "LOCK"

def logDirName : String := "log"

def defaultMaxSegmentBytes : Nat := 67108864

def digitChar (n : Nat) : Char :=
  Char.ofNat (n + 48)

def natDigitsFuel : Nat → Nat → List Char
  | 0, n => [digitChar (n % 10)]
  | fuel + 1, n =>
    if n < 10 then [digitChar n] else natDigitsFuel fuel (n / 10) ++ [digitChar (n % 10)]

def natDigits (n : Nat) : List Char :=
  natDigitsFuel 20 n

def padLeftZeros (width : Nat) (cs : List Char) : List Char :=
  if cs.length ≥ width then cs else List.replicate (width - cs.length) '0' ++ cs

def segmentFileName (seq : UInt64) : String :=
  String.ofList (padLeftZeros 20 (natDigits seq.toNat)) ++ ".fglog"

def lockPath : String := lockFileName

def segmentPath (seq : UInt64) : String :=
  logDirName ++ "/" ++ segmentFileName seq

def parseDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48) else none

def parseDigits : List Char → Option Nat
  | [] => some 0
  | c :: rest =>
    match parseDigit c, parseDigits rest with
    | some d, some n => some (d * Nat.pow 10 rest.length + n)
    | _, _ => none

def parseSegmentFileName (name : String) : Option UInt64 :=
  let cs := name.toList
  if cs.length != 26 then
    none
  else if cs.drop 20 != ['.', 'f', 'g', 'l', 'o', 'g'] then
    none
  else
    match parseDigits (cs.take 20) with
    | none => none
    | some n =>
      if n == 0 || n > 18446744073709551615 then none else some (UInt64.ofNat n)

structure SegmentFile where
  fileSeq : UInt64
  bytes : Bytes
  deriving DecidableEq, Repr

structure OpenSegment where
  file : SegmentFile
  state : LogState
  index : FrameIndex
  deriving DecidableEq, Repr

structure SegmentedLog where
  closed : List SegmentFile
  active : SegmentFile
  maxSegmentBytes : Nat
  deriving DecidableEq, Repr

def emptySegmentFile (firstSeq : UInt64) : SegmentFile :=
  { fileSeq := firstSeq, bytes := encodeHeader { firstSeq } }

def emptySegmentedLog (maxSegmentBytes : Nat) : SegmentedLog :=
  { closed := [], active := emptySegmentFile 1, maxSegmentBytes }

def segmentFiles (log : SegmentedLog) : List SegmentFile :=
  log.closed ++ [log.active]

def fileValidBytes (f : SegmentFile) : Nat :=
  f.bytes.length

def activeNonempty (log : SegmentedLog) : Bool :=
  decide (headerLen < fileValidBytes log.active)

def encodedFrameLen (events : List Event) : Nat :=
  (encodeFrame events).length

def needsRotate (log : SegmentedLog) (nextSeq : Option UInt64) (frameLen : Nat) : Bool :=
  activeNonempty log &&
    decide (fileValidBytes log.active + frameLen > log.maxSegmentBytes) &&
    nextSeq.isSome

def insertSegment (f : SegmentFile) : List SegmentFile → List SegmentFile
  | [] => [f]
  | g :: rest =>
    if f.fileSeq.toNat ≤ g.fileSeq.toNat then f :: g :: rest else g :: insertSegment f rest

def sortSegments : List SegmentFile → List SegmentFile
  | [] => []
  | f :: rest => insertSegment f (sortSegments rest)

def namedFiles : List (String × Bytes) → Except LogError (List SegmentFile)
  | [] => .ok []
  | (name, bytes) :: rest =>
    match parseSegmentFileName name, namedFiles rest with
    | some seq, .ok files => .ok ({ fileSeq := seq, bytes } :: files)
    | _, .error err => .error err
    | none, _ => .error .corruptHeader

def discoverSegments (named : List (String × Bytes)) : Except LogError (List SegmentFile) :=
  match namedFiles named with
  | .error err => .error err
  | .ok files => .ok (sortSegments files)

def decodeNamedSegment (f : SegmentFile) : Except LogError OpenSegment :=
  match streamScan f.bytes with
  | .error err => .error err
  | .ok (state, index) =>
    if state.firstSeq != f.fileSeq then
      .error .corruptHeader
    else
      .ok { file := f, state, index }

def timestampChainOk : Option Int64 → List LogState → Bool
  | _, [] => true
  | last, s :: rest =>
    timestampsOk last (s.events.map (·.timestamp)) &&
      timestampChainOk (lastTsAfter last s.events) rest

def seqChainOk : Option UInt64 → List LogState → Bool
  | _, [] => true
  | none, _ :: _ => false
  | some expected, s :: rest =>
    (s.firstSeq == expected) && seqChainOk s.nextSeq rest

def closedNonempty : List LogState → Bool
  | [] => true
  | s :: rest => !s.batches.isEmpty && closedNonempty rest

def statesOf (opened : List OpenSegment) : List LogState :=
  opened.map (·.state)

def flattenBatches : List LogState → List (List Event)
  | [] => []
  | s :: rest => s.batches ++ flattenBatches rest

def flattenStates : List LogState → LogState
  | [] => emptyState
  | s :: rest => { firstSeq := s.firstSeq, batches := flattenBatches (s :: rest) }

def chainOk (states : List LogState) : Bool :=
  match states with
  | [] => false
  | s :: rest =>
    s.firstSeq == 1 &&
      closedNonempty (s :: rest).dropLast &&
      seqChainOk (some 1) (s :: rest) &&
      timestampChainOk none (s :: rest)

def chainError (states : List LogState) : LogError :=
  match states with
  | [] => .corruptHeader
  | s :: rest =>
    if s.firstSeq != 1 then
      .corruptHeader
    else if !closedNonempty (s :: rest).dropLast then
      .corruptBody
    else if !seqChainOk (some 1) (s :: rest) then
      .seqGap
    else if !timestampChainOk none (s :: rest) then
      .clockRewind
    else
      .corruptBody

def openNamedSegments : List SegmentFile → Except LogError (List OpenSegment)
  | [] => .ok []
  | f :: rest =>
    match decodeNamedSegment f with
    | .error err => .error err
    | .ok opened =>
      match openNamedSegments rest with
      | .error err => .error err
      | .ok more => .ok (opened :: more)

def openSegments (files : List SegmentFile) : Except LogError (List OpenSegment) :=
  let ordered := sortSegments files
  match ordered with
  | [] => .error .corruptHeader
  | _ =>
    match openNamedSegments ordered with
    | .error err => .error err
    | .ok opened =>
      if chainOk (statesOf opened) then
        .ok opened
      else
        .error (chainError (statesOf opened))

def decodeSegments (files : List SegmentFile) : Except LogError LogState :=
  match openSegments files with
  | .error err => .error err
  | .ok opened => .ok (flattenStates (statesOf opened))

def openExisting (files : List SegmentFile) : Except LogError (List OpenSegment) :=
  openSegments files

def repairNamedActive (f : SegmentFile) : Except LogError (SegmentFile × OpenSegment) :=
  match repairSegment f.bytes with
  | .error err => .error err
  | .ok (state, validLen) =>
    if state.firstSeq != f.fileSeq then
      .error .corruptHeader
    else
      let trimmed := { fileSeq := f.fileSeq, bytes := f.bytes.take validLen }
      match streamScan trimmed.bytes with
      | .error err => .error err
      | .ok (scanned, index) =>
        if scanned.firstSeq != f.fileSeq then
          .error .corruptHeader
        else
          .ok (trimmed, { file := trimmed, state := scanned, index })

def repairClosed : List SegmentFile → Except LogError (List OpenSegment)
  | [] => .ok []
  | f :: rest =>
    match decodeNamedSegment f with
    | .error err => .error err
    | .ok opened =>
      if opened.state.batches.isEmpty then
        .error .corruptBody
      else
        match repairClosed rest with
        | .error err => .error err
        | .ok more => .ok (opened :: more)

def repairSegments (files : List SegmentFile) :
    Except LogError (List SegmentFile × List OpenSegment) :=
  let ordered := sortSegments files
  match ordered.getLast? with
  | none => .error .corruptHeader
  | some active =>
    match repairClosed ordered.dropLast with
    | .error err => .error err
    | .ok closedOpened =>
      match repairNamedActive active with
      | .error err => .error err
      | .ok (trimmed, activeOpened) =>
        let opened := closedOpened ++ [activeOpened]
        if chainOk (statesOf opened) then
          .ok (closedOpened.map (·.file) ++ [trimmed], opened)
        else
          .error (chainError (statesOf opened))

def findSegment : List OpenSegment → UInt64 → Nat
  | [], _ => 0
  | s :: rest, after =>
    if after.toNat < s.state.lastSeq.toNat then 0 else Nat.succ (findSegment rest after)

def readOpenSegments (opened : List OpenSegment) (after : UInt64) (limit : Nat) :
    Except LogError (List Event) :=
  match opened with
  | [] => .ok []
  | s :: rest =>
    if limit == 0 then
      .ok []
    else
      let startFrame := findStart s.index.entries after
      let frames := s.index.entries.drop startFrame
      match decodeIndexedTake (frames.length + 1) (seekSeq s.index startFrame)
          (seekTs s.index startFrame) s.file.bytes after limit frames with
      | .error err => .error err
      | .ok rows =>
        if rows.length == limit then
          .ok rows
        else
          match readOpenSegments rest after (limit - rows.length) with
          | .error err => .error err
          | .ok more => .ok (rows ++ more)

def segmentedReadAfter (opened : List OpenSegment) (after : UInt64) (limit : Nat) :
    Except LogError (List Event) :=
  if limit == 0 then
    .ok []
  else if after == seqMax then
    .ok []
  else
    readOpenSegments (opened.drop (findSegment opened after)) after limit

def readAfterSegments (files : List SegmentFile) (after : UInt64) (limit : Nat) :
    Except LogError (List Event) :=
  match openSegments files with
  | .error err => .error err
  | .ok opened => segmentedReadAfter opened after limit

def rotate (log : SegmentedLog) (activeState : LogState) : Except LogError SegmentedLog :=
  if !activeNonempty log then
    .error .corruptBody
  else
    match activeState.nextSeq with
    | none => .error .seqGap
    | some next =>
      .ok
        { closed := log.closed ++ [log.active]
          active := emptySegmentFile next
          maxSegmentBytes := log.maxSegmentBytes }

def appendActiveBytes (active : SegmentFile) (events : List Event) : SegmentFile :=
  { active with bytes := active.bytes ++ encodeFrame events }

def appendSegments (log : SegmentedLog) (inputs : List Input) : Except LogError SegmentedLog :=
  match decodeSegments (segmentFiles log) with
  | .error err => .error err
  | .ok flat =>
    match stepAppendBatch flat inputs with
    | .error err => .error err
    | .ok _ =>
      match flat.nextSeq with
      | none => .error .seqGap
      | some next =>
        let events := assignSeqs next inputs
        let frameLen := encodedFrameLen events
        if needsRotate log flat.nextSeq frameLen then
          match rotate log flat with
          | .error err => .error err
          | .ok rotated =>
            .ok { rotated with active := appendActiveBytes rotated.active events }
        else
          .ok { log with active := appendActiveBytes log.active events }

def encodedFile (s : LogState) : SegmentFile :=
  { fileSeq := s.firstSeq, bytes := encodeSegment s }

theorem wellFormed_seq (s : LogState) (h : wellFormed s = true) :
    s.firstSeq ≠ 0 ∧ seqsFrom s.firstSeq s.events = true ∧
      timestampsNondec none s.events = true := by
  simp [wellFormed, Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨h.1.1.1, h.1.2, h.2⟩

theorem streamScan_ok_decode (bs : Bytes) (s : LogState) (idx : FrameIndex)
    (h : streamScan bs = .ok (s, idx)) :
    decodeSegment bs = .ok s := by
  have href := stream_scan_refinement bs
  simp [scanState, h] at href
  exact href.symm

theorem streamScan_ok_wellFormed (bs : Bytes) (s : LogState) (idx : FrameIndex)
    (h : streamScan bs = .ok (s, idx)) :
    wellFormed s = true :=
  recovered_segment_wellFormed bs s (streamScan_ok_decode bs s idx h)

theorem decodeNamedSegment_wellFormed (f : SegmentFile) (opened : OpenSegment)
    (h : decodeNamedSegment f = .ok opened) :
    wellFormed opened.state = true ∧ opened.state.firstSeq = f.fileSeq := by
  unfold decodeNamedSegment at h
  cases hs : streamScan f.bytes with
  | error err =>
    simp [hs] at h
  | ok pair =>
    rcases pair with ⟨state, index⟩
    simp [hs] at h
    by_cases hne : state.firstSeq = f.fileSeq
    · simp [hne] at h
      cases h
      exact ⟨streamScan_ok_wellFormed f.bytes state index hs, hne⟩
    · simp [hne] at h

theorem openNamedSegments_wellFormed (files : List SegmentFile) (opened : List OpenSegment)
    (h : openNamedSegments files = .ok opened) :
    ∀ s ∈ statesOf opened, wellFormed s = true := by
  induction files generalizing opened with
  | nil =>
    simp [openNamedSegments] at h
    cases h
    simp [statesOf]
  | cons f rest ih =>
    simp [openNamedSegments] at h
    cases hd : decodeNamedSegment f with
    | error err =>
      simp [hd] at h
    | ok one =>
      simp [hd] at h
      cases hr : openNamedSegments rest with
      | error err =>
        simp [hr] at h
      | ok more =>
        simp [hr] at h
        cases h
        intro s hs
        simp [statesOf] at hs
        cases hs with
        | inl heq =>
          subst heq
          exact (decodeNamedSegment_wellFormed f one hd).1
        | inr hin =>
          exact ih more hr s (by simpa [statesOf] using hin)

theorem flattenBatches_append (s : LogState) (rest : List LogState) :
    flattenBatches (s :: rest) = s.batches ++ flattenBatches rest :=
  rfl

theorem flattenStates_events_cons (s : LogState) (rest : List LogState) :
    (flattenStates (s :: rest)).events = s.events ++ (flattenBatches rest).flatten := by
  simp [flattenStates, LogState.events, flattenBatches_append, List.flatten_append]

theorem flattenStates_events_nil :
    (flattenStates ([] : List LogState)).events = [] := by
  simp [flattenStates, emptyState, LogState.events]

theorem batchesNonempty_append (xs ys : List (List Event))
    (hx : batchesNonempty xs = true) (hy : batchesNonempty ys = true) :
    batchesNonempty (xs ++ ys) = true := by
  induction xs with
  | nil =>
    simpa using hy
  | cons x xs ih =>
    simp [batchesNonempty] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

theorem batchesNonempty_flattenBatches (states : List LogState)
    (h : ∀ s ∈ states, batchesNonempty s.batches = true) :
    batchesNonempty (flattenBatches states) = true := by
  induction states with
  | nil =>
    simp [flattenBatches, batchesNonempty]
  | cons s rest ih =>
    simp [flattenBatches]
    apply batchesNonempty_append
    · exact h s (by simp)
    · exact ih (fun t ht => h t (by simp [ht]))

theorem lastTsAfter_eq_lastTsOf (last : Option Int64) (events : List Event) :
    lastTsAfter last events = lastTsOf last events := by
  cases events with
  | nil =>
    simp [lastTsAfter, lastTsOf]
  | cons e es =>
    simp [lastTsAfter, lastTsOf, List.getLast?]

theorem timestampsNondec_none_of_ok (last : Int64) (events : List Event)
    (h : timestampsNondec none events = true)
    (hfirst :
      match events.head? with
      | some e => last.toInt ≤ e.timestamp.toInt
      | none => True) :
    timestampsNondec (some last) events = true := by
  cases events with
  | nil =>
    simp [timestampsNondec]
  | cons e es =>
    simp [List.head?] at hfirst
    simp [timestampsNondec] at h ⊢
    have hle : last.toInt ≤ e.timestamp.toInt := by
      omega
    exact ⟨hle, h⟩

theorem timestampsOk_head_ge (last : Int64) (events : List Event)
    (h : timestampsOk (some last) (events.map (·.timestamp)) = true) :
    match events.head? with
    | some e => last.toInt ≤ e.timestamp.toInt
    | none => True := by
  cases events with
  | nil =>
    trivial
  | cons e es =>
    simp [List.head?]
    simp [List.map, timestampsOk] at h
    exact h.1

theorem timestampChainOk_cons_flatten (last : Option Int64) (s : LogState) (rest : List LogState)
    (hs : timestampsNondec none s.events = true)
    (hchain : timestampChainOk last (s :: rest) = true)
    (hrest :
      timestampChainOk (lastTsAfter last s.events) rest = true →
        timestampsNondec (lastTsAfter last s.events) (flattenBatches rest).flatten = true) :
    timestampsNondec last (s.events ++ (flattenBatches rest).flatten) = true := by
  simp [timestampChainOk] at hchain
  have hts : timestampsOk last (s.events.map (·.timestamp)) = true := hchain.1
  have htail : timestampChainOk (lastTsAfter last s.events) rest = true := hchain.2
  have hs' : timestampsNondec last s.events = true := by
    cases last with
    | none =>
      simpa [timestampsOk_eq_nondec] using hts
    | some t =>
      have hhead := timestampsOk_head_ge t s.events hts
      exact timestampsNondec_none_of_ok t s.events hs hhead
  have hrestTs := hrest htail
  have hrestTs' :
      timestampsNondec (lastTsOf last s.events) (flattenBatches rest).flatten = true := by
    simpa [lastTsAfter_eq_lastTsOf] using hrestTs
  rw [timestampsNondec_append, hs', hrestTs']
  simp

theorem timestampChainOk_flatten (last : Option Int64) (states : List LogState)
    (hw : ∀ s ∈ states, timestampsNondec none s.events = true)
    (hchain : timestampChainOk last states = true) :
    timestampsNondec last (flattenBatches states).flatten = true := by
  induction states generalizing last with
  | nil =>
    cases last <;> simp [flattenBatches, timestampsNondec]
  | cons s rest ih =>
    have hs : timestampsNondec none s.events = true := hw s (by simp)
    have hrest : ∀ t ∈ rest, timestampsNondec none t.events = true :=
      fun t ht => hw t (by simp [ht])
    simp [flattenBatches]
    apply timestampChainOk_cons_flatten last s rest hs hchain
    intro htail
    exact ih (lastTsAfter last s.events) hrest htail

theorem nextSeq_none_rest_empty (expected : UInt64) (s : LogState) (rest : List LogState)
    (h : seqChainOk (some expected) (s :: rest) = true)
    (hn : s.nextSeq = none) :
    rest = [] := by
  simp [seqChainOk, hn] at h
  cases rest with
  | nil =>
    rfl
  | cons _ _ =>
    simp [seqChainOk] at h

theorem seqChainOk_flatten (expected : UInt64) (states : List LogState)
    (hw : ∀ s ∈ states, seqsFrom s.firstSeq s.events = true)
    (hchain : seqChainOk (some expected) states = true) :
    seqsFrom expected (flattenBatches states).flatten = true := by
  induction states generalizing expected with
  | nil =>
    simp [flattenBatches, seqsFrom]
  | cons s rest ih =>
    simp [seqChainOk] at hchain
    have hfirst : s.firstSeq = expected := hchain.1
    have hrest : seqChainOk s.nextSeq rest = true := hchain.2
    have hs : seqsFrom expected s.events = true := by
      simpa [hfirst] using hw s (by simp)
    have hrestSeqs : ∀ t ∈ rest, seqsFrom t.firstSeq t.events = true :=
      fun t ht => hw t (by simp [ht])
    simp [flattenBatches, List.flatten_append]
    have hs' : seqsFrom expected s.batches.flatten = true := by
      simpa [LogState.events] using hs
    rw [seqsFrom_append, hs']
    simp
    have hnext : nextAfterList expected s.events = s.nextSeq := by
      have := nextSeq_eq_nextAfterList s
      simpa [hfirst] using this.symm
    have hnext' : nextAfterList expected s.batches.flatten = s.nextSeq := by
      simpa [LogState.events] using hnext
    rw [hnext']
    cases hn : s.nextSeq with
    | none =>
      have : rest = [] := nextSeq_none_rest_empty expected s rest (by simpa [seqChainOk, hfirst] using hchain) hn
      subst this
      simp [flattenBatches]
    | some n =>
      have hrest' : seqChainOk (some n) rest = true := by
        simpa [hn] using hrest
      simpa [hn] using ih n hrestSeqs hrest'

theorem wellFormed_flatten_cons (s : LogState) (rest : List LogState)
    (hw : ∀ t ∈ s :: rest, wellFormed t = true)
    (hchain : chainOk (s :: rest) = true) :
    wellFormed (flattenStates (s :: rest)) = true := by
  simp [chainOk] at hchain
  have hseq1 : s.firstSeq = 1 := by
    simpa using hchain.1.1.1
  have hseq : seqChainOk (some 1) (s :: rest) = true := hchain.1.2
  have hts : timestampChainOk none (s :: rest) = true := hchain.2
  have hseqs : ∀ t ∈ s :: rest, seqsFrom t.firstSeq t.events = true :=
    fun t ht => (wellFormed_seq t (hw t ht)).2.1
  have htss : ∀ t ∈ s :: rest, timestampsNondec none t.events = true :=
    fun t ht => (wellFormed_seq t (hw t ht)).2.2
  have hbatches : ∀ t ∈ s :: rest, batchesNonempty t.batches = true := by
    intro t ht
    have := hw t ht
    simp [wellFormed, Bool.and_eq_true] at this
    exact this.1.1.2
  simp [wellFormed, flattenStates, Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp [hseq1]
  · simpa [flattenBatches] using batchesNonempty_flattenBatches (s :: rest) hbatches
  · simpa [LogState.events, hseq1] using seqChainOk_flatten 1 (s :: rest) hseqs hseq
  · simpa [LogState.events] using timestampChainOk_flatten none (s :: rest) htss hts

theorem chainOk_contiguous (states : List LogState) (h : chainOk states = true) :
    seqChainOk (some 1) states = true ∧ timestampChainOk none states = true := by
  cases states with
  | nil =>
    simp [chainOk] at h
  | cons s rest =>
    simp [chainOk] at h
    exact ⟨h.1.2, h.2⟩

theorem openNamedSegments_ok_states (files : List SegmentFile) (opened : List OpenSegment)
    (h : openNamedSegments files = .ok opened) :
    opened.map (·.file) = files := by
  induction files generalizing opened with
  | nil =>
    simp [openNamedSegments] at h
    cases h
    simp
  | cons f rest ih =>
    simp [openNamedSegments] at h
    cases hd : decodeNamedSegment f with
    | error err =>
      simp [hd] at h
    | ok one =>
      simp [hd] at h
      cases hr : openNamedSegments rest with
      | error err =>
        simp [hr] at h
      | ok more =>
        simp [hr] at h
        cases h
        have hf : one.file = f := by
          unfold decodeNamedSegment at hd
          cases hs : streamScan f.bytes with
          | error err =>
            simp [hs] at hd
          | ok pair =>
            rcases pair with ⟨state, index⟩
            simp [hs] at hd
            by_cases hne : state.firstSeq = f.fileSeq
            · simp [hne] at hd
              cases hd
              rfl
            · simp [hne] at hd
        simp [hf, ih more hr]

theorem openNamedSegments_length (files : List SegmentFile) (opened : List OpenSegment)
    (h : openNamedSegments files = .ok opened) :
    opened.length = files.length := by
  have := openNamedSegments_ok_states files opened h
  simpa using congrArg List.length this

theorem openSegments_ok (files : List SegmentFile) (opened : List OpenSegment)
    (h : openSegments files = .ok opened) :
    chainOk (statesOf opened) = true ∧
      (∀ s ∈ statesOf opened, wellFormed s = true) ∧
        statesOf opened ≠ [] := by
  unfold openSegments at h
  cases hs : sortSegments files with
  | nil =>
    simp [hs] at h
  | cons f rest =>
    simp [hs] at h
    cases hn : openNamedSegments (f :: rest) with
    | error err =>
      simp [hn] at h
    | ok opened' =>
      simp [hn] at h
      split at h
      · rename_i hc
        cases h
        have hw := openNamedSegments_wellFormed (f :: rest) opened hn
        have hlen := openNamedSegments_length (f :: rest) opened hn
        refine ⟨hc, hw, ?_⟩
        intro hz
        have : opened.length = 0 := by
          simpa [statesOf] using congrArg List.length hz
        simp [hlen] at this
      · cases h

def openedStates (files : List SegmentFile) : List LogState :=
  match openSegments files with
  | .ok opened => statesOf opened
  | .error _ => []

theorem segments_decode_refinement (files : List SegmentFile) (s : LogState)
    (h : decodeSegments files = .ok s) :
    wellFormed s = true ∧
      seqChainOk (some 1) (openedStates files) = true ∧
        timestampChainOk none (openedStates files) = true ∧
          s = flattenStates (openedStates files) := by
  unfold decodeSegments at h
  cases ho : openSegments files with
  | error err =>
    simp [ho] at h
  | ok opened =>
    simp [ho] at h
    cases h
    have hok := openSegments_ok files opened ho
    cases hst : statesOf opened with
    | nil =>
      exact (hok.2.2 hst).elim
    | cons st rest =>
      have hw' : ∀ t ∈ st :: rest, wellFormed t = true := by
        simpa [hst] using hok.2.1
      have hchain' : chainOk (st :: rest) = true := by
        simpa [hst] using hok.1
      have hwf := wellFormed_flatten_cons st rest hw' hchain'
      have hc := chainOk_contiguous (st :: rest) hchain'
      simp [openedStates, ho, hst, hc.1, hc.2]
      simpa [flattenStates] using hwf

theorem readIndexedSegment_eq (s : OpenSegment) (after : UInt64) (limit : Nat) :
    (let startFrame := findStart s.index.entries after
      let frames := s.index.entries.drop startFrame
      decodeIndexedTake (frames.length + 1) (seekSeq s.index startFrame)
        (seekTs s.index startFrame) s.file.bytes after limit frames) =
      indexedReadAfter s.file.bytes s.index after limit :=
  rfl

theorem lastSeq_nil (s : LogState) (h : s.events = []) :
    s.lastSeq = s.firstSeq - 1 := by
  simp [LogState.lastSeq, h]

theorem lastSeq_cons (s : LogState) (last : Event) (h : s.events.getLast? = some last) :
    s.lastSeq = last.seq := by
  simp [LogState.lastSeq, h]

theorem wellFormed_seq_le_last (s : LogState) (ev : Event)
    (hw : wellFormed s = true)
    (hev : ev ∈ s.events) :
    ev.seq.toNat ≤ s.lastSeq.toNat := by
  have hseqs := (wellFormed_seq s hw).2.1
  cases hlast : s.events.getLast? with
  | none =>
    have : s.events = [] := List.getLast?_eq_none_iff.mp hlast
    simp [this] at hev
  | some last =>
    have hle := seqsFrom_mem_le_last s.firstSeq s.events last ev hlast hseqs hev
    simpa [lastSeq_cons s last hlast] using hle

theorem filter_after_nil (events : List Event) (after : UInt64)
    (h : ∀ ev ∈ events, ev.seq.toNat ≤ after.toNat) :
    (events.filter fun e => after.toNat < e.seq.toNat) = [] := by
  induction events with
  | nil =>
    simp
  | cons e es ih =>
    have he : e.seq.toNat ≤ after.toNat := h e (by simp)
    have hrest : ∀ ev ∈ es, ev.seq.toNat ≤ after.toNat := fun ev hev => h ev (by simp [hev])
    have hn : ¬ after.toNat < e.seq.toNat := by
      omega
    simp [hn, ih hrest]

theorem filter_after_le_last (s : LogState) (after : UInt64)
    (hw : wellFormed s = true)
    (hle : s.lastSeq.toNat ≤ after.toNat) :
    (s.events.filter fun e => after.toNat < e.seq.toNat) = [] :=
  filter_after_nil s.events after (fun ev hev =>
    Nat.le_trans (wellFormed_seq_le_last s ev hw hev) hle)

theorem c1ReadAfter_le_last (s : LogState) (after : UInt64) (limit : Nat)
    (hw : wellFormed s = true)
    (hle : s.lastSeq.toNat ≤ after.toNat) :
    c1ReadAfter s after limit = [] := by
  simp [c1ReadAfter, filter_after_le_last s after hw hle]

theorem c1ReadAfter_zero (s : LogState) (after : UInt64) :
    c1ReadAfter s after 0 = [] := by
  simp [c1ReadAfter]

theorem seq_toNat_le_max (seq : UInt64) : seq.toNat ≤ seqMax.toNat := by
  have := UInt64.toNat_lt seq
  simp [seqMax]
  omega

theorem c1ReadAfter_seqMax (s : LogState) (limit : Nat) :
    c1ReadAfter s seqMax limit = [] := by
  have hnil :
      (s.events.filter fun e => seqMax.toNat < e.seq.toNat) = [] :=
    filter_after_nil s.events seqMax (fun ev _ => seq_toNat_le_max ev.seq)
  simp [c1ReadAfter, hnil]

theorem flattenStates_events (states : List LogState) :
    (flattenStates states).events =
      match states with
      | [] => []
      | _ :: _ => (flattenBatches states).flatten := by
  cases states with
  | nil =>
    simp [flattenStates, emptyState, LogState.events]
  | cons s rest =>
    simp [flattenStates, LogState.events]

theorem filter_flatten_batches (batches : List (List Event)) (after : UInt64) :
    (batches.flatten.filter fun e => after.toNat < e.seq.toNat) =
      (batches.map fun batch => batch.filter fun e => after.toNat < e.seq.toNat).flatten := by
  induction batches with
  | nil =>
    simp
  | cons b bs ih =>
    simp [List.flatten, List.filter_append, ih]

theorem flattenBatches_map_filter (states : List LogState) (after : UInt64) :
    ((flattenBatches states).map fun batch => batch.filter fun e => after.toNat < e.seq.toNat) =
      states.flatMap fun s => s.batches.map fun batch => batch.filter fun e => after.toNat < e.seq.toNat := by
  induction states with
  | nil =>
    simp [flattenBatches]
  | cons s rest ih =>
    simp [flattenBatches, List.map_append, ih]

theorem flattenBatches_filter (states : List LogState) (after : UInt64) :
    ((flattenBatches states).flatten.filter fun e => after.toNat < e.seq.toNat) =
      (states.map fun s => s.events.filter fun e => after.toNat < e.seq.toNat).flatten := by
  induction states with
  | nil =>
    simp [flattenBatches]
  | cons s rest ih =>
    simp [flattenBatches, List.flatten_append, List.filter_append, LogState.events, ih]

theorem flattenStates_filter (states : List LogState) (after : UInt64) :
    ((flattenStates states).events.filter fun e => after.toNat < e.seq.toNat) =
      (states.map fun s => s.events.filter fun e => after.toNat < e.seq.toNat).flatten := by
  cases states with
  | nil =>
    simp [flattenStates, emptyState, LogState.events]
  | cons s rest =>
    simpa [flattenStates, LogState.events] using flattenBatches_filter (s :: rest) after

theorem c1ReadAfter_flatten_cons (s : LogState) (rest : List LogState) (after : UInt64)
    (limit : Nat) :
    c1ReadAfter (flattenStates (s :: rest)) after limit =
      ((s.events.filter fun e => after.toNat < e.seq.toNat) ++
          ((flattenStates rest).events.filter fun e => after.toNat < e.seq.toNat)).take
        limit := by
  simp [c1ReadAfter, flattenStates_filter, List.filter_append]

theorem take_append_limit (xs ys : List Event) (limit : Nat) :
    (xs ++ ys).take limit = xs.take limit ++ ys.take (limit - (xs.take limit).length) := by
  rw [List.take_append]
  by_cases h : xs.length ≤ limit
  · have htake : xs.take limit = xs := List.take_of_length_le h
    have hlen : (xs.take limit).length = xs.length := by
      simp [htake]
    simp [htake, hlen]
  · have hlt : limit < xs.length := Nat.lt_of_not_ge h
    have hlen : (xs.take limit).length = limit := by
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
    have hsub : limit - xs.length = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    simp [hlen, hsub]

theorem encoded_streamScan (s : LogState)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true) :
    streamScan (encodeSegment s) =
      .ok
        (s,
          { firstSeq := s.firstSeq
            entries := entriesOf (some s.firstSeq) none headerLen s.batches
            tail := indexTail s.firstSeq s.batches (encodeSegment s).length }) :=
  streamScan_encode s hseq hok

theorem decodeNamed_encoded (s : LogState)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true) :
    decodeNamedSegment (encodedFile s) =
      .ok
        { file := encodedFile s
          state := s
          index :=
            { firstSeq := s.firstSeq
              entries := entriesOf (some s.firstSeq) none headerLen s.batches
              tail := indexTail s.firstSeq s.batches (encodeSegment s).length } } := by
  have hscan := encoded_streamScan s hseq hok
  simp [decodeNamedSegment, encodedFile, hscan]

theorem indexedRead_encoded (s : LogState) (after : UInt64) (limit : Nat)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true) :
    indexedReadAfter (encodeSegment s)
        { firstSeq := s.firstSeq
          entries := entriesOf (some s.firstSeq) none headerLen s.batches
          tail := indexTail s.firstSeq s.batches (encodeSegment s).length }
        after limit =
      .ok (c1ReadAfter s after limit) := by
  have href := indexed_readAfter_refinement s after limit hseq hok
  have hscan := encoded_streamScan s hseq hok
  simp [streamReadAfter, hscan] at href
  exact href

theorem findSegment_le (opened : List OpenSegment) (after : UInt64) :
    findSegment opened after ≤ opened.length := by
  induction opened with
  | nil =>
    simp [findSegment]
  | cons s rest ih =>
    simp [findSegment]
    split
    · omega
    · exact Nat.succ_le_succ ih

theorem findSegment_zero_of_lt (s : OpenSegment) (rest : List OpenSegment) (after : UInt64)
    (h : after.toNat < s.state.lastSeq.toNat) :
    findSegment (s :: rest) after = 0 := by
  simp [findSegment, h]

theorem findSegment_succ_of_ge (s : OpenSegment) (rest : List OpenSegment) (after : UInt64)
    (h : ¬ after.toNat < s.state.lastSeq.toNat) :
    findSegment (s :: rest) after = Nat.succ (findSegment rest after) := by
  simp [findSegment, h]

theorem drop_findSegment_cons_ge (s : OpenSegment) (rest : List OpenSegment) (after : UInt64)
    (h : ¬ after.toNat < s.state.lastSeq.toNat) :
    (s :: rest).drop (findSegment (s :: rest) after) = rest.drop (findSegment rest after) := by
  simp [findSegment_succ_of_ge s rest after h]

theorem openNamed_encoded (states : List LogState)
    (hseq : ∀ s ∈ states, s.firstSeq ≠ 0)
    (hok : ∀ s ∈ states, batchChainOk (some s.firstSeq) none s.batches = true) :
    openNamedSegments (states.map encodedFile) =
      .ok
        (states.map fun s =>
          { file := encodedFile s
            state := s
            index :=
              { firstSeq := s.firstSeq
                entries := entriesOf (some s.firstSeq) none headerLen s.batches
                tail := indexTail s.firstSeq s.batches (encodeSegment s).length } }) := by
  induction states with
  | nil =>
    simp [openNamedSegments]
  | cons s rest ih =>
    have hs := hseq s (by simp)
    have ho := hok s (by simp)
    have hrestSeq : ∀ t ∈ rest, t.firstSeq ≠ 0 := fun t ht => hseq t (by simp [ht])
    have hrestOk : ∀ t ∈ rest, batchChainOk (some t.firstSeq) none t.batches = true :=
      fun t ht => hok t (by simp [ht])
    simp [openNamedSegments, decodeNamed_encoded s hs ho, ih hrestSeq hrestOk]

def encodedIndex (s : LogState) : FrameIndex :=
  { firstSeq := s.firstSeq
    entries := entriesOf (some s.firstSeq) none headerLen s.batches
    tail := indexTail s.firstSeq s.batches (encodeSegment s).length }

def encodedOpen (s : LogState) : OpenSegment :=
  { file := encodedFile s, state := s, index := encodedIndex s }

theorem encodedOpen_eq (s : LogState)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true) :
    decodeNamedSegment (encodedFile s) = .ok (encodedOpen s) := by
  simpa [encodedOpen, encodedIndex] using decodeNamed_encoded s hseq hok

theorem openNamed_encodedOpen (states : List LogState)
    (hseq : ∀ s ∈ states, s.firstSeq ≠ 0)
    (hok : ∀ s ∈ states, batchChainOk (some s.firstSeq) none s.batches = true) :
    openNamedSegments (states.map encodedFile) = .ok (states.map encodedOpen) := by
  have h := openNamed_encoded states hseq hok
  have hmap :
      states.map encodedOpen =
        states.map fun s =>
          { file := encodedFile s
            state := s
            index :=
              { firstSeq := s.firstSeq
                entries := entriesOf (some s.firstSeq) none headerLen s.batches
                tail := indexTail s.firstSeq s.batches (encodeSegment s).length } } := by
    induction states with
    | nil =>
      rfl
    | cons s rest ih =>
      simp [encodedOpen, encodedIndex, ih]
  simpa [hmap] using h

theorem c1_length_eq_limit_of_full (s : LogState) (after : UInt64) (limit : Nat)
    (h : (c1ReadAfter s after limit).length = limit) :
    limit ≤ (s.events.filter fun e => after.toNat < e.seq.toNat).length := by
  simp [c1ReadAfter, List.length_take] at h
  omega

theorem c1_eq_filter_of_short (s : LogState) (after : UInt64) (limit : Nat)
    (h : (c1ReadAfter s after limit).length ≠ limit) :
    c1ReadAfter s after limit = s.events.filter fun e => after.toNat < e.seq.toNat := by
  have hle : (s.events.filter fun e => after.toNat < e.seq.toNat).length ≤ limit := by
    simp [c1ReadAfter, List.length_take] at h
    omega
  simp [c1ReadAfter, List.take_of_length_le hle]

theorem readOpen_encoded (states : List LogState) (after : UInt64) (limit : Nat)
    (hseq : ∀ s ∈ states, s.firstSeq ≠ 0)
    (hok : ∀ s ∈ states, batchChainOk (some s.firstSeq) none s.batches = true) :
    readOpenSegments (states.map encodedOpen) after limit =
      .ok (c1ReadAfter (flattenStates states) after limit) := by
  induction states generalizing limit with
  | nil =>
    simp [readOpenSegments, flattenStates, emptyState, c1ReadAfter, LogState.events]
  | cons s rest ih =>
    by_cases hlim : limit = 0
    · subst hlim
      simp [readOpenSegments, c1ReadAfter_zero]
    · have hs := hseq s (by simp)
      have ho := hok s (by simp)
      have hrestSeq : ∀ t ∈ rest, t.firstSeq ≠ 0 := fun t ht => hseq t (by simp [ht])
      have hrestOk : ∀ t ∈ rest, batchChainOk (some t.firstSeq) none t.batches = true :=
        fun t ht => hok t (by simp [ht])
      have hread := indexedRead_encoded s after limit hs ho
      have hidxeq := readIndexedSegment_eq (encodedOpen s) after limit
      simp [encodedOpen, encodedFile, encodedIndex] at hidxeq
      simp [readOpenSegments, encodedOpen, encodedFile, encodedIndex, hlim]
      rw [hidxeq, hread]
      simp
      by_cases hfull : (c1ReadAfter s after limit).length = limit
      · simp [hfull]
        have hge := c1_length_eq_limit_of_full s after limit hfull
        rw [c1ReadAfter_flatten_cons, take_append_limit]
        simp [c1ReadAfter]
        have hmin :
            min limit (s.events.filter fun e => after.toNat < e.seq.toNat).length = limit :=
          Nat.min_eq_left hge
        have hrem :
            limit - min limit (s.events.filter fun e => after.toNat < e.seq.toNat).length = 0 := by
          simp [hmin]
        simp [hrem]
      · simp [hfull]
        have ih' := ih (limit - (c1ReadAfter s after limit).length) hrestSeq hrestOk
        rw [ih']
        simp
        rw [c1ReadAfter_flatten_cons, take_append_limit]
        have hshort := c1_eq_filter_of_short s after limit hfull
        have hle : (s.events.filter fun e => after.toNat < e.seq.toNat).length ≤ limit := by
          simp [c1ReadAfter, List.length_take] at hfull
          omega
        simp [c1ReadAfter, hshort, List.take_of_length_le hle]

theorem statesOf_encodedOpen (states : List LogState) :
    statesOf (states.map encodedOpen) = states := by
  induction states with
  | nil =>
    simp [statesOf]
  | cons s rest ih =>
    unfold statesOf
    simp [encodedOpen]
    simpa [statesOf] using ih

theorem drop_map_encoded (states : List LogState) (n : Nat) :
    (states.map encodedOpen).drop n = (states.drop n).map encodedOpen := by
  induction states generalizing n with
  | nil =>
    simp
  | cons s rest ih =>
    cases n with
    | zero =>
      simp
    | succ n =>
      exact ih n

theorem segmentedReadAfter_eq_readOpen (opened : List OpenSegment) (after : UInt64) (limit : Nat)
    (hlim : limit ≠ 0) (hmax : after ≠ seqMax) :
    segmentedReadAfter opened after limit =
      readOpenSegments (opened.drop (findSegment opened after)) after limit := by
  have hlim' : (limit == 0) = false := by
    simp [hlim]
  have hmax' : (after == seqMax) = false := by
    simp [hmax]
  simp [segmentedReadAfter, hlim', hmax']

theorem findSegment_skip_all_encoded (states : List LogState) (after : UInt64)
    (hskip : ∀ s ∈ states, ¬ after.toNat < s.lastSeq.toNat) :
    findSegment (states.map encodedOpen) after = states.length := by
  induction states with
  | nil =>
    simp [findSegment]
  | cons s rest ih =>
    have hs : ¬ after.toNat < s.lastSeq.toNat := hskip s (by simp)
    have hrest : ∀ t ∈ rest, ¬ after.toNat < t.lastSeq.toNat := fun t ht => hskip t (by simp [ht])
    simp [encodedOpen, findSegment, hs, ih hrest]

theorem c1ReadAfter_drop_skip (states : List LogState) (after : UInt64) (limit : Nat)
    (hw : ∀ s ∈ states, wellFormed s = true) :
    c1ReadAfter (flattenStates states) after limit =
      c1ReadAfter (flattenStates (states.drop (findSegment (states.map encodedOpen) after))) after
        limit := by
  induction states with
  | nil =>
    simp [findSegment, flattenStates, c1ReadAfter, emptyState, LogState.events]
  | cons s rest ih =>
    by_cases hlt : after.toNat < s.lastSeq.toNat
    · simp [encodedOpen, findSegment, hlt]
    · have hle : s.lastSeq.toNat ≤ after.toNat := Nat.le_of_not_gt hlt
      have hs : wellFormed s = true := hw s (by simp)
      have hnil := filter_after_le_last s after hs hle
      have hrestW : ∀ t ∈ rest, wellFormed t = true := fun t ht => hw t (by simp [ht])
      have ih' := ih hrestW
      simp [encodedOpen, findSegment, hlt]
      have hflat :
          ((flattenStates (s :: rest)).events.filter fun e => after.toNat < e.seq.toNat) =
            ((flattenStates rest).events.filter fun e => after.toNat < e.seq.toNat) := by
        simp [flattenStates_filter, hnil]
      simp [c1ReadAfter, hflat]
      simpa [c1ReadAfter] using ih'

theorem segmentedReadAfter_encoded (states : List LogState) (after : UInt64) (limit : Nat)
    (hseq : ∀ s ∈ states, s.firstSeq ≠ 0)
    (hok : ∀ s ∈ states, batchChainOk (some s.firstSeq) none s.batches = true)
    (hw : ∀ s ∈ states, wellFormed s = true) :
    segmentedReadAfter (states.map encodedOpen) after limit =
      .ok (c1ReadAfter (flattenStates states) after limit) := by
  by_cases hlim : limit = 0
  · subst hlim
    simp [segmentedReadAfter, c1ReadAfter_zero]
  · by_cases hmax : after = seqMax
    · subst hmax
      simp [segmentedReadAfter, hlim, c1ReadAfter_seqMax]
    · rw [segmentedReadAfter_eq_readOpen (states.map encodedOpen) after limit hlim hmax]
      rw [drop_map_encoded]
      have hseq' :
          ∀ s ∈ states.drop (findSegment (states.map encodedOpen) after), s.firstSeq ≠ 0 :=
        fun s hs => hseq s (List.mem_of_mem_drop hs)
      have hok' :
          ∀ s ∈ states.drop (findSegment (states.map encodedOpen) after),
            batchChainOk (some s.firstSeq) none s.batches = true :=
        fun s hs => hok s (List.mem_of_mem_drop hs)
      rw [readOpen_encoded _ after limit hseq' hok']
      simp [c1ReadAfter_drop_skip states after limit hw]

theorem sortSegments_one (f : SegmentFile) : sortSegments [f] = [f] :=
  rfl

theorem open_encoded_states (states : List LogState)
    (hne : states ≠ [])
    (hsort : sortSegments (states.map encodedFile) = states.map encodedFile)
    (hseq : ∀ s ∈ states, s.firstSeq ≠ 0)
    (hok : ∀ s ∈ states, batchChainOk (some s.firstSeq) none s.batches = true)
    (hchain : chainOk states = true) :
    openSegments (states.map encodedFile) = .ok (states.map encodedOpen) := by
  have hnamed := openNamed_encodedOpen states hseq hok
  have hstates := statesOf_encodedOpen states
  cases states with
  | nil =>
    exact (hne rfl).elim
  | cons s rest =>
    have hsort' :
        sortSegments (encodedFile s :: rest.map encodedFile) =
          encodedFile s :: rest.map encodedFile := by
      simpa using hsort
    have hnamed' :
        openNamedSegments (encodedFile s :: rest.map encodedFile) =
          .ok (encodedOpen s :: rest.map encodedOpen) := by
      simpa using hnamed
    have hstates' : statesOf (encodedOpen s :: rest.map encodedOpen) = s :: rest := by
      simpa using hstates
    simp [openSegments, hsort', hnamed', hstates', hchain]

theorem cross_segment_readAfter_refinement (states : List LogState) (after : UInt64) (limit : Nat)
    (hne : states ≠ [])
    (hsort : sortSegments (states.map encodedFile) = states.map encodedFile)
    (hseq : ∀ s ∈ states, s.firstSeq ≠ 0)
    (hok : ∀ s ∈ states, batchChainOk (some s.firstSeq) none s.batches = true)
    (hw : ∀ s ∈ states, wellFormed s = true)
    (hchain : chainOk states = true) :
    readAfterSegments (states.map encodedFile) after limit =
      .ok (c1ReadAfter (flattenStates states) after limit) := by
  have hopen := open_encoded_states states hne hsort hseq hok hchain
  have hread := segmentedReadAfter_encoded states after limit hseq hok hw
  simp [readAfterSegments, hopen, hread]

theorem encodeSegment_append_frame (s : LogState) (events : List Event) :
    encodeSegment { s with batches := s.batches ++ [events] } =
      encodeSegment s ++ encodeFrame events := by
  simp [encodeSegment, encodeBatches_append_one]

theorem streamScan_append_encode (s : LogState) (events : List Event) :
    streamScan (encodeSegment s ++ encodeFrame events) =
      streamScan (encodeSegment { s with batches := s.batches ++ [events] }) := by
  simp [encodeSegment_append_frame]

theorem decode_append_encode (s : LogState) (events : List Event)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none (s.batches ++ [events]) = true) :
    decodeNamedSegment
        { fileSeq := s.firstSeq
          bytes := encodeSegment s ++ encodeFrame events } =
      .ok (encodedOpen { s with batches := s.batches ++ [events] }) := by
  have hscan :=
    encoded_streamScan { s with batches := s.batches ++ [events] } hseq hok
  have hbytes :
      encodeSegment s ++ encodeFrame events =
        encodeSegment { s with batches := s.batches ++ [events] } :=
    (encodeSegment_append_frame s events).symm
  simp [decodeNamedSegment, encodedOpen, encodedIndex, encodedFile, hbytes, hscan]

theorem flatten_events_append_active (closed : List LogState) (active : LogState)
    (events : List Event) :
    (flattenStates (closed ++ [{ active with batches := active.batches ++ [events] }])).events =
      (flattenStates (closed ++ [active])).events ++ events := by
  cases closed with
  | nil =>
    simp [flattenStates, flattenBatches, LogState.events, List.flatten_append]
  | cons s rest =>
    simp [flattenStates, flattenBatches, LogState.events, List.flatten_append]
    induction rest generalizing s with
    | nil =>
      simp [flattenBatches]
    | cons t ts ih =>
      simp [flattenBatches, ih t]

theorem flatten_append_empty_active (closed : List LogState) (active : LogState) (next : UInt64) :
    flattenStates (closed ++ [active, { firstSeq := next, batches := [] }]) =
      flattenStates (closed ++ [active]) := by
  cases closed with
  | nil =>
    simp [flattenStates, flattenBatches]
  | cons s rest =>
    simp [flattenStates, flattenBatches]
    induction rest generalizing s with
    | nil =>
      simp [flattenBatches]
    | cons t ts ih =>
      simp [flattenBatches, ih t]

theorem seqChainOk_snoc_empty (expected : UInt64) (states : List LogState) (next : UInt64)
    (hchain : seqChainOk (some expected) states = true)
    (hne : states ≠ [])
    (hnext : (states.getLast hne).nextSeq = some next) :
    seqChainOk (some expected) (states ++ [{ firstSeq := next, batches := [] }]) = true := by
  induction states generalizing expected with
  | nil =>
    cases hne rfl
  | cons s rest ih =>
    simp [seqChainOk] at hchain ⊢
    refine ⟨hchain.1, ?_⟩
    cases rest with
    | nil =>
      have hs : s.nextSeq = some next := by
        simpa using hnext
      simp [seqChainOk, hs]
    | cons t ts =>
      cases hns : s.nextSeq with
      | none =>
        simp [hns, seqChainOk] at hchain
      | some n =>
        have hne' : t :: ts ≠ [] := by simp
        have hlast : (s :: t :: ts).getLast hne = (t :: ts).getLast hne' := by
          simp [List.getLast]
        have hchain' : seqChainOk (some n) (t :: ts) = true := by
          simpa [hns] using hchain.2
        have := ih n hchain' hne' (by simpa [hlast] using hnext)
        simpa [seqChainOk, hns] using this

theorem timestampChainOk_snoc_empty (last : Option Int64) (states : List LogState) :
    timestampChainOk last (states ++ [{ firstSeq := 1, batches := [] }]) =
      timestampChainOk last states := by
  induction states generalizing last with
  | nil =>
    simp [timestampChainOk, LogState.events, timestampsOk]
  | cons s rest ih =>
    simp [timestampChainOk, ih]

theorem closedNonempty_append_nonempty (states : List LogState) (active : LogState)
    (h : closedNonempty states = true)
    (hne : active.batches ≠ []) :
    closedNonempty (states ++ [active]) = true := by
  induction states with
  | nil =>
    simp [closedNonempty, hne]
  | cons s rest ih =>
    simp [closedNonempty] at h ⊢
    exact ⟨h.1, ih h.2⟩

theorem rotate_closed_prefix (log log' : SegmentedLog) (activeState : LogState)
    (h : rotate log activeState = .ok log') :
    log'.closed.take log.closed.length = log.closed ∧
      log'.closed = log.closed ++ [log.active] ∧
        log'.maxSegmentBytes = log.maxSegmentBytes := by
  unfold rotate at h
  split at h
  · cases h
  · cases hnext : activeState.nextSeq with
    | none =>
      simp [hnext] at h
    | some next =>
      simp [hnext] at h
      cases h
      simp

theorem rotate_opens_empty_active (log log' : SegmentedLog) (activeState : LogState)
    (next : UInt64)
    (h : rotate log activeState = .ok log')
    (hnext : activeState.nextSeq = some next) :
    log'.active = emptySegmentFile next ∧ fileValidBytes log'.active = headerLen := by
  unfold rotate at h
  split at h
  · cases h
  · simp [hnext] at h
    cases h
    simp [emptySegmentFile, fileValidBytes, encodeHeader_length, headerLen]

theorem rotation_preserves_state (log log' : SegmentedLog) (activeState : LogState)
    (closed : List LogState) (active : LogState) (next : UInt64)
    (hrot : rotate log activeState = .ok log')
    (hnext : activeState.nextSeq = some next)
    (hlog : log.closed = closed.map encodedFile)
    (hactive : log.active = encodedFile active)
    (hne : closed ++ [active] ≠ [])
    (hsort : sortSegments ((closed ++ [active]).map encodedFile) =
      (closed ++ [active]).map encodedFile)
    (hseq : ∀ s ∈ closed ++ [active], s.firstSeq ≠ 0)
    (hok : ∀ s ∈ closed ++ [active], batchChainOk (some s.firstSeq) none s.batches = true)
    (hchain : chainOk (closed ++ [active]) = true)
    (hnext0 : next ≠ 0)
    (hemptyOk : batchChainOk (some next) none ([] : List (List Event)) = true)
    (hchain' : chainOk (closed ++ [active, { firstSeq := next, batches := [] }]) = true)
    (hsort' :
      sortSegments ((closed ++ [active]).map encodedFile ++ [emptySegmentFile next]) =
        (closed ++ [active]).map encodedFile ++ [emptySegmentFile next]) :
    log'.closed.take log.closed.length = log.closed ∧
      decodeSegments (segmentFiles log) = .ok (flattenStates (closed ++ [active])) ∧
        decodeSegments (segmentFiles log') =
          .ok (flattenStates (closed ++ [active])) ∧
          wellFormed (flattenStates (closed ++ [active])) = true := by
  have hp := rotate_closed_prefix log log' activeState hrot
  have hempty := rotate_opens_empty_active log log' activeState next hrot hnext
  have hdec := open_encoded_states (closed ++ [active]) hne hsort hseq hok hchain
  have hdec' :
      decodeSegments (segmentFiles log) = .ok (flattenStates (closed ++ [active])) := by
    have hfiles : segmentFiles log = (closed ++ [active]).map encodedFile := by
      simp [segmentFiles, hlog, hactive, encodedFile]
    rw [hfiles]
    have hmap :
        (closed ++ [active]).map encodedFile =
          closed.map encodedFile ++ [encodedFile active] := by
      simp
    have hdecMap :
        openSegments (closed.map encodedFile ++ [encodedFile active]) =
          .ok ((closed ++ [active]).map encodedOpen) := by
      simpa [hmap] using hdec
    have hstates :
        statesOf (closed.map encodedOpen ++ [encodedOpen active]) = closed ++ [active] := by
      simpa [List.map_append] using statesOf_encodedOpen (closed ++ [active])
    simp [decodeSegments, hdecMap, hstates]
  have hwf := segments_decode_refinement (segmentFiles log) (flattenStates (closed ++ [active])) hdec'
  have hfiles' :
      segmentFiles log' =
        (closed ++ [active]).map encodedFile ++ [emptySegmentFile next] := by
    simp [segmentFiles, hp.2.1, hempty.1, hlog, hactive, encodedFile]
  have hemptyFile : encodedFile { firstSeq := next, batches := [] } = emptySegmentFile next := by
    simp [encodedFile, emptySegmentFile, encodeSegment, encodeBatches]
  have hseq' :
      ∀ s ∈ closed ++ [active, { firstSeq := next, batches := [] }], s.firstSeq ≠ 0 := by
    intro s hs
    simp [List.mem_append, List.mem_cons, List.mem_singleton] at hs
    rcases hs with hin | heq | heq
    · exact hseq s (by simp [List.mem_append, hin])
    · subst heq
      exact hseq s (by simp)
    · subst heq
      exact hnext0
  have hok' :
      ∀ s ∈ closed ++ [active, { firstSeq := next, batches := [] }],
        batchChainOk (some s.firstSeq) none s.batches = true := by
    intro s hs
    simp [List.mem_append, List.mem_cons, List.mem_singleton] at hs
    rcases hs with hin | heq | heq
    · exact hok s (by simp [List.mem_append, hin])
    · subst heq
      exact hok s (by simp)
    · subst heq
      exact hemptyOk
  have hne' : closed ++ [active, { firstSeq := next, batches := [] }] ≠ [] := by
    simp
  have hsort'' :
      sortSegments ((closed ++ [active, { firstSeq := next, batches := [] }]).map encodedFile) =
        (closed ++ [active, { firstSeq := next, batches := [] }]).map encodedFile := by
    simpa [hemptyFile] using hsort'
  have hopen' :=
    open_encoded_states (closed ++ [active, { firstSeq := next, batches := [] }]) hne' hsort''
      hseq' hok' hchain'
  have hdec'' :
      decodeSegments (segmentFiles log') =
        .ok (flattenStates (closed ++ [active, { firstSeq := next, batches := [] }])) := by
    rw [hfiles']
    have hmap :
        (closed ++ [active]).map encodedFile ++ [emptySegmentFile next] =
          (closed ++ [active, { firstSeq := next, batches := [] }]).map encodedFile := by
      simp [hemptyFile]
    rw [hmap]
    have hopenMap :
        openSegments
            (closed.map encodedFile ++
              [encodedFile active, encodedFile { firstSeq := next, batches := [] }]) =
          .ok
            ((closed ++ [active, { firstSeq := next, batches := [] }]).map encodedOpen) := by
      simpa [List.map_append] using hopen'
    have hstates :
        statesOf
            (closed.map encodedOpen ++
              [encodedOpen active, encodedOpen { firstSeq := next, batches := [] }]) =
          closed ++ [active, { firstSeq := next, batches := [] }] := by
      simpa [List.map_append] using
        statesOf_encodedOpen (closed ++ [active, { firstSeq := next, batches := [] }])
    simp [decodeSegments, hopenMap, hstates]
  have hflat := flatten_append_empty_active closed active next
  refine ⟨hp.1, hdec', ?_, hwf.1⟩
  simpa [hflat] using hdec''

theorem rotation_preserves_readAfter
    (log log' : SegmentedLog) (activeState : LogState)
    (closed : List LogState) (active : LogState) (next : UInt64)
    (after : UInt64) (limit : Nat)
    (hrot : rotate log activeState = .ok log')
    (hnext : activeState.nextSeq = some next)
    (hlog : log.closed = closed.map encodedFile)
    (hactive : log.active = encodedFile active)
    (hne : closed ++ [active] ≠ [])
    (hsort : sortSegments ((closed ++ [active]).map encodedFile) =
      (closed ++ [active]).map encodedFile)
    (hseq : ∀ s ∈ closed ++ [active], s.firstSeq ≠ 0)
    (hok : ∀ s ∈ closed ++ [active], batchChainOk (some s.firstSeq) none s.batches = true)
    (hw : ∀ s ∈ closed ++ [active], wellFormed s = true)
    (hchain : chainOk (closed ++ [active]) = true)
    (hnext0 : next ≠ 0)
    (hemptyOk : batchChainOk (some next) none ([] : List (List Event)) = true)
    (hemptyWf : wellFormed { firstSeq := next, batches := [] } = true)
    (hchain' : chainOk (closed ++ [active, { firstSeq := next, batches := [] }]) = true)
    (hsort' :
      sortSegments ((closed ++ [active]).map encodedFile ++ [emptySegmentFile next]) =
        (closed ++ [active]).map encodedFile ++ [emptySegmentFile next]) :
    readAfterSegments (segmentFiles log') after limit =
      readAfterSegments (segmentFiles log) after limit := by
  have hleft :=
    cross_segment_readAfter_refinement (closed ++ [active]) after limit hne hsort hseq hok hw
      hchain
  have hfiles : segmentFiles log = (closed ++ [active]).map encodedFile := by
    simp [segmentFiles, hlog, hactive, encodedFile]
  have hp := rotate_closed_prefix log log' activeState hrot
  have hempty := rotate_opens_empty_active log log' activeState next hrot hnext
  have hfiles' :
      segmentFiles log' =
        (closed ++ [active, { firstSeq := next, batches := [] }]).map encodedFile := by
    have hemptyFile : encodedFile { firstSeq := next, batches := [] } = emptySegmentFile next := by
      simp [encodedFile, emptySegmentFile, encodeSegment, encodeBatches]
    simp [segmentFiles, hp.2.1, hempty.1, hlog, hactive, encodedFile]
    exact hemptyFile.symm
  have hseq' :
      ∀ s ∈ closed ++ [active, { firstSeq := next, batches := [] }], s.firstSeq ≠ 0 := by
    intro s hs
    simp [List.mem_append, List.mem_cons, List.mem_singleton] at hs
    rcases hs with hin | heq | heq
    · exact hseq s (by simp [List.mem_append, hin])
    · subst heq
      exact hseq s (by simp)
    · subst heq
      exact hnext0
  have hok' :
      ∀ s ∈ closed ++ [active, { firstSeq := next, batches := [] }],
        batchChainOk (some s.firstSeq) none s.batches = true := by
    intro s hs
    simp [List.mem_append, List.mem_cons, List.mem_singleton] at hs
    rcases hs with hin | heq | heq
    · exact hok s (by simp [List.mem_append, hin])
    · subst heq
      exact hok s (by simp)
    · subst heq
      exact hemptyOk
  have hw' :
      ∀ s ∈ closed ++ [active, { firstSeq := next, batches := [] }], wellFormed s = true := by
    intro s hs
    simp [List.mem_append, List.mem_cons, List.mem_singleton] at hs
    rcases hs with hin | heq | heq
    · exact hw s (by simp [List.mem_append, hin])
    · subst heq
      exact hw s (by simp)
    · subst heq
      exact hemptyWf
  have hne' : closed ++ [active, { firstSeq := next, batches := [] }] ≠ [] := by simp
  have hsort'' :
      sortSegments ((closed ++ [active, { firstSeq := next, batches := [] }]).map encodedFile) =
        (closed ++ [active, { firstSeq := next, batches := [] }]).map encodedFile := by
    have hemptyFile : encodedFile { firstSeq := next, batches := [] } = emptySegmentFile next := by
      simp [encodedFile, emptySegmentFile, encodeSegment, encodeBatches]
    simpa [hemptyFile] using hsort'
  have hright :=
    cross_segment_readAfter_refinement
      (closed ++ [active, { firstSeq := next, batches := [] }]) after limit hne' hsort'' hseq'
      hok' hw' hchain'
  have hflat := flatten_append_empty_active closed active next
  rw [hfiles, hfiles', hleft, hright, hflat]

theorem openNamed_append_error (xs ys : List SegmentFile) (opened : List OpenSegment)
    (err : LogError)
    (hx : openNamedSegments xs = .ok opened)
    (hy : openNamedSegments ys = .error err) :
    openNamedSegments (xs ++ ys) = .error err := by
  induction xs generalizing opened with
  | nil =>
    simp [openNamedSegments] at hx
    cases hx
    simpa using hy
  | cons f rest ih =>
    simp [openNamedSegments] at hx
    cases hd : decodeNamedSegment f with
    | error e =>
      simp [hd] at hx
    | ok one =>
      simp [hd] at hx
      cases hr : openNamedSegments rest with
      | error e =>
        simp [hr] at hx
      | ok more =>
        simp [hr] at hx
        cases hx
        simp [openNamedSegments, hd, ih more hr]

theorem repairClosed_append_error (xs ys : List SegmentFile) (opened : List OpenSegment)
    (err : LogError)
    (hx : repairClosed xs = .ok opened)
    (hy : repairClosed ys = .error err) :
    repairClosed (xs ++ ys) = .error err := by
  induction xs generalizing opened with
  | nil =>
    simp [repairClosed] at hx
    cases hx
    simpa using hy
  | cons f rest ih =>
    simp [repairClosed] at hx
    cases hd : decodeNamedSegment f with
    | error e =>
      simp [hd] at hx
    | ok one =>
      simp [hd] at hx
      split at hx
      · cases hx
      · cases hr : repairClosed rest with
        | error e =>
          simp [hr] at hx
        | ok more =>
          simp [repairClosed, hd]
          split
          · rename_i hempty
            contradiction
          · simp [ih more hr]

theorem header_short_fails (bs : Bytes) (h : bs.length < headerLen) :
    decodeSegment bs = .error .corruptHeader ∧ repairSegment bs = .error .corruptHeader := by
  have hh := header_truncation_fails bs h
  simp [decodeSegment, repairSegment, hh]

theorem appendSegments_ok_shape (log log' : SegmentedLog) (inputs : List Input)
    (happ : appendSegments log inputs = .ok log') :
    ∃ flat next events,
      decodeSegments (segmentFiles log) = .ok flat ∧
        (∃ flat', stepAppendBatch flat inputs = .ok flat') ∧
          flat.nextSeq = some next ∧
            events = assignSeqs next inputs ∧
              ((needsRotate log flat.nextSeq (encodedFrameLen events) = true ∧
                  ∃ rotated,
                    rotate log flat = .ok rotated ∧
                      log'.closed = rotated.closed ∧
                        log'.active = appendActiveBytes rotated.active events ∧
                          log'.maxSegmentBytes = rotated.maxSegmentBytes) ∨
                (needsRotate log flat.nextSeq (encodedFrameLen events) = false ∧
                  log'.closed = log.closed ∧
                    log'.active = appendActiveBytes log.active events ∧
                      log'.maxSegmentBytes = log.maxSegmentBytes)) := by
  unfold appendSegments at happ
  cases hdec : decodeSegments (segmentFiles log) with
  | error err =>
    simp [hdec] at happ
  | ok flat =>
    simp [hdec] at happ
    cases hstep : stepAppendBatch flat inputs with
    | error err =>
      simp [hstep] at happ
    | ok flat' =>
      simp [hstep] at happ
      cases hnext : flat.nextSeq with
      | none =>
        simp [hnext] at happ
      | some next =>
        simp [hnext] at happ
        refine ⟨flat, next, assignSeqs next inputs, rfl, ⟨flat', hstep⟩, hnext, rfl, ?_⟩
        by_cases hrot : needsRotate log (some next) (encodedFrameLen (assignSeqs next inputs)) = true
        · simp [hrot] at happ
          cases hrotate : rotate log flat with
          | error err =>
            simp [hrotate] at happ
          | ok rotated =>
            simp [hrotate] at happ
            cases happ
            refine Or.inl ⟨?_, rotated, ?_, ?_, ?_, ?_⟩
            · simpa [hnext] using hrot
            · rfl
            · rfl
            · rfl
            · rfl
        · have hfalse : needsRotate log (some next) (encodedFrameLen (assignSeqs next inputs)) = false := by
            cases hnr : needsRotate log (some next) (encodedFrameLen (assignSeqs next inputs)) with
            | false => rfl
            | true => exact (hrot hnr).elim
          simp [hfalse] at happ
          cases happ
          refine Or.inr ⟨?_, ?_, ?_, ?_⟩
          · simpa [hnext] using hfalse
          · rfl
          · rfl
          · rfl

theorem decode_encoded_states (states : List LogState)
    (hne : states ≠ [])
    (hsort : sortSegments (states.map encodedFile) = states.map encodedFile)
    (hseq : ∀ s ∈ states, s.firstSeq ≠ 0)
    (hok : ∀ s ∈ states, batchChainOk (some s.firstSeq) none s.batches = true)
    (hchain : chainOk states = true) :
    decodeSegments (states.map encodedFile) = .ok (flattenStates states) := by
  have hopen := open_encoded_states states hne hsort hseq hok hchain
  cases states with
  | nil =>
    exact (hne rfl).elim
  | cons s rest =>
    have hmap : (s :: rest).map encodedFile = encodedFile s :: rest.map encodedFile := rfl
    have hopen' :
        openSegments (encodedFile s :: rest.map encodedFile) =
          .ok (encodedOpen s :: rest.map encodedOpen) := by
      simpa [hmap] using hopen
    have hstates :
        statesOf (encodedOpen s :: rest.map encodedOpen) = s :: rest := by
      simpa [List.map_append] using statesOf_encodedOpen (s :: rest)
    simp [decodeSegments, hopen', hstates]

theorem flatten_firstSeq_cons (s : LogState) (rest : List LogState) :
    (flattenStates (s :: rest)).firstSeq = s.firstSeq :=
  rfl

theorem flatten_batches_append_active (closed : List LogState) (active : LogState)
    (events : List Event) :
    (flattenStates (closed ++ [{ active with batches := active.batches ++ [events] }])).batches =
      (flattenStates (closed ++ [active])).batches ++ [events] := by
  cases closed with
  | nil =>
    simp [flattenStates, flattenBatches]
  | cons s rest =>
    simp [flattenStates, flattenBatches]
    induction rest generalizing s with
    | nil =>
      simp [flattenBatches]
    | cons t ts ih =>
      simp [flattenBatches, ih t]

theorem logState_eq_of_fields (a b : LogState)
    (hf : a.firstSeq = b.firstSeq) (hb : a.batches = b.batches) : a = b := by
  cases a
  cases b
  simp_all

def fileSeqsSorted : List SegmentFile → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
    decide (a.fileSeq.toNat ≤ b.fileSeq.toNat) && fileSeqsSorted (b :: rest)

theorem sortSegments_of_fileSeqsSorted (files : List SegmentFile)
    (h : fileSeqsSorted files = true) :
    sortSegments files = files := by
  induction files with
  | nil =>
    rfl
  | cons f rest ih =>
    cases rest with
    | nil =>
      simp [sortSegments, insertSegment]
    | cons g gs =>
      simp [fileSeqsSorted] at h
      have hsort := ih h.2
      unfold sortSegments
      rw [hsort]
      simp [insertSegment, h.1]

theorem encoded_fileSeqs (states : List LogState) :
    (states.map encodedFile).map (·.fileSeq) = states.map (·.firstSeq) := by
  induction states with
  | nil =>
    rfl
  | cons s rest ih =>
    simp [encodedFile, ih]

theorem fileSeqsSorted_congr (xs ys : List SegmentFile)
    (h : xs.map (·.fileSeq) = ys.map (·.fileSeq))
    (hs : fileSeqsSorted xs = true) :
    fileSeqsSorted ys = true := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      simp [fileSeqsSorted]
    | cons y yt =>
      simp at h
  | cons x xt ih =>
    cases ys with
    | nil =>
      simp at h
    | cons y yt =>
      simp at h
      cases xt with
      | nil =>
        cases yt with
        | nil =>
          simp [fileSeqsSorted]
        | cons z zs =>
          simp at h
      | cons x2 xt2 =>
        cases yt with
        | nil =>
          simp at h
        | cons y2 yt2 =>
          simp [fileSeqsSorted] at hs ⊢
          have hxy : x.fileSeq = y.fileSeq := h.1
          have htail : (x2 :: xt2).map (·.fileSeq) = (y2 :: yt2).map (·.fileSeq) := h.2
          have hx2 : x2.fileSeq = y2.fileSeq := by
            simpa using congrArg List.head? htail
          refine ⟨?_, ih (y2 :: yt2) htail hs.2⟩
          simpa [hxy, hx2] using hs.1

theorem fileSeqsSorted_snoc (files : List SegmentFile) (f : SegmentFile)
    (hs : fileSeqsSorted files = true)
    (hne : files ≠ [])
    (hle : (files.getLast hne).fileSeq.toNat ≤ f.fileSeq.toNat) :
    fileSeqsSorted (files ++ [f]) = true := by
  induction files with
  | nil =>
    cases hne rfl
  | cons g rest ih =>
    cases rest with
    | nil =>
      have hg : g.fileSeq.toNat ≤ f.fileSeq.toNat := by
        simpa using hle
      simp [fileSeqsSorted, hg]
    | cons x xs =>
      simp [fileSeqsSorted] at hs ⊢
      have hne' : x :: xs ≠ [] := by simp
      have hlast : (g :: x :: xs).getLast hne = (x :: xs).getLast hne' := by
        simp [List.getLast]
      exact ⟨hs.1, ih hs.2 hne' (by simpa [hlast] using hle)⟩

theorem timestampsOk_none_of_some (last : Int64) (ts : List Int64)
    (h : timestampsOk (some last) ts = true) :
    timestampsOk none ts = true := by
  cases ts with
  | nil =>
    simp [timestampsOk]
  | cons t rest =>
    simp [timestampsOk] at h ⊢
    exact h.2

theorem batchTimestampsOk_of_flat (flatActive : Option Int64) (activeLast : Option Int64)
    (inputs : List Input)
    (hflat : batchTimestampsOk flatActive inputs = true)
    (hrel : activeLast = none ∨ activeLast = flatActive) :
    batchTimestampsOk activeLast inputs = true := by
  cases hrel with
  | inl hnone =>
    subst hnone
    cases flatActive with
    | none =>
      simpa [batchTimestampsOk] using hflat
    | some t =>
      simp [batchTimestampsOk] at hflat ⊢
      exact timestampsOk_none_of_some t _ hflat
  | inr heq =>
    simpa [heq] using hflat

theorem flatten_events_append (closed : List LogState) (active : LogState) :
    (flattenStates (closed ++ [active])).events =
      match closed with
      | [] => active.events
      | s :: rest => (flattenStates (s :: rest)).events ++ active.events := by
  cases closed with
  | nil =>
    simp [flattenStates, flattenBatches, LogState.events]
  | cons s rest =>
    simp [flattenStates, flattenBatches, LogState.events, List.flatten_append]
    induction rest generalizing s with
    | nil =>
      simp [flattenBatches]
    | cons t ts ih =>
      simp [flattenBatches, ih t]

theorem flatten_nextSeq_chain (expected : UInt64) (states : List LogState)
    (hne : states ≠ [])
    (hseq : seqChainOk (some expected) states = true) :
    (flattenStates states).nextSeq = (states.getLast hne).nextSeq := by
  induction states generalizing expected with
  | nil =>
    cases hne rfl
  | cons s rest ih =>
    cases rest with
    | nil =>
      simp [flattenStates, flattenBatches, LogState.nextSeq, LogState.events]
    | cons t ts =>
      simp [seqChainOk] at hseq
      have hne' : t :: ts ≠ [] := by simp
      have hlast : (s :: t :: ts).getLast hne = (t :: ts).getLast hne' := by
        simp [List.getLast]
      cases hns : s.nextSeq with
      | none =>
        simp [hns, seqChainOk] at hseq
      | some n =>
        have hrest : seqChainOk (some n) (t :: ts) = true := by
          simpa [hns] using hseq.2
        have ih' := ih n hne' hrest
        have hflat :
            (flattenStates (s :: t :: ts)).events =
              s.events ++ (flattenStates (t :: ts)).events := by
          simp [flattenStates, flattenBatches, LogState.events, List.flatten_append]
        cases ht : (flattenStates (t :: ts)).events.getLast? with
        | some e =>
          have hlastEv : (flattenStates (s :: t :: ts)).events.getLast? = some e := by
            rw [hflat]
            simp [List.getLast?_append, ht]
          have htail : (flattenStates (t :: ts)).nextSeq = succSeq e.seq := by
            simp [LogState.nextSeq, ht]
          rw [hlast, ← ih']
          unfold LogState.nextSeq
          simp [hlastEv, ht]
        | none =>
          have htailEmpty : (flattenStates (t :: ts)).events = [] :=
            List.getLast?_eq_none_iff.mp ht
          have htailNext : (flattenStates (t :: ts)).nextSeq =
              some (flattenStates (t :: ts)).firstSeq := by
            simp [LogState.nextSeq, ht]
          have hfirstTail : (flattenStates (t :: ts)).firstSeq = t.firstSeq := by
            simp [flattenStates]
          have htFirst : t.firstSeq = n := by
            simp [seqChainOk] at hrest
            exact hrest.1
          cases hs : s.events.getLast? with
          | some e =>
            have hsNext : s.nextSeq = succSeq e.seq := by
              simp [LogState.nextSeq, hs]
            have hflatLast : (flattenStates (s :: t :: ts)).events.getLast? = some e := by
              rw [hflat, htailEmpty]
              simp [hs]
            have hsucc : succSeq e.seq = some n := by
              rw [← hsNext, hns]
            rw [hlast, ← ih']
            unfold LogState.nextSeq
            simp [hflatLast, ht, hsucc, hfirstTail, htFirst]
          | none =>
            have hsEmpty : s.events = [] := List.getLast?_eq_none_iff.mp hs
            have hsNext : s.nextSeq = some s.firstSeq := by
              simp [LogState.nextSeq, hs]
            have hflatEmpty : (flattenStates (s :: t :: ts)).events = [] := by
              rw [hflat, htailEmpty, hsEmpty]
              simp
            have hflatFirst : (flattenStates (s :: t :: ts)).firstSeq = s.firstSeq := by
              simp [flattenStates]
            have hsFirst : s.firstSeq = n := by
              have : s.nextSeq = some s.firstSeq := hsNext
              rw [hns] at this
              exact Option.some.inj this.symm
            rw [hlast, ← ih']
            unfold LogState.nextSeq
            have hflatFirstN : (flattenStates (s :: t :: ts)).firstSeq = n := by
              simp [flattenStates, hsFirst]
            simp [hflatEmpty, ht, hflatFirstN, hfirstTail, htFirst]

theorem flatten_lastTimestamp_of_nonempty_active (closed : List LogState) (active : LogState)
    (hne : active.events ≠ []) :
    (flattenStates (closed ++ [active])).lastTimestamp = active.lastTimestamp := by
  have hflat := flatten_events_append closed active
  cases ha : active.events.getLast? with
  | none =>
    have : active.events = [] := List.getLast?_eq_none_iff.mp ha
    exact (hne this).elim
  | some e =>
    have hlast : (flattenStates (closed ++ [active])).events.getLast? = some e := by
      cases closed with
      | nil =>
        have : (flattenStates [active]).events = active.events := by
          simp [flattenStates, flattenBatches, LogState.events]
        simpa [this] using ha
      | cons s rest =>
        have : (flattenStates (s :: rest ++ [active])).events =
            (flattenStates (s :: rest)).events ++ active.events := by
          simpa using hflat
        rw [this]
        simp [List.getLast?_append, ha]
    simp [LogState.lastTimestamp, hlast, ha]

theorem active_lastTimestamp_none_of_empty (active : LogState)
    (h : active.events = []) :
    active.lastTimestamp = none := by
  simp [LogState.lastTimestamp, h]

theorem seqStart_eq_of_nextSeq (s : LogState) (next : UInt64)
    (h : s.nextSeq = some next) :
    seqStart s = next.toNat := by
  cases hl : s.events.getLast? with
  | none =>
    simp [LogState.nextSeq, hl] at h
    cases h
    simp [seqStart, hl]
  | some e =>
    simp [LogState.nextSeq, hl, succSeq] at h
    by_cases hmax : e.seq = seqMax
    · simp [hmax] at h
    · simp [hmax] at h
      cases h
      simp [seqStart, hl]
      have hlt : e.seq.toNat < 18446744073709551615 := by
        have hne : e.seq.toNat ≠ seqMax.toNat := by
          intro heq
          exact hmax (UInt64.toNat_inj.mp heq)
        have hmaxNat : seqMax.toNat = 18446744073709551615 := by
          decide
        have hle : e.seq.toNat ≤ 18446744073709551615 := by
          have := UInt64.toNat_lt e.seq
          omega
        exact Nat.lt_of_le_of_ne hle (by simpa [hmaxNat] using hne)
      have hadd : (e.seq + 1).toNat = e.seq.toNat + 1 := by
        rw [UInt64.toNat_add]
        have : (1 : UInt64).toNat = 1 := rfl
        simp [this]
        omega
      exact hadd.symm

theorem seqStart_none_max (s : LogState) (h : s.nextSeq = none) :
    seqStart s = 18446744073709551616 := by
  cases hl : s.events.getLast? with
  | none =>
    simp [LogState.nextSeq, hl] at h
  | some e =>
    simp [LogState.nextSeq, hl, succSeq] at h
    have hmax : e.seq = seqMax := by
      simpa using h
    simp [seqStart, hl, hmax, seqMax]

theorem seqFits_of_nextSeq_eq (a b : LogState) (n : Nat)
    (ha : a.nextSeq = b.nextSeq)
    (hb : seqFits b n = true) :
    seqFits a n = true := by
  cases hn : b.nextSeq with
  | none =>
    have ha0 : a.nextSeq = none := by simpa [hn] using ha
    have hsa := seqStart_none_max a ha0
    have hsb := seqStart_none_max b hn
    simp [seqFits, hsa, hsb] at hb ⊢
    exact hb
  | some next =>
    have ha' : a.nextSeq = some next := by simpa [hn] using ha
    have hsa := seqStart_eq_of_nextSeq a next ha'
    have hsb := seqStart_eq_of_nextSeq b next hn
    simp [seqFits, hsa, hsb] at hb ⊢
    exact hb

theorem active_wellFormed_of_batch (active : LogState)
    (hseq : active.firstSeq ≠ 0)
    (hok : batchChainOk (some active.firstSeq) none active.batches = true) :
    wellFormed active = true := by
  have hscan := encoded_streamScan active hseq hok
  exact streamScan_ok_wellFormed (encodeSegment active) active (encodedIndex active) hscan

theorem stepAppendBatch_active_of_flat (flat active : LogState) (inputs : List Input)
    (flat' : LogState)
    (hstep : stepAppendBatch flat inputs = .ok flat')
    (hnext : active.nextSeq = flat.nextSeq)
    (hts :
      active.lastTimestamp = none ∨ active.lastTimestamp = flat.lastTimestamp) :
    ∃ active', stepAppendBatch active inputs = .ok active' := by
  have hne : inputs ≠ [] := by
    intro hz
    subst hz
    simp [stepAppendBatch] at hstep
  have hpay : payloadFits inputs = true := by
    unfold stepAppendBatch at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · simp_all
  have htsFlat : batchTimestampsOk flat.lastTimestamp inputs = true := by
    unfold stepAppendBatch at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · simp_all
  have htsA : batchTimestampsOk active.lastTimestamp inputs = true :=
    batchTimestampsOk_of_flat flat.lastTimestamp active.lastTimestamp inputs htsFlat hts
  have hfitFlat : seqFits flat inputs.length = true := by
    unfold stepAppendBatch at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · simp_all
  have hfitA : seqFits active inputs.length = true :=
    seqFits_of_nextSeq_eq active flat inputs.length hnext hfitFlat
  cases hns : flat.nextSeq with
  | none =>
    unfold stepAppendBatch at hstep
    simp [hne, hpay, htsFlat, hfitFlat, hns] at hstep
  | some next =>
    have hnsA : active.nextSeq = some next := by simpa [hns] using hnext
    unfold stepAppendBatch at hstep
    simp [hne, hpay, htsFlat, hfitFlat, hns] at hstep
    unfold stepAppendBatch
    simp [hne, hpay, htsA, hfitA, hnsA]
    by_cases hgt : frameLenOf (assignSeqs next inputs) > maxFrameLen
    · simp [hgt] at hstep
    · refine ⟨{ active with batches := active.batches ++ [assignSeqs next inputs] }, ?_⟩
      simp [hgt]

theorem insertSegment_congr_fileSeq (f f' : SegmentFile) (xs ys : List SegmentFile)
    (hf : f.fileSeq = f'.fileSeq)
    (h : xs.map (·.fileSeq) = ys.map (·.fileSeq)) :
    (insertSegment f xs).map (·.fileSeq) = (insertSegment f' ys).map (·.fileSeq) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      simp [insertSegment, hf]
    | cons y yt =>
      simp at h
  | cons x xt ih =>
    cases ys with
    | nil =>
      simp at h
    | cons y yt =>
      simp at h
      have hx : x.fileSeq = y.fileSeq := h.1
      simp [insertSegment, hf, hx]
      by_cases hle : f.fileSeq.toNat ≤ x.fileSeq.toNat
      · have hle' : f'.fileSeq.toNat ≤ y.fileSeq.toNat := by
          simpa [hf, hx] using hle
        simp [hle, hle', hf, h]
      · have hle' : ¬ f'.fileSeq.toNat ≤ y.fileSeq.toNat := by
          simpa [hf, hx] using hle
        simp [hle, hle', hx]
        exact ih yt h.2

theorem sortSegments_congr_fileSeq (xs ys : List SegmentFile)
    (h : xs.map (·.fileSeq) = ys.map (·.fileSeq)) :
    (sortSegments xs).map (·.fileSeq) = (sortSegments ys).map (·.fileSeq) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      rfl
    | cons y yt =>
      simp at h
  | cons x xt ih =>
    cases ys with
    | nil =>
      simp at h
    | cons y yt =>
      simp at h
      have hx : x.fileSeq = y.fileSeq := h.1
      simp [sortSegments]
      exact insertSegment_congr_fileSeq x y (sortSegments xt) (sortSegments yt) hx (ih yt h.2)

theorem insertSegment_prefix (f : SegmentFile) (sorted : List SegmentFile) (g : SegmentFile)
    (rest : List SegmentFile)
    (h : insertSegment f sorted = f :: g :: rest) :
    sorted = g :: rest ∧ f.fileSeq.toNat ≤ g.fileSeq.toNat := by
  cases sorted with
  | nil =>
    simp [insertSegment] at h
  | cons x xs =>
    simp [insertSegment] at h
    by_cases hle : f.fileSeq.toNat ≤ x.fileSeq.toNat
    · simp [hle] at h
      cases h.1
      cases h.2
      exact ⟨rfl, hle⟩
    · simp [hle] at h
      have hx : x = f := h.1
      have hxf : x.fileSeq.toNat = f.fileSeq.toNat := by
        simp [hx]
      have : f.fileSeq.toNat ≤ x.fileSeq.toNat := by
        simp [hxf]
      exact (hle this).elim

theorem sortSegments_tail_id (f : SegmentFile) (rest : List SegmentFile)
    (h : sortSegments (f :: rest) = f :: rest) :
    sortSegments rest = rest := by
  cases rest with
  | nil =>
    rfl
  | cons g gs =>
    have hins : insertSegment f (sortSegments (g :: gs)) = f :: g :: gs := by
      simpa [sortSegments] using h
    have := insertSegment_prefix f (sortSegments (g :: gs)) g gs hins
    exact this.1

theorem fileSeqsSorted_of_sort_id (files : List SegmentFile)
    (h : sortSegments files = files) :
    fileSeqsSorted files = true := by
  induction files with
  | nil =>
    simp [fileSeqsSorted]
  | cons f rest ih =>
    cases rest with
    | nil =>
      simp [fileSeqsSorted]
    | cons g gs =>
      have htail := sortSegments_tail_id f (g :: gs) h
      have hins : insertSegment f (sortSegments (g :: gs)) = f :: g :: gs := by
        simpa [sortSegments] using h
      rw [htail] at hins
      have hle := (insertSegment_prefix f (g :: gs) g gs hins).2
      simp [fileSeqsSorted, hle, ih htail]

theorem sortSegments_id_of_fileSeqs (xs ys : List SegmentFile)
    (hseq : xs.map (·.fileSeq) = ys.map (·.fileSeq))
    (hsort : sortSegments xs = xs) :
    sortSegments ys = ys := by
  have hsorted := fileSeqsSorted_of_sort_id xs hsort
  have hsortedY := fileSeqsSorted_congr xs ys hseq hsorted
  exact sortSegments_of_fileSeqsSorted ys hsortedY

theorem seqsFrom_le_last (expected : UInt64) (events : List Event) (e : Event)
    (h : seqsFrom expected events = true)
    (hmem : e ∈ events) :
    expected.toNat ≤ e.seq.toNat := by
  induction events generalizing expected with
  | nil =>
    cases hmem
  | cons x xs ih =>
    have hseq0 : seqsFrom expected (x :: xs) = true := h
    simp [seqsFrom] at h
    have hx : x.seq = expected := by
      simpa using h.1
    have hmem' : e = x ∨ e ∈ xs := by
      simpa using hmem
    cases hmem' with
    | inl heq =>
      subst heq
      simp [hx]
    | inr htail =>
      cases xs with
      | nil =>
        cases htail
      | cons y ys =>
        have hseqCons : (x.seq == expected &&
            match succSeq expected with
            | none => false
            | some next => seqsFrom next (y :: ys)) = true := by
          change seqsFrom expected (x :: y :: ys) = true
          exact hseq0
        cases hsucc : succSeq expected with
        | none =>
          simp [hsucc] at hseqCons
        | some next =>
          have hrest : seqsFrom next (y :: ys) = true := by
            simp [hsucc] at hseqCons
            exact hseqCons.2
          have := ih next hrest htail
          have hle : expected.toNat ≤ next.toNat := by
            have hne : expected ≠ seqMax := by
              intro heq
              simp [succSeq, heq] at hsucc
            have hnext : next = expected + 1 := by
              simp [succSeq, hne] at hsucc
              exact hsucc.symm
            have hlt : expected.toNat < 18446744073709551615 := by
              have hne' : expected.toNat ≠ seqMax.toNat := by
                intro heq'
                exact hne (UInt64.toNat_inj.mp heq')
              have hmaxNat : seqMax.toNat = 18446744073709551615 := by
                decide
              have hleMax : expected.toNat ≤ 18446744073709551615 := by
                have := UInt64.toNat_lt expected
                omega
              exact Nat.lt_of_le_of_ne hleMax (by simpa [hmaxNat] using hne')
            have hadd : (expected + 1).toNat = expected.toNat + 1 := by
              rw [UInt64.toNat_add]
              simp
              omega
            rw [hnext, hadd]
            exact Nat.le_succ _
          exact Nat.le_trans hle this

theorem seqChainOk_last_batches (expected : UInt64) (states : List LogState) (s : LogState)
    (b1 b2 : List (List Event)) :
    seqChainOk (some expected) (states ++ [{ s with batches := b1 }]) =
      seqChainOk (some expected) (states ++ [{ s with batches := b2 }]) := by
  induction states generalizing expected with
  | nil =>
    simp [seqChainOk]
  | cons x xs ih =>
    simp [seqChainOk]
    cases hns : x.nextSeq with
    | none =>
      cases xs <;> simp [hns, seqChainOk]
    | some n =>
      have := ih n
      simp [hns, this]

theorem timestampChainOk_append_last (last : Option Int64) (states : List LogState)
    (s : LogState)
    (h : timestampChainOk last states = true)
    (hne : states ≠ [])
    (hts : timestampsOk (states.getLast hne).lastTimestamp (s.events.map (·.timestamp)) = true)
    (hlastEv : (states.getLast hne).events ≠ []) :
    timestampChainOk last (states ++ [s]) = true := by
  induction states generalizing last with
  | nil =>
    cases hne rfl
  | cons x xs ih =>
    simp [timestampChainOk] at h ⊢
    refine ⟨h.1, ?_⟩
    cases xs with
    | nil =>
      have hneEv : x.events ≠ [] := by
        simpa using hlastEv
      have hlast : x.lastTimestamp = lastTsAfter last x.events := by
        cases hl : x.events.getLast? with
        | none =>
          have : x.events = [] := List.getLast?_eq_none_iff.mp hl
          exact (hneEv this).elim
        | some e =>
          simp [LogState.lastTimestamp, lastTsAfter, hl]
      simpa [timestampChainOk, hlast] using hts
    | cons y ys =>
      have hne' : y :: ys ≠ [] := by simp
      have hlast : (x :: y :: ys).getLast hne = (y :: ys).getLast hne' := by
        simp [List.getLast]
      have hts' :
          timestampsOk ((y :: ys).getLast hne').lastTimestamp (s.events.map (·.timestamp)) =
            true := by
        simpa [hlast] using hts
      have hev' : ((y :: ys).getLast hne').events ≠ [] := by
        simpa [hlast] using hlastEv
      exact ih (lastTsAfter last x.events) h.2 hne' hts' hev'

theorem closedNonempty_false_of_last_empty (states : List LogState) (hne : states ≠ [])
    (hempty : (states.getLast hne).batches = []) :
    closedNonempty states = false := by
  induction states with
  | nil =>
    cases hne rfl
  | cons s rest ih =>
    cases rest with
    | nil =>
      have hs : s.batches = [] := by
        simpa using hempty
      simp [closedNonempty, hs]
    | cons t ts =>
      have hne' : t :: ts ≠ [] := by simp
      have hlast : (s :: t :: ts).getLast hne = (t :: ts).getLast hne' := by
        simp [List.getLast]
      have htail := ih hne' (by simpa [hlast] using hempty)
      by_cases hs : s.batches = []
      · simp [closedNonempty, hs]
      · by_cases ht : t.batches = []
        · simp [closedNonempty, hs, ht]
        · have htsFalse : closedNonempty ts = false := by
            have := htail
            simp [closedNonempty, ht] at this
            exact this
          simp [closedNonempty, hs, ht, htsFalse]

theorem timestampChainOk_drop_last_empty (last : Option Int64) (states : List LogState)
    (active : LogState)
    (h : timestampChainOk last (states ++ [active]) = true)
    (hne : states ≠ []) :
    timestampChainOk last states = true := by
  induction states generalizing last with
  | nil =>
    cases hne rfl
  | cons s rest ih =>
    simp [timestampChainOk] at h ⊢
    refine ⟨h.1, ?_⟩
    cases rest with
    | nil =>
      simp [timestampChainOk]
    | cons t ts =>
      have hne' : t :: ts ≠ [] := by simp
      exact ih (lastTsAfter last s.events) h.2 hne'

theorem dropLast_append_getLast (states : List LogState) (hne : states ≠ []) :
    states.dropLast ++ [states.getLast hne] = states := by
  induction states with
  | nil =>
    cases hne rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp
    | cons y ys =>
      have hne' : y :: ys ≠ [] := by simp
      have := ih hne'
      simp [List.dropLast, List.getLast]
      exact this

theorem timestampsOk_append (last : Option Int64) (xs tail : List Int64)
    (hx : timestampsOk last xs = true)
    (hy : timestampsOk (match xs.getLast? with | some t => some t | none => last) tail = true) :
    timestampsOk last (xs ++ tail) = true := by
  induction xs generalizing last with
  | nil =>
    simpa using hy
  | cons x xt ih =>
    simp [timestampsOk] at hx ⊢
    cases xt with
    | nil =>
      have hx' : timestampsOk (some x) tail = true := by
        simpa [List.getLast?] using hy
      cases last with
      | none =>
        simp [timestampsOk] at hx ⊢
        simpa [hx] using hy
      | some t =>
        simp [timestampsOk] at hx ⊢
        exact ⟨hx, by simpa [List.getLast?] using hy⟩
    | cons y ys =>
      have htail : timestampsOk (some x) (y :: ys) = true := by
        cases last with
        | none =>
          change timestampsOk (some x) (y :: ys) = true
          simpa [timestampsOk] using hx
        | some t =>
          have hx' : (if x.toInt < t.toInt then false else timestampsOk (some x) (y :: ys)) = true := by
            simpa [timestampsOk] using hx
          by_cases hlt : x.toInt < t.toInt
          · simp [hlt] at hx'
          · simpa [hlt] using hx'
      have hlast : (x :: y :: ys).getLast? = (y :: ys).getLast? := rfl
      have hy' :
          timestampsOk
              (match (y :: ys).getLast? with
              | some t => some t
              | none => some x)
              tail = true := by
        cases hg : (y :: ys).getLast? with
        | none =>
          simp [List.getLast?] at hg
        | some t =>
          have hySome : timestampsOk (some t) tail = true := by
            have := hy
            rw [hlast, hg] at this
            simpa using this
          simpa [hg] using hySome
      have hrec := ih (some x) htail hy'
      cases last with
      | none =>
        have hx1 : timestampsOk (some x) ((y :: ys) ++ tail) = true := hrec
        simp [timestampsOk] at hx ⊢
        have hx1' : x.toInt ≤ y.toInt ∧ timestampsOk (some y) (ys ++ tail) = true := by
          simpa [timestampsOk] using hx1
        exact ⟨hx.1, hx1'.2⟩
      | some t =>
        have hx1 : timestampsOk (some x) ((y :: ys) ++ tail) = true := hrec
        simp [timestampsOk] at hx ⊢
        have hx1' : x.toInt ≤ y.toInt ∧ timestampsOk (some y) (ys ++ tail) = true := by
          simpa [timestampsOk] using hx1
        exact ⟨hx.1, hx1'⟩

theorem timestampChainOk_last_event_timestamps (last : Option Int64) (states : List LogState)
    (active : LogState)
    (h : timestampChainOk last (states ++ [active]) = true)
    (hne : states ≠ [])
    (hlastEv : (states.getLast hne).events ≠ []) :
    timestampsOk (states.getLast hne).lastTimestamp (active.events.map (·.timestamp)) = true := by
  induction states generalizing last with
  | nil =>
    cases hne rfl
  | cons s rest ih =>
    simp [timestampChainOk] at h
    cases rest with
    | nil =>
      have hlast : (s :: ([] : List LogState)).getLast hne = s := rfl
      have hts : timestampsOk (lastTsAfter last s.events) (active.events.map (·.timestamp)) = true := by
        have htail : timestampChainOk (lastTsAfter last s.events) [active] = true := h.2
        simpa [timestampChainOk] using htail
      have hlastTs : s.lastTimestamp = lastTsAfter last s.events := by
        cases hl : s.events.getLast? with
        | none =>
          have : s.events = [] := List.getLast?_eq_none_iff.mp hl
          exact (hlastEv (by simpa [hlast] using this)).elim
        | some e =>
          simp [LogState.lastTimestamp, lastTsAfter, hl]
      simpa [hlast, hlastTs] using hts
    | cons t ts =>
      have hne' : t :: ts ≠ [] := by simp
      have hlast : (s :: t :: ts).getLast hne = (t :: ts).getLast hne' := by
        simp [List.getLast]
      have htailEv : ((t :: ts).getLast hne').events ≠ [] := by
        simpa [hlast] using hlastEv
      have := ih (lastTsAfter last s.events) h.2 hne' htailEv
      simpa [hlast] using this

theorem append_segments_preserves
    (log log' : SegmentedLog) (inputs : List Input)
    (closed : List LogState) (active : LogState)
    (flat flat' : LogState) (next : UInt64) (events : List Event)
    (hlog : log.closed = closed.map encodedFile)
    (hactive : log.active = encodedFile active)
    (happ : appendSegments log inputs = .ok log')
    (hdec : decodeSegments (segmentFiles log) = .ok flat)
    (hstep : stepAppendBatch flat inputs = .ok flat')
    (hnext : flat.nextSeq = some next)
    (hevents : events = assignSeqs next inputs)
    (hne0 : closed ++ [active] ≠ [])
    (hsort0 : sortSegments ((closed ++ [active]).map encodedFile) =
      (closed ++ [active]).map encodedFile)
    (hseq0 : ∀ s ∈ closed ++ [active], s.firstSeq ≠ 0)
    (hok0 : ∀ s ∈ closed ++ [active], batchChainOk (some s.firstSeq) none s.batches = true)
    (hchain0 : chainOk (closed ++ [active]) = true) :
    decodeSegments (segmentFiles log') = .ok flat' ∧
      wellFormed flat' = true ∧
        flat'.events = flat.events ++ events := by
  have hdec0 := decode_encoded_states (closed ++ [active]) hne0 hsort0 hseq0 hok0 hchain0
  have hfiles0 : segmentFiles log = (closed ++ [active]).map encodedFile := by
    simp [segmentFiles, hlog, hactive, encodedFile]
  have hflatEq : flat = flattenStates (closed ++ [active]) := by
    rw [hfiles0] at hdec
    rw [hdec0] at hdec
    cases hdec
    rfl
  have hwfFlat : wellFormed flat = true := (segments_decode_refinement _ _ hdec).1
  have hwf' : wellFormed flat' = true :=
    stepAppendBatch_preserves_wellFormed flat flat' inputs hwfFlat hstep
  rcases stepAppendBatch_batch flat flat' inputs hstep with ⟨n, evs, hn, hev, hflat', _, _⟩
  have hnEq : n = next := by
    rw [hnext] at hn
    cases hn
    rfl
  have hevs : evs = events := by
    simp [hev, hnEq, hevents]
  have hevents' : flat'.events = flat.events ++ events := by
    simp [hflat', hevs, LogState.events, List.flatten_append]
  rcases appendSegments_ok_shape log log' inputs happ with
    ⟨flat1, next1, events1, hdec1, _, hnext1, hev1, hbranch⟩
  have hflat1 : flat1 = flat := by
    rw [hdec] at hdec1
    cases hdec1
    rfl
  have hnextEq : next1 = next := by
    have : flat.nextSeq = some next1 := by
      simpa [hflat1] using hnext1
    rw [hnext] at this
    cases this
    rfl
  have hevEq : events1 = events := by
    simp [hev1, hevents, hnextEq]
  cases hbranch with
  | inl hrot =>
    rcases hrot with ⟨hneed, rotated, hrotate, hclosed', hact', _⟩
    have hneed' : needsRotate log flat.nextSeq (encodedFrameLen events) = true := by
      simpa [hflat1, hevEq] using hneed
    have hrotate' : rotate log flat = .ok rotated := by
      simpa [hflat1] using hrotate
    have hnext0 : next ≠ 0 := by
      have hseqA : active.firstSeq ≠ 0 := hseq0 active (by simp)
      have hokA : batchChainOk (some active.firstSeq) none active.batches = true :=
        hok0 active (by simp)
      have hwfA := active_wellFormed_of_batch active hseqA hokA
      have hseqFlat : flat.firstSeq ≠ 0 := (wellFormed_seq flat hwfFlat).1
      have hseqs : seqsFrom flat.firstSeq flat.events = true := (wellFormed_seq flat hwfFlat).2.1
      cases hl : flat.events.getLast? with
      | none =>
        simp [LogState.nextSeq, hl] at hnext
        cases hnext
        exact hseqFlat
      | some e =>
        simp [LogState.nextSeq, hl, succSeq] at hnext
        by_cases hmax : e.seq = seqMax
        · simp [hmax] at hnext
        · simp [hmax] at hnext
          cases hnext
          intro hz
          have : (e.seq + 1).toNat = 0 := by
            simp [hz]
          have hlt : e.seq.toNat < 18446744073709551615 := by
            have hne : e.seq.toNat ≠ seqMax.toNat := by
              intro heq
              exact hmax (UInt64.toNat_inj.mp heq)
            have hmaxNat : seqMax.toNat = 18446744073709551615 := by
              decide
            have hle : e.seq.toNat ≤ 18446744073709551615 := by
              have := UInt64.toNat_lt e.seq
              omega
            exact Nat.lt_of_le_of_ne hle (by simpa [hmaxNat] using hne)
          have hadd : (e.seq + 1).toNat = e.seq.toNat + 1 := by
            rw [UInt64.toNat_add]
            simp
            omega
          omega
    have hseqChain := (chainOk_contiguous (closed ++ [active]) hchain0).1
    have hnextActive : active.nextSeq = some next := by
      have := flatten_nextSeq_chain 1 (closed ++ [active]) hne0 hseqChain
      have hflatNext : (flattenStates (closed ++ [active])).nextSeq = some next := by
        simpa [hflatEq] using hnext
      simpa [this] using hflatNext
    have htsRel :
        active.lastTimestamp = none ∨ active.lastTimestamp = flat.lastTimestamp := by
      cases ha : active.events with
      | nil =>
        left
        exact active_lastTimestamp_none_of_empty active ha
      | cons e es =>
        right
        have hneEv : active.events ≠ [] := by
          simp [ha]
        have := flatten_lastTimestamp_of_nonempty_active closed active hneEv
        simpa [hflatEq] using this.symm
    have hstepA :=
      stepAppendBatch_active_of_flat flat active inputs flat' hstep
        (by simp [hnextActive, hnext]) htsRel
    rcases hstepA with ⟨active', hstepActive⟩
    have hokActive' :=
      batchChainOk_step active active' inputs (hseq0 active (by simp))
        (hok0 active (by simp)) hstepActive
    have hseqA' : active'.firstSeq = active.firstSeq := by
      rcases stepAppendBatch_batch active active' inputs hstepActive with ⟨_, _, _, _, hs, _, _⟩
      simp [hs]
    have hbatchesA' : active'.batches = active.batches ++ [events] := by
      rcases stepAppendBatch_batch active active' inputs hstepActive with
        ⟨nA, evA, hnA, hevA, hs, _, _⟩
      have : nA = next := by
        rw [hnextActive] at hnA
        cases hnA
        rfl
      simp [hs, hevA, this, hevents]
    have hfileSeqs :
        ((closed ++ [active, { firstSeq := next, batches := [events] }]).map encodedFile).map
            (·.fileSeq) =
          (((closed ++ [active]).map encodedFile) ++
              [({ fileSeq := next, bytes := [] } : SegmentFile)]).map (·.fileSeq) := by
      simp [encodedFile]
    have hsortBase : fileSeqsSorted ((closed ++ [active]).map encodedFile) = true :=
      fileSeqsSorted_of_sort_id _ hsort0
    have hlastSeq :
        (((closed ++ [active]).map encodedFile).getLast (by simp)).fileSeq.toNat ≤ next.toNat := by
      have hlastFile :
          ((closed ++ [active]).map encodedFile).getLast (by simp) = encodedFile active := by
        simp [encodedFile]
      simp [hlastFile, encodedFile]
      cases hl : active.events.getLast? with
      | none =>
        have : active.nextSeq = some active.firstSeq := by
          simp [LogState.nextSeq, hl]
        rw [this] at hnextActive
        cases hnextActive
        exact Nat.le_refl _
      | some e =>
        have : active.nextSeq = succSeq e.seq := by
          simp [LogState.nextSeq, hl]
        rw [this] at hnextActive
        by_cases hmax : e.seq = seqMax
        · simp [succSeq, hmax] at hnextActive
        · simp [succSeq, hmax] at hnextActive
          cases hnextActive
          have hwfA :=
            active_wellFormed_of_batch active (hseq0 active (by simp)) (hok0 active (by simp))
          have hseqs : seqsFrom active.firstSeq active.events = true :=
            (wellFormed_seq active hwfA).2.1
          have hle : active.firstSeq.toNat ≤ e.seq.toNat := by
            have hwfA :=
              active_wellFormed_of_batch active (hseq0 active (by simp)) (hok0 active (by simp))
            have hseqs : seqsFrom active.firstSeq active.events = true :=
              (wellFormed_seq active hwfA).2.1
            have hmem : e ∈ active.events := List.mem_of_getLast? hl
            exact seqsFrom_le_last active.firstSeq active.events e hseqs hmem
          have hlt : e.seq.toNat < 18446744073709551615 := by
            have hne : e.seq.toNat ≠ seqMax.toNat := by
              intro heq
              exact hmax (UInt64.toNat_inj.mp heq)
            have hmaxNat : seqMax.toNat = 18446744073709551615 := by
              decide
            have hleMax : e.seq.toNat ≤ 18446744073709551615 := by
              have := UInt64.toNat_lt e.seq
              omega
            exact Nat.lt_of_le_of_ne hleMax (by simpa [hmaxNat] using hne)
          have hadd : (e.seq + 1).toNat = e.seq.toNat + 1 := by
            rw [UInt64.toNat_add]
            simp
            omega
          omega
    have hsortSnoc :=
      fileSeqsSorted_snoc ((closed ++ [active]).map encodedFile)
        ({ fileSeq := next, bytes := [] } : SegmentFile) hsortBase (by simp) hlastSeq
    have hsort' :
        sortSegments
            ((closed ++ [active, { firstSeq := next, batches := [events] }]).map encodedFile) =
          (closed ++ [active, { firstSeq := next, batches := [events] }]).map encodedFile := by
      have hsortedNew :
          fileSeqsSorted
              ((closed ++ [active, { firstSeq := next, batches := [events] }]).map encodedFile) =
            true := by
        have hcong :=
          fileSeqsSorted_congr
            (((closed ++ [active]).map encodedFile) ++
              [({ fileSeq := next, bytes := [] } : SegmentFile)])
            ((closed ++ [active, { firstSeq := next, batches := [events] }]).map encodedFile)
            (by simp [encodedFile]) hsortSnoc
        exact hcong
      exact sortSegments_of_fileSeqsSorted _ hsortedNew
    have hseq' :
        ∀ s ∈ closed ++ [active, { firstSeq := next, batches := [events] }], s.firstSeq ≠ 0 := by
      intro s hs
      simp [List.mem_append, List.mem_cons, List.mem_singleton] at hs
      rcases hs with hin | heq | heq
      · exact hseq0 s (by simp [List.mem_append, hin])
      · subst heq
        exact hseq0 s (by simp)
      · subst heq
        exact hnext0
    have hok' :
        ∀ s ∈ closed ++ [active, { firstSeq := next, batches := [events] }],
          batchChainOk (some s.firstSeq) none s.batches = true := by
      intro s hs
      simp [List.mem_append, List.mem_cons, List.mem_singleton] at hs
      rcases hs with hin | heq | heq
      · exact hok0 s (by simp [List.mem_append, hin])
      · subst heq
        exact hok0 s (by simp)
      · subst heq
        have hemptyNext : ({ firstSeq := next, batches := [] } : LogState).nextSeq = some next := by
          simp [LogState.nextSeq, LogState.events]
        have hstepNewExists :=
          stepAppendBatch_active_of_flat flat { firstSeq := next, batches := [] } inputs flat' hstep
            (by simp [hemptyNext, hnext]) (Or.inl (by simp [LogState.lastTimestamp, LogState.events]))
        rcases hstepNewExists with ⟨newActive, hstepNew⟩
        have hnewEq : newActive = { firstSeq := next, batches := [events] } := by
          rcases stepAppendBatch_batch { firstSeq := next, batches := [] } newActive inputs hstepNew with
            ⟨nN, evN, hnN, hevN, hs, _, _⟩
          have : nN = next := by
            rw [hemptyNext] at hnN
            cases hnN
            rfl
          simp [hs, hevN, this, hevents]
        have hstepNew' :
            stepAppendBatch { firstSeq := next, batches := [] } inputs =
              .ok { firstSeq := next, batches := [events] } := by
          simpa [hnewEq] using hstepNew
        exact
          batchChainOk_step { firstSeq := next, batches := [] }
            { firstSeq := next, batches := [events] } inputs hnext0 (by simp [batchChainOk])
            hstepNew'
    have hchain' :
        chainOk (closed ++ [active, { firstSeq := next, batches := [events] }]) = true := by
      have hfirst : (closed ++ [active]).head?.map (·.firstSeq) =
          (closed ++ [active, { firstSeq := next, batches := [events] }]).head?.map (·.firstSeq) := by
        cases closed <;> simp
      have hdrop :
          (closed ++ [active, { firstSeq := next, batches := [events] }]).dropLast =
            closed ++ [active] := by
        simp
      have hnonemptyActive : active.batches ≠ [] := by
        have hrotNeed : activeNonempty log = true := by
          simp [needsRotate] at hneed'
          exact hneed'.1.1
        have hbytes : headerLen < (encodedFile active).bytes.length := by
          have : log.active = encodedFile active := hactive
          simp [activeNonempty, fileValidBytes, this] at hrotNeed
          exact hrotNeed
        intro hempty
        have : (encodedFile active).bytes.length = headerLen := by
          simp [encodedFile, encodeSegment, hempty, encodeBatches, encodeHeader_length, headerLen]
        omega
      have hclosedNew : closedNonempty (closed ++ [active]) = true := by
        have hold : closedNonempty (closed ++ [active]).dropLast = true := by
          have := hchain0
          cases hs : closed ++ [active] with
          | nil =>
            cases hne0 hs
          | cons s rest =>
            simp [chainOk, hs] at this
            exact this.1.1.2
        cases closed with
        | nil =>
          simp [closedNonempty, hnonemptyActive]
        | cons s rest =>
          have hclosedOnly : closedNonempty (s :: rest) = true := by
            have hdropClosed : (s :: (rest ++ [active])).dropLast = s :: rest := by
              simp [List.dropLast_cons_of_ne_nil]
            have hold' : closedNonempty (s :: (rest ++ [active])).dropLast = true := by
              simpa using hold
            simpa [hdropClosed] using hold'
          exact closedNonempty_append_nonempty (s :: rest) active hclosedOnly hnonemptyActive
      have hseqNew :
          seqChainOk (some 1)
              (closed ++ [active, { firstSeq := next, batches := [events] }]) =
            true := by
        have hsnoc :=
          seqChainOk_snoc_empty 1 (closed ++ [active]) next hseqChain hne0 (by
            have : (closed ++ [active]).getLast hne0 = active := by
              simp [List.getLast]
            simpa [this] using hnextActive)
        have hseqEmpty :
            seqChainOk (some 1)
                (closed ++ [active, { firstSeq := next, batches := [] }]) =
              true := by
          simpa using hsnoc
        have hseqEq :
            seqChainOk (some 1)
                (closed ++ [active, { firstSeq := next, batches := [events] }]) =
              seqChainOk (some 1)
                (closed ++ [active, { firstSeq := next, batches := [] }]) := by
          simpa using
            seqChainOk_last_batches 1 (closed ++ [active])
              { firstSeq := next, batches := [] } [events] []
        simpa [hseqEq] using hseqEmpty
      have htsNew :
          timestampChainOk none
              (closed ++ [active, { firstSeq := next, batches := [events] }]) =
            true := by
        have htsOld := (chainOk_contiguous (closed ++ [active]) hchain0).2
        have htsEvents : timestampsOk flat.lastTimestamp (events.map (·.timestamp)) = true := by
          have hbatch : batchTimestampsOk flat.lastTimestamp inputs = true := by
            unfold stepAppendBatch at hstep
            split at hstep
            · cases hstep
            · split at hstep
              · cases hstep
              · split at hstep
                · cases hstep
                · simp_all
          have hmap : events.map (·.timestamp) = inputs.map (·.timestamp) := by
            rw [hevents]
            exact assignSeqs_timestamps next inputs
          simpa [batchTimestampsOk, hmap] using hbatch
        have hlastTs :
            ((closed ++ [active]).getLast hne0).lastTimestamp = flat.lastTimestamp := by
          have hneEv : active.events ≠ [] := by
            intro hempty
            cases hb : active.batches with
            | nil =>
              exact hnonemptyActive hb
            | cons b bs =>
              have hwfA :=
                active_wellFormed_of_batch active (hseq0 active (by simp))
                  (hok0 active (by simp))
              have hbne : batchesNonempty (b :: bs) = true := by
                have := hwfA
                simp [wellFormed, Bool.and_eq_true, hb] at this
                exact this.1.1.2
              simp [batchesNonempty] at hbne
              have hflat : active.events = b ++ bs.flatten := by
                simp [LogState.events, hb, List.flatten]
              have hbnil : b = [] := by
                have : b ++ bs.flatten = [] := by
                  simpa [hflat] using hempty
                exact (List.append_eq_nil_iff.mp this).1
              exact hbne.1 hbnil
          have htsEq := flatten_lastTimestamp_of_nonempty_active closed active hneEv
          have hlast : (closed ++ [active]).getLast hne0 = active := by
            simp [List.getLast]
          have hflatTs : flat.lastTimestamp = active.lastTimestamp := by
            simpa [hflatEq] using htsEq
          rw [hlast, hflatTs]
        have htsActive :
            timestampsOk ((closed ++ [active]).getLast hne0).lastTimestamp
                (({ firstSeq := next, batches := [events] } : LogState).events.map (·.timestamp)) =
              true := by
          have hev : ({ firstSeq := next, batches := [events] } : LogState).events = events := by
            simp [LogState.events]
          have htsFlat := htsEvents
          rw [← hlastTs] at htsFlat
          simpa [hev] using htsFlat
        have hlastEv : ((closed ++ [active]).getLast hne0).events ≠ [] := by
          have hlast : (closed ++ [active]).getLast hne0 = active := by
            simp [List.getLast]
          intro hempty
          have hneEv : active.events ≠ [] := by
            intro hnone
            cases hb : active.batches with
            | nil =>
              exact hnonemptyActive hb
            | cons b bs =>
              have hwfA :=
                active_wellFormed_of_batch active (hseq0 active (by simp))
                  (hok0 active (by simp))
              have hbne : batchesNonempty (b :: bs) = true := by
                have := hwfA
                simp [wellFormed, Bool.and_eq_true, hb] at this
                exact this.1.1.2
              simp [batchesNonempty] at hbne
              have hflat : active.events = b ++ bs.flatten := by
                simp [LogState.events, hb, List.flatten]
              have hbnil : b = [] := by
                have : b ++ bs.flatten = [] := by
                  simpa [hflat] using hnone
                exact (List.append_eq_nil_iff.mp this).1
              exact hbne.1 hbnil
          exact hneEv (by simpa [hlast] using hempty)
        have happTs :=
          timestampChainOk_append_last none (closed ++ [active])
            { firstSeq := next, batches := [events] } htsOld hne0 htsActive hlastEv
        simpa using happTs
      cases hhead : closed ++ [active, { firstSeq := next, batches := [events] }] with
      | nil =>
        simp at hhead
      | cons s rest =>
        have hchainGoal :
            chainOk (closed ++ [active, { firstSeq := next, batches := [events] }]) = true := by
          cases hfull : closed ++ [active, { firstSeq := next, batches := [events] }] with
          | nil =>
            simp at hfull
          | cons u us =>
            have hdropU : (u :: us).dropLast = closed ++ [active] := by
              simpa [hfull] using hdrop
            have hseqU : seqChainOk (some 1) (u :: us) = true := by
              simpa [hfull] using hseqNew
            have htsU : timestampChainOk none (u :: us) = true := by
              simpa [hfull] using htsNew
            simp [chainOk, hdropU, hclosedNew, hseqU, htsU]
            have hfirst1 : u.firstSeq = 1 := by
              have := hchain0
              cases hold : closed ++ [active] with
              | nil =>
                cases hne0 hold
              | cons t ts =>
                simp [chainOk, hold] at this
                have ht : t.firstSeq = 1 := by
                  simpa using this.1.1.1
                have hut : u.firstSeq = t.firstSeq := by
                  have hheads :
                      (closed ++ [active, { firstSeq := next, batches := [events] }]).head? =
                        (closed ++ [active]).head? := by
                    cases closed <;> simp
                  have hu : some u = some t := by
                    calc
                      some u = (u :: us).head? := rfl
                      _ = (closed ++ [active, { firstSeq := next, batches := [events] }]).head? := by
                        simp [hfull]
                      _ = (closed ++ [active]).head? := hheads
                      _ = (t :: ts).head? := by
                        simp [hold]
                      _ = some t := rfl
                  exact congrArg LogState.firstSeq (Option.some.inj hu)
                simp [hut, ht]
            simp [hfirst1]
        simpa [hhead] using hchainGoal
    have hne' : closed ++ [active, { firstSeq := next, batches := [events] }] ≠ [] := by
      simp
    have hp := rotate_closed_prefix log rotated flat hrotate'
    have hempty := rotate_opens_empty_active log rotated flat next hrotate' hnext
    have hfiles :
        segmentFiles log' =
          (closed ++ [active, { firstSeq := next, batches := [events] }]).map encodedFile := by
      have hactBytes :
          log'.active.bytes =
            encodeHeader { firstSeq := next } ++ encodeFrame events := by
        simp [hact', appendActiveBytes, hempty.1, emptySegmentFile, hevEq]
      have hactSeq : log'.active.fileSeq = next := by
        simp [hact', appendActiveBytes, hempty.1, emptySegmentFile, hevEq]
      have henc :
          encodedFile { firstSeq := next, batches := [events] } =
            { fileSeq := next, bytes := encodeHeader { firstSeq := next } ++ encodeFrame events } := by
        simp [encodedFile, encodeSegment, encodeBatches]
      have hactive' : log'.active = encodedFile { firstSeq := next, batches := [events] } := by
        cases hla : log'.active
        simp [hla] at hactSeq hactBytes
        simp [henc, hactSeq, hactBytes]
      simp [segmentFiles, hclosed', hp.2.1, hlog, hactive, encodedFile, hactive']
    have hne' : closed ++ [active, { firstSeq := next, batches := [events] }] ≠ [] := by
      simp
    have hdec' := decode_encoded_states _ hne' hsort' hseq' hok' hchain'
    rw [hfiles, hdec']
    have hfirst : flat'.firstSeq = flat.firstSeq := by
      simp [hflat']
    have hbatches : flat'.batches = flat.batches ++ [events] := by
      simp [hflat', hevs]
    have hflatFirst :
        (flattenStates (closed ++ [active])).firstSeq = flat.firstSeq := by
      rw [hflatEq]
    have hnewFirst :
        (flattenStates (closed ++ [active, { firstSeq := next, batches := [events] }])).firstSeq =
          flat.firstSeq := by
      cases closed with
      | nil =>
        simp [flattenStates, hflatEq]
      | cons s rest =>
        simp [flattenStates, hflatEq]
    have hnewBatches :
        (flattenStates (closed ++ [active, { firstSeq := next, batches := [events] }])).batches =
          flat.batches ++ [events] := by
      have := flatten_batches_append_active (closed ++ [active]) { firstSeq := next, batches := [] } events
      have hemptyBatches :
          flattenStates ((closed ++ [active]) ++ [{ firstSeq := next, batches := [] }]) =
            flattenStates (closed ++ [active]) := by
        simpa using flatten_append_empty_active closed active next
      have happb :=
        flatten_batches_append_active (closed ++ [active])
          { firstSeq := next, batches := [] } events
      have hassoc :
          closed ++ [active, { firstSeq := next, batches := [events] }] =
            (closed ++ [active]) ++ [{ firstSeq := next, batches := [events] }] := by
        simp
      rw [hassoc]
      have happb' :
          (flattenStates
              ((closed ++ [active]) ++
                [{ firstSeq := next, batches := [events] }])).batches =
            (flattenStates ((closed ++ [active]) ++ [{ firstSeq := next, batches := [] }])).batches ++
              [events] := by
        simpa using happb
      rw [happb', hemptyBatches, hflatEq]
    have heq :=
      logState_eq_of_fields
        (flattenStates (closed ++ [active, { firstSeq := next, batches := [events] }])) flat'
        (by simp [hnewFirst, hfirst]) (by simp [hnewBatches, hbatches])
    simp [heq, hwf', hevents']
  | inr hnr =>
    have hno' : needsRotate log flat.nextSeq (encodedFrameLen events) = false := by
      simpa [hflat1, hevEq] using hnr.1
    have hseqChain := (chainOk_contiguous (closed ++ [active]) hchain0).1
    have hnextActive : active.nextSeq = some next := by
      have := flatten_nextSeq_chain 1 (closed ++ [active]) hne0 hseqChain
      have hflatNext : (flattenStates (closed ++ [active])).nextSeq = some next := by
        simpa [hflatEq] using hnext
      simpa [this] using hflatNext
    have htsRel :
        active.lastTimestamp = none ∨ active.lastTimestamp = flat.lastTimestamp := by
      cases ha : active.events with
      | nil =>
        left
        exact active_lastTimestamp_none_of_empty active ha
      | cons e es =>
        right
        have hneEv : active.events ≠ [] := by
          simp [ha]
        have := flatten_lastTimestamp_of_nonempty_active closed active hneEv
        simpa [hflatEq] using this.symm
    have hstepA :=
      stepAppendBatch_active_of_flat flat active inputs flat' hstep
        (by simp [hnextActive, hnext]) htsRel
    rcases hstepA with ⟨active', hstepActive⟩
    have hokActive' :=
      batchChainOk_step active active' inputs (hseq0 active (by simp))
        (hok0 active (by simp)) hstepActive
    have hbatchesA' : active'.batches = active.batches ++ [events] := by
      rcases stepAppendBatch_batch active active' inputs hstepActive with
        ⟨nA, evA, hnA, hevA, hs, _, _⟩
      have : nA = next := by
        rw [hnextActive] at hnA
        cases hnA
        rfl
      have hevA' : evA = events := by
        simp [hevA, this, hevents]
      simp [hs, hevA']
    have hactiveEq : active' = { active with batches := active.batches ++ [events] } := by
      rcases stepAppendBatch_batch active active' inputs hstepActive with
        ⟨_, _, _, _, hs, _, _⟩
      apply logState_eq_of_fields
      · simp [hs]
      · simp [hs]
        have hbatches := hbatchesA'
        simp [hs] at hbatches
        exact hbatches
    have hne' : closed ++ [{ active with batches := active.batches ++ [events] }] ≠ [] := by
      simp
    have hfileSeqs :
        ((closed ++ [({ active with batches := active.batches ++ [events] } : LogState)]).map
              encodedFile).map
            (·.fileSeq) =
          ((closed ++ [active]).map encodedFile).map (·.fileSeq) := by
      simp [encodedFile]
    have hsort' :
        sortSegments
            ((closed ++ [{ active with batches := active.batches ++ [events] }]).map encodedFile) =
          (closed ++ [{ active with batches := active.batches ++ [events] }]).map encodedFile :=
      sortSegments_id_of_fileSeqs _ _ hfileSeqs.symm hsort0
    have hseq' :
        ∀ s ∈ closed ++ [{ active with batches := active.batches ++ [events] }],
          s.firstSeq ≠ 0 := by
      intro s hs
      simp [List.mem_append, List.mem_cons, List.mem_singleton] at hs
      rcases hs with hin | heq
      · exact hseq0 s (by simp [List.mem_append, hin])
      · subst heq
        exact hseq0 active (by simp)
    have hok' :
        ∀ s ∈ closed ++ [{ active with batches := active.batches ++ [events] }],
          batchChainOk (some s.firstSeq) none s.batches = true := by
      intro s hs
      simp [List.mem_append, List.mem_cons, List.mem_singleton] at hs
      rcases hs with hin | heq
      · exact hok0 s (by simp [List.mem_append, hin])
      · subst heq
        simpa [hactiveEq] using hokActive'
    have hchain' :
        chainOk (closed ++ [{ active with batches := active.batches ++ [events] }]) = true := by
      have hdrop :
          (closed ++ [{ active with batches := active.batches ++ [events] }]).dropLast =
            (closed ++ [active]).dropLast := by
        cases closed with
        | nil =>
          simp
        | cons s rest =>
          simp [List.dropLast]
      have hclosedSame :
          closedNonempty
              (closed ++ [{ active with batches := active.batches ++ [events] }]).dropLast =
            closedNonempty (closed ++ [active]).dropLast := by
        simp [hdrop]
      have hseqSame :
          seqChainOk (some 1)
              (closed ++ [{ active with batches := active.batches ++ [events] }]) =
            seqChainOk (some 1) (closed ++ [active]) := by
        simpa using
          seqChainOk_last_batches 1 closed active (active.batches ++ [events]) active.batches
      have htsOld := (chainOk_contiguous (closed ++ [active]) hchain0).2
      have htsNew :
          timestampChainOk none
              (closed ++ [{ active with batches := active.batches ++ [events] }]) =
            true := by
        cases hc : closed with
        | nil =>
          have hwfA' :=
            stepAppendBatch_preserves_wellFormed active active' inputs
              (active_wellFormed_of_batch active (hseq0 active (by simp)) (hok0 active (by simp)))
              hstepActive
          have htsA' : timestampsNondec none active'.events = true :=
            (wellFormed_seq active' hwfA').2.2
          have htsOk : timestampsOk none (active'.events.map (·.timestamp)) = true := by
            simpa [timestampsOk_eq_nondec] using htsA'
          simpa [timestampChainOk, hactiveEq, LogState.events] using htsOk
        | cons s rest =>
          have htsEvents : timestampsOk flat.lastTimestamp (events.map (·.timestamp)) = true := by
            have hbatch : batchTimestampsOk flat.lastTimestamp inputs = true := by
              unfold stepAppendBatch at hstep
              split at hstep
              · cases hstep
              · split at hstep
                · cases hstep
                · split at hstep
                  · cases hstep
                  · simp_all
            have hmap : events.map (·.timestamp) = inputs.map (·.timestamp) :=
              assignSeqs_timestamps next inputs ▸ by simp [hevents]
            simpa [batchTimestampsOk, hmap] using hbatch
          cases ha : active.events with
          | nil =>
            have hclosedNe : closed ≠ [] := by
              simp [hc]
            have htsClosed : timestampChainOk none closed = true := by
              have hfullTs : timestampChainOk none (closed ++ [active]) = true := htsOld
              cases hcl : closed with
              | nil =>
                cases hclosedNe hcl
              | cons u us =>
                simp [timestampChainOk] 
                have := hfullTs
                simp [hcl, timestampChainOk] at this
                refine ⟨this.1, ?_⟩
                cases us with
                | nil =>
                  simp [timestampChainOk]
                | cons v vs =>
                  have htail : timestampChainOk (lastTsAfter none u.events) ((v :: vs) ++ [active]) = true := by
                    simpa using this.2
                  have hneTail : v :: vs ≠ [] := by simp
                  exact timestampChainOk_drop_last_empty (lastTsAfter none u.events) (v :: vs) active
                    htail hneTail
            have hclosedNonempty : closedNonempty closed = true := by
              have := hchain0
              simp [chainOk, hc] at this
              have hdropClosed : (s :: (rest ++ [active])).dropLast = s :: rest := by
                simp [List.dropLast]
              have : closedNonempty (s :: rest) = true := by
                simpa [hdropClosed] using this.1.1.2
              simpa [hc] using this
            have hlastClosedEv : (closed.getLast hclosedNe).events ≠ [] := by
              have hneBatch : (closed.getLast hclosedNe).batches ≠ [] := by
                intro hempty
                have hfalse := closedNonempty_false_of_last_empty closed hclosedNe hempty
                simp [hfalse] at hclosedNonempty
              have hokLast := hok0 (closed.getLast hclosedNe) (by
                have : closed.getLast hclosedNe ∈ closed := List.getLast_mem hclosedNe
                simp [this])
              have hwfLast :=
                active_wellFormed_of_batch (closed.getLast hclosedNe)
                  (hseq0 _ (by
                    have : closed.getLast hclosedNe ∈ closed := List.getLast_mem hclosedNe
                    simp [this]))
                  hokLast
              have hbne : batchesNonempty (closed.getLast hclosedNe).batches = true := by
                simp [wellFormed, Bool.and_eq_true] at hwfLast
                exact hwfLast.1.1.2
              intro hempty
              cases hb : (closed.getLast hclosedNe).batches with
              | nil =>
                exact hneBatch hb
              | cons b bs =>
                have hb' : batchesNonempty (b :: bs) = true := by
                  simpa [hb] using hbne
                simp [batchesNonempty] at hb'
                have hflat : (closed.getLast hclosedNe).events = b ++ bs.flatten := by
                  simp [LogState.events, hb, List.flatten]
                have hbnil : b = [] := by
                  have : b ++ bs.flatten = [] := by
                    simpa [hflat] using hempty
                  exact (List.append_eq_nil_iff.mp this).1
                exact hb'.1 hbnil
            have hlastClosed :
                (closed.getLast hclosedNe).lastTimestamp = flat.lastTimestamp := by
              have hflatEv : flat.events = (flattenStates closed).events := by
                have := hflatEq
                have hflatClosedEv :
                    (flattenStates (closed ++ [active])).events = (flattenStates closed).events := by
                  have hev := flatten_events_append closed active
                  cases hcl : closed with
                  | nil =>
                    cases hclosedNe hcl
                  | cons u us =>
                    have hev' :
                        (flattenStates (u :: us ++ [active])).events =
                          (flattenStates (u :: us)).events ++ active.events := by
                      simpa [hcl] using hev
                    rw [hev', ha]
                    simp
                simpa [hflatEq] using hflatClosedEv
              have hneClosedEv : (flattenStates closed).events ≠ [] := by
                intro hempty
                have hsplit : closed.dropLast ++ [closed.getLast hclosedNe] = closed :=
                  (dropLast_append_getLast closed hclosedNe)
                have hflatClosed :
                    (flattenStates closed).events =
                      (flattenStates (closed.dropLast ++ [closed.getLast hclosedNe])).events := by
                  simp [hsplit]
                have hlast : (closed.getLast hclosedNe).events = [] := by
                  have hev := flatten_events_append closed.dropLast (closed.getLast hclosedNe)
                  cases hd : closed.dropLast with
                  | nil =>
                    have : (flattenStates closed).events = (closed.getLast hclosedNe).events := by
                      simpa [hflatClosed, hd] using hev
                    simpa [this] using hempty
                  | cons u us =>
                    have : (flattenStates closed).events =
                        (flattenStates (u :: us)).events ++ (closed.getLast hclosedNe).events := by
                      simpa [hflatClosed, hd] using hev
                    have happ : (flattenStates (u :: us)).events ++ (closed.getLast hclosedNe).events = [] := by
                      simpa [this] using hempty
                    exact (List.append_eq_nil_iff.mp happ).2
                exact hlastClosedEv hlast
              have htsFlat :=
                flatten_lastTimestamp_of_nonempty_active closed.dropLast (closed.getLast hclosedNe)
                  hlastClosedEv
              have hsplit : closed.dropLast ++ [closed.getLast hclosedNe] = closed :=
                dropLast_append_getLast closed hclosedNe
              have hflatClosed : (flattenStates closed).lastTimestamp =
                  (closed.getLast hclosedNe).lastTimestamp := by
                simpa [hsplit] using htsFlat
              have hflatEvTs : flat.lastTimestamp = (flattenStates closed).lastTimestamp := by
                simp [LogState.lastTimestamp, hflatEv]
              simp [hflatEvTs, hflatClosed]
            have htsNewActive :
                timestampsOk (closed.getLast hclosedNe).lastTimestamp
                    (({ active with batches := active.batches ++ [events] } : LogState).events.map
                      (·.timestamp)) =
                  true := by
              have htsEvents : timestampsOk flat.lastTimestamp (events.map (·.timestamp)) = true :=
                htsEvents
              have hev :
                  ({ active with batches := active.batches ++ [events] } : LogState).events =
                    events := by
                have hbatches : active.batches.flatten = [] := by
                  simpa [LogState.events] using ha
                simp [LogState.events, hbatches]
              simpa [hlastClosed, hev] using htsEvents
            have happTs :=
              timestampChainOk_append_last none closed
                { active with batches := active.batches ++ [events] } htsClosed hclosedNe
                htsNewActive hlastClosedEv
            simpa [hc] using happTs
          | cons e es =>
            have hneEv : active.events ≠ [] := by
              simp [ha]
            have hlastTs : active.lastTimestamp = flat.lastTimestamp := by
              have := flatten_lastTimestamp_of_nonempty_active closed active hneEv
              simpa [hflatEq] using this.symm
            have htsActive :
                timestampsOk active.lastTimestamp (events.map (·.timestamp)) = true := by
              simpa [hlastTs] using htsEvents
            have hwfA' :=
              stepAppendBatch_preserves_wellFormed active active' inputs
                (active_wellFormed_of_batch active (hseq0 active (by simp))
                  (hok0 active (by simp)))
                hstepActive
            have htsAll : timestampsOk none (active'.events.map (·.timestamp)) = true := by
              have := (wellFormed_seq active' hwfA').2.2
              simpa [timestampsOk_eq_nondec] using this
            have hclosedNe : closed ≠ [] := by
              simp [hc]
            have htsClosed : timestampChainOk none closed = true := by
              have hfullTs : timestampChainOk none (closed ++ [active]) = true := htsOld
              cases hcl : closed with
              | nil =>
                cases hclosedNe hcl
              | cons u us =>
                simp [timestampChainOk]
                have := hfullTs
                simp [hcl, timestampChainOk] at this
                refine ⟨this.1, ?_⟩
                cases us with
                | nil =>
                  simp [timestampChainOk]
                | cons v vs =>
                  have htail :
                      timestampChainOk (lastTsAfter none u.events) ((v :: vs) ++ [active]) = true := by
                    simpa using this.2
                  exact timestampChainOk_drop_last_empty (lastTsAfter none u.events) (v :: vs) active
                    htail (by simp)
            have hlastClosedEv : (closed.getLast hclosedNe).events ≠ [] := by
              have hokLast := hok0 (closed.getLast hclosedNe) (by
                have : closed.getLast hclosedNe ∈ closed := List.getLast_mem hclosedNe
                simp [this])
              have hwfLast :=
                active_wellFormed_of_batch (closed.getLast hclosedNe)
                  (hseq0 _ (by
                    have : closed.getLast hclosedNe ∈ closed := List.getLast_mem hclosedNe
                    simp [this]))
                  hokLast
              have hbne : batchesNonempty (closed.getLast hclosedNe).batches = true := by
                simp [wellFormed, Bool.and_eq_true] at hwfLast
                exact hwfLast.1.1.2
              intro hempty
              cases hb : (closed.getLast hclosedNe).batches with
              | nil =>
                have : closedNonempty closed = false :=
                  closedNonempty_false_of_last_empty closed hclosedNe hb
                have hclosedNonempty : closedNonempty closed = true := by
                  have := hchain0
                  simp [chainOk, hc] at this
                  have hdropClosed : (s :: (rest ++ [active])).dropLast = s :: rest := by
                    simp [List.dropLast]
                  have : closedNonempty (s :: rest) = true := by
                    simpa [hdropClosed] using this.1.1.2
                  simpa [hc] using this
                simp [this] at hclosedNonempty
              | cons b bs =>
                have hb' : batchesNonempty (b :: bs) = true := by
                  simpa [hb] using hbne
                simp [batchesNonempty] at hb'
                have hflat : (closed.getLast hclosedNe).events = b ++ bs.flatten := by
                  simp [LogState.events, hb, List.flatten]
                have hbnil : b = [] := by
                  have : b ++ bs.flatten = [] := by
                    simpa [hflat] using hempty
                  exact (List.append_eq_nil_iff.mp this).1
                exact hb'.1 hbnil
            have htsPrefix :
                timestampsOk (closed.getLast hclosedNe).lastTimestamp
                    (active.events.map (·.timestamp)) = true := by
              have hfullTs : timestampChainOk none (closed ++ [active]) = true := htsOld
              exact timestampChainOk_last_event_timestamps none closed active hfullTs hclosedNe
                hlastClosedEv
            have htsAppend :
                timestampsOk (closed.getLast hclosedNe).lastTimestamp
                    ((({ active with batches := active.batches ++ [events] } : LogState).events).map
                      (·.timestamp)) =
                  true := by
              have hev :
                  ({ active with batches := active.batches ++ [events] } : LogState).events =
                    active.events ++ events := by
                simp [LogState.events, List.flatten_append]
              have htsEvents : timestampsOk flat.lastTimestamp (events.map (·.timestamp)) = true :=
                htsEvents
              have hlastTs : active.lastTimestamp = flat.lastTimestamp := hlastTs
              have htsOldActive :
                  timestampsOk (closed.getLast hclosedNe).lastTimestamp
                      (active.events.map (·.timestamp)) = true := htsPrefix
              have htsNew : timestampsOk active.lastTimestamp (events.map (·.timestamp)) = true :=
                htsActive
              have hlastActive : active.lastTimestamp =
                  lastTsAfter (closed.getLast hclosedNe).lastTimestamp active.events := by
                cases hl : active.events.getLast? with
                | none =>
                  have : active.events = [] := List.getLast?_eq_none_iff.mp hl
                  exact (hneEv this).elim
                | some e =>
                  simp [LogState.lastTimestamp, lastTsAfter, hl]
              have htsNew' :
                  timestampsOk
                      (lastTsAfter (closed.getLast hclosedNe).lastTimestamp active.events)
                      (events.map (·.timestamp)) = true := by
                simpa [hlastActive] using htsNew
              have hcat :
                  timestampsOk (closed.getLast hclosedNe).lastTimestamp
                      ((active.events ++ events).map (·.timestamp)) = true := by
                have hlastMap :
                    (active.events.map (·.timestamp)).getLast? =
                      active.events.getLast?.map (·.timestamp) := by
                  simp [List.getLast?_map]
                have hright' :
                    timestampsOk
                        (match (active.events.map (·.timestamp)).getLast? with
                        | some t => some t
                        | none => (closed.getLast hclosedNe).lastTimestamp)
                        (events.map (·.timestamp)) = true := by
                  cases hl : active.events.getLast? with
                  | none =>
                    have : active.events = [] := List.getLast?_eq_none_iff.mp hl
                    exact (hneEv this).elim
                  | some e =>
                    have hts' := htsNew'
                    simp [lastTsAfter, hl] at hts'
                    simpa [hlastMap, hl] using hts'
                have happTsOk :=
                  timestampsOk_append (closed.getLast hclosedNe).lastTimestamp
                    (active.events.map (·.timestamp)) (events.map (·.timestamp)) htsOldActive hright'
                simpa [List.map_append] using happTsOk
              have hmapAppend :
                  (active.events ++ events).map (·.timestamp) =
                    active.events.map (·.timestamp) ++ events.map (·.timestamp) := by
                simp [List.map_append]
              simpa [hev, hmapAppend] using hcat
            have happTs :=
              timestampChainOk_append_last none closed
                { active with batches := active.batches ++ [events] } htsClosed hclosedNe
                htsAppend hlastClosedEv
            simpa [hc] using happTs
      cases hfull : closed ++ [{ active with batches := active.batches ++ [events] }] with
      | nil =>
        simp at hfull
      | cons u us =>
        have hold : chainOk (closed ++ [active]) = true := hchain0
        cases hprev : closed ++ [active] with
        | nil =>
          cases hne0 hprev
        | cons t ts =>
          simp [chainOk, hprev] at hold
          have hdropU : (u :: us).dropLast = (t :: ts).dropLast := by
            simpa [hfull, hprev] using hdrop
          have hseqU : seqChainOk (some 1) (u :: us) = true := by
            have : seqChainOk (some 1) (closed ++ [{ active with batches := active.batches ++ [events] }]) =
                seqChainOk (some 1) (closed ++ [active]) := hseqSame
            have hseqPrev : seqChainOk (some 1) (closed ++ [active]) = true := by
              simpa [hprev] using hold.1.2
            have hseqEq := this
            simpa [hfull, hprev] using hseqEq.trans hseqPrev
          have htsU : timestampChainOk none (u :: us) = true := by
            simpa [hfull] using htsNew
          have hclosedU : closedNonempty (u :: us).dropLast = true := by
            simpa [hdropU] using hold.1.1.2
          have hfirstU : u.firstSeq = 1 := by
            have hheads :
                ((closed ++ [{ active with batches := active.batches ++ [events] }]).head?).map
                    (fun s : LogState => s.firstSeq) =
                  ((closed ++ [active]).head?).map (fun s : LogState => s.firstSeq) := by
              cases closed <;> simp
            have hu : some u.firstSeq = some t.firstSeq := by
              calc
                some u.firstSeq = ((u :: us).head?).map (fun s : LogState => s.firstSeq) := rfl
                _ = ((closed ++ [{ active with batches := active.batches ++ [events] }]).head?).map
                      (fun s : LogState => s.firstSeq) := by
                  simp [hfull]
                _ = ((closed ++ [active]).head?).map (fun s : LogState => s.firstSeq) := hheads
                _ = ((t :: ts).head?).map (fun s : LogState => s.firstSeq) := by
                  simp [hprev]
                _ = some t.firstSeq := rfl
            have : u.firstSeq = t.firstSeq := Option.some.inj hu
            have ht : t.firstSeq = 1 := by
              simpa using hold.1.1.1
            simp [this, ht]
          simp [chainOk, hfirstU, hclosedU, hseqU, htsU]
    have hfiles :
        segmentFiles log' =
          (closed ++ [{ active with batches := active.batches ++ [events] }]).map encodedFile := by
      have hactBytes :
          log'.active.bytes = encodeSegment active ++ encodeFrame events := by
        simp [hnr.2.2.1, appendActiveBytes, hactive, encodedFile, hevEq]
      have hactSeq : log'.active.fileSeq = active.firstSeq := by
        simp [hnr.2.2.1, appendActiveBytes, hactive, encodedFile, hevEq]
      have henc :
          encodedFile { active with batches := active.batches ++ [events] } =
            { fileSeq := active.firstSeq
              bytes := encodeSegment active ++ encodeFrame events } := by
        simp [encodedFile, encodeSegment_append_frame]
      have hactive' :
          log'.active = encodedFile { active with batches := active.batches ++ [events] } := by
        cases hla : log'.active
        simp [hla] at hactSeq hactBytes
        simp [henc, hactSeq, hactBytes]
      simp [segmentFiles, hnr.2.1, hlog, encodedFile, hactive']
    have hdec' := decode_encoded_states _ hne' hsort' hseq' hok' hchain'
    rw [hfiles, hdec']
    have hfirst : flat'.firstSeq = flat.firstSeq := by
      simp [hflat']
    have hbatches : flat'.batches = flat.batches ++ [events] := by
      simp [hflat', hevs]
    have hnewFirst :
        (flattenStates (closed ++ [{ active with batches := active.batches ++ [events] }])).firstSeq =
          flat.firstSeq := by
      cases closed with
      | nil =>
        simp [flattenStates, hflatEq]
      | cons s rest =>
        simp [flattenStates, hflatEq]
    have hnewBatches :
        (flattenStates (closed ++ [{ active with batches := active.batches ++ [events] }])).batches =
          flat.batches ++ [events] := by
      rw [flatten_batches_append_active, hflatEq]
    have heq :=
      logState_eq_of_fields
        (flattenStates (closed ++ [{ active with batches := active.batches ++ [events] }])) flat'
        (by simp [hnewFirst, hfirst]) (by simp [hnewBatches, hbatches])
    simp [heq, hwf', hevents']

theorem openNamed_append_ok (xs ys : List SegmentFile) (opened more : List OpenSegment)
    (hx : openNamedSegments xs = .ok opened)
    (hy : openNamedSegments ys = .ok more) :
    openNamedSegments (xs ++ ys) = .ok (opened ++ more) := by
  induction xs generalizing opened with
  | nil =>
    simp [openNamedSegments] at hx
    cases hx
    simpa using hy
  | cons f rest ih =>
    simp [openNamedSegments] at hx
    cases hd : decodeNamedSegment f with
    | error err =>
      simp [hd] at hx
    | ok one =>
      simp [hd] at hx
      cases hr : openNamedSegments rest with
      | error err =>
        simp [hr] at hx
      | ok restOpened =>
        simp [hr] at hx
        cases hx
        simp [openNamedSegments, hd, ih restOpened hr]

theorem openNamed_ok_implies_streamScan (files : List SegmentFile) (opened : List OpenSegment)
    (h : openNamedSegments files = .ok opened) :
    ∀ f ∈ files, ∃ state idx, streamScan f.bytes = .ok (state, idx) := by
  induction files generalizing opened with
  | nil =>
    intro f hf
    cases hf
  | cons f rest ih =>
    simp [openNamedSegments] at h
    cases hd : decodeNamedSegment f with
    | error err =>
      simp [hd] at h
    | ok one =>
      simp [hd] at h
      cases hr : openNamedSegments rest with
      | error err =>
        simp [hr] at h
      | ok more =>
        intro g hg
        simp at hg
        cases hg with
        | inl heq =>
          subst heq
          unfold decodeNamedSegment at hd
          cases hs : streamScan g.bytes with
          | error err =>
            simp [hs] at hd
          | ok pair =>
            exact ⟨pair.1, pair.2, rfl⟩
        | inr hin =>
          exact ih more hr g hin

theorem open_named_fail_implies_open (files : List SegmentFile) (err : LogError)
    (hsort : sortSegments files = files)
    (hne : files ≠ [])
    (hfail : openNamedSegments files = .error err) :
    openSegments files = .error err := by
  cases files with
  | nil =>
    exact (hne rfl).elim
  | cons f rest =>
    simp [openSegments, hsort, hfail]

theorem repairClosed_error_fails (files : List SegmentFile) (err : LogError)
    (hsort : sortSegments files = files)
    (hlast : files.getLast? ≠ none)
    (hfail : repairClosed files.dropLast = .error err) :
    repairSegments files = .error err := by
  unfold repairSegments
  rw [hsort]
  cases hgl : files.getLast? with
  | none =>
    simp [hgl] at hlast
  | some active =>
    simp [hgl, hfail]

theorem empty_closed_fails_repair_general (closed : List SegmentFile) (f active : SegmentFile)
    (opened : OpenSegment) (pref : List OpenSegment)
    (hsort : sortSegments (closed ++ [f, active]) = closed ++ [f, active])
    (hpref : repairClosed closed = .ok pref)
    (hdec : decodeNamedSegment f = .ok opened)
    (hempty : opened.state.batches.isEmpty = true) :
    repairSegments (closed ++ [f, active]) = .error .corruptBody := by
  have hy : repairClosed [f] = .error .corruptBody := by
    simp [repairClosed, hdec, hempty]
  have hrep := repairClosed_append_error closed [f] pref .corruptBody hpref hy
  have hdrop : (closed ++ [f, active]).dropLast = closed ++ [f] := by
    simp
  have hlast : (closed ++ [f, active]).getLast? = some active := by
    simp
  unfold repairSegments
  simp [hsort, hlast, hdrop, hrep]

theorem closedNonempty_snoc_false (states : List LogState) (s : LogState)
    (hempty : s.batches = []) :
    closedNonempty (states ++ [s]) = false := by
  induction states with
  | nil =>
    simp [closedNonempty, hempty]
  | cons x xs ih =>
    simp [closedNonempty, ih]

theorem empty_closed_fails_open (closed : List SegmentFile) (f active : SegmentFile)
    (pref : List OpenSegment) (opened activeOpened : OpenSegment)
    (hsort : sortSegments (closed ++ [f, active]) = closed ++ [f, active])
    (hpref : openNamedSegments closed = .ok pref)
    (hdec : decodeNamedSegment f = .ok opened)
    (hact : decodeNamedSegment active = .ok activeOpened)
    (hempty : opened.state.batches.isEmpty = true) :
    ∃ err, openSegments (closed ++ [f, active]) = .error err := by
  have htail : openNamedSegments [f, active] = .ok [opened, activeOpened] := by
    simp [openNamedSegments, hdec, hact]
  have hnamed := openNamed_append_ok closed [f, active] pref [opened, activeOpened] hpref htail
  have hdrop :
      (statesOf (pref ++ [opened, activeOpened])).dropLast =
        statesOf pref ++ [opened.state] := by
    simp [statesOf]
  have hbatches : opened.state.batches = [] := by
    simpa using hempty
  have hfalse : closedNonempty (statesOf pref ++ [opened.state]) = false :=
    closedNonempty_snoc_false (statesOf pref) opened.state hbatches
  have hchain : chainOk (statesOf (pref ++ [opened, activeOpened])) = false := by
    cases hs : statesOf (pref ++ [opened, activeOpened]) with
    | nil =>
      simp [statesOf] at hs
    | cons st rest =>
      have hdrop' : (st :: rest).dropLast = statesOf pref ++ [opened.state] := by
        simpa [hs] using hdrop
      simp [chainOk, hdrop', hfalse]
  cases hs : closed ++ [f, active] with
  | nil =>
    simp at hs
  | cons g gs =>
    have hsorted : sortSegments (g :: gs) = g :: gs := by
      simpa [hs] using hsort
    have hnamed' : openNamedSegments (g :: gs) = .ok (pref ++ [opened, activeOpened]) := by
      simpa [hs] using hnamed
    refine ⟨chainError (statesOf (pref ++ [opened, activeOpened])), ?_⟩
    simp [openSegments, hsorted, hnamed', hchain]

theorem chain_fail_open_and_repair (files : List SegmentFile) (opened : List OpenSegment)
    (closedOpened : List OpenSegment) (trimmed : SegmentFile) (activeOpened : OpenSegment)
    (hsort : sortSegments files = files)
    (hne : files ≠ [])
    (hopen : openNamedSegments files = .ok opened)
    (hchain : chainOk (statesOf opened) = false)
    (hrepairClosed : repairClosed files.dropLast = .ok closedOpened)
    (hrepairActive : repairNamedActive (files.getLast hne) = .ok (trimmed, activeOpened))
    (hchainR : chainOk (statesOf (closedOpened ++ [activeOpened])) = false) :
    openSegments files = .error (chainError (statesOf opened)) ∧
      repairSegments files =
        .error (chainError (statesOf (closedOpened ++ [activeOpened]))) := by
  cases files with
  | nil =>
    exact (hne rfl).elim
  | cons f rest =>
    constructor
    · have hfalse : chainOk (statesOf opened) = false := hchain
      simp [openSegments, hsort, hopen, hfalse]
    · unfold repairSegments
      rw [hsort]
      cases rest with
      | nil =>
        have hdrop : ([f] : List SegmentFile).dropLast = [] := rfl
        have hclosedNil : repairClosed [] = .ok closedOpened := by
          simpa [hdrop] using hrepairClosed
        have hact : repairNamedActive f = .ok (trimmed, activeOpened) := by
          simpa using hrepairActive
        simp [repairClosed, hclosedNil, hact, hchainR]
      | cons g gs =>
        cases hgl : (g :: gs).getLast? with
        | none =>
          simp [List.getLast?] at hgl
        | some activeFile =>
          have hlastEq : activeFile = (f :: g :: gs).getLast hne := by
            have hsome := List.getLast?_eq_some_getLast hne
            have hcons : (f :: g :: gs).getLast? = (g :: gs).getLast? := by
              simp [List.getLast?]
            rw [hcons, hgl] at hsome
            exact Option.some.inj hsome
          subst hlastEq
          have hdrop : (f :: g :: gs).dropLast = f :: (g :: gs).dropLast := by
            simp
          have hclosedDrop : repairClosed (f :: (g :: gs).dropLast) = .ok closedOpened := by
            simpa [hdrop] using hrepairClosed
          have hlastTail : (g :: gs).getLast (by simp) = (f :: g :: gs).getLast hne := by
            simp [List.getLast]
          simp
          rw [hgl, hclosedDrop]
          have hactTail :
              repairNamedActive ((g :: gs).getLast (by simp)) = .ok (trimmed, activeOpened) := by
            rw [hlastTail]
            exact hrepairActive
          simp [hactTail, hchainR]

theorem openNamed_prefix_error (xs ys : List SegmentFile) (err : LogError)
    (h : openNamedSegments xs = .error err) :
    openNamedSegments (xs ++ ys) = .error err := by
  induction xs with
  | nil =>
    simp [openNamedSegments] at h
  | cons f rest ih =>
    simp [openNamedSegments] at h ⊢
    cases hd : decodeNamedSegment f with
    | error e =>
      simp [hd] at h
      cases h
      simp [hd]
    | ok one =>
      simp [hd] at h ⊢
      cases hr : openNamedSegments rest with
      | error e =>
        simp [hr] at h
        cases h
        simp [ih hr]
      | ok more =>
        simp [hr] at h

theorem files_dropLast_append_last (files : List SegmentFile) (hne : files ≠ []) :
    files.dropLast ++ [files.getLast hne] = files := by
  induction files with
  | nil =>
    exact (hne rfl).elim
  | cons f rest ih =>
    cases rest with
    | nil =>
      simp
    | cons g gs =>
      have hne' : g :: gs ≠ [] := by simp
      have := ih hne'
      simp [List.dropLast, List.getLast]
      exact this

theorem closed_segment_strict (files : List SegmentFile) (err : LogError)
    (hsort : sortSegments files = files)
    (hlast : files.getLast? ≠ none)
    (hfail : repairClosed files.dropLast = .error err)
    (hopenFail : openNamedSegments files.dropLast = .error err)
    (hne : files ≠ []) :
    repairSegments files = .error err ∧ openSegments files = .error err := by
  have hr := repairClosed_error_fails files err hsort hlast hfail
  have hsplit := files_dropLast_append_last files hne
  have hnamed : openNamedSegments files = .error err := by
    rw [← hsplit]
    exact openNamed_prefix_error files.dropLast [files.getLast hne] err hopenFail
  exact ⟨hr, open_named_fail_implies_open files err hsort hne hnamed⟩

theorem open_non_mutating_fails_loudly
    (closed : List SegmentFile) (active : SegmentFile) (err : LogError)
    (hsort : sortSegments (closed ++ [active]) = closed ++ [active])
    (pref : List OpenSegment)
    (hclosed : openNamedSegments closed = .ok pref)
    (htorn : streamScan active.bytes = .error err) :
    openSegments (closed ++ [active]) = .error err ∧
      openExisting (closed ++ [active]) = .error err ∧
        decodeSegments (closed ++ [active]) = .error err ∧
          readAfterSegments (closed ++ [active]) 0 8 = .error err := by
  have hdec : decodeNamedSegment active = .error err := by
    simp [decodeNamedSegment, htorn]
  have hy : openNamedSegments [active] = .error err := by
    simp [openNamedSegments, hdec]
  have hnamed := openNamed_append_error closed [active] pref err hclosed hy
  have hne : closed ++ [active] ≠ [] := by
    simp
  cases hs : closed ++ [active] with
  | nil =>
    exact (hne hs).elim
  | cons f rest =>
    have hsorted : sortSegments (f :: rest) = f :: rest := by
      simpa [hs] using hsort
    have hnamed' : openNamedSegments (f :: rest) = .error err := by
      simpa [hs] using hnamed
    simp [openSegments, openExisting, decodeSegments, readAfterSegments, hsorted, hnamed']

theorem rotation_crash_recovery (s : LogState) (next : UInt64)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true)
    (hnext : s.nextSeq = some next)
    (hnext0 : next ≠ 0)
    (hchain : chainOk [s, { firstSeq := next, batches := [] }] = true)
    (hsort :
      sortSegments [encodedFile s, emptySegmentFile next] =
        [encodedFile s, emptySegmentFile next])
    (hneActive : s.batches ≠ [])
    (hsortTorn :
      sortSegments
          [encodedFile s, { fileSeq := next, bytes := (emptySegmentFile next).bytes.take 16 }] =
        [encodedFile s, { fileSeq := next, bytes := (emptySegmentFile next).bytes.take 16 }]) :
    rotate { closed := [], active := encodedFile s, maxSegmentBytes := defaultMaxSegmentBytes } s =
        .ok
          { closed := [encodedFile s]
            active := emptySegmentFile next
            maxSegmentBytes := defaultMaxSegmentBytes } ∧
      openSegments [encodedFile s, emptySegmentFile next] =
        .ok [encodedOpen s, encodedOpen { firstSeq := next, batches := [] }] ∧
      decodeSegments [encodedFile s, emptySegmentFile next] =
        .ok (flattenStates [s, { firstSeq := next, batches := [] }]) ∧
        (flattenStates [s, { firstSeq := next, batches := [] }]).events = s.events ∧
          openSegments
              [encodedFile s,
                { fileSeq := next, bytes := (emptySegmentFile next).bytes.take 16 }] =
            .error .corruptHeader ∧
            repairSegments
                [encodedFile s,
                  { fileSeq := next, bytes := (emptySegmentFile next).bytes.take 16 }] =
              .error .corruptHeader := by
  have hemptyOk : batchChainOk (some next) none ([] : List (List Event)) = true := by
    simp [batchChainOk]
  have hbytes : headerLen < (encodedFile s).bytes.length := by
    have hlen : (encodeSegment s).length = headerLen + (encodeBatches s.batches).length := by
      simp [encodeSegment, encodeHeader_length, headerLen]
    have hpos : 0 < (encodeBatches s.batches).length := by
      cases hb : s.batches with
      | nil =>
        exact (hneActive hb).elim
      | cons b bs =>
        simp [encodeBatches, encodeFrame_length]
        omega
    simp [encodedFile, hlen]
    omega
  have hrot :
      rotate { closed := [], active := encodedFile s, maxSegmentBytes := defaultMaxSegmentBytes } s =
        .ok
          { closed := [encodedFile s]
            active := emptySegmentFile next
            maxSegmentBytes := defaultMaxSegmentBytes } := by
    simp [rotate, activeNonempty, fileValidBytes, hbytes, hnext]
  have hdecS := encodedOpen_eq s hseq hok
  have hdecE := encodedOpen_eq { firstSeq := next, batches := [] } hnext0 hemptyOk
  have hemptyFile : encodedFile { firstSeq := next, batches := [] } = emptySegmentFile next := by
    simp [encodedFile, emptySegmentFile, encodeSegment, encodeBatches]
  have hopenNamed :
      openNamedSegments [encodedFile s, emptySegmentFile next] =
        .ok [encodedOpen s, encodedOpen { firstSeq := next, batches := [] }] := by
    simp [openNamedSegments, hdecS, ← hemptyFile, hdecE]
  have hopen :
      openSegments [encodedFile s, emptySegmentFile next] =
        .ok [encodedOpen s, encodedOpen { firstSeq := next, batches := [] }] := by
    simp [openSegments, hsort, hopenNamed, statesOf, encodedOpen, hchain]
  have hshort : ((emptySegmentFile next).bytes.take 16).length < headerLen := by
    simp [emptySegmentFile, encodeHeader_length, headerLen]
  have hhdr := header_short_fails ((emptySegmentFile next).bytes.take 16) hshort
  have htornScan : streamScan ((emptySegmentFile next).bytes.take 16) = .error .corruptHeader := by
    have href := stream_scan_refinement ((emptySegmentFile next).bytes.take 16)
    cases hs : streamScan ((emptySegmentFile next).bytes.take 16) with
    | error err =>
      simp [scanState, hs, hhdr.1] at href
      cases href
      rfl
    | ok pair =>
      simp [scanState, hs, hhdr.1] at href
  have hdecTorn :
      decodeNamedSegment { fileSeq := next, bytes := (emptySegmentFile next).bytes.take 16 } =
        .error .corruptHeader := by
    simp [decodeNamedSegment, htornScan]
  have hopenTorn :
      openSegments [encodedFile s, { fileSeq := next, bytes := (emptySegmentFile next).bytes.take 16 }] =
        .error .corruptHeader := by
    simp [openSegments, hsortTorn, openNamedSegments, hdecS, hdecTorn]
  have hrepairTorn :
      repairSegments [encodedFile s, { fileSeq := next, bytes := (emptySegmentFile next).bytes.take 16 }] =
        .error .corruptHeader := by
    have hclosed : repairClosed [encodedFile s] = .ok [encodedOpen s] := by
      have hemptyActive : (encodedOpen s).state.batches.isEmpty = false := by
        simp [encodedOpen, hneActive]
      simp [repairClosed, hdecS, hemptyActive]
    have hact :
        repairNamedActive { fileSeq := next, bytes := (emptySegmentFile next).bytes.take 16 } =
          .error .corruptHeader := by
      simp [repairNamedActive, hhdr.2]
    unfold repairSegments
    simp [hsortTorn, hclosed, hact]
  refine ⟨hrot, hopen, ?_, ?_, hopenTorn, hrepairTorn⟩
  · simp [decodeSegments, hopen, statesOf, encodedOpen]
  · simp [flattenStates, flattenBatches, LogState.events]

end EventLogSpec


