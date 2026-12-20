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

def firstTimestamp (s : LogState) : Option Int64 :=
  s.events.head?.map (·.timestamp)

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
    let start := findSegment opened after
    let skipped := opened.drop start
    match skipped with
    | [] => .ok []
    | s :: rest =>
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
  unfold segmentedReadAfter
  simp [hlim', hmax']
  cases hdrop : opened.drop (findSegment opened after) with
  | nil =>
    simp [readOpenSegments]
  | cons s rest =>
    simp [readOpenSegments, hlim']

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

theorem open_encoded_one (s : LogState)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true)
    (hchain : chainOk [s] = true) :
    openSegments [encodedFile s] = .ok [encodedOpen s] := by
  have hdec := encodedOpen_eq s hseq hok
  simp [openSegments, sortSegments_one, openNamedSegments, hdec, statesOf, encodedOpen, hchain]

theorem cross_segment_readAfter_refinement (states : List LogState) (after : UInt64) (limit : Nat)
    (hseq : ∀ s ∈ states, s.firstSeq ≠ 0)
    (hok : ∀ s ∈ states, batchChainOk (some s.firstSeq) none s.batches = true)
    (hw : ∀ s ∈ states, wellFormed s = true)
    (hopen : openSegments (states.map encodedFile) = .ok (states.map encodedOpen)) :
    readAfterSegments (states.map encodedFile) after limit =
        .ok (c1ReadAfter (flattenStates states) after limit) ∧
      (limit = 0 →
          segmentedReadAfter (states.map encodedOpen) after 0 = .ok []) ∧
        (after = seqMax →
          segmentedReadAfter (states.map encodedOpen) seqMax limit = .ok []) := by
  have hread := segmentedReadAfter_encoded states after limit hseq hok hw
  refine ⟨?_, ?_, ?_⟩
  · simp [readAfterSegments, hopen, hread]
  · intro hlim
    subst hlim
    simp [segmentedReadAfter]
  · intro hmax
    subst hmax
    by_cases hlim : limit = 0
    · subst hlim
      simp [segmentedReadAfter]
    · simp [segmentedReadAfter, hlim]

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
    (h : rotate log activeState = .ok log') :
    log'.closed.take log.closed.length = log.closed ∧
      (∀ f ∈ log.closed, f ∈ log'.closed) ∧
        log.active ∈ log'.closed := by
  have hp := rotate_closed_prefix log log' activeState h
  refine ⟨hp.1, ?_, ?_⟩
  · intro f hf
    simp [hp.2.1, hf]
  · simp [hp.2.1]

theorem flatten_append_empty (states : List LogState) (firstSeq : UInt64)
    (h : states ≠ []) :
    flattenStates (states ++ [{ firstSeq := firstSeq, batches := [] }]) =
      flattenStates states := by
  cases states with
  | nil =>
    cases h rfl
  | cons s rest =>
    simp [flattenStates, flattenBatches]
    induction rest generalizing s with
    | nil =>
      simp [flattenBatches]
    | cons t ts ih =>
      simp [flattenBatches, ih t]

theorem rotation_preserves_readAfter (states : List LogState) (firstSeq : UInt64)
    (after : UInt64) (limit : Nat)
    (hne : states ≠ []) :
    c1ReadAfter (flattenStates states) after limit =
      c1ReadAfter
        (flattenStates (states ++ [{ firstSeq := firstSeq, batches := [] }])) after limit := by
  have hflat := flatten_append_empty states firstSeq hne
  simp [hflat]

theorem needsRotate_empty (log : SegmentedLog) (nextSeq : Option UInt64) (frameLen : Nat)
    (h : fileValidBytes log.active = headerLen) :
    needsRotate log nextSeq frameLen = false := by
  simp [needsRotate, activeNonempty, h]

theorem needsRotate_exhausted (log : SegmentedLog) (frameLen : Nat) :
    needsRotate log none frameLen = false := by
  simp [needsRotate]

theorem empty_active_accepts_large_frame (log : SegmentedLog) (frameLen : Nat)
    (h : fileValidBytes log.active = headerLen) :
    needsRotate log (some 1) frameLen = false :=
  needsRotate_empty log (some 1) frameLen h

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

theorem closed_scan_fail_open (closed : List SegmentFile) (bad active : SegmentFile)
    (closedOpened : List OpenSegment) (err : LogError)
    (hsort : sortSegments (closed ++ [bad, active]) = closed ++ [bad, active])
    (hclosed : openNamedSegments closed = .ok closedOpened)
    (hbad : decodeNamedSegment bad = .error err) :
    openSegments (closed ++ [bad, active]) = .error err ∧
      decodeSegments (closed ++ [bad, active]) = .error err := by
  have hy : openNamedSegments [bad, active] = .error err := by
    simp [openNamedSegments, hbad]
  have hnamed := openNamed_append_error closed [bad, active] closedOpened err hclosed hy
  have hne : closed ++ [bad, active] ≠ [] := by
    simp
  cases hs : closed ++ [bad, active] with
  | nil =>
    cases hne hs
  | cons f rest =>
    have hsorted : sortSegments (f :: rest) = f :: rest := by
      simpa [hs] using hsort
    have hnamed' : openNamedSegments (f :: rest) = .error err := by
      simpa [hs] using hnamed
    simp [openSegments, hsorted, hnamed', decodeSegments]

theorem closed_scan_fail_repair (closed : List SegmentFile) (bad active : SegmentFile)
    (closedOpened : List OpenSegment) (err : LogError)
    (hsort : sortSegments (closed ++ [bad, active]) = closed ++ [bad, active])
    (hclosed : repairClosed closed = .ok closedOpened)
    (hbad : decodeNamedSegment bad = .error err) :
    repairSegments (closed ++ [bad, active]) = .error err := by
  have hy : repairClosed [bad] = .error err := by
    simp [repairClosed, hbad]
  have hrep := repairClosed_append_error closed [bad] closedOpened err hclosed hy
  have hdrop : (closed ++ [bad, active]).dropLast = closed ++ [bad] := by
    simp
  have hlast : (closed ++ [bad, active]).getLast? = some active := by
    simp
  unfold repairSegments
  simp [hsort, hlast, hdrop, hrep]

theorem empty_closed_fails_repair (f active : SegmentFile) (opened : OpenSegment)
    (hsort : sortSegments [f, active] = [f, active])
    (hdec : decodeNamedSegment f = .ok opened)
    (hempty : opened.state.batches.isEmpty = true) :
    repairSegments [f, active] = .error .corruptBody := by
  simp [repairSegments, hsort, repairClosed, hdec, hempty]

theorem header_short_fails (bs : Bytes) (h : bs.length < headerLen) :
    decodeSegment bs = .error .corruptHeader ∧ repairSegment bs = .error .corruptHeader := by
  have hh := header_truncation_fails bs h
  simp [decodeSegment, repairSegment, hh]

theorem closed_segment_strict (closed : List SegmentFile) (bad active : SegmentFile)
    (openOpened repairOpened : List OpenSegment) (err : LogError)
    (hsort : sortSegments (closed ++ [bad, active]) = closed ++ [bad, active])
    (hopenClosed : openNamedSegments closed = .ok openOpened)
    (hrepairClosed : repairClosed closed = .ok repairOpened)
    (hbad : decodeNamedSegment bad = .error err) :
    openSegments (closed ++ [bad, active]) = .error err ∧
      repairSegments (closed ++ [bad, active]) = .error err := by
  have ho :=
    closed_scan_fail_open closed bad active openOpened err hsort hopenClosed hbad
  have hr :=
    closed_scan_fail_repair closed bad active repairOpened err hsort hrepairClosed hbad
  exact ⟨ho.1, hr⟩

theorem repair_closed_bytes (closed : List SegmentFile) (opened : List OpenSegment)
    (h : repairClosed closed = .ok opened) :
    opened.map (·.file) = closed := by
  induction closed generalizing opened with
  | nil =>
    simp [repairClosed] at h
    cases h
    simp
  | cons f rest ih =>
    simp [repairClosed] at h
    cases hd : decodeNamedSegment f with
    | error err =>
      simp [hd] at h
    | ok one =>
      simp [hd] at h
      split at h
      · cases h
      · cases hr : repairClosed rest with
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

theorem repair_active_tail_only (closed : List SegmentFile) (active trimmed : SegmentFile)
    (closedOpened : List OpenSegment) (activeOpened : OpenSegment)
    (files : List SegmentFile) (opened : List OpenSegment)
    (hsort : sortSegments (closed ++ [active]) = closed ++ [active])
    (hclosed : repairClosed closed = .ok closedOpened)
    (hactive : repairNamedActive active = .ok (trimmed, activeOpened))
    (hchain : chainOk (statesOf (closedOpened ++ [activeOpened])) = true)
    (hrep : repairSegments (closed ++ [active]) = .ok (files, opened)) :
    files.take closed.length = closed ∧
      files.drop closed.length = [trimmed] ∧
        opened = closedOpened ++ [activeOpened] ∧
          (∀ f ∈ closed, f ∈ files) := by
  have hbytes := repair_closed_bytes closed closedOpened hclosed
  have hlast : (closed ++ [active]).getLast? = some active := by
    simp
  have hdrop : (closed ++ [active]).dropLast = closed := by
    simp
  unfold repairSegments at hrep
  simp [hsort, hlast, hdrop, hclosed, hactive, hchain] at hrep
  cases hrep
  rename_i hfiles hopened
  cases hfiles
  cases hopened
  have hmap : closedOpened.map (·.file) = closed := hbytes
  refine ⟨?_, ?_, rfl, ?_⟩
  · simp [hmap]
  · simp [hmap]
  · intro f hf
    simp [hmap, hf]

theorem open_uses_strict_decode (f : SegmentFile) (err : LogError)
    (h : decodeNamedSegment f = .error err) :
    decodeNamedSegment f = .error err ∧
      (streamScan f.bytes = .error err ∨
        ∃ state idx, streamScan f.bytes = .ok (state, idx) ∧ state.firstSeq != f.fileSeq) := by
  refine ⟨h, ?_⟩
  unfold decodeNamedSegment at h
  cases hs : streamScan f.bytes with
  | error e =>
    simp [hs] at h
    cases h
    exact Or.inl rfl
  | ok pair =>
    rcases pair with ⟨state, idx⟩
    simp [hs] at h
    by_cases hne : state.firstSeq = f.fileSeq
    · simp [hne] at h
    · refine Or.inr ⟨state, idx, rfl, ?_⟩
      simp [hne]

theorem open_non_mutating_fails_loudly (files : List SegmentFile) (err : LogError)
    (h : openSegments files = .error err) :
    decodeSegments files = .error err ∧
      readAfterSegments files 0 8 = .error err ∧
        openExisting files = .error err := by
  simp [decodeSegments, readAfterSegments, openExisting, h]

theorem empty_active_header_ok (seq : UInt64) (hseq : seq ≠ 0) :
    decodeSegment (encodeHeader { firstSeq := seq }) =
        .ok { firstSeq := seq, batches := [] } ∧
      repairSegment (encodeHeader { firstSeq := seq }) =
        .ok ({ firstSeq := seq, batches := [] }, headerLen) := by
  have hok : batchChainOk (some seq) none ([] : List (List Event)) = true := by
    simp [batchChainOk]
  have hdec := segment_roundtrip { firstSeq := seq, batches := [] } hseq hok
  have hrep := repair_clean_noop { firstSeq := seq, batches := [] } hseq hok
  simp [encodeSegment, encodeBatches] at hdec hrep
  exact ⟨hdec, by simpa [encodeHeader_length, headerLen] using hrep⟩

theorem rotation_crash_recovery (s : LogState) (next : UInt64)
    (hseq : s.firstSeq ≠ 0)
    (hok : batchChainOk (some s.firstSeq) none s.batches = true)
    (_hnext : s.nextSeq = some next)
    (hnext0 : next ≠ 0)
    (hchain : chainOk [s, { firstSeq := next, batches := [] }] = true)
    (hsort :
      sortSegments [encodedFile s, emptySegmentFile next] =
        [encodedFile s, emptySegmentFile next]) :
    openSegments [encodedFile s, emptySegmentFile next] =
        .ok
          [encodedOpen s,
            encodedOpen { firstSeq := next, batches := [] }] ∧
      decodeSegments [encodedFile s, emptySegmentFile next] =
        .ok (flattenStates [s, { firstSeq := next, batches := [] }]) ∧
        (flattenStates [s, { firstSeq := next, batches := [] }]).events = s.events := by
  have hemptyOk : batchChainOk (some next) none ([] : List (List Event)) = true := by
    simp [batchChainOk]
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
  refine ⟨hopen, ?_, ?_⟩
  · simp [decodeSegments, hopen, statesOf, encodedOpen]
  · simp [flattenStates, flattenBatches, LogState.events]

theorem discover_empty : discoverSegments [] = .ok [] := by
  simp [discoverSegments, namedFiles, sortSegments]

theorem default_max_positive : 0 < defaultMaxSegmentBytes := by
  decide

theorem lock_beside_log_dir :
    lockPath = lockFileName ∧ segmentPath 1 = logDirName ++ "/" ++ segmentFileName 1 := by
  simp [lockPath, segmentPath]

theorem openExisting_eq_open (files : List SegmentFile) :
    openExisting files = openSegments files :=
  rfl

end EventLogSpec


