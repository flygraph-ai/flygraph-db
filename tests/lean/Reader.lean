import Snapshot

set_option maxRecDepth 100000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace EventLogSpec

inductive ReaderError where
  | reopenRequired
  | log (err : LogError)
  | snapshot (err : SnapshotError)
  deriving DecidableEq, Repr

structure ReaderState where
  closed : List OpenSegment
  active : OpenSegment
  cachedWriteOffset : Nat
  observed : List Event
  deriving DecidableEq, Repr

structure WriterState where
  closed : List SegmentFile
  activeSeq : UInt64
  cachedWriteOffset : Nat
  deriving DecidableEq, Repr

structure HandleWorld where
  store : SnapshotStore
  extras : List (String × Bytes)
  readers : List (Option ReaderState)
  writer : Option WriterState
  deriving DecidableEq, Repr

inductive HandleOp where
  | append (timestamp : Int64) (payload : Bytes)
  | rotate
  | saveSnapshot (throughSeq : UInt64) (payload : Bytes)
  | repair (k : Nat)
  | putExtra (name : String) (bytes : Bytes)
  | openReader (idx : Nat)
  | refresh (idx : Nat)
  | readerRead (idx : Nat) (after : UInt64) (limit : Nat)
  | readerLoad (idx : Nat)
  deriving DecidableEq, Repr

def tmpSuffix : List Char := ['.', 't', 'm', 'p']

def fglogSuffix : List Char := ['.', 'f', 'g', 'l', 'o', 'g']

def endsWithChars (name : String) (suffix : List Char) : Bool :=
  let cs := name.toList
  decide (suffix.length ≤ cs.length) && cs.drop (cs.length - suffix.length) == suffix

def isTmpName (name : String) : Bool :=
  endsWithChars name tmpSuffix

def isFglogName (name : String) : Bool :=
  endsWithChars name fglogSuffix

def readerNamedFiles : List (String × Bytes) → Except LogError (List SegmentFile)
  | [] => .ok []
  | (name, bytes) :: rest =>
    if isTmpName name then
      readerNamedFiles rest
    else if !isFglogName name then
      readerNamedFiles rest
    else
      match parseSegmentFileName name, readerNamedFiles rest with
      | some seq, .ok files => .ok ({ fileSeq := seq, bytes } :: files)
      | _, .error err => .error err
      | none, _ => .error .corruptHeader

def discoverReaderSegments (named : List (String × Bytes)) :
    Except LogError (List SegmentFile) :=
  match readerNamedFiles named with
  | .error err => .error err
  | .ok files => .ok (sortSegments files)

def logNamed (store : SnapshotStore) (extras : List (String × Bytes)) :
    List (String × Bytes) :=
  (segmentFiles store.log).map (fun f => (segmentFileName f.fileSeq, f.bytes)) ++ extras

def readerOpened (reader : ReaderState) : List OpenSegment :=
  reader.closed ++ [reader.active]

def readerLogState (reader : ReaderState) : LogState :=
  flattenStates (statesOf (readerOpened reader))

def readerFromOpened (opened : List OpenSegment) : Option ReaderState :=
  match opened.getLast? with
  | none => none
  | some active =>
    some
      { closed := opened.dropLast
        active
        cachedWriteOffset := active.file.bytes.length
        observed := (flattenStates (statesOf opened)).events }

def openReader (files : List SegmentFile) : Except LogError ReaderState :=
  match openSegments files with
  | .error err => .error err
  | .ok opened =>
    match readerFromOpened opened with
    | none => .error .corruptHeader
    | some reader => .ok reader

def openReaderNamed (named : List (String × Bytes)) : Except LogError ReaderState :=
  match discoverReaderSegments named with
  | .error err => .error err
  | .ok files => openReader files

def openReaderDisk (store : SnapshotStore) (extras : List (String × Bytes)) :
    Except LogError ReaderState :=
  openReaderNamed (logNamed store extras)

def appendScan (opened : OpenSegment) (bytes : Bytes) : Except LogError OpenSegment :=
  if bytes.length < opened.index.tail.validBytes then
    .error .corruptBody
  else if bytes.take opened.index.tail.validBytes != opened.file.bytes then
    .error .corruptBody
  else
    let rest := bytes.drop opened.index.tail.validBytes
    match
        streamOn (rest.length + 1) opened.index.tail.nextSeq opened.index.tail.lastTs
          opened.index.tail.validBytes rest with
    | .error err => .error err
    | .ok (batches, entries) =>
      let state := { opened.state with batches := opened.state.batches ++ batches }
      .ok
        { file := { fileSeq := opened.file.fileSeq, bytes }
          state
          index :=
            { firstSeq := opened.index.firstSeq
              entries := opened.index.entries ++ entries
              tail := indexTail opened.state.firstSeq state.batches bytes.length } }

def closedFilesMatch (cached : List OpenSegment) (files : List SegmentFile) : Bool :=
  cached.map (·.file) == files.take cached.length

def refreshReader (reader : ReaderState) (files : List SegmentFile) :
    Except ReaderError ReaderState :=
  let ordered := sortSegments files
  if ordered.length < reader.closed.length + 1 then
    .error (.log .corruptHeader)
  else if !closedFilesMatch reader.closed ordered then
    .error (.log .corruptBody)
  else
    match ordered.drop reader.closed.length with
    | [] => .error (.log .corruptHeader)
    | current :: newer =>
      if current.fileSeq != reader.active.file.fileSeq then
        .error (.log .corruptHeader)
      else if current.bytes.length < reader.cachedWriteOffset then
        .error .reopenRequired
      else
        match appendScan reader.active current.bytes with
        | .error err => .error (.log err)
        | .ok scanned =>
          match newer with
          | [] =>
            match readerFromOpened (reader.closed ++ [scanned]) with
            | none => .error (.log .corruptHeader)
            | some next => .ok next
          | _ =>
            match openNamedSegments newer with
            | .error err => .error (.log err)
            | .ok openedNew =>
              let all := reader.closed ++ [scanned] ++ openedNew
              if chainOk (statesOf all) then
                match readerFromOpened all with
                | none => .error (.log .corruptHeader)
                | some next => .ok next
              else
                .error (.log (chainError (statesOf all)))

def refreshReaderNamed (reader : ReaderState) (named : List (String × Bytes)) :
    Except ReaderError ReaderState :=
  match discoverReaderSegments named with
  | .error err => .error (.log err)
  | .ok files => refreshReader reader files

def refreshReaderDisk (reader : ReaderState) (store : SnapshotStore)
    (extras : List (String × Bytes)) : Except ReaderError ReaderState :=
  refreshReaderNamed reader (logNamed store extras)

def readerReadAfter (reader : ReaderState) (after : UInt64) (limit : Nat) :
    Except LogError (List Event) :=
  segmentedReadAfter (readerOpened reader) after limit

def readerLoadSnapshot (reader : ReaderState) (snapBytes : Option Bytes) :
    Except SnapshotError (Option Snapshot × List Event) :=
  match loadSnapshot snapBytes (readerLogState reader).lastSeq with
  | .error err => .error err
  | .ok none =>
    match readerReadAfter reader 0 (reader.observed.length) with
    | .error err => .error (.log err)
    | .ok tail => .ok (none, tail)
  | .ok (some snap) =>
    match readerReadAfter reader snap.throughSeq (reader.observed.length) with
    | .error err => .error (.log err)
    | .ok tail => .ok (some snap, tail)

def openWriter (store : SnapshotStore) : WriterState :=
  { closed := store.log.closed
    activeSeq := store.log.active.fileSeq
    cachedWriteOffset := store.log.active.bytes.length }

def refreshWriter (writer : WriterState) (store : SnapshotStore) : Except ReaderError WriterState :=
  if store.log.active.fileSeq == writer.activeSeq then
    if store.log.active.bytes.length < writer.cachedWriteOffset then
      .error .reopenRequired
    else
      .ok (openWriter store)
  else if writer.closed.length < store.log.closed.length then
    .ok (openWriter store)
  else
    .error (.log .corruptHeader)

def emptyHandleWorld (maxSegmentBytes : Nat) : HandleWorld :=
  { store := emptySnapshotStore maxSegmentBytes
    extras := []
    readers := []
    writer := some (openWriter (emptySnapshotStore maxSegmentBytes)) }

def worldFiles (world : HandleWorld) : List SegmentFile :=
  segmentFiles world.store.log

def worldDiskBytes (world : HandleWorld) :
    List (String × Bytes) × Option Bytes × Option Bytes :=
  (logNamed world.store world.extras, world.store.snapshot, world.store.tmp)

def ensureReaderSlot (readers : List (Option ReaderState)) (idx : Nat) :
    List (Option ReaderState) :=
  if idx < readers.length then readers else readers ++ List.replicate (idx + 1 - readers.length) none

def setReader (readers : List (Option ReaderState)) (idx : Nat)
    (reader : Option ReaderState) : List (Option ReaderState) :=
  (ensureReaderSlot readers idx).set idx reader

def getReader (readers : List (Option ReaderState)) (idx : Nat) : Option ReaderState :=
  match readers.drop idx with
  | r :: _ => r
  | [] => none

def refreshWorldWriter (world : HandleWorld) : Except ReaderError HandleWorld :=
  match world.writer with
  | none => .ok { world with writer := some (openWriter world.store) }
  | some writer =>
    match refreshWriter writer world.store with
    | .error err => .error err
    | .ok next => .ok { world with writer := some next }

def applyWriterAppend (world : HandleWorld) (timestamp : Int64) (payload : Bytes) :
    Except ReaderError HandleWorld :=
  match refreshWorldWriter world with
  | .error err => .error err
  | .ok ready =>
    match appendSegments ready.store.log [{ timestamp, payload }] with
    | .error err => .error (.log err)
    | .ok log' =>
      let store' := { ready.store with log := log' }
      .ok { ready with store := store', writer := some (openWriter store') }

def applyWriterRotate (world : HandleWorld) : Except ReaderError HandleWorld :=
  match refreshWorldWriter world with
  | .error err => .error err
  | .ok ready =>
    match decodeSegments (worldFiles ready) with
    | .error err => .error (.log err)
    | .ok flat =>
      match rotate ready.store.log flat with
      | .error err => .error (.log err)
      | .ok log' =>
        let store' := { ready.store with log := log' }
        .ok { ready with store := store', writer := some (openWriter store') }

def applyWriterSave (world : HandleWorld) (throughSeq : UInt64) (payload : Bytes) :
    Except ReaderError HandleWorld :=
  match refreshWorldWriter world with
  | .error err => .error err
  | .ok ready =>
    match saveSnapshot ready.store throughSeq payload with
    | .error err => .error (.snapshot err)
    | .ok store' => .ok { ready with store := store', writer := some (openWriter store') }

def applyWriterRepair (world : HandleWorld) (k : Nat) : Except ReaderError HandleWorld :=
  let trimmed := { world.store.log.active with bytes := world.store.log.active.bytes.take k }
  match repairSnapshotStore { world.store with log := { world.store.log with active := trimmed } } with
  | .error err => .error (.snapshot err)
  | .ok store' => .ok { world with store := store', writer := some (openWriter store') }

def applyOpenReader (world : HandleWorld) (idx : Nat) : Except ReaderError HandleWorld :=
  match openReaderDisk world.store world.extras with
  | .error err => .error (.log err)
  | .ok reader => .ok { world with readers := setReader world.readers idx (some reader) }

def applyRefreshReader (world : HandleWorld) (idx : Nat) : Except ReaderError HandleWorld :=
  match getReader world.readers idx with
  | none => .error (.log .corruptHeader)
  | some reader =>
    match refreshReaderDisk reader world.store world.extras with
    | .error err => .error err
    | .ok next => .ok { world with readers := setReader world.readers idx (some next) }

def applyReaderRead (world : HandleWorld) (idx : Nat) (after : UInt64) (limit : Nat) :
    Except ReaderError (List Event × HandleWorld) :=
  match getReader world.readers idx with
  | none => .error (.log .corruptHeader)
  | some reader =>
    match readerReadAfter reader after limit with
    | .error err => .error (.log err)
    | .ok rows => .ok (rows, world)

def applyReaderLoad (world : HandleWorld) (idx : Nat) :
    Except ReaderError ((Option Snapshot × List Event) × HandleWorld) :=
  match getReader world.readers idx with
  | none => .error (.log .corruptHeader)
  | some reader =>
    match readerLoadSnapshot reader world.store.snapshot with
    | .error err => .error (.snapshot err)
    | .ok loaded => .ok (loaded, world)

def applyHandleOp (world : HandleWorld) : HandleOp → Except ReaderError HandleWorld
  | .append ts payload => applyWriterAppend world ts payload
  | .rotate => applyWriterRotate world
  | .saveSnapshot seq payload => applyWriterSave world seq payload
  | .repair k => applyWriterRepair world k
  | .putExtra name bytes =>
    .ok { world with extras := world.extras ++ [(name, bytes)] }
  | .openReader idx => applyOpenReader world idx
  | .refresh idx => applyRefreshReader world idx
  | .readerRead idx after limit =>
    match applyReaderRead world idx after limit with
    | .error err => .error err
    | .ok (_, world') => .ok world'
  | .readerLoad idx =>
    match applyReaderLoad world idx with
    | .error err => .error err
    | .ok (_, world') => .ok world'

def runHandleOps (world : HandleWorld) : List HandleOp → HandleWorld
  | [] => world
  | op :: rest =>
    match applyHandleOp world op with
    | .error _ => runHandleOps world rest
    | .ok world' => runHandleOps world' rest

def canonicalEvents (world : HandleWorld) : Except LogError (List Event) :=
  match openReaderDisk world.store world.extras with
  | .error err => .error err
  | .ok reader => .ok reader.observed

def isPrefixEvents (pref all : List Event) : Bool :=
  pref == all.take pref.length

def readersObservePrefix (world : HandleWorld) : Bool :=
  match canonicalEvents world with
  | .error _ => false
  | .ok events =>
    world.readers.all fun slot =>
      match slot with
      | none => true
      | some reader => isPrefixEvents reader.observed events

def openedInv (opened : OpenSegment) : Prop :=
  decodeNamedSegment opened.file = .ok opened

def readerInv (reader : ReaderState) : Prop :=
  (∀ opened ∈ reader.closed, openedInv opened) ∧
    openedInv reader.active ∧
      reader.cachedWriteOffset = reader.active.file.bytes.length ∧
        reader.observed = (readerLogState reader).events

def writerInv (writer : WriterState) (store : SnapshotStore) : Prop :=
  writer.cachedWriteOffset = store.log.active.bytes.length ∧
    writer.activeSeq = store.log.active.fileSeq ∧
      writer.closed = store.log.closed

def worldInv (world : HandleWorld) : Prop :=
  (∀ idx reader, getReader world.readers idx = some reader → readerInv reader) ∧
    (∀ writer, world.writer = some writer →
      writer.closed = world.store.log.closed →
        writer.activeSeq = world.store.log.active.fileSeq) ∧
      (match openReaderDisk world.store world.extras with
        | .ok _ => readersObservePrefix world = true
        | .error _ => True)

theorem readFrame_eof_nil (seq : Option UInt64) (ts : Option Int64) (bs : Bytes)
    (h : readFrame seq ts bs = .eof) :
    bs = [] := by
  unfold readFrame at h
  split at h
  · rename_i hempty
    cases bs with
    | nil => rfl
    | cons b rest =>
      simp at hempty
  · cases hlen : decodeU32 bs with
    | none =>
      simp [hlen] at h
    | some p =>
      rcases p with ⟨len, afterLen⟩
      simp [hlen] at h
      split at h
      · cases h
      · cases hcrc : decodeU32 afterLen with
        | none =>
          simp [hcrc] at h
        | some q =>
          rcases q with ⟨crc, afterCrc⟩
          simp [hcrc] at h
          cases htake : takeBytes len.toNat afterCrc with
          | none =>
            simp [htake] at h
          | some r =>
            rcases r with ⟨body, rest⟩
            rw [htake] at h
            dsimp at h
            split at h
            · cases hbody : decodeFrameBody seq ts body with
              | error err =>
                simp [hbody] at h
              | ok evs =>
                simp [hbody] at h
            · cases h

theorem readFrame_got_rest_lt (seq : Option UInt64) (ts : Option Int64) (bs rest : Bytes)
    (events : List Event) (h : readFrame seq ts bs = .got events rest) :
    rest.length < bs.length := by
  rcases readFrame_got_pref seq ts bs rest events h with ⟨pref, hbs, hpref⟩
  have hp : 0 < pref.length := by omega
  simp [hbs, List.length_append]
  omega

theorem streamOn_enough_aux (n : Nat) :
    ∀ (fuel : Nat) (seq : Option UInt64) (ts : Option Int64) (offset : Nat) (remaining : Bytes),
      remaining.length ≤ n →
        remaining.length < fuel →
          streamOn fuel seq ts offset remaining =
            streamOn (remaining.length + 1) seq ts offset remaining := by
  induction n with
  | zero =>
    intro fuel seq ts offset remaining hlen hfuel
    have hnil : remaining = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    cases fuel with
    | zero =>
      simp at hfuel
    | succ fuel =>
      simp [streamOn, readFrame]
  | succ n ih =>
    intro fuel seq ts offset remaining hlen hfuel
    cases remaining with
    | nil =>
      cases fuel with
      | zero =>
        simp at hfuel
      | succ fuel =>
        simp [streamOn, readFrame]
    | cons b rest =>
      cases fuel with
      | zero =>
        simp at hfuel
      | succ fuel =>
        have hL : (b :: rest).length = rest.length + 1 := rfl
        have hR : streamOn ((b :: rest).length + 1) seq ts offset (b :: rest) =
            streamOn (rest.length + 2) seq ts offset (b :: rest) := by
          simp [hL]
        rw [hR]
        simp [streamOn]
        cases hread : readFrame seq ts (b :: rest) with
        | eof =>
          have hnil := readFrame_eof_nil seq ts (b :: rest) hread
          cases hnil
        | torn =>
          simp
        | bad err =>
          simp
        | got events rest' =>
          have hlt := readFrame_got_rest_lt seq ts (b :: rest) rest' events hread
          have hlen' : rest'.length ≤ n := by
            have : (b :: rest).length ≤ n + 1 := hlen
            omega
          have hfuel' : rest'.length < fuel := by
            have : (b :: rest).length < fuel + 1 := hfuel
            omega
          have hfuelR : rest'.length < rest.length + 1 := by
            omega
          have ih' :=
            ih fuel (nextSeqAfter seq events) (lastTsAfter ts events)
              (offset + ((b :: rest).length - rest'.length)) rest' hlen' hfuel'
          have ihR :=
            ih (rest.length + 1) (nextSeqAfter seq events) (lastTsAfter ts events)
              (offset + ((b :: rest).length - rest'.length)) rest' hlen' hfuelR
          dsimp
          rw [← hL]
          rw [ih']
          have hrhs :
              streamOn (rest.length + 1) (nextSeqAfter seq events) (lastTsAfter ts events)
                  (offset + ((b :: rest).length - rest'.length)) rest' =
                match readFrame (nextSeqAfter seq events) (lastTsAfter ts events) rest' with
                | .eof => .ok ([], [])
                | .torn => .error .corruptBody
                | .bad err => .error err
                | .got events1 rest1 =>
                  match
                      streamOn rest.length (nextSeqAfter (nextSeqAfter seq events) events1)
                        (lastTsAfter (lastTsAfter ts events) events1)
                        (offset + ((b :: rest).length - rest'.length) + (rest'.length - rest1.length))
                        rest1 with
                  | Except.error err => Except.error err
                  | .ok (batches, entries) =>
                    .ok
                      (events1 :: batches,
                        mkEntry events1 (offset + ((b :: rest).length - rest'.length))
                            (rest'.length - rest1.length) ::
                          entries) := by
            simp [streamOn]
            rfl
          rw [← ihR, hrhs]
          rfl

theorem streamOn_enough (fuel : Nat) (seq : Option UInt64) (ts : Option Int64)
    (offset : Nat) (remaining : Bytes)
    (hfuel : remaining.length < fuel) :
    streamOn fuel seq ts offset remaining =
      streamOn (remaining.length + 1) seq ts offset remaining :=
  streamOn_enough_aux remaining.length fuel seq ts offset remaining (Nat.le_refl _) hfuel

def batchesNextSeq (seq : Option UInt64) : List (List Event) → Option UInt64
  | [] => seq
  | b :: rest => batchesNextSeq (nextSeqAfter seq b) rest

def batchesLastTs (ts : Option Int64) : List (List Event) → Option Int64
  | [] => ts
  | b :: rest => batchesLastTs (lastTsAfter ts b) rest

theorem readFrame_got_extend (seq : Option UInt64) (ts : Option Int64)
    (bs rest extra : Bytes) (events : List Event)
    (h : readFrame seq ts bs = .got events rest) :
    readFrame seq ts (bs ++ extra) = .got events (rest ++ extra) := by
  rcases readFrame_got_pref seq ts bs rest events h with ⟨pref, hbs, hpref⟩
  have h' : readFrame seq ts (pref ++ rest) = .got events rest := by
    simpa [hbs] using h
  have := readFrame_got_suffix seq ts pref rest (rest ++ extra) events hpref h'
  simpa [hbs, List.append_assoc] using this


theorem streamOn_nil_ok (seq : Option UInt64) (ts : Option Int64) (offset : Nat)
    (batches : List (List Event)) (entries : List FrameEntry)
    (h : streamOn 1 seq ts offset [] = .ok (batches, entries)) :
    batches = [] ∧ entries = [] := by
  simp [streamOn, readFrame] at h
  cases h
  rename_i hb he
  exact ⟨hb, he⟩

theorem streamOn_append_nil (seq : Option UInt64) (ts : Option Int64) (offset : Nat)
    (extra : Bytes) :
    streamOn (extra.length + 1) seq ts offset extra =
      match streamOn (extra.length + 1) seq ts offset extra with
      | Except.error err => Except.error err
      | .ok (more, moreEntries) => .ok ([] ++ more, [] ++ moreEntries) := by
  cases hscan : streamOn (extra.length + 1) seq ts offset extra with
  | error err =>
    simp
  | ok pair =>
    simp

theorem streamOn_append_aux (n : Nat) :
    ∀ (seq : Option UInt64) (ts : Option Int64) (offset : Nat) (remaining extra : Bytes)
      (batches : List (List Event)) (entries : List FrameEntry),
      remaining.length ≤ n →
        streamOn (remaining.length + 1) seq ts offset remaining = .ok (batches, entries) →
          streamOn ((remaining ++ extra).length + 1) seq ts offset (remaining ++ extra) =
            match
                streamOn (extra.length + 1) (batchesNextSeq seq batches) (batchesLastTs ts batches)
                  (offset + remaining.length) extra with
            | Except.error err => Except.error err
            | .ok (more, moreEntries) => .ok (batches ++ more, entries ++ moreEntries) := by
  induction n with
  | zero =>
    intro seq ts offset remaining extra batches entries hlen h
    have hnil : remaining = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    have hbe := streamOn_nil_ok seq ts offset batches entries (by simpa using h)
    cases hbe.1
    cases hbe.2
    cases hscan : streamOn (extra.length + 1) seq ts offset extra with
    | error err =>
      simp [batchesNextSeq, batchesLastTs, hscan]
    | ok pair =>
      simp [batchesNextSeq, batchesLastTs, hscan]
  | succ n ih =>
    intro seq ts offset remaining extra batches entries hlen h
    cases remaining with
    | nil =>
      have hbe := streamOn_nil_ok seq ts offset batches entries (by simpa using h)
      cases hbe.1
      cases hbe.2
      cases hscan : streamOn (extra.length + 1) seq ts offset extra with
      | error err =>
        simp [batchesNextSeq, batchesLastTs, hscan]
      | ok pair =>
        simp [batchesNextSeq, batchesLastTs, hscan]
    | cons b rest =>
      have hlen1 : (b :: rest).length + 1 = rest.length + 2 := rfl
      rw [hlen1] at h
      simp [streamOn] at h
      cases hread : readFrame seq ts (b :: rest) with
      | eof =>
        have hnil := readFrame_eof_nil seq ts (b :: rest) hread
        cases hnil
      | torn =>
        rw [hread] at h
        cases h
      | bad err =>
        rw [hread] at h
        cases h
      | got events rest' =>
        have h' :
            (match
                streamOn (rest.length + 1) (nextSeqAfter seq events) (lastTsAfter ts events)
                  (offset + (rest.length + 1 - rest'.length)) rest' with
              | Except.error err => Except.error err
              | Except.ok (more, moreEntries) =>
                Except.ok
                  (events :: more,
                    mkEntry events offset (rest.length + 1 - rest'.length) :: moreEntries)) =
              Except.ok (batches, entries) := by
          have hstep := h
          rw [hread] at hstep
          have hfold :
              streamOn (rest.length + 1) (nextSeqAfter seq events) (lastTsAfter ts events)
                  (offset + (rest.length + 1 - rest'.length)) rest' =
                match readFrame (nextSeqAfter seq events) (lastTsAfter ts events) rest' with
                | .eof => .ok ([], [])
                | .torn => .error .corruptBody
                | .bad err => .error err
                | .got events1 rest1 =>
                  match
                      streamOn rest.length (nextSeqAfter (nextSeqAfter seq events) events1)
                        (lastTsAfter (lastTsAfter ts events) events1)
                        (offset + (rest.length + 1 - rest'.length) + (rest'.length - rest1.length))
                        rest1 with
                  | .error err => .error err
                  | .ok (bs, es) =>
                    .ok
                      (events1 :: bs,
                        mkEntry events1 (offset + (rest.length + 1 - rest'.length))
                            (rest'.length - rest1.length) ::
                          es) := by
            simp [streamOn]
            rfl
          rw [hfold]
          exact hstep
        cases hnext :
            streamOn (rest.length + 1) (nextSeqAfter seq events) (lastTsAfter ts events)
              (offset + (rest.length + 1 - rest'.length)) rest' with
        | error err =>
          simp [hnext] at h'
        | ok pair =>
          rcases pair with ⟨more, moreEntries⟩
          simp [hnext] at h'
          cases h'
          rename_i hb he
          subst hb
          subst he
          have hlt := readFrame_got_rest_lt seq ts (b :: rest) rest' events hread
          have hlen' : rest'.length ≤ n := by
            have : rest'.length < (b :: rest).length := hlt
            have : (b :: rest).length ≤ n + 1 := hlen
            omega
          have hread' := readFrame_got_extend seq ts (b :: rest) rest' extra events hread
          have hlenrem : rest'.length ≤ (b :: rest).length := Nat.le_of_lt hlt
          have hcons : (b :: rest).length - rest'.length + rest'.length = (b :: rest).length :=
            Nat.sub_add_cancel hlenrem
          have hnextCanon :
              streamOn (rest'.length + 1) (nextSeqAfter seq events) (lastTsAfter ts events)
                  (offset + ((b :: rest).length - rest'.length)) rest' =
                .ok (more, moreEntries) := by
            have hge : rest'.length < rest.length + 1 := by
              simpa using hlt
            have :=
              streamOn_enough (rest.length + 1) (nextSeqAfter seq events) (lastTsAfter ts events)
                (offset + ((b :: rest).length - rest'.length)) rest' hge
            rw [← this]
            exact hnext
          have ih' :=
            ih (nextSeqAfter seq events) (lastTsAfter ts events)
              (offset + ((b :: rest).length - rest'.length)) rest' extra more moreEntries hlen'
              hnextCanon
          have hgoal :
              streamOn (((b :: rest) ++ extra).length + 1) seq ts offset ((b :: rest) ++ extra) =
                match readFrame seq ts ((b :: rest) ++ extra) with
                | .eof => .ok ([], [])
                | .torn => .error .corruptBody
                | .bad err => .error err
                | .got ev rest1 =>
                  match
                      streamOn (((b :: rest) ++ extra).length) (nextSeqAfter seq ev)
                        (lastTsAfter ts ev)
                        (offset + (((b :: rest) ++ extra).length - rest1.length)) rest1 with
                  | .error err => .error err
                  | .ok (bs, es) =>
                    .ok
                      (ev :: bs,
                        mkEntry ev offset (((b :: rest) ++ extra).length - rest1.length) :: es) := by
            have : ((b :: rest) ++ extra).length + 1 = Nat.succ ((b :: rest) ++ extra).length := rfl
            simp [streamOn]
            rfl
          rw [hgoal, hread']
          dsimp
          have hltApp : (rest' ++ extra).length < ((b :: rest) ++ extra).length := by
            simp [List.length_append]
            omega
          have hsub :
              ((b :: rest) ++ extra).length - (rest' ++ extra).length =
                (b :: rest).length - rest'.length := by
            simp [List.length_append]
            omega
          have hred :=
            streamOn_enough (((b :: rest) ++ extra).length) (nextSeqAfter seq events)
              (lastTsAfter ts events)
              (offset + (((b :: rest) ++ extra).length - (rest' ++ extra).length))
              (rest' ++ extra) hltApp
          rw [hsub] at hred
          have hL1 : (rest ++ extra).length + 1 = ((b :: rest) ++ extra).length := by
            simp [List.length_append]
          rw [hL1]
          have hoff2 :
              offset + (((b :: rest) ++ extra).length - (rest' ++ extra).length) =
                offset + ((b :: rest).length - rest'.length) := by
            rw [hsub]
          rw [hoff2, hred, ih']
          cases hscan :
              streamOn (extra.length + 1)
                (batchesNextSeq (nextSeqAfter seq events) more)
                (batchesLastTs (lastTsAfter ts events) more)
                (offset + ((b :: rest).length - rest'.length) + rest'.length) extra with
          | error err =>
            have hoff3 :
                offset + ((b :: rest).length - rest'.length) + rest'.length =
                  offset + (b :: rest).length := by
              omega
            have hseqB : batchesNextSeq seq (events :: more) =
                batchesNextSeq (nextSeqAfter seq events) more := rfl
            have htsB : batchesLastTs ts (events :: more) =
                batchesLastTs (lastTsAfter ts events) more := rfl
            rw [hseqB, htsB]
            have hlenb : (b :: rest).length = rest.length + 1 := rfl
            rw [← hlenb, ← hoff3, hscan]
          | ok morePair =>
            rcases morePair with ⟨more2, entries2⟩
            have hoff3 :
                offset + ((b :: rest).length - rest'.length) + rest'.length =
                  offset + (b :: rest).length := by
              omega
            have hseqB : batchesNextSeq seq (events :: more) =
                batchesNextSeq (nextSeqAfter seq events) more := rfl
            have htsB : batchesLastTs ts (events :: more) =
                batchesLastTs (lastTsAfter ts events) more := rfl
            have hbyte : (b :: rest).length - rest'.length = rest.length + 1 - rest'.length := rfl
            rw [hseqB, htsB]
            have hlenb : (b :: rest).length = rest.length + 1 := rfl
            rw [← hlenb, ← hoff3, hscan]
            have hmk :
                rest.length + extra.length + 1 - (rest'.length + extra.length) =
                  rest.length + 1 - rest'.length := by
              have : rest'.length ≤ rest.length + 1 := by
                have := hlt
                simp at this
                omega
              omega
            simp [hmk]


theorem streamOn_fuel_mono (fuel k : Nat) (seq : Option UInt64) (ts : Option Int64)
    (offset : Nat) (remaining : Bytes) (batches : List (List Event))
    (entries : List FrameEntry)
    (h : streamOn fuel seq ts offset remaining = .ok (batches, entries)) :
    streamOn (fuel + k) seq ts offset remaining = .ok (batches, entries) := by
  induction fuel generalizing k seq ts offset remaining batches entries with
  | zero =>
    unfold streamOn at h
    split at h
    · rename_i hempty
      cases h
      cases k with
      | zero =>
        simp [streamOn, hempty]
      | succ k =>
        simp [streamOn, hempty, readFrame]
    · cases h
  | succ fuel ih =>
    simp [streamOn] at h
    cases hread : readFrame seq ts remaining with
    | eof =>
      simp [hread] at h
      cases h
      rename_i hb he
      simp [Nat.succ_add, streamOn, hread, hb, he]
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
        cases h
        rename_i hb he
        have ih' :=
          ih k (nextSeqAfter seq events) (lastTsAfter ts events)
            (offset + (remaining.length - rest.length)) rest more moreEntries hnext
        simp [Nat.succ_add, streamOn, hread, ih', hb, he]

theorem streamOn_ok_canon (fuel : Nat) (seq : Option UInt64) (ts : Option Int64)
    (offset : Nat) (remaining : Bytes) (batches : List (List Event))
    (entries : List FrameEntry)
    (h : streamOn fuel seq ts offset remaining = .ok (batches, entries)) :
    streamOn (remaining.length + 1) seq ts offset remaining = .ok (batches, entries) := by
  cases fuel with
  | zero =>
    unfold streamOn at h
    split at h
    · rename_i hempty
      cases h
      have hnil : remaining = [] := by
        cases remaining with
        | nil => rfl
        | cons b rest =>
          simp at hempty
      subst hnil
      simp [streamOn, readFrame]
    · cases h
  | succ fuel =>
    by_cases hfuel : remaining.length < fuel + 1
    · have := streamOn_enough (fuel + 1) seq ts offset remaining hfuel
      rw [← this]
      exact h
    · have hle : fuel + 1 ≤ remaining.length + 1 := by
        have := Nat.le_of_not_gt hfuel
        omega
      have hmono :=
        streamOn_fuel_mono (fuel + 1) (remaining.length + 1 - (fuel + 1)) seq ts offset
          remaining batches entries h
      have : fuel + 1 + (remaining.length + 1 - (fuel + 1)) = remaining.length + 1 :=
        Nat.add_sub_of_le hle
      rw [this] at hmono
      exact hmono

theorem streamOn_append (fuel : Nat) (seq : Option UInt64) (ts : Option Int64)
    (offset : Nat) (remaining extra : Bytes) (batches : List (List Event))
    (entries : List FrameEntry)
    (h : streamOn fuel seq ts offset remaining = .ok (batches, entries)) :
    streamOn ((remaining ++ extra).length + 1) seq ts offset (remaining ++ extra) =
      match
          streamOn (extra.length + 1) (batchesNextSeq seq batches) (batchesLastTs ts batches)
            (offset + remaining.length) extra with
      | .error err => .error err
      | .ok (more, moreEntries) => .ok (batches ++ more, entries ++ moreEntries) :=
  streamOn_append_aux remaining.length seq ts offset remaining extra batches entries
    (Nat.le_refl _) (streamOn_ok_canon fuel seq ts offset remaining batches entries h)

theorem decodeHeader_append (bs extra : Bytes) (hdr : Header) (rest : Bytes)
    (h : decodeHeader bs = .ok (hdr, rest)) :
    decodeHeader (bs ++ extra) = .ok (hdr, rest ++ extra) := by
  have hlen := decodeHeader_ok_len bs hdr rest h
  have hrest := decodeHeader_ok_drop bs hdr rest h
  have htake : (bs ++ extra).take headerLen = bs.take headerLen :=
    List.take_append_of_le_length hlen
  have hdrop : (bs ++ extra).drop headerLen = rest ++ extra := by
    rw [List.drop_append_of_le_length hlen, ← hrest]
  have hge : ¬ (bs ++ extra).length < headerLen := by
    simp [List.length_append]
    omega
  have hge0 : ¬ bs.length < headerLen := Nat.not_lt.mpr hlen
  unfold decodeHeader
  rw [ite_eq_right hge, htake, hdrop]
  unfold decodeHeader at h
  rw [ite_eq_right hge0] at h
  dsimp at h ⊢
  rw [← hrest] at h
  revert h
  generalize hhdr : bs.take headerLen = hdrBs
  intro h
  by_cases hmagic : (hdrBs.take 8 != magicBytes) = true
  · rw [ite_eq_left hmagic] at h
    cases h
  · rw [ite_eq_right hmagic] at h ⊢
    cases hver : decodeU32 (hdrBs.drop 8) with
    | none =>
      rw [hver] at h
      cases h
    | some p =>
      rcases p with ⟨ver, afterVer⟩
      rw [hver] at h
      dsimp at h ⊢
      by_cases hv : (ver != 1) = true
      · rw [ite_eq_left hv] at h
        cases h
      · rw [ite_eq_right hv] at h ⊢
        cases hflags : decodeU32 afterVer with
        | none =>
          rw [hflags] at h
          cases h
        | some q =>
          rcases q with ⟨flags, afterFlags⟩
          rw [hflags] at h
          dsimp at h ⊢
          by_cases hf : (flags != 0) = true
          · rw [ite_eq_left hf] at h
            cases h
          · rw [ite_eq_right hf] at h ⊢
            cases hseq : decodeU64 afterFlags with
            | none =>
              rw [hseq] at h
              cases h
            | some r =>
              rcases r with ⟨firstSeq, afterSeq⟩
              rw [hseq] at h
              dsimp at h ⊢
              by_cases hz : (firstSeq == 0) = true
              · rw [ite_eq_left hz] at h
                cases h
              · rw [ite_eq_right hz] at h ⊢
                cases hres : decodeU32 afterSeq with
                | none =>
                  rw [hres] at h
                  cases h
                | some s =>
                  rcases s with ⟨reserved, afterRes⟩
                  rw [hres] at h
                  dsimp at h ⊢
                  by_cases hr : (reserved != 0) = true
                  · rw [ite_eq_left hr] at h
                    cases h
                  · rw [ite_eq_right hr] at h ⊢
                    cases hcrc : decodeU32 afterRes with
                    | none =>
                      rw [hcrc] at h
                      cases h
                    | some t =>
                      rcases t with ⟨crc, leftover⟩
                      rw [hcrc] at h
                      dsimp at h ⊢
                      by_cases hl : (leftover != []) = true
                      · rw [ite_eq_left hl] at h
                        cases h
                      · rw [ite_eq_right hl] at h ⊢
                        by_cases hc : (crc != crc32c (hdrBs.take 28)) = true
                        · rw [ite_eq_left hc] at h
                          cases h
                        · rw [ite_eq_right hc] at h ⊢
                          cases h
                          rfl




theorem option_or_some {α : Type} (a : α) (o : Option α) : (some a).or o = some a :=
  rfl

theorem flatten_getLast?_cons_nonempty (b : List Event) (rest : List (List Event))
    (h : rest.flatten ≠ []) :
    (b ++ rest.flatten).getLast? = rest.flatten.getLast? := by
  rw [List.getLast?_append]
  cases hlast : rest.flatten.getLast? with
  | none =>
    have : rest.flatten = [] := by
      cases hf : rest.flatten with
      | nil => rfl
      | cons x xs =>
        simp [hf] at hlast
    exact (h this).elim
  | some e =>
    simp

theorem batchesLastTs_flatten (ts : Option Int64) (batches : List (List Event)) :
    batchesLastTs ts batches =
      match batches.flatten.getLast? with
      | some e => some e.timestamp
      | none => ts := by
  induction batches generalizing ts with
  | nil =>
    simp [batchesLastTs]
  | cons b rest ih =>
    simp [batchesLastTs, ih, List.flatten, lastTsAfter]
    cases hrest : rest.flatten.getLast? with
    | none =>
      cases b.getLast? with
      | none =>
        simp
      | some e =>
        simp
    | some e =>
      simp [Option.or]

theorem batchesNextSeq_flatten (seq : Option UInt64) (batches : List (List Event))
    (h : ∀ b ∈ batches, b ≠ []) :
    batchesNextSeq seq batches =
      match batches.flatten.getLast? with
      | some e => succSeq e.seq
      | none => seq := by
  induction batches generalizing seq with
  | nil =>
    simp [batchesNextSeq]
  | cons b rest ih =>
    have hb : b ≠ [] := h b (by simp)
    have hrest : ∀ c ∈ rest, c ≠ [] := fun c hc => h c (by simp [hc])
    simp [batchesNextSeq, ih _ hrest, List.flatten, nextSeqAfter]
    cases hrestLast : rest.flatten.getLast? with
    | none =>
      have hlast : b.getLast? = some (b.getLast hb) := List.getLast?_eq_some_getLast hb
      simp [List.getLast?_append, hrestLast, hlast]
    | some e =>
      simp [List.getLast?_append, hrestLast]

theorem batchesNonempty_ne (batches : List (List Event))
    (h : batchesNonempty batches = true) :
    ∀ b ∈ batches, b ≠ [] := by
  induction batches with
  | nil =>
    intro b hb
    cases hb
  | cons x xs ih =>
    simp [batchesNonempty] at h
    intro b hb
    have hmem : b = x ∨ b ∈ xs := by
      simpa using hb
    cases hmem with
    | inl heq =>
      subst heq
      intro hnil
      simp [hnil] at h
    | inr hin =>
      exact ih h.2 b hin

theorem streamOn_ok_nonempty (fuel : Nat) (seq : Option UInt64) (ts : Option Int64)
    (offset : Nat) (remaining : Bytes) (batches : List (List Event))
    (entries : List FrameEntry)
    (h : streamOn fuel seq ts offset remaining = .ok (batches, entries)) :
    ∀ b ∈ batches, b ≠ [] := by
  have hdec := streamOn_eq_decode fuel seq ts offset remaining
  rw [h] at hdec
  simp [streamBatches] at hdec
  have hprops := decodeFramesFuel_ok_props fuel seq ts remaining batches hdec.symm
  exact batchesNonempty_ne batches hprops.1

theorem streamScan_ok_tail (bs : Bytes) (s : LogState) (idx : FrameIndex)
    (h : streamScan bs = .ok (s, idx)) :
    idx.tail.validBytes = bs.length ∧
      idx.tail.nextSeq =
        (match s.events.getLast? with
          | some e => succSeq e.seq
          | none => some s.firstSeq) ∧
        idx.tail.lastTs = s.events.getLast?.map (·.timestamp) ∧
          idx.firstSeq = s.firstSeq ∧
            s.firstSeq ≠ 0 := by
  unfold streamScan at h
  cases hdec : decodeHeader bs with
  | error err =>
    simp [hdec] at h
  | ok p =>
    rcases p with ⟨hdr, rest⟩
    simp [hdec] at h
    split at h
    · cases h
    · rename_i hnz
      cases hstream : streamOn (rest.length + 1) (some hdr.firstSeq) none headerLen rest with
      | error err =>
        simp [hstream] at h
      | ok pair =>
        rcases pair with ⟨batches, entries⟩
        simp [hstream] at h
        cases h
        rename_i hs hi
        subst hs
        subst hi
        refine ⟨rfl, ?_, ?_, rfl, ?_⟩
        · simp [indexTail, LogState.events]
          rfl
        · simp [indexTail, LogState.events]
        · simpa using hnz

theorem streamScan_append (bs extra : Bytes) (s : LogState) (idx : FrameIndex)
    (h : streamScan bs = .ok (s, idx)) :
    streamScan (bs ++ extra) =
      match
          streamOn (extra.length + 1) idx.tail.nextSeq idx.tail.lastTs bs.length extra with
      | .error err => .error err
      | .ok (more, moreEntries) =>
        .ok
          ({ s with batches := s.batches ++ more },
            { idx with
              entries := idx.entries ++ moreEntries
              tail := indexTail s.firstSeq (s.batches ++ more) (bs ++ extra).length }) := by
  have htail := streamScan_ok_tail bs s idx h
  unfold streamScan at h
  cases hdec : decodeHeader bs with
  | error err =>
    simp [hdec] at h
  | ok p =>
    rcases p with ⟨hdr, rest⟩
    simp [hdec] at h
    split at h
    · cases h
    · rename_i hnz
      cases hstream : streamOn (rest.length + 1) (some hdr.firstSeq) none headerLen rest with
      | error err =>
        simp [hstream] at h
      | ok pair =>
        rcases pair with ⟨batches, entries⟩
        simp [hstream] at h
        cases h
        rename_i hs hi
        subst hs
        subst hi
        have hdec' := decodeHeader_append bs extra hdr rest hdec
        have hne :=
          streamOn_ok_nonempty (rest.length + 1) (some hdr.firstSeq) none headerLen rest
            batches entries hstream
        have hnext := batchesNextSeq_flatten (some hdr.firstSeq) batches hne
        have hts := batchesLastTs_flatten none batches
        have hrestLen : headerLen + rest.length = bs.length := by
          have hdrop := decodeHeader_ok_drop bs hdr rest hdec
          have hlen := decodeHeader_ok_len bs hdr rest hdec
          simp [hdrop, List.length_drop]
          omega
        have happ :=
          streamOn_append (rest.length + 1) (some hdr.firstSeq) none headerLen rest extra
            batches entries hstream
        unfold streamScan
        simp [hdec', hnz]
        have hlenApp : (rest ++ extra).length + 1 = rest.length + extra.length + 1 := by
          simp [List.length_append]
        have happ' :
            streamOn (rest.length + extra.length + 1) (some hdr.firstSeq) none headerLen
                (rest ++ extra) =
              match
                  streamOn (extra.length + 1) (batchesNextSeq (some hdr.firstSeq) batches)
                    (batchesLastTs none batches) (headerLen + rest.length) extra with
              | .error err => .error err
              | .ok (more, moreEntries) =>
                .ok (batches ++ more, entries ++ moreEntries) := by
          simpa [List.length_append] using happ
        rw [happ']
        have hnext' :
            (indexTail hdr.firstSeq batches bs.length).nextSeq =
              batchesNextSeq (some hdr.firstSeq) batches := by
          simp [indexTail, LogState.events, hnext]
          rfl
        have hts' :
            (indexTail hdr.firstSeq batches bs.length).lastTs =
              batchesLastTs none batches := by
          simp [indexTail, LogState.events, hts]
          cases batches.flatten.getLast? <;> rfl
        rw [← hnext', ← hts', hrestLen]
        cases hscan :
            streamOn (extra.length + 1) (indexTail hdr.firstSeq batches bs.length).nextSeq
              (indexTail hdr.firstSeq batches bs.length).lastTs bs.length extra with
        | error err =>
          simp [hscan]
        | ok morePair =>
          rcases morePair with ⟨more, moreEntries⟩
          simp [hscan, indexTail, LogState.events]

theorem decodeNamedSegment_scan (f : SegmentFile) (opened : OpenSegment)
    (h : decodeNamedSegment f = .ok opened) :
    streamScan f.bytes = .ok (opened.state, opened.index) ∧
      opened.file = f ∧ opened.state.firstSeq = f.fileSeq := by
  unfold decodeNamedSegment at h
  cases hs : streamScan f.bytes with
  | error err =>
    simp [hs] at h
  | ok pair =>
    rcases pair with ⟨state, index⟩
    simp [hs] at h
    by_cases hseq : state.firstSeq = f.fileSeq
    · simp [hseq] at h
      cases h
      simp [hseq]
    · simp [hseq] at h

theorem take_self_length (bs : Bytes) : bs.take bs.length = bs :=
  List.take_length

theorem drop_length_append (pref extra : Bytes) :
    (pref ++ extra).drop pref.length = extra :=
  List.drop_left

theorem appendScan_eq_decode (opened : OpenSegment) (bytes : Bytes)
    (hscan : streamScan opened.file.bytes = .ok (opened.state, opened.index))
    (hlen : opened.file.bytes.length ≤ bytes.length)
    (hpref : bytes.take opened.file.bytes.length = opened.file.bytes)
    (hseq : opened.state.firstSeq = opened.file.fileSeq) :
    appendScan opened bytes =
      decodeNamedSegment { fileSeq := opened.file.fileSeq, bytes } := by
  have htail := streamScan_ok_tail opened.file.bytes opened.state opened.index hscan
  have hvalid : opened.index.tail.validBytes = opened.file.bytes.length := htail.1
  have hnlt : ¬ bytes.length < opened.index.tail.validBytes := by
    simp [hvalid]
    omega
  have htake : bytes.take opened.index.tail.validBytes = opened.file.bytes := by
    simpa [hvalid] using hpref
  have hne : (bytes.take opened.index.tail.validBytes != opened.file.bytes) = false := by
    simp [htake]
  have hbytes : bytes = opened.file.bytes ++ bytes.drop opened.file.bytes.length := by
    have := List.take_append_drop opened.file.bytes.length bytes
    rw [hpref] at this
    exact this.symm
  have hdropLen : (bytes.drop opened.file.bytes.length).length =
      bytes.length - opened.file.bytes.length :=
    List.length_drop
  have happ := streamScan_append opened.file.bytes (bytes.drop opened.file.bytes.length)
    opened.state opened.index hscan
  unfold appendScan
  simp [hnlt, hne, hvalid, hdropLen]
  cases hscanTail :
      streamOn (bytes.length - opened.file.bytes.length + 1) opened.index.tail.nextSeq
        opened.index.tail.lastTs opened.file.bytes.length
        (bytes.drop opened.file.bytes.length) with
  | error err =>
    have hfull : streamScan bytes = .error err := by
      rw [hbytes, happ]
      simp [hdropLen, hscanTail]
    have hnlt' : ¬ bytes.length < opened.file.bytes.length := Nat.not_lt.mpr hlen
    simp [decodeNamedSegment, hfull, hnlt', hpref]
  | ok pair =>
    rcases pair with ⟨more, moreEntries⟩
    have hfull :
        streamScan bytes =
          .ok
            ({ opened.state with batches := opened.state.batches ++ more },
              { opened.index with
                entries := opened.index.entries ++ moreEntries
                tail :=
                  indexTail opened.state.firstSeq (opened.state.batches ++ more)
                    bytes.length }) := by
      rw [hbytes, happ]
      have hlenEq :
          (opened.file.bytes ++ bytes.drop opened.file.bytes.length).length = bytes.length := by
        rw [← hbytes]
      simp [hdropLen, hscanTail, hlenEq]
    have hnlt' : ¬ bytes.length < opened.file.bytes.length := Nat.not_lt.mpr hlen
    simp [decodeNamedSegment, hfull, hseq, hnlt', hpref]

theorem reader_refresh_fails_on_shrink (reader : ReaderState) (files : List SegmentFile)
    (current : SegmentFile) (newer : List SegmentFile)
    (hlen : reader.closed.length + 1 ≤ (sortSegments files).length)
    (hclosed : closedFilesMatch reader.closed (sortSegments files) = true)
    (hdrop : (sortSegments files).drop reader.closed.length = current :: newer)
    (hseq : current.fileSeq = reader.active.file.fileSeq)
    (hshrink : current.bytes.length < reader.cachedWriteOffset) :
    refreshReader reader files = .error .reopenRequired := by
  have hnlt : ¬ (sortSegments files).length < reader.closed.length + 1 :=
    Nat.not_lt.mpr hlen
  have hclosed' : (!closedFilesMatch reader.closed (sortSegments files)) = false := by
    simp [hclosed]
  simp [refreshReader, hnlt, hclosed', hdrop, hseq, hshrink]



theorem repair_shrink_refresh_fails (reader : ReaderState) (store store' : SnapshotStore)
    (hrepair : repairSnapshotStore store = .ok store')
    (hsort : sortSegments (segmentFiles store'.log) = segmentFiles store'.log)
    (hclosed : store'.log.closed = reader.closed.map (·.file))
    (hseq : store'.log.active.fileSeq = reader.active.file.fileSeq)
    (hshrink : store'.log.active.bytes.length < reader.cachedWriteOffset) :
    refreshReader reader (segmentFiles store'.log) = .error .reopenRequired := by
  have _ := hrepair
  have hfiles : segmentFiles store'.log = store'.log.closed ++ [store'.log.active] := rfl
  have hlen : reader.closed.length + 1 ≤ (sortSegments (segmentFiles store'.log)).length := by
    rw [hsort, hfiles, hclosed]
    simp [List.length_append, List.length_map]
  have hmatch : closedFilesMatch reader.closed (sortSegments (segmentFiles store'.log)) = true := by
    rw [hsort, hfiles, hclosed]
    simp [closedFilesMatch, List.take_left]
  have hdrop :
      (sortSegments (segmentFiles store'.log)).drop reader.closed.length =
        [store'.log.active] := by
    rw [hsort, hfiles, hclosed]
    simp [List.drop_left]
  exact
    reader_refresh_fails_on_shrink reader (segmentFiles store'.log) store'.log.active []
      hlen hmatch hdrop hseq hshrink

theorem writer_refresh_fails_on_shrink (writer : WriterState) (store : SnapshotStore)
    (hseq : store.log.active.fileSeq = writer.activeSeq)
    (hshrink : store.log.active.bytes.length < writer.cachedWriteOffset) :
    refreshWriter writer store = .error .reopenRequired := by
  have hbeq : (store.log.active.fileSeq == writer.activeSeq) = true := by
    simp [hseq]
  simp [refreshWriter, hbeq, hshrink]

theorem applyOpenReader_store (world world' : HandleWorld) (idx : Nat)
    (h : applyOpenReader world idx = .ok world') :
    world'.store = world.store ∧ world'.extras = world.extras := by
  unfold applyOpenReader at h
  cases ho : openReaderDisk world.store world.extras with
  | error err =>
    simp [ho] at h
  | ok reader =>
    simp [ho] at h
    cases h
    simp

theorem applyRefreshReader_store (world world' : HandleWorld) (idx : Nat)
    (h : applyRefreshReader world idx = .ok world') :
    world'.store = world.store ∧ world'.extras = world.extras := by
  unfold applyRefreshReader at h
  cases hg : getReader world.readers idx with
  | none =>
    simp [hg] at h
  | some reader =>
    simp [hg] at h
    cases hr : refreshReaderDisk reader world.store world.extras with
    | error err =>
      simp [hr] at h
    | ok next =>
      simp [hr] at h
      cases h
      simp


theorem applyReaderRead_world (world : HandleWorld) (idx : Nat) (after : UInt64) (limit : Nat)
    (rows : List Event) (world' : HandleWorld)
    (h : applyReaderRead world idx after limit = .ok (rows, world')) :
    world' = world := by
  unfold applyReaderRead at h
  cases hg : getReader world.readers idx with
  | none =>
    simp [hg] at h
  | some reader =>
    simp [hg] at h
    cases hr : readerReadAfter reader after limit with
    | error err =>
      simp [hr] at h
    | ok got =>
      simp [hr] at h
      exact h.2.symm

theorem applyReaderLoad_world (world : HandleWorld) (idx : Nat)
    (loaded : Option Snapshot × List Event) (world' : HandleWorld)
    (h : applyReaderLoad world idx = .ok (loaded, world')) :
    world' = world := by
  unfold applyReaderLoad at h
  cases hg : getReader world.readers idx with
  | none =>
    simp [hg] at h
  | some reader =>
    simp [hg] at h
    cases hl : readerLoadSnapshot reader world.store.snapshot with
    | error err =>
      simp [hl] at h
    | ok got =>
      simp [hl] at h
      exact h.2.symm

theorem reader_never_mutates_disk (world world' : HandleWorld) (idx : Nat)
    (after : UInt64) (limit : Nat) (rows : List Event)
    (loaded : Option Snapshot × List Event) :
    (applyOpenReader world idx = .ok world' → worldDiskBytes world' = worldDiskBytes world) ∧
      (applyRefreshReader world idx = .ok world' →
        worldDiskBytes world' = worldDiskBytes world) ∧
        (applyReaderRead world idx after limit = .ok (rows, world') →
          world' = world ∧ worldDiskBytes world' = worldDiskBytes world) ∧
          (applyReaderLoad world idx = .ok (loaded, world') →
            world' = world ∧ worldDiskBytes world' = worldDiskBytes world) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hs := applyOpenReader_store world world' idx h
    simp [worldDiskBytes, hs.1, hs.2]
  · intro h
    have hs := applyRefreshReader_store world world' idx h
    simp [worldDiskBytes, hs.1, hs.2]
  · intro h
    have hw := applyReaderRead_world world idx after limit rows world' h
    exact ⟨hw, by simp [hw]⟩
  · intro h
    have hw := applyReaderLoad_world world idx loaded world' h
    exact ⟨hw, by simp [hw]⟩

theorem reader_readAfter_refinement (reader : ReaderState) (after : UInt64) (limit : Nat)
    (henc : readerOpened reader = (statesOf (readerOpened reader)).map encodedOpen)
    (hseq : ∀ s ∈ statesOf (readerOpened reader), s.firstSeq ≠ 0)
    (hok : ∀ s ∈ statesOf (readerOpened reader), batchChainOk (some s.firstSeq) none s.batches = true)
    (hw : ∀ s ∈ statesOf (readerOpened reader), wellFormed s = true) :
    readerReadAfter reader after limit =
      .ok (c1ReadAfter (readerLogState reader) after limit) := by
  have href :=
    segmentedReadAfter_encoded (statesOf (readerOpened reader)) after limit hseq hok hw
  rw [readerReadAfter, henc]
  simpa [readerLogState] using href

theorem loadSnapshot_ahead_reader (reader : ReaderState) (snap : Snapshot)
    (hfit : snap.payload.length ≤ maxSnapshotLen)
    (hahead : (readerLogState reader).lastSeq.toNat < snap.throughSeq.toNat) :
    readerLoadSnapshot reader (some (encodeSnapshot snap)) = .error .corruptSnapshot := by
  have hrej :=
    snapshot_ahead_of_log_rejected snap (readerLogState reader).lastSeq hfit hahead
  simp [readerLoadSnapshot, hrej.2.1]

theorem loadSnapshot_corrupt_reader (reader : ReaderState) (bs : Bytes)
    (h : decodeSnapshot bs = .error .corruptSnapshot) :
    readerLoadSnapshot reader (some bs) = .error .corruptSnapshot := by
  simp [readerLoadSnapshot, loadSnapshot, h]

theorem openReader_ok_opened (files : List SegmentFile) (reader : ReaderState)
    (h : openReader files = .ok reader) :
    ∃ opened, openSegments files = .ok opened ∧ readerFromOpened opened = some reader := by
  unfold openReader at h
  cases ho : openSegments files with
  | error err =>
    simp [ho] at h
  | ok opened =>
    simp [ho] at h
    cases hf : readerFromOpened opened with
    | none =>
      simp [hf] at h
    | some r =>
      simp [hf] at h
      cases h
      exact ⟨opened, rfl, hf⟩

theorem readerFromOpened_observed (opened : List OpenSegment) (reader : ReaderState)
    (h : readerFromOpened opened = some reader) :
    reader.observed = (flattenStates (statesOf opened)).events ∧
      reader.closed = opened.dropLast ∧
        opened.getLast? = some reader.active ∧
          reader.cachedWriteOffset = reader.active.file.bytes.length := by
  unfold readerFromOpened at h
  cases hlast : opened.getLast? with
  | none =>
    simp [hlast] at h
  | some active =>
    simp [hlast] at h
    cases h
    simp [hlast]

theorem openReader_observed (files : List SegmentFile) (reader : ReaderState)
    (h : openReader files = .ok reader) :
    ∃ flat, decodeSegments files = .ok flat ∧ reader.observed = flat.events := by
  rcases openReader_ok_opened files reader h with ⟨opened, ho, hf⟩
  have hobs := readerFromOpened_observed opened reader hf
  refine ⟨flattenStates (statesOf opened), ?_, hobs.1⟩
  simp [decodeSegments, ho]

theorem take_closed_dropLast_append (closed : List OpenSegment) (scanned : OpenSegment)
    (openedNew : List OpenSegment) :
    (closed ++ [scanned] ++ openedNew).dropLast.take closed.length = closed := by
  have hne : ([scanned] ++ openedNew) ≠ [] := by
    simp
  rw [List.append_assoc, List.dropLast_append_of_ne_nil hne]
  exact List.take_left

theorem closedFilesMatch_eq (cached : List OpenSegment) (files : List SegmentFile)
    (h : closedFilesMatch cached files = true) :
    cached.map (·.file) = files.take cached.length :=
  eq_of_beq h

theorem appendScan_ok_props (opened scanned : OpenSegment) (bytes : Bytes)
    (h : appendScan opened bytes = .ok scanned) :
    ¬ bytes.length < opened.index.tail.validBytes ∧
      bytes.take opened.index.tail.validBytes = opened.file.bytes ∧
        scanned.file.fileSeq = opened.file.fileSeq ∧
          scanned.file.bytes = bytes := by
  unfold appendScan at h
  split at h
  · cases h
  · rename_i hnlt
    split at h
    · cases h
    · rename_i hpref
      have htake : bytes.take opened.index.tail.validBytes = opened.file.bytes :=
        bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hpref)
      cases hs :
          streamOn (bytes.length - opened.index.tail.validBytes + 1)
            opened.index.tail.nextSeq opened.index.tail.lastTs opened.index.tail.validBytes
            (bytes.drop opened.index.tail.validBytes) with
      | error err =>
        simp [hs] at h
      | ok pair =>
        rcases pair with ⟨batches, entries⟩
        simp [hs] at h
        cases h
        exact ⟨hnlt, htake, rfl, rfl⟩

theorem openedInv_scan (opened : OpenSegment) (h : openedInv opened) :
    streamScan opened.file.bytes = .ok (opened.state, opened.index) ∧
      opened.state.firstSeq = opened.file.fileSeq := by
  have := decodeNamedSegment_scan opened.file opened h
  exact ⟨this.1, this.2.2⟩

theorem openNamedSegments_of_inv (opened : List OpenSegment)
    (h : ∀ s ∈ opened, openedInv s) :
    openNamedSegments (opened.map (·.file)) = .ok opened := by
  induction opened with
  | nil =>
    simp [openNamedSegments]
  | cons s rest ih =>
    have hs : decodeNamedSegment s.file = .ok s := h s (by simp)
    have hr : ∀ t ∈ rest, openedInv t := fun t ht => h t (List.mem_cons_of_mem s ht)
    simp [openNamedSegments, hs, ih hr]

theorem openNamedSegments_inv (files : List SegmentFile) (opened : List OpenSegment)
    (h : openNamedSegments files = .ok opened) :
    ∀ s ∈ opened, openedInv s := by
  induction files generalizing opened with
  | nil =>
    simp [openNamedSegments] at h
    cases h
    intro s hs
    cases hs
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
        cases hs with
        | head =>
          have hf : one.file = f := (decodeNamedSegment_scan f one hd).2.1
          simpa [openedInv, hf] using hd
        | tail _ hin =>
          exact ih more hr s hin

theorem readerOpened_of_from (opened : List OpenSegment) (reader : ReaderState)
    (h : readerFromOpened opened = some reader) :
    readerOpened reader = opened := by
  have hobs := readerFromOpened_observed opened reader h
  have hne : opened ≠ [] := by
    intro hz
    simp [readerFromOpened, hz] at h
  have hlast : opened.getLast hne = reader.active := by
    have := hobs.2.2.1
    simp [List.getLast?_eq_some_getLast hne] at this
    exact this
  have hdrop : opened.dropLast ++ [reader.active] = opened := by
    simpa [hlast] using dropLast_append_getLast_eq opened hne
  simp [readerOpened, hobs.2.1, hdrop]

theorem readerFromOpened_inv (opened : List OpenSegment) (reader : ReaderState)
    (hopened : ∀ s ∈ opened, openedInv s)
    (h : readerFromOpened opened = some reader) :
    readerInv reader := by
  have hobs := readerFromOpened_observed opened reader h
  have hlast : reader.active ∈ opened := List.mem_of_getLast? hobs.2.2.1
  refine ⟨?_, hopened reader.active hlast, hobs.2.2.2, ?_⟩
  · intro s hs
    have : s ∈ opened.dropLast := by
      simpa [hobs.2.1] using hs
    exact hopened s (List.dropLast_subset opened this)
  · have hre := readerOpened_of_from opened reader h
    simp [readerLogState, hobs.1, hre]

theorem openReader_inv (files : List SegmentFile) (reader : ReaderState)
    (h : openReader files = .ok reader) :
    readerInv reader := by
  rcases openReader_ok_opened files reader h with ⟨opened, ho, hf⟩
  unfold openSegments at ho
  cases hs : sortSegments files with
  | nil =>
    simp [hs] at ho
  | cons f rest =>
    simp [hs] at ho
    cases hn : openNamedSegments (f :: rest) with
    | error err =>
      simp [hn] at ho
    | ok opened' =>
      simp [hn] at ho
      split at ho
      · cases ho
        exact readerFromOpened_inv opened reader (openNamedSegments_inv _ _ hn) hf
      · cases ho

theorem appendScan_eq_decode_current (reader : ReaderState) (current : SegmentFile)
    (scanned : OpenSegment)
    (hinv : readerInv reader)
    (hseq : current.fileSeq = reader.active.file.fileSeq)
    (hlen : reader.cachedWriteOffset ≤ current.bytes.length)
    (hscan : appendScan reader.active current.bytes = .ok scanned) :
    decodeNamedSegment current = .ok scanned := by
  have hprops := appendScan_ok_props reader.active scanned current.bytes hscan
  have hscanActive := openedInv_scan reader.active hinv.2.1
  have htail := streamScan_ok_tail reader.active.file.bytes reader.active.state reader.active.index
    hscanActive.1
  have hvalid : reader.active.index.tail.validBytes = reader.active.file.bytes.length := htail.1
  have hlen' : reader.active.file.bytes.length ≤ current.bytes.length := by
    simpa [hinv.2.2.1] using hlen
  have hpref : current.bytes.take reader.active.file.bytes.length = reader.active.file.bytes := by
    simpa [hvalid] using hprops.2.1
  have heq :=
    appendScan_eq_decode reader.active current.bytes hscanActive.1 hlen' hpref hscanActive.2
  have hcur : current = { fileSeq := reader.active.file.fileSeq, bytes := current.bytes } := by
    cases current with
    | mk fileSeq bytes =>
      simp at hseq
      simp [hseq]
  rw [hcur, ← heq, hscan]

theorem refresh_ordered_split (reader : ReaderState) (files : List SegmentFile)
    (current : SegmentFile) (newer : List SegmentFile)
    (hmatch : closedFilesMatch reader.closed (sortSegments files) = true)
    (hdrop : (sortSegments files).drop reader.closed.length = current :: newer) :
    sortSegments files =
      reader.closed.map (·.file) ++ current :: newer := by
  have htake := closedFilesMatch_eq reader.closed (sortSegments files) hmatch
  calc
    sortSegments files =
        (sortSegments files).take reader.closed.length ++
          (sortSegments files).drop reader.closed.length :=
      (List.take_append_drop _ _).symm
    _ = reader.closed.map (·.file) ++ current :: newer := by
      simp [← htake, hdrop]

theorem openSegments_named_ok (files : List SegmentFile) (opened : List OpenSegment)
    (h : openSegments files = .ok opened) :
    openNamedSegments (sortSegments files) = .ok opened := by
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
      · cases h
        simp [hs]
      · cases h

theorem scanned_file_eq_current (reader : ReaderState) (current : SegmentFile)
    (scanned : OpenSegment)
    (hseq : current.fileSeq = reader.active.file.fileSeq)
    (happend : appendScan reader.active current.bytes = .ok scanned) :
    scanned.file = current := by
  have hp := appendScan_ok_props reader.active scanned current.bytes happend
  have h1 : scanned.file.fileSeq = current.fileSeq := hp.2.2.1.trans hseq.symm
  have h2 : scanned.file.bytes = current.bytes := hp.2.2.2
  cases hs : scanned.file
  cases hc : current
  simp [hs, hc] at h1 h2
  simp [h1, h2]

theorem reader_refresh_equiv_fresh_open (files' : List SegmentFile)
    (reader refreshed fresh : ReaderState)
    (hinv : readerInv reader)
    (hrefresh : refreshReader reader files' = .ok refreshed)
    (hfresh : openReader files' = .ok fresh) :
    refreshed.observed = fresh.observed ∧
      refreshed.cachedWriteOffset = fresh.cachedWriteOffset ∧
        refreshed.closed.take reader.closed.length = reader.closed ∧
          refreshed = fresh := by
  rcases openReader_ok_opened files' fresh hfresh with ⟨opened', ho', hf'⟩
  by_cases hlen : (sortSegments files').length < reader.closed.length + 1
  · have : refreshReader reader files' = .error (.log .corruptHeader) := by
      simp [refreshReader, hlen]
    simp [this] at hrefresh
  · by_cases hmatch : (!closedFilesMatch reader.closed (sortSegments files')) = true
    · have : refreshReader reader files' = .error (.log .corruptBody) := by
        simp [refreshReader, hlen, hmatch]
      simp [this] at hrefresh
    · cases hdrop : (sortSegments files').drop reader.closed.length with
      | nil =>
        have : refreshReader reader files' = .error (.log .corruptHeader) := by
          simp [refreshReader, hlen, hmatch, hdrop]
        simp [this] at hrefresh
      | cons current newer =>
        by_cases hseq : (current.fileSeq != reader.active.file.fileSeq) = true
        · have : refreshReader reader files' = .error (.log .corruptHeader) := by
            simp [refreshReader, hlen, hmatch, hdrop, hseq]
          simp [this] at hrefresh
        · by_cases hshrink : current.bytes.length < reader.cachedWriteOffset
          · have : refreshReader reader files' = .error .reopenRequired := by
              simp [refreshReader, hlen, hmatch, hdrop, hseq, hshrink]
            simp [this] at hrefresh
          · cases happend : appendScan reader.active current.bytes with
            | error err =>
              have : refreshReader reader files' = .error (.log err) := by
                simp [refreshReader, hlen, hmatch, hdrop, hseq, hshrink, happend]
              simp [this] at hrefresh
            | ok scanned =>
              have hmatchT : closedFilesMatch reader.closed (sortSegments files') = true := by
                simpa using hmatch
              have hseqEq : current.fileSeq = reader.active.file.fileSeq := by
                simpa using hseq
              have hge : reader.cachedWriteOffset ≤ current.bytes.length :=
                Nat.not_lt.mp hshrink
              have hdec :=
                appendScan_eq_decode_current reader current scanned hinv hseqEq hge happend
              have hsplit := refresh_ordered_split reader files' current newer hmatchT hdrop
              have hclosedOpen := openNamedSegments_of_inv reader.closed hinv.1
              have hopenNamed := openSegments_named_ok files' opened' ho'
              cases newer with
              | nil =>
                cases hfrom : readerFromOpened (reader.closed ++ [scanned]) with
                | none =>
                  have : refreshReader reader files' = .error (.log .corruptHeader) := by
                    simp [refreshReader, hlen, hmatch, hdrop, hseq, hshrink, happend, hfrom]
                  simp [this] at hrefresh
                | some next =>
                  have href' : refreshReader reader files' = .ok next := by
                    simp [refreshReader, hlen, hmatch, hdrop, hseq, hshrink, happend, hfrom]
                  simp [href'] at hrefresh
                  cases hrefresh
                  have hnamed :
                      openNamedSegments (sortSegments files') =
                        .ok (reader.closed ++ [scanned]) := by
                    rw [hsplit]
                    have hcur : openNamedSegments [current] = .ok [scanned] := by
                      simp [openNamedSegments, hdec]
                    simpa using openNamed_append_ok _ _ _ _ hclosedOpen hcur
                  have hsame : opened' = reader.closed ++ [scanned] := by
                    rw [hopenNamed] at hnamed
                    cases hnamed
                    rfl
                  have hobsR := readerFromOpened_observed (reader.closed ++ [scanned]) refreshed hfrom
                  have heq : refreshed = fresh := by
                    have hfR : readerFromOpened opened' = some refreshed := by
                      simpa [hsame] using hfrom
                    exact Option.some.inj (hfR.symm.trans hf')
                  refine ⟨by simp [heq], by simp [heq], ?_, heq⟩
                  have hdropLast : (reader.closed ++ [scanned]).dropLast = reader.closed := by
                    simp
                  rw [hobsR.2.1, hdropLast]
                  exact List.take_length
              | cons n ns =>
                cases hnew : openNamedSegments (n :: ns) with
                | error err =>
                  have : refreshReader reader files' = .error (.log err) := by
                    simp [refreshReader, hlen, hmatch, hdrop, hseq, hshrink, happend, hnew]
                  simp [this] at hrefresh
                | ok openedNew =>
                  by_cases hchain :
                      chainOk (statesOf (reader.closed ++ [scanned] ++ openedNew)) = true
                  · cases hfrom :
                        readerFromOpened (reader.closed ++ [scanned] ++ openedNew) with
                    | none =>
                      have : refreshReader reader files' = .error (.log .corruptHeader) := by
                        unfold refreshReader
                        rw [ite_eq_right hlen, ite_eq_right hmatch, hdrop]
                        dsimp
                        rw [ite_eq_right hseq, ite_eq_right hshrink, happend]
                        dsimp
                        rw [hnew]
                        dsimp
                        rw [ite_eq_left hchain, hfrom]
                      simp [this] at hrefresh
                    | some next =>
                      have href' : refreshReader reader files' = .ok next := by
                        unfold refreshReader
                        rw [ite_eq_right hlen, ite_eq_right hmatch, hdrop]
                        dsimp
                        rw [ite_eq_right hseq, ite_eq_right hshrink, happend]
                        dsimp
                        rw [hnew]
                        dsimp
                        rw [ite_eq_left hchain, hfrom]
                      simp [href'] at hrefresh
                      cases hrefresh
                      have hnamed :
                          openNamedSegments (sortSegments files') =
                            .ok (reader.closed ++ [scanned] ++ openedNew) := by
                        rw [hsplit]
                        have hcur : openNamedSegments [current] = .ok [scanned] := by
                          simp [openNamedSegments, hdec]
                        have hmid := openNamed_append_ok _ _ _ _ hclosedOpen hcur
                        simpa using openNamed_append_ok _ _ _ _ hmid hnew
                      have hsame : opened' = reader.closed ++ [scanned] ++ openedNew := by
                        rw [hopenNamed] at hnamed
                        cases hnamed
                        rfl
                      have hobsR :=
                        readerFromOpened_observed
                          (reader.closed ++ [scanned] ++ openedNew) refreshed hfrom
                      have heq : refreshed = fresh := by
                        have hfR : readerFromOpened opened' = some refreshed := by
                          simpa [hsame] using hfrom
                        exact Option.some.inj (hfR.symm.trans hf')
                      refine ⟨by simp [heq], by simp [heq], ?_, heq⟩
                      rw [hobsR.2.1]
                      exact take_closed_dropLast_append reader.closed scanned openedNew
                  · have : refreshReader reader files' =
                        .error
                          (.log
                            (chainError
                              (statesOf (reader.closed ++ [scanned] ++ openedNew)))) := by
                      unfold refreshReader
                      rw [ite_eq_right hlen, ite_eq_right hmatch, hdrop]
                      dsimp
                      rw [ite_eq_right hseq, ite_eq_right hshrink, happend]
                      dsimp
                      rw [hnew]
                      dsimp
                      rw [ite_eq_right hchain]
                    simp [this] at hrefresh

theorem refreshReader_inv (files : List SegmentFile) (reader refreshed : ReaderState)
    (hinv : readerInv reader)
    (hrefresh : refreshReader reader files = .ok refreshed) :
    readerInv refreshed := by
  by_cases hlen : (sortSegments files).length < reader.closed.length + 1
  · simp [refreshReader, hlen] at hrefresh
  · by_cases hmatch : (!closedFilesMatch reader.closed (sortSegments files)) = true
    · simp [refreshReader, hlen, hmatch] at hrefresh
    · cases hdrop : (sortSegments files).drop reader.closed.length with
      | nil =>
        simp [refreshReader, hlen, hmatch, hdrop] at hrefresh
      | cons current newer =>
        by_cases hseq : (current.fileSeq != reader.active.file.fileSeq) = true
        · simp [refreshReader, hlen, hmatch, hdrop, hseq] at hrefresh
        · by_cases hshrink : current.bytes.length < reader.cachedWriteOffset
          · simp [refreshReader, hlen, hmatch, hdrop, hseq, hshrink] at hrefresh
          · cases happend : appendScan reader.active current.bytes with
            | error err =>
              simp [refreshReader, hlen, hmatch, hdrop, hseq, hshrink, happend] at hrefresh
            | ok scanned =>
              have hmatchT : closedFilesMatch reader.closed (sortSegments files) = true := by
                simpa using hmatch
              have hseqEq : current.fileSeq = reader.active.file.fileSeq := by
                simpa using hseq
              have hge : reader.cachedWriteOffset ≤ current.bytes.length := Nat.not_lt.mp hshrink
              have hdec :=
                appendScan_eq_decode_current reader current scanned hinv hseqEq hge happend
              have hscanned : openedInv scanned := by
                have hf := scanned_file_eq_current reader current scanned hseqEq happend
                simpa [openedInv, hf] using hdec
              cases newer with
              | nil =>
                cases hfrom : readerFromOpened (reader.closed ++ [scanned]) with
                | none =>
                  simp [refreshReader, hlen, hmatch, hdrop, hseq, hshrink, happend, hfrom] at hrefresh
                | some next =>
                  simp [refreshReader, hlen, hmatch, hdrop, hseq, hshrink, happend, hfrom] at hrefresh
                  cases hrefresh
                  have hall : ∀ s ∈ reader.closed ++ [scanned], openedInv s := by
                    intro s hs
                    have hs' := List.mem_append.mp hs
                    cases hs' with
                    | inl hc => exact hinv.1 s hc
                    | inr hs1 =>
                      have : s = scanned := List.mem_singleton.mp hs1
                      simpa [this] using hscanned
                  exact readerFromOpened_inv _ refreshed hall hfrom
              | cons n ns =>
                cases hnew : openNamedSegments (n :: ns) with
                | error err =>
                  simp [refreshReader, hlen, hmatch, hdrop, hseq, hshrink, happend, hnew] at hrefresh
                | ok openedNew =>
                  by_cases hchain :
                      chainOk (statesOf (reader.closed ++ [scanned] ++ openedNew)) = true
                  · cases hfrom :
                        readerFromOpened (reader.closed ++ [scanned] ++ openedNew) with
                    | none =>
                      unfold refreshReader at hrefresh
                      rw [ite_eq_right hlen, ite_eq_right hmatch, hdrop] at hrefresh
                      dsimp at hrefresh
                      rw [ite_eq_right hseq, ite_eq_right hshrink, happend] at hrefresh
                      dsimp at hrefresh
                      rw [hnew] at hrefresh
                      dsimp at hrefresh
                      rw [ite_eq_left hchain, hfrom] at hrefresh
                      cases hrefresh
                    | some next =>
                      unfold refreshReader at hrefresh
                      rw [ite_eq_right hlen, ite_eq_right hmatch, hdrop] at hrefresh
                      dsimp at hrefresh
                      rw [ite_eq_right hseq, ite_eq_right hshrink, happend] at hrefresh
                      dsimp at hrefresh
                      rw [hnew] at hrefresh
                      dsimp at hrefresh
                      rw [ite_eq_left hchain, hfrom] at hrefresh
                      cases hrefresh
                      have hnewInv := openNamedSegments_inv _ _ hnew
                      have hall : ∀ s ∈ reader.closed ++ [scanned] ++ openedNew, openedInv s := by
                        intro s hs
                        have hs' := List.mem_append.mp hs
                        cases hs' with
                        | inl hleft =>
                          have hs'' := List.mem_append.mp hleft
                          cases hs'' with
                          | inl hc => exact hinv.1 s hc
                          | inr hs1 =>
                            have : s = scanned := List.mem_singleton.mp hs1
                            simpa [this] using hscanned
                        | inr hn =>
                          exact hnewInv s hn
                      exact readerFromOpened_inv _ refreshed hall hfrom
                  · unfold refreshReader at hrefresh
                    rw [ite_eq_right hlen, ite_eq_right hmatch, hdrop] at hrefresh
                    dsimp at hrefresh
                    rw [ite_eq_right hseq, ite_eq_right hshrink, happend] at hrefresh
                    dsimp at hrefresh
                    rw [hnew] at hrefresh
                    dsimp at hrefresh
                    rw [ite_eq_right hchain] at hrefresh
                    cases hrefresh

theorem isPrefixEvents_self (xs : List Event) : isPrefixEvents xs xs = true := by
  simp [isPrefixEvents]

theorem openReaderDisk_inv (store : SnapshotStore) (extras : List (String × Bytes))
    (reader : ReaderState) (h : openReaderDisk store extras = .ok reader) :
    readerInv reader := by
  unfold openReaderDisk openReaderNamed at h
  cases hd : discoverReaderSegments (logNamed store extras) with
  | error err =>
    simp [hd] at h
  | ok files =>
    simp [hd] at h
    exact openReader_inv files reader h

theorem refreshReaderDisk_inv (reader refreshed : ReaderState) (store : SnapshotStore)
    (extras : List (String × Bytes))
    (hinv : readerInv reader)
    (h : refreshReaderDisk reader store extras = .ok refreshed) :
    readerInv refreshed := by
  unfold refreshReaderDisk refreshReaderNamed at h
  cases hd : discoverReaderSegments (logNamed store extras) with
  | error err =>
    simp [hd] at h
  | ok files =>
    simp [hd] at h
    exact refreshReader_inv files reader refreshed hinv h

theorem refresh_matches_openReaderDisk (reader refreshed fresh : ReaderState)
    (store : SnapshotStore) (extras : List (String × Bytes))
    (hinv : readerInv reader)
    (href : refreshReaderDisk reader store extras = .ok refreshed)
    (hfresh : openReaderDisk store extras = .ok fresh) :
    refreshed = fresh := by
  unfold refreshReaderDisk refreshReaderNamed at href
  unfold openReaderDisk openReaderNamed at hfresh
  cases hd : discoverReaderSegments (logNamed store extras) with
  | error err =>
    simp [hd] at href
  | ok files =>
    simp [hd] at href hfresh
    exact (reader_refresh_equiv_fresh_open files reader refreshed fresh hinv href hfresh).2.2.2

theorem getReader_eq_slot (readers : List (Option ReaderState)) (idx : Nat) :
    getReader readers idx =
      match readers[idx]? with
      | some slot => slot
      | none => none := by
  induction readers generalizing idx with
  | nil =>
    cases idx <;> simp [getReader]
  | cons r rest ih =>
    cases idx with
    | zero =>
      simp [getReader]
    | succ j =>
      simpa [getReader] using ih j

theorem getReader_set_eq (readers : List (Option ReaderState)) (idx : Nat)
    (reader : ReaderState) :
    getReader (setReader readers idx (some reader)) idx = some reader := by
  rw [getReader_eq_slot]
  unfold setReader ensureReaderSlot
  by_cases hlt : idx < readers.length
  · simp [hlt]
  · simp [hlt]
    have hlen :
        idx < (readers ++ List.replicate (idx + 1 - readers.length) (none : Option ReaderState)).length := by
      simp
      omega
    have hlt' : idx < readers.length + (idx + 1 - readers.length) := by
      omega
    simp [hlt']

theorem getReader_set_ne (readers : List (Option ReaderState)) (idx j : Nat)
    (reader : ReaderState) (hne : j ≠ idx) :
    getReader (setReader readers idx (some reader)) j = getReader readers j := by
  rw [getReader_eq_slot, getReader_eq_slot]
  unfold setReader ensureReaderSlot
  by_cases hlt : idx < readers.length
  · simp [hlt]
    simp [List.getElem?_set_ne (Ne.symm hne)]
  · simp [hlt]
    have hset :=
      List.getElem?_set_ne (l := readers ++ List.replicate (idx + 1 - readers.length) none)
        (i := idx) (j := j) (a := some reader) (Ne.symm hne)
    rw [hset]
    by_cases hj : j < readers.length
    · simp [List.getElem?_append, hj]
    · have hge : readers.length ≤ j := Nat.not_lt.mp hj
      simp [List.getElem?_eq_none hge]
      by_cases hjpad : j < readers.length + (idx + 1 - readers.length)
      · simp [List.getElem?_append, hj]
        have : j - readers.length < idx + 1 - readers.length := by omega
        simp [this]
      · have hnone' :
            (readers ++ List.replicate (idx + 1 - readers.length) none)[j]? = none := by
          apply List.getElem?_eq_none
          simp
          omega
        simp [hnone']

theorem readersInv_set (world : HandleWorld) (idx : Nat) (reader : ReaderState)
    (hinv : ∀ i r, getReader world.readers i = some r → readerInv r)
    (hreader : readerInv reader) :
    ∀ i r, getReader (setReader world.readers idx (some reader)) i = some r → readerInv r := by
  intro i r hget
  by_cases heq : i = idx
  · subst heq
    have := getReader_set_eq world.readers i reader
    simp [this] at hget
    cases hget
    exact hreader
  · have := getReader_set_ne world.readers idx i reader heq
    rw [this] at hget
    exact hinv i r hget

theorem applyHandleOp_readersInv (world world' : HandleWorld) (op : HandleOp)
    (hinv : ∀ i r, getReader world.readers i = some r → readerInv r)
    (h : applyHandleOp world op = .ok world') :
    ∀ i r, getReader world'.readers i = some r → readerInv r := by
  cases op with
  | append ts payload =>
    simp [applyHandleOp, applyWriterAppend] at h
    cases hr : refreshWorldWriter world with
    | error err =>
      simp [hr] at h
    | ok ready =>
      simp [hr] at h
      cases ha : appendSegments ready.store.log [{ timestamp := ts, payload }] with
      | error err =>
        simp [ha] at h
      | ok log' =>
        simp [ha] at h
        cases h
        have hready : ready.readers = world.readers := by
          unfold refreshWorldWriter at hr
          cases hw : world.writer with
          | none =>
            simp [hw] at hr
            cases hr
            rfl
          | some writer =>
            simp [hw] at hr
            cases hrf : refreshWriter writer world.store with
            | error err =>
              simp [hrf] at hr
            | ok next =>
              simp [hrf] at hr
              cases hr
              rfl
        simpa [hready] using hinv
  | rotate =>
    simp [applyHandleOp, applyWriterRotate] at h
    cases hr : refreshWorldWriter world with
    | error err =>
      simp [hr] at h
    | ok ready =>
      simp [hr] at h
      cases hd : decodeSegments (worldFiles ready) with
      | error err =>
        simp [hd] at h
      | ok flat =>
        simp [hd] at h
        cases hrot : rotate ready.store.log flat with
        | error err =>
          simp [hrot] at h
        | ok log' =>
          simp [hrot] at h
          cases h
          have hready : ready.readers = world.readers := by
            unfold refreshWorldWriter at hr
            cases hw : world.writer with
            | none =>
              simp [hw] at hr
              cases hr
              rfl
            | some writer =>
              simp [hw] at hr
              cases hrf : refreshWriter writer world.store with
              | error err =>
                simp [hrf] at hr
              | ok next =>
                simp [hrf] at hr
                cases hr
                rfl
          simpa [hready] using hinv
  | saveSnapshot seq payload =>
    simp [applyHandleOp, applyWriterSave] at h
    cases hr : refreshWorldWriter world with
    | error err =>
      simp [hr] at h
    | ok ready =>
      simp [hr] at h
      cases hs : saveSnapshot ready.store seq payload with
      | error err =>
        simp [hs] at h
      | ok store' =>
        simp [hs] at h
        cases h
        have hready : ready.readers = world.readers := by
          unfold refreshWorldWriter at hr
          cases hw : world.writer with
          | none =>
            simp [hw] at hr
            cases hr
            rfl
          | some writer =>
            simp [hw] at hr
            cases hrf : refreshWriter writer world.store with
            | error err =>
              simp [hrf] at hr
            | ok next =>
              simp [hrf] at hr
              cases hr
              rfl
        simpa [hready] using hinv
  | repair k =>
    simp [applyHandleOp, applyWriterRepair] at h
    cases hs :
        repairSnapshotStore
          { world.store with
            log :=
              { world.store.log with
                active :=
                  { world.store.log.active with
                    bytes := world.store.log.active.bytes.take k } } } with
    | error err =>
      simp [hs] at h
    | ok store' =>
      simp [hs] at h
      cases h
      simpa using hinv
  | putExtra name bytes =>
    simp [applyHandleOp] at h
    cases h
    simpa using hinv
  | openReader idx =>
    simp [applyHandleOp, applyOpenReader] at h
    cases ho : openReaderDisk world.store world.extras with
    | error err =>
      simp [ho] at h
    | ok reader =>
      simp [ho] at h
      cases h
      exact readersInv_set world idx reader hinv (openReaderDisk_inv _ _ _ ho)
  | refresh idx =>
    simp [applyHandleOp, applyRefreshReader] at h
    cases hg : getReader world.readers idx with
    | none =>
      simp [hg] at h
    | some reader =>
      simp [hg] at h
      cases href : refreshReaderDisk reader world.store world.extras with
      | error err =>
        simp [href] at h
      | ok next =>
        simp [href] at h
        cases h
        exact readersInv_set world idx next hinv
          (refreshReaderDisk_inv reader next world.store world.extras (hinv idx reader hg) href)
  | readerRead idx after limit =>
    simp [applyHandleOp] at h
    cases hr : applyReaderRead world idx after limit with
    | error err =>
      simp [hr] at h
    | ok pair =>
      simp [hr] at h
      cases h
      have hw := applyReaderRead_world world idx after limit pair.1 pair.2 hr
      simpa [hw] using hinv
  | readerLoad idx =>
    simp [applyHandleOp] at h
    cases hl : applyReaderLoad world idx with
    | error err =>
      simp [hl] at h
    | ok pair =>
      simp [hl] at h
      cases h
      have hw := applyReaderLoad_world world idx pair.1 pair.2 hl
      simpa [hw] using hinv

theorem runHandleOps_readersInv (world : HandleWorld) (ops : List HandleOp)
    (hinv : ∀ i r, getReader world.readers i = some r → readerInv r) :
    ∀ i r, getReader (runHandleOps world ops).readers i = some r → readerInv r := by
  induction ops generalizing world with
  | nil =>
    simpa [runHandleOps] using hinv
  | cons op rest ih =>
    cases hop : applyHandleOp world op with
    | error err =>
      simp [runHandleOps, hop]
      exact ih world hinv
    | ok world' =>
      simp [runHandleOps, hop]
      exact ih world' (applyHandleOp_readersInv world world' op hinv hop)

theorem emptyHandleWorld_readersInv (n : Nat) :
    ∀ i r, getReader (emptyHandleWorld n).readers i = some r → readerInv r := by
  intro i r h
  simp [emptyHandleWorld, getReader] at h

theorem multi_handle_linearizability (maxSegmentBytes : Nat) (ops : List HandleOp) :
    let world := runHandleOps (emptyHandleWorld maxSegmentBytes) ops
    (∀ idx reader,
        getReader world.readers idx = some reader →
          readerInv reader) ∧
      (∀ idx reader refreshed fresh,
          getReader world.readers idx = some reader →
            refreshReaderDisk reader world.store world.extras = .ok refreshed →
              openReaderDisk world.store world.extras = .ok fresh →
                refreshed.observed = fresh.observed ∧
                  refreshed = fresh ∧
                    canonicalEvents world = .ok fresh.observed) ∧
        (∀ idx reader events,
            getReader world.readers idx = some reader →
              canonicalEvents world = .ok events →
                refreshReaderDisk reader world.store world.extras = .ok reader →
                  isPrefixEvents reader.observed events = true ∧
                    reader.observed = events) ∧
          (∀ idx reader refreshed events,
              getReader world.readers idx = some reader →
                refreshReaderDisk reader world.store world.extras = .ok refreshed →
                  canonicalEvents world = .ok events →
                    refreshed.observed = events ∧
                      isPrefixEvents refreshed.observed events = true ∧
                        (isPrefixEvents reader.observed events = true →
                          isPrefixEvents reader.observed refreshed.observed = true)) := by
  intro world
  have hinv :=
    runHandleOps_readersInv (emptyHandleWorld maxSegmentBytes) ops
      (emptyHandleWorld_readersInv maxSegmentBytes)
  refine ⟨hinv, ?_, ?_, ?_⟩
  · intro idx reader refreshed fresh hget href hfresh
    have heq :=
      refresh_matches_openReaderDisk reader refreshed fresh world.store world.extras
        (hinv idx reader hget) href hfresh
    refine ⟨by simp [heq], heq, ?_⟩
    simp [canonicalEvents, hfresh]
  · intro idx reader events hget hcan href
    have hfresh : openReaderDisk world.store world.extras = .ok reader := by
      unfold canonicalEvents at hcan
      cases ho : openReaderDisk world.store world.extras with
      | error err =>
        simp [ho] at hcan
      | ok fresh =>
        simp [ho] at hcan
        have heq :=
          refresh_matches_openReaderDisk reader reader fresh world.store world.extras
            (hinv idx reader hget) href ho
        simp [heq, hcan]
    have hobs : reader.observed = events := by
      simp [canonicalEvents, hfresh] at hcan
      exact hcan
    exact ⟨by simp [isPrefixEvents, hobs], hobs⟩
  · intro idx reader refreshed events hget href hcan
    have hfresh : openReaderDisk world.store world.extras = .ok refreshed := by
      unfold canonicalEvents at hcan
      cases ho : openReaderDisk world.store world.extras with
      | error err =>
        simp [ho] at hcan
      | ok fresh =>
        simp [ho] at hcan
        have heq :=
          refresh_matches_openReaderDisk reader refreshed fresh world.store world.extras
            (hinv idx reader hget) href ho
        simp [heq]
    have hobs : refreshed.observed = events := by
      simp [canonicalEvents, hfresh] at hcan
      exact hcan
    refine ⟨hobs, by simp [isPrefixEvents, hobs], ?_⟩
    intro hp
    simpa [hobs] using hp

theorem readerLoadSnapshot_some (reader : ReaderState) (snapBytes : Option Bytes)
    (snap : Snapshot) (tail : List Event)
    (hload : readerLoadSnapshot reader snapBytes = .ok (some snap, tail)) :
    loadSnapshot snapBytes (readerLogState reader).lastSeq = .ok (some snap) ∧
      readerReadAfter reader snap.throughSeq reader.observed.length = .ok tail := by
  unfold readerLoadSnapshot at hload
  cases hl : loadSnapshot snapBytes (readerLogState reader).lastSeq with
  | error err =>
    simp [hl] at hload
  | ok loaded =>
    simp [hl] at hload
    cases loaded with
    | none =>
      cases hr : readerReadAfter reader 0 reader.observed.length with
      | error err =>
        simp [hr] at hload
      | ok rows =>
        simp [hr] at hload
    | some snap' =>
      cases hr : readerReadAfter reader snap'.throughSeq reader.observed.length with
      | error err =>
        simp [hr] at hload
      | ok rows =>
        simp [hr] at hload
        cases hload
        rename_i hsnap hrows
        subst hsnap
        subst hrows
        exact ⟨by simp [hl], hr⟩

theorem reader_snapshot_tail_consistency (reader : ReaderState) (snapBytes : Option Bytes)
    (snap : Snapshot) (tail : List Event)
    (hinv : readerInv reader)
    (hload : readerLoadSnapshot reader snapBytes = .ok (some snap, tail))
    (henc : readerOpened reader = (statesOf (readerOpened reader)).map encodedOpen)
    (hne : statesOf (readerOpened reader) ≠ [])
    (hsort :
      sortSegments ((statesOf (readerOpened reader)).map encodedFile) =
        (statesOf (readerOpened reader)).map encodedFile)
    (hseq : ∀ s ∈ statesOf (readerOpened reader), s.firstSeq ≠ 0)
    (hok :
      ∀ s ∈ statesOf (readerOpened reader),
        batchChainOk (some s.firstSeq) none s.batches = true)
    (hw : ∀ s ∈ statesOf (readerOpened reader), wellFormed s = true)
    (hchain : chainOk (statesOf (readerOpened reader)) = true)
    (hle : snap.throughSeq.toNat ≤ (readerLogState reader).lastSeq.toNat)
    (hfit :
      (List.foldl (fun acc e => acc ++ e.payload) []
          (prefixThrough (readerLogState reader).events snap.throughSeq)).length ≤
        maxSnapshotLen) :
    (∀ ahead : Snapshot,
        ahead.payload.length ≤ maxSnapshotLen →
          (readerLogState reader).lastSeq.toNat < ahead.throughSeq.toNat →
            readerLoadSnapshot reader (some (encodeSnapshot ahead)) = .error .corruptSnapshot) ∧
      (∀ bs, decodeSnapshot bs = .error .corruptSnapshot →
        readerLoadSnapshot reader (some bs) = .error .corruptSnapshot) ∧
        (readerLogState reader).events =
            prefixThrough (readerLogState reader).events snap.throughSeq ++
              tailThrough (readerLogState reader).events snap.throughSeq ∧
          tail = tailThrough reader.observed snap.throughSeq ∧
            tail = tailThrough (readerLogState reader).events snap.throughSeq ∧
              (snap.payload =
                  List.foldl (fun acc e => acc ++ e.payload) []
                    (prefixThrough reader.observed snap.throughSeq) →
                List.foldl (fun acc e => acc ++ e.payload) snap.payload tail =
                  List.foldl (fun acc e => acc ++ e.payload) [] reader.observed) ∧
                (let folded :=
                    List.foldl (fun acc e => acc ++ e.payload) []
                      (prefixThrough (readerLogState reader).events snap.throughSeq)
                  let snap' : Snapshot := { throughSeq := snap.throughSeq, payload := folded }
                  decodeSnapshot (encodeSnapshot snap') = .ok snap' ∧
                    List.foldl (fun acc e => acc ++ e.payload) folded
                        (tailThrough (readerLogState reader).events snap.throughSeq) =
                      List.foldl (fun acc e => acc ++ e.payload) []
                        (readerLogState reader).events) := by
  have hpart :=
    snapshot_tail_partition (statesOf (readerOpened reader)) snap.throughSeq hne hsort hseq hok hw
      hchain (by simpa [readerLogState] using hle)
  have hobs : reader.observed = (readerLogState reader).events := hinv.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ahead hfitA hahead
    exact loadSnapshot_ahead_reader reader ahead hfitA hahead
  · intro bs h
    exact loadSnapshot_corrupt_reader reader bs h
  · simpa [readerLogState] using hpart.1
  · have hs := readerLoadSnapshot_some reader snapBytes snap tail hload
    have href :=
      reader_readAfter_refinement reader snap.throughSeq reader.observed.length henc hseq hok hw
    have hread := hs.2
    rw [href] at hread
    cases hread
    have hc1 := c1ReadAfter_unbounded (readerLogState reader) snap.throughSeq
    have hlim : reader.observed.length = (readerLogState reader).events.length := by
      simp [hobs]
    have htail :
        c1ReadAfter (readerLogState reader) snap.throughSeq reader.observed.length =
          tailThrough reader.observed snap.throughSeq := by
      simpa [hobs, hlim] using hc1
    simp [htail]
  · have hs := readerLoadSnapshot_some reader snapBytes snap tail hload
    have href :=
      reader_readAfter_refinement reader snap.throughSeq reader.observed.length henc hseq hok hw
    have hread := hs.2
    rw [href] at hread
    cases hread
    have hc1 := c1ReadAfter_unbounded (readerLogState reader) snap.throughSeq
    have hlim : reader.observed.length = (readerLogState reader).events.length := by
      simp [hobs]
    have htail :
        c1ReadAfter (readerLogState reader) snap.throughSeq reader.observed.length =
          tailThrough (readerLogState reader).events snap.throughSeq := by
      simpa [hlim] using hc1
    simp [htail]
  · intro hpay
    have hs := readerLoadSnapshot_some reader snapBytes snap tail hload
    have href :=
      reader_readAfter_refinement reader snap.throughSeq reader.observed.length henc hseq hok hw
    have hread := hs.2
    rw [href] at hread
    cases hread
    have hc1 := c1ReadAfter_unbounded (readerLogState reader) snap.throughSeq
    have hlim : reader.observed.length = (readerLogState reader).events.length := by
      simp [hobs]
    have htail :
        c1ReadAfter (readerLogState reader) snap.throughSeq reader.observed.length =
          tailThrough reader.observed snap.throughSeq := by
      simpa [hobs, hlim] using hc1
    have hpref :
        reader.observed =
          prefixThrough reader.observed snap.throughSeq ++
            tailThrough reader.observed snap.throughSeq := by
      simpa [hobs, readerLogState] using hpart.1
    have hfold :=
      foldl_prefix_tail (fun acc e => acc ++ e.payload) [] reader.observed snap.throughSeq hpref
    rw [hpay, htail]
    exact hfold.symm
  · have hrefn :=
      parametric_fold_refinement (statesOf (readerOpened reader)) snap.throughSeq
        ([] : Bytes) (fun acc e => acc ++ e.payload) id (fun b => some b)
        (fun _ => rfl) hne hsort hseq hok hw hchain hle (by simpa [readerLogState] using hfit)
    refine ⟨hrefn.1, ?_⟩
    have hread := hrefn.2.2
    have hokread := hpart.2.2
    simp [hokread] at hread
    simpa [readerLogState] using hread

end EventLogSpec
