import Reader

namespace EventLogSpec

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (n + 48) else Char.ofNat (n + 87)

def byteHex (b : UInt8) : String :=
  let n := b.toNat
  String.ofList [hexDigit (n / 16), hexDigit (n % 16)]

def bytesHex : Bytes → String
  | [] => "-"
  | b :: rest =>
    let rec go : Bytes → String
      | [] => ""
      | x :: xs => byteHex x ++ go xs
    byteHex b ++ go rest

def renderError : LogError → String
  | .emptyBatch => "error EmptyBatch"
  | .clockRewind => "error ClockRewind"
  | .frameTooLarge => "error FrameTooLarge"
  | .seqGap => "error SeqGap"
  | .corruptHeader => "error CorruptHeader"
  | .badVersion => "error BadVersion"
  | .corruptBody => "error CorruptBody"

def renderSnapshotError : SnapshotError → String
  | .corruptSnapshot => "error CorruptSnapshot"
  | .log err => renderError err

def renderReaderError : ReaderError → String
  | .reopenRequired => "error ReopenRequired"
  | .log err => renderError err
  | .snapshot err => renderSnapshotError err

def renderTs : Option Int64 → String
  | none => "none"
  | some t => toString t.toInt

def renderEvent (e : Event) : String :=
  s!"event {e.seq.toNat} {e.timestamp.toInt} {bytesHex e.payload}"

def renderState (s : LogState) : List String :=
  [s!"head {s.lastSeq.toNat} {renderTs s.lastTimestamp} {s.events.length}"] ++
    s.events.map renderEvent

def parseHexNibble (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

def parseHexBytes : List Char → Option Bytes
  | [] => some []
  | ['-'] => some []
  | [_] => none
  | a :: b :: rest =>
    match parseHexNibble a, parseHexNibble b, parseHexBytes rest with
    | some hi, some lo, some tail => some (UInt8.ofNat (hi * 16 + lo) :: tail)
    | _, _, _ => none

def parseInt64 (s : String) : Option Int64 :=
  match s.toInt? with
  | none => none
  | some i => some (Int64.ofInt i)

inductive TraceOp where
  | append (timestamp : Int64) (payload : Bytes)
  | batch (inputs : List Input)
  | readAfter (after : UInt64) (limit : Nat)
  | iterAll
  | reopen
  | truncate (k : Nat)
  | repair (k : Nat)
  | rotate
  | setMax (n : Nat)
  | saveSnapshot (throughSeq : UInt64) (payload : Bytes)
  | loadSnapshot
  | corruptSnapshot (k : Nat)
  | openReader (idx : Nat)
  | refreshReader (idx : Nat)
  | readerReadAfter (idx : Nat) (after : UInt64) (limit : Nat)
  | readerLoadSnapshot (idx : Nat)
  | putExtra (name : String) (bytes : Bytes)

def logicalState (log : SegmentedLog) : Except LogError LogState :=
  decodeSegments (segmentFiles log)

def renderLog (log : SegmentedLog) : List String :=
  match logicalState log with
  | .error e => [renderError e]
  | .ok s => renderState s

def renderStore (store : SnapshotStore) : List String :=
  renderLog store.log

def worldOf (store : SnapshotStore) : HandleWorld :=
  { store, extras := [], readers := [], writer := some (openWriter store) }

def applyStoreOp (store : SnapshotStore) : TraceOp → List String × SnapshotStore
  | .append ts payload =>
    match appendSegments store.log [{ timestamp := ts, payload }] with
    | .error e => ([renderError e], store)
    | .ok log' =>
      match logicalState log' with
      | .error e => ([renderError e], store)
      | .ok s =>
        match s.events.getLast? with
        | some ev => ([s!"ok {ev.seq.toNat}"], { store with log := log' })
        | none => (["error CorruptBody"], store)
  | .batch inputs =>
    match logicalState store.log with
    | .error e => ([renderError e], store)
    | .ok before =>
      match appendSegments store.log inputs with
      | .error e => ([renderError e], store)
      | .ok log' =>
        match logicalState log' with
        | .error e => ([renderError e], store)
        | .ok after =>
          let added := after.events.drop before.events.length
          (added.map (fun ev => s!"ok {ev.seq.toNat}"), { store with log := log' })
  | .readAfter after limit =>
    match readAfterSegments (segmentFiles store.log) after limit with
    | .error e => ([renderError e], store)
    | .ok rows => (rows.map renderEvent, store)
  | .iterAll =>
    match logicalState store.log with
    | .error e => ([renderError e], store)
    | .ok s => (s.events.map renderEvent, store)
  | .reopen =>
    match openSegments (segmentFiles store.log) with
    | .error e => ([renderError e], store)
    | .ok _ => (["ok reopen"], store)
  | .truncate k =>
    let trimmed := { store.log.active with bytes := store.log.active.bytes.take k }
    match openSegments (store.log.closed ++ [trimmed]) with
    | .error e => ([renderError e], store)
    | .ok _ => (["ok truncate"], { store with log := { store.log with active := trimmed } })
  | .repair k =>
    let trimmed := { store.log.active with bytes := store.log.active.bytes.take k }
    match repairSegments (store.log.closed ++ [trimmed]) with
    | .error e => ([renderError e], store)
    | .ok (files, _) =>
      match files.getLast? with
      | none => (["error CorruptHeader"], store)
      | some active =>
        let log := { store.log with closed := files.dropLast, active }
        match decodeSegments files with
        | .error e => ([renderError e], store)
        | .ok flat =>
          (["ok repair"],
            { store with
              log
              snapshot := repairSnapshot store.snapshot flat.lastSeq
              tmp := none })
  | .rotate =>
    match logicalState store.log with
    | .error e => ([renderError e], store)
    | .ok flat =>
      match rotate store.log flat with
      | .error e => ([renderError e], store)
      | .ok log' => (["ok rotate"], { store with log := log' })
  | .setMax n =>
    (["ok max"], { store with log := { store.log with maxSegmentBytes := n } })
  | .saveSnapshot throughSeq payload =>
    match saveSnapshot store throughSeq payload with
    | .error err => ([renderSnapshotError err], store)
    | .ok store' => ([s!"ok snapshot {throughSeq.toNat}"], store')
  | .loadSnapshot =>
    match replayPlan (storeFiles store) store.snapshot with
    | .error err => ([renderSnapshotError err], store)
    | .ok (none, tail) => ("ok none" :: tail.map renderEvent, store)
    | .ok (some snap, tail) =>
      (s!"snapshot {snap.throughSeq.toNat} {bytesHex snap.payload}" :: tail.map renderEvent, store)
  | .corruptSnapshot k =>
    match store.snapshot with
    | none => (["error CorruptSnapshot"], store)
    | some bs => (["ok corrupt"], { store with snapshot := some (bs.take k) })
  | _ => ([], store)

def applyOp (world : HandleWorld) : TraceOp → List String × HandleWorld
  | .openReader idx =>
    match applyOpenReader world idx with
    | .error err => ([renderReaderError err], world)
    | .ok world' =>
      match getReader world'.readers idx with
      | none => (["error CorruptHeader"], world)
      | some reader =>
        ([s!"ok reader {idx} { (readerLogState reader).lastSeq.toNat } {reader.observed.length}"],
          world')
  | .refreshReader idx =>
    match applyRefreshReader world idx with
    | .error err => ([renderReaderError err], world)
    | .ok world' =>
      match getReader world'.readers idx with
      | none => (["error CorruptHeader"], world)
      | some reader =>
        ([s!"ok refresh {idx} { (readerLogState reader).lastSeq.toNat } {reader.observed.length}"],
          world')
  | .readerReadAfter idx after limit =>
    match getReader world.readers idx with
    | none => (["error CorruptHeader"], world)
    | some reader =>
      match readerReadAfter reader after limit with
      | .error e => ([renderError e], world)
      | .ok rows => (rows.map renderEvent, world)
  | .readerLoadSnapshot idx =>
    match getReader world.readers idx with
    | none => (["error CorruptHeader"], world)
    | some reader =>
      match readerLoadSnapshot reader world.store.snapshot with
      | .error err => ([renderSnapshotError err], world)
      | .ok (none, tail) => ("ok none" :: tail.map renderEvent, world)
      | .ok (some snap, tail) =>
        (s!"snapshot {snap.throughSeq.toNat} {bytesHex snap.payload}" :: tail.map renderEvent, world)
  | .putExtra name bytes =>
    (["ok extra"], { world with extras := world.extras ++ [(name, bytes)] })
  | op =>
    let (lines, store') := applyStoreOp world.store op
    (lines, { world with store := store' })

def traceFrom (world : HandleWorld) : List TraceOp → List String
  | [] => ["end"]
  | op :: rest =>
    let (lines, world') := applyOp world op
    lines ++ renderStore world'.store ++ traceFrom world' rest

def trace (ops : List TraceOp) : List String :=
  let world := worldOf (emptySnapshotStore defaultMaxSegmentBytes)
  renderStore world.store ++ traceFrom world ops

def parseNat (s : String) : Option Nat :=
  s.toNat?

def parseOp (line : String) : Option TraceOp :=
  let parts := line.splitOn " "
  match parts with
  | ["A", ts, hex] =>
    match parseInt64 ts, parseHexBytes hex.toList with
    | some timestamp, some payload => some (.append timestamp payload)
    | _, _ => none
  | "B" :: count :: rest =>
    match parseNat count with
    | none => none
    | some n =>
      if rest.length != n * 2 then none
      else
        let rec go (xs : List String) (acc : List Input) : Option (List Input) :=
          match xs with
          | [] => some acc.reverse
          | ts :: hex :: tail =>
            match parseInt64 ts, parseHexBytes hex.toList with
            | some timestamp, some payload => go tail ({ timestamp, payload } :: acc)
            | _, _ => none
          | _ => none
        match go rest [] with
        | some inputs => some (.batch inputs)
        | none => none
  | ["R", after, limit] =>
    match parseNat after, parseNat limit with
    | some a, some l => some (.readAfter (UInt64.ofNat a) l)
    | _, _ => none
  | ["I"] => some .iterAll
  | ["O"] => some .reopen
  | ["T", k] =>
    match parseNat k with
    | some n => some (.truncate n)
    | none => none
  | ["P", k] =>
    match parseNat k with
    | some n => some (.repair n)
    | none => none
  | ["X"] => some .rotate
  | ["M", n] =>
    match parseNat n with
    | some v => some (.setMax v)
    | none => none
  | ["S", seq, hex] =>
    match parseNat seq, parseHexBytes hex.toList with
    | some n, some payload => some (.saveSnapshot (UInt64.ofNat n) payload)
    | _, _ => none
  | ["L"] => some .loadSnapshot
  | ["C", k] =>
    match parseNat k with
    | some n => some (.corruptSnapshot n)
    | none => none
  | ["RO", idx] =>
    match parseNat idx with
    | some n => some (.openReader n)
    | none => none
  | ["RF", idx] =>
    match parseNat idx with
    | some n => some (.refreshReader n)
    | none => none
  | ["RR", idx, after, limit] =>
    match parseNat idx, parseNat after, parseNat limit with
    | some i, some a, some l => some (.readerReadAfter i (UInt64.ofNat a) l)
    | _, _, _ => none
  | ["RL", idx] =>
    match parseNat idx with
    | some n => some (.readerLoadSnapshot n)
    | none => none
  | ["TF", name, hex] =>
    match parseHexBytes hex.toList with
    | some bytes => some (.putExtra name bytes)
    | none => none
  | _ => none

def readOps (stdin : IO.FS.Stream) (n : Nat) (acc : List TraceOp) : IO (List TraceOp) := do
  match n with
  | 0 => pure acc.reverse
  | n + 1 =>
    let line ← stdin.getLine
    match parseOp line.trimAscii.toString with
    | some op => readOps stdin n (op :: acc)
    | none => readOps stdin n acc

def runCases (stdin : IO.FS.Stream) (n : Nat) : IO Unit := do
  match n with
  | 0 => pure ()
  | n + 1 =>
    let countLine ← stdin.getLine
    let count := (parseNat countLine.trimAscii.toString).getD 0
    let ops ← readOps stdin count []
    for line in trace ops do
      IO.println line
    runCases stdin n

end EventLogSpec

def main : IO Unit := do
  let stdin ← IO.getStdin
  let line ← stdin.getLine
  let n := (EventLogSpec.parseNat line.trimAscii.toString).getD 0
  EventLogSpec.runCases stdin n
