import Segments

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

def logicalState (log : SegmentedLog) : Except LogError LogState :=
  decodeSegments (segmentFiles log)

def renderLog (log : SegmentedLog) : List String :=
  match logicalState log with
  | .error e => [renderError e]
  | .ok s => renderState s

def applyOp (log : SegmentedLog) : TraceOp → List String × SegmentedLog
  | .append ts payload =>
    match appendSegments log [{ timestamp := ts, payload }] with
    | .error e => ([renderError e], log)
    | .ok log' =>
      match logicalState log' with
      | .error e => ([renderError e], log)
      | .ok s =>
        match s.events.getLast? with
        | some ev => ([s!"ok {ev.seq.toNat}"], log')
        | none => (["error CorruptBody"], log)
  | .batch inputs =>
    match logicalState log with
    | .error e => ([renderError e], log)
    | .ok before =>
      match appendSegments log inputs with
      | .error e => ([renderError e], log)
      | .ok log' =>
        match logicalState log' with
        | .error e => ([renderError e], log)
        | .ok after =>
          let added := after.events.drop before.events.length
          (added.map (fun ev => s!"ok {ev.seq.toNat}"), log')
  | .readAfter after limit =>
    match readAfterSegments (segmentFiles log) after limit with
    | .error e => ([renderError e], log)
    | .ok rows => (rows.map renderEvent, log)
  | .iterAll =>
    match logicalState log with
    | .error e => ([renderError e], log)
    | .ok s => (s.events.map renderEvent, log)
  | .reopen =>
    match openSegments (segmentFiles log) with
    | .error e => ([renderError e], log)
    | .ok _ => (["ok reopen"], log)
  | .truncate k =>
    let trimmed := { log.active with bytes := log.active.bytes.take k }
    match openSegments (log.closed ++ [trimmed]) with
    | .error e => ([renderError e], log)
    | .ok _ => (["ok truncate"], { log with active := trimmed })
  | .repair k =>
    let trimmed := { log.active with bytes := log.active.bytes.take k }
    match repairSegments (log.closed ++ [trimmed]) with
    | .error e => ([renderError e], log)
    | .ok (files, _) =>
      match files.getLast? with
      | none => (["error CorruptHeader"], log)
      | some active =>
        (["ok repair"], { log with closed := files.dropLast, active })
  | .rotate =>
    match logicalState log with
    | .error e => ([renderError e], log)
    | .ok flat =>
      match rotate log flat with
      | .error e => ([renderError e], log)
      | .ok log' => (["ok rotate"], log')
  | .setMax n =>
    (["ok max"], { log with maxSegmentBytes := n })

def traceFrom (log : SegmentedLog) : List TraceOp → List String
  | [] => ["end"]
  | op :: rest =>
    let (lines, log') := applyOp log op
    lines ++ renderLog log' ++ traceFrom log' rest

def trace (ops : List TraceOp) : List String :=
  let log := emptySegmentedLog defaultMaxSegmentBytes
  renderLog log ++ traceFrom log ops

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
