import GraphBridge

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

namespace GraphBridge

open EventLogSpec
open GraphStoreSpec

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

def parseNat (s : String) : Option Nat :=
  s.toNat?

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

def renderAction : VocabAction → String
  | .add => "add"
  | .retire => "retire"

def renderOpt : Option String → String
  | none => "-"
  | some s => s

def renderGraph (s : GraphState) : List String :=
  [s!"graph {s.lastEventId} {s.lastRecordedAt} {s.events.length} {s.vocab.length} {s.nodes.length} {s.edges.length} {s.claims.length}"] ++
    s.events.map (fun e => s!"gevent {e.eventId} {e.recordedAt}") ++
      s.vocab.map (fun v => s!"gvocab {v.eventId} {v.kind} {renderAction v.action} {v.version}") ++
        s.nodes.map (fun n => s!"gnode {n.eventId} {n.nodeId} {n.kind} {renderOpt n.value}") ++
          s.edges.map (fun e => s!"gedge {e.eventId} {e.edgeId} {e.srcNodeId} {e.dstNodeId} {e.kind}") ++
            s.claims.map (fun c => s!"gclaim {c.eventId} {c.claimId} {c.nodeId} {c.holder} {c.kind} {c.expiresAt}")

def logicalEvents (store : SnapshotStore) : Except LogError (List Event) :=
  match decodeSegments (segmentFiles store.log) with
  | .error err => .error err
  | .ok flat => .ok flat.events

def renderHead (store : SnapshotStore) : List String :=
  match decodeSegments (segmentFiles store.log) with
  | .error err => [renderError err]
  | .ok s =>
    [s!"head {s.lastSeq.toNat} {match s.lastTimestamp with | none => "none" | some t => toString t.toInt} {s.events.length}"]

structure GraphWorld where
  store : SnapshotStore
  t0 : Int64

inductive GraphTraceOp where
  | setGenesis (t0 : Int64)
  | appendRaw (timestamp : Int64) (payload : Bytes)
  | appendOp (timestamp : Int64) (payload : Bytes)
  | saveGraph
  | query
  | loadGraph

def applyGraphOp (world : GraphWorld) : GraphTraceOp → List String × GraphWorld
  | .setGenesis t0 =>
    (["ok genesis"], { world with t0 })
  | .appendRaw ts payload =>
    match appendSegments world.store.log [{ timestamp := ts, payload }] with
    | .error e => ([renderError e], world)
    | .ok log' =>
      match decodeSegments (segmentFiles log') with
      | .error e => ([renderError e], world)
      | .ok s =>
        match s.events.getLast? with
        | some ev => ([s!"ok {ev.seq.toNat}"], { world with store := { world.store with log := log' } })
        | none => (["error CorruptBody"], world)
  | .appendOp ts payload =>
    match decodeGraphOp payload with
    | none => (["error MalformedOp"], world)
    | some _ =>
      match appendSegments world.store.log [{ timestamp := ts, payload }] with
      | .error e => ([renderError e], world)
      | .ok log' =>
        match decodeSegments (segmentFiles log') with
        | .error e => ([renderError e], world)
        | .ok s =>
          match s.events.getLast? with
          | some ev =>
            ([s!"ok {ev.seq.toNat}"], { world with store := { world.store with log := log' } })
          | none => (["error CorruptBody"], world)
  | .saveGraph =>
    match logicalEvents world.store with
    | .error e => ([renderError e], world)
    | .ok events =>
      let g := projectGraphState world.t0 events
      let payload := encodeGraphState g
      let through := match events.getLast? with | some e => e.seq | none => 0
      match saveSnapshot world.store through payload with
      | .error err => ([renderSnapshotError err], world)
      | .ok store' => ([s!"ok snapshot {through.toNat}"], { world with store := store' })
  | .query =>
    match logicalEvents world.store with
    | .error e => ([renderError e], world)
    | .ok events => (renderGraph (projectGraphState world.t0 events), world)
  | .loadGraph =>
    match replayPlan (storeFiles world.store) world.store.snapshot with
    | .error err => ([renderSnapshotError err], world)
    | .ok (none, tail) =>
      (renderGraph (projectGraphState world.t0 tail), world)
    | .ok (some snap, tail) =>
      match decodeGraphState snap.payload with
      | none => (["error CorruptSnapshot"], world)
      | some g =>
        (renderGraph (tail.foldl applyPayload g), world)

def graphTraceFrom (world : GraphWorld) : List GraphTraceOp → List String
  | [] => ["end"]
  | op :: rest =>
    let (lines, world') := applyGraphOp world op
    lines ++ renderHead world'.store ++ graphTraceFrom world' rest

def graphTrace (ops : List GraphTraceOp) : List String :=
  let world : GraphWorld :=
    { store := emptySnapshotStore defaultMaxSegmentBytes, t0 := 0 }
  renderHead world.store ++ graphTraceFrom world ops

def parseGraphOp (line : String) : Option GraphTraceOp :=
  let parts := line.splitOn " "
  match parts with
  | ["GT", t0] =>
    match parseInt64 t0 with
    | some ts => some (.setGenesis ts)
    | none => none
  | ["A", ts, hex] =>
    match parseInt64 ts, parseHexBytes hex.toList with
    | some timestamp, some payload => some (.appendRaw timestamp payload)
    | _, _ => none
  | ["GA", ts, hex] =>
    match parseInt64 ts, parseHexBytes hex.toList with
    | some timestamp, some payload => some (.appendOp timestamp payload)
    | _, _ => none
  | ["GS"] => some .saveGraph
  | ["GQ"] => some .query
  | ["GL"] => some .loadGraph
  | _ => none

def readOps (stdin : IO.FS.Stream) (n : Nat) (acc : List GraphTraceOp) : IO (List GraphTraceOp) := do
  match n with
  | 0 => pure acc.reverse
  | n + 1 =>
    let line ← stdin.getLine
    match parseGraphOp line.trimAscii.toString with
    | some op => readOps stdin n (op :: acc)
    | none => readOps stdin n acc

def runCases (stdin : IO.FS.Stream) (n : Nat) : IO Unit := do
  match n with
  | 0 => pure ()
  | n + 1 =>
    let countLine ← stdin.getLine
    let count := (parseNat countLine.trimAscii.toString).getD 0
    let ops ← readOps stdin count []
    for line in graphTrace ops do
      IO.println line
    runCases stdin n

end GraphBridge

def main : IO Unit := do
  let stdin ← IO.getStdin
  let line ← stdin.getLine
  let n := (GraphBridge.parseNat line.trimAscii.toString).getD 0
  GraphBridge.runCases stdin n
