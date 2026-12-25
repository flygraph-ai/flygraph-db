import R4Replay

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

namespace RevisedAlgebra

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

def textHex (s : String) : String :=
  bytesHex s.toUTF8.data.toList

def parseHexNibble (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

def parseHexLoop : List Char → Bytes → Option Bytes
  | [], acc => some acc.reverse
  | [_], _ => none
  | a :: b :: rest, acc =>
    match parseHexNibble a, parseHexNibble b with
    | some hi, some lo => parseHexLoop rest (UInt8.ofNat (hi * 16 + lo) :: acc)
    | _, _ => none

def parseHexBytes (cs : List Char) : Option Bytes :=
  match cs with
  | [] => some []
  | ['-'] => some []
  | _ => parseHexLoop cs []

def u64Limit : Nat := 18446744073709551616

def i64Min : Int := -9223372036854775808

def i64Max : Int := 9223372036854775807

def allDigits : List Char → Bool
  | [] => true
  | c :: cs => '0' ≤ c && c ≤ '9' && allDigits cs

def decimalNat (s : String) : Bool :=
  match s.toList with
  | [] => false
  | cs => allDigits cs

def decimalInt (s : String) : Bool :=
  match s.toList with
  | '-' :: rest => decimalNat (String.ofList rest)
  | cs =>
    match cs with
    | [] => false
    | _ => allDigits cs

def parseInt64 (s : String) : Option Int64 :=
  if decimalInt s then
    match s.toInt? with
    | none => none
    | some i =>
      if i64Min ≤ i && i ≤ i64Max then some (Int64.ofInt i) else none
  else none

def parseNat (s : String) : Option Nat :=
  if decimalNat s then s.toNat? else none

def parseU64 (s : String) : Option UInt64 :=
  match parseNat s with
  | none => none
  | some n => if n < u64Limit then some (UInt64.ofNat n) else none

def renderReject : Reject → String
  | .tooLarge => "tooLarge"
  | .expiryOutOfRange => "expiryOutOfRange"
  | .idsExhausted => "idsExhausted"
  | .clockRewind => "clockRewind"
  | .clockTooFar => "clockTooFar"
  | .kindWasRetired => "kindWasRetired"
  | .kindExists => "kindExists"
  | .kindUnknown => "kindUnknown"
  | .kindAlreadyRetired => "kindAlreadyRetired"
  | .kindInactive => "kindInactive"
  | .nodeUnknown => "nodeUnknown"
  | .nodeRetired => "nodeRetired"
  | .edgeUnknown => "edgeUnknown"
  | .edgeRetired => "edgeRetired"
  | .endpointUnknown => "endpointUnknown"
  | .endpointRetired => "endpointRetired"
  | .claimNodeUnknown => "claimNodeUnknown"
  | .claimNodeRetired => "claimNodeRetired"
  | .expiryNotFuture => "expiryNotFuture"
  | .nodeHeld => "nodeHeld"
  | .claimUnknown => "claimUnknown"
  | .claimAlreadyRetired => "claimAlreadyRetired"
  | .transferNodeRetired => "transferNodeRetired"
  | .claimExpired => "claimExpired"

def renderReason : Reason → String
  | .wrongSeq => "wrongSeq"
  | .undecodable => "undecodable"
  | .missingGenesis => "missingGenesis"
  | .repeatedGenesis => "repeatedGenesis"
  | .rejected r => s!"rejected {renderReject r}"

def renderAction : KindAction → String
  | .add => "add"
  | .retire => "retire"

def renderStatus : ClaimStatus → String
  | .leased => "leased"
  | .retired => "retired"

def renderValue : Option String → String
  | none => "none"
  | some s => s!"some:{textHex s}"

def renderNodeEntry : NodeEntry KindName → String
  | .labeled k v => s!"labeled {textHex k} {renderValue v}"
  | .retired => "retired"

def renderEdgeEntry : EdgeEntry KindName → String
  | .linked k => s!"linked {textHex k}"
  | .retired => "retired"

def renderState (s : Store) : List String :=
  let events := s.events.reverse
  let kinds := s.kinds.reverse
  let nodes := s.graph.nodes.reverse
  let edges := s.graph.edges.reverse
  let claims := s.graph.claims.reverse
  [s!"state {s.lastId} {s.lastTime} {events.length} {kinds.length} {nodes.length} {edges.length} {claims.length}"] ++
    events.map (fun e => s!"event {e.id} {e.time}") ++
      kinds.map (fun r => s!"kind {r.eventId} {textHex r.kind} {renderAction r.action}") ++
        nodes.map (fun r => s!"node {r.eventId} {r.node} {renderNodeEntry r.entry}") ++
          edges.map (fun r =>
            s!"edge {r.eventId} {r.edge} {r.src} {r.dst} {renderEdgeEntry r.entry}") ++
            claims.map (fun r =>
              s!"claim {r.eventId} {r.claim} {r.node} {textHex r.holder} {renderStatus r.status} {r.expiresAt}")

def renderOutcome (o : Outcome) : List String :=
  let body :=
    match o.state with
    | none => ["empty"]
    | some s => renderState s
  match o.fault with
  | none => body ++ ["ok"]
  | some (q, r) => body ++ [s!"fault {q} {renderReason r}"]

def leanPayloadCeiling : Nat := 200000

def parseLogEvent (line : String) : Option LogEvent :=
  match line.splitOn " " with
  | [seq, ts, hex] =>
    match parseU64 seq, parseInt64 ts, parseHexBytes hex.toList with
    | some sequence, some timestamp, some payload =>
      some { seq := sequence, timestamp, payload }
    | _, _, _ => none
  | _ => none

def fail (msg : String) : IO α :=
  throw (IO.userError msg)

def requireCount (s : String) : IO Nat :=
  match parseNat s.trimAscii.toString with
  | some n => pure n
  | none => fail "malformed count"

def guardPayload (ev : LogEvent) : IO LogEvent :=
  if ev.payload.length > maxPayload then
    pure ev
  else if ev.payload.length > leanPayloadCeiling then
    fail "payload exceeds runner ceiling"
  else
    pure ev

def requireEvent (line : String) : IO LogEvent :=
  match parseLogEvent line.trimAscii.toString with
  | some ev => guardPayload ev
  | none => fail "malformed event"

def readEvents (stdin : IO.FS.Stream) (n : Nat) (acc : List LogEvent) : IO (List LogEvent) := do
  match n with
  | 0 => pure acc.reverse
  | n + 1 =>
    let line ← stdin.getLine
    let ev ← requireEvent line
    readEvents stdin n (ev :: acc)

def leftoverEmpty (line : String) : Bool :=
  line.trimAscii.toString.isEmpty

partial def rejectTrailingStdin (stdin : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    pure ()
  else if leftoverEmpty line then
    rejectTrailingStdin stdin
  else
    fail "trailing input"

def runCases (stdin : IO.FS.Stream) (n : Nat) : IO Unit := do
  match n with
  | 0 => rejectTrailingStdin stdin
  | n + 1 =>
    let countLine ← stdin.getLine
    let count ← requireCount countLine
    let log ← readEvents stdin count []
    for line in renderOutcome (replay log) do
      IO.println line
    runCases stdin n

def takeEvents (lines : List String) (n : Nat) (acc : List LogEvent) : IO (List LogEvent × List String) := do
  match n with
  | 0 => pure (acc.reverse, lines)
  | n + 1 =>
    match lines with
    | [] => fail "malformed event"
    | line :: rest =>
      let ev ← requireEvent line
      takeEvents rest n (ev :: acc)

def leftoverLinesEmpty : List String → Bool
  | [] => true
  | line :: rest => leftoverEmpty line && leftoverLinesEmpty rest

def runLines (lines : List String) (n : Nat) : IO Unit := do
  match n with
  | 0 =>
    if leftoverLinesEmpty lines then
      pure ()
    else
      fail "trailing input"
  | n + 1 =>
    match lines with
    | [] => fail "malformed count"
    | countLine :: rest =>
      let count ← requireCount countLine
      let (log, leftover) ← takeEvents rest count []
      for line in renderOutcome (replay log) do
        IO.println line
      runLines leftover n

def dropTrailingEmpty (lines : List String) : List String :=
  match lines.reverse with
  | "" :: rest => rest.reverse
  | _ => lines

def runText (text : String) : IO Unit := do
  let lines := dropTrailingEmpty ((text.splitOn "\n").map (fun line => line.trimAscii.toString))
  match lines with
  | [] => fail "malformed count"
  | countLine :: rest =>
    let n ← requireCount countLine
    runLines rest n

end RevisedAlgebra

def main (args : List String) : IO Unit := do
  match args with
  | path :: _ =>
    let text ← IO.FS.readFile path
    RevisedAlgebra.runText text
  | [] =>
    let stdin ← IO.getStdin
    let line ← stdin.getLine
    let n ← RevisedAlgebra.requireCount line
    RevisedAlgebra.runCases stdin n
