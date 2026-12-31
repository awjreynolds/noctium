import Noctium.Semantics.Storage
import Noctium.Testing.Hash

namespace Noctium.Testing

def sampleSize := 4

abbrev DuplicateChecks := List (Nat × String × _root_.Bool)

structure Record where
  json : Lean.Json
  changes : Option (List LedgerState) → Hash.Session → IO (DuplicateChecks × List Lean.Json)
  refusalMessage : Option String := none
  contractName : Option String := none
  refusalStart : Option LedgerState := none
  walletId : Option Nat := none
  skippedWrites : List String := []

def Record.isDeployment (row : Record) : _root_.Bool :=
  (row.json.getObjVal? "deployed").isOk

def Record.replayJson (row : Record) : Lean.Json :=
  match row.contractName with
  | some name => row.json.setObjVal! "contract" (.str name)
  | none => row.json

def Record.localnetJson (row : Record) : Lean.Json :=
  let json := row.walletId.elim row.json fun id => row.json.setObjVal! "walletId" (Lean.toJson id)
  row.refusalMessage.elim json fun message => json.setObjVal! "message" (.str message)

inductive Removal where
  | accepted
  | refused (reason : String) (noticed : _root_.Bool)
  | unknown
  deriving BEq

structure TestState where
  removals : List (SourceSpan × Removal) := []
  calls : Array Record
  seconds : Option Nat := none
  hashes : Hash.Table := {}

abbrev Check := ExceptT String (StateT TestState Hash.Pending)

def Check.recorded (check : Check α) (state : TestState) : Hash.Pending (Except String α × TestState) :=
  StateT.run (ExceptT.run check) state

def Record.isConstructor (row : Record) : _root_.Bool :=
  row.isDeployment || (row.json.getObjVal? "refusedDeployment").isOk

def Record.pairOperations (row : Record) : List String :=
  ["left", "right"].filterMap fun side => Except.toOption do
    let call ← row.json.getObjVal? side
    return (← call.getObjValAs? String "contract") ++ "." ++ (← call.getObjValAs? String "operation")

def Record.uncheckedWallet (row : Record) : _root_.Bool :=
  (some row.json :: [(row.json.getObjVal? "left").toOption, (row.json.getObjVal? "right").toOption]).any fun json =>
    json.any fun json => (json.getObjVal? "uncheckedWallet").isOk

def Record.isPair (row : Record) : _root_.Bool := (row.json.getObjVal? "pair").isOk

private def withoutPairs (outcome : Except String α × TestState) : Except String (α × Array Record) := do
  let value ← outcome.1
  if outcome.2.calls.any Record.isPair then
    throw "a pair waits for its native replay. Keep callPair and refusePair in the test itself"
  return (value, outcome.2.calls)

def Check.run (check : Check α) (calls : Array Record) : Except String (α × Array Record) :=
  Hash.offline (withoutPairs <$> check.recorded { calls })

def Check.run' (check : Check α) (calls : Array Record) : Except String α :=
  Prod.fst <$> check.run calls

def Check.runNative (check : Check α) (calls : Array Record) (session : Hash.Session) :
    IO (Except String (α × Array Record)) :=
  Hash.resolve session fun hashes => withoutPairs <$> check.recorded { calls, hashes }

def pairSteps (calls : Array Record) (session : Hash.Session) : IO (Array Lean.Json) := do
  let mut sampled : List (String × String) := []
  let mut trace := #[]
  for row in calls do
    let field := fun name => ((row.json.getObjVal? name).toOption.getD .null).compress
    let name := fun side => ((row.json.getObjVal? side).bind (·.getObjValAs? String "operation")).toOption.getD ""
    let operation := name "left" ++ "+" ++ name "right"
    let known := sampled.filter (·.1 == operation)
    let sample := row.isPair && field "expected" == "\"accepted\"" && known.length < sampleSize &&
      !known.contains (operation, row.json.compress)
    if sample then sampled := (operation, row.json.compress) :: sampled
    let (_, rows) ← if sample then row.changes (some []) session else pure ([], [])
    trace := trace.push (rows.headD row.json)
  return trace

def warp (seconds : Nat) : Check Unit := do
  unless seconds < 2 ^ 64 do throw "block time must fit UInt 64 seconds"
  if let some previous := (← get).seconds then
    if seconds < previous then
      throw s!"block time cannot go backwards from {previous} to {seconds} seconds"
  modify fun state => { state with seconds := some seconds }

def changedCallsWithNotices (calls : Array Record) (session : Hash.Session) :
    IO (Array Lean.Json × Array String) := do
  let mut sampled : List (String × String) := []
  let mut result := #[]
  let mut checks := #[]
  for call in calls do
    let field := fun name => ((call.json.getObjVal? name).toOption.getD .null).compress
    if field "refused" != "false" then
      result := result.push call.replayJson
      continue
    let entryName := (call.json.getObjValAs? String "operation").toOption.getD ""
    let operation := (call.contractName.map (· ++ ".")).getD "" ++ entryName
    let key := field "before" ++ field "inputs" ++ field "blockTimeSeconds"
    let known := sampled.filter (·.1 == operation)
    let mut sample := none
    if known.length < sampleSize && !known.any (·.2 == key) then
      sampled := (operation, key) :: sampled
      sample := some (calls.toList.filterMap fun row => do
        guard (row.contractName == call.contractName &&
          (row.json.getObjVal? "operation").toOption == (call.json.getObjVal? "operation").toOption)
        row.refusalStart)
    let (rules, changes) ← call.changes sample session
    for (number, name, isolated) in rules do
      checks := checks.push ((operation, number, name), isolated, sample.isSome)
    result := result.push (if sample.isSome then call.replayJson.setObjVal! "changes" (.arr changes.toArray)
      else call.replayJson)
  let mut notices := #[]
  for key in (checks.toList.map Prod.fst).eraseDups do
    let isolated := checks.filter fun row => row.1 == key && row.2.1
    unless isolated.any (·.2.2) do
      let (op, number, field) := key
      let advice := if isolated.isEmpty then "Add a call where this check fails first."
        else "A call where this check fails first is outside the four sampled calls. Move it earlier."
      notices := notices.push s!"{op}: duplicate rule not judged for {field} (check {number}). {advice}"
  return (result, notices)

def changedCalls (calls : Array Record) (session : Hash.Session) : IO (Array Lean.Json) := do
  let (rows, notices) ← changedCallsWithNotices calls session
  for notice in notices do IO.println notice
  return rows

end Noctium.Testing
