import Noctium.Semantics.Storage
import Noctium.Testing.Hash

namespace Noctium.Testing

structure Record where
  json : Lean.Json
  changes : Option (List LedgerState) → Hash.Session → IO (List Lean.Json)
  refusalMessage : Option String := none
  contractName : Option String := none
  refusalStart : Option LedgerState := none

def Record.isDeployment (row : Record) : _root_.Bool :=
  (row.json.getObjVal? "deployed").isOk

def Record.replayJson (row : Record) : Lean.Json :=
  match row.contractName with
  | some name => row.json.setObjVal! "contract" (.str name)
  | none => row.json

def Record.localnetJson (row : Record) : Lean.Json :=
  match row.refusalMessage with
  | some message => row.json.setObjVal! "message" (.str message)
  | none => row.json

structure TestState where
  calls : Array Record
  seconds : Option Nat := none
  hashes : Hash.Table := {}

abbrev Check := StateT TestState (ExceptT String Hash.Pending)

def Check.run (check : Check α) (calls : Array Record) : Except String (α × Array Record) := do
  let (result, state) ← Hash.offline (StateT.run check { calls }).run
  return (result, state.calls)

def Check.run' (check : Check α) (calls : Array Record) : Except String α :=
  Prod.fst <$> check.run calls

private def fetchNative (runner : String) (request : Native.Request) : IO (List Nat) := do
  let fields := request.fields.map toString
  let hash := request.operation == "hash"
  let body := if hash then Lean.toJson fields else Lean.toJson (request.operation, fields)
  let response ← IO.Process.output { cmd := runner, args := #[if hash then "test-hash" else "test-point"] }
    (some body.compress)
  unless response.exitCode == 0 && response.stderr.isEmpty do
    throw (IO.userError (if hash then Hash.unavailable else Native.invalidPoint))
  IO.ofExcept (Hash.decodeReply request response.stdout)

def hashSession (runner : String) : IO Hash.Session := do
  return ⟨fetchNative runner, ← IO.mkRef {}⟩

def Check.runNative (check : Check α) (calls : Array Record) (session : Hash.Session) :
    IO (Except String (α × Array Record)) :=
  Hash.resolve session fun hashes =>
    (StateT.run check { calls, hashes }).run.map fun result =>
      result.map fun (value, state) => (value, state.calls)

def warp (seconds : Nat) : Check Unit := do
  unless seconds < 2 ^ 64 do throw "block time must fit UInt 64 seconds"
  if let some previous := (← get).seconds then
    if seconds < previous then
      throw s!"block time cannot go backwards from {previous} to {seconds} seconds"
  modify fun state => { state with seconds := some seconds }

def sampleSize := 4

def changedCalls (calls : Array Record) (session : Hash.Session) : IO (Array Lean.Json) := do
  let mut sampled : List (String × String) := []
  let mut result := #[]
  for call in calls do
    let field := fun name => ((call.json.getObjVal? name).toOption.getD .null).compress
    let operation := call.contractName.getD "" ++ "." ++ field "operation"
    let key := field "before" ++ field "inputs" ++ field "blockTimeSeconds"
    let known := sampled.filter (·.1 == operation)
    if field "refused" == "false" && known.length < sampleSize && !known.any (·.2 == key) then
      sampled := (operation, key) :: sampled
      let starts := calls.toList.filterMap fun row => do
        guard (row.contractName == call.contractName &&
          (row.json.getObjVal? "operation").toOption == (call.json.getObjVal? "operation").toOption)
        row.refusalStart
      result := result.push (call.replayJson.setObjVal! "changes" (.arr (← call.changes (some starts) session).toArray))
    else
      if field "refused" == "false" then discard (call.changes none session)
      result := result.push call.replayJson
  return result

end Noctium.Testing
