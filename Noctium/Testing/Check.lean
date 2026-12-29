import Lean.Data.Json

namespace Noctium.Testing

structure Record where
  json : Lean.Json
  changes : Unit → List Lean.Json
  refusalMessage : Option String := none

def Record.localnetJson (row : Record) : Lean.Json :=
  match row.refusalMessage with
  | some message => row.json.setObjVal! "message" (.str message)
  | none => row.json

structure TestState where
  calls : Array Record
  seconds : Option Nat := none

abbrev Check := EStateM String TestState

instance : MonadLift (Except String) Check where
  monadLift
    | .ok value => pure value
    | .error reason => throw reason

def Record.isPair (row : Record) : _root_.Bool := (row.json.getObjVal? "pair").isOk

def Check.recorded (check : Check α) (start : TestState) : Except String α × TestState :=
  match EStateM.run check start with
  | .ok value state => (.ok value, state)
  | .error reason state => (.error reason, state)

def Check.run (check : Check α) (calls : Array Record) : Except String (α × Array Record) := do
  let (result, state) := check.recorded { calls }
  let value ← result
  if state.calls.any Record.isPair then
    throw "a pair waits for its native replay. Keep callPair and refusePair in the test itself"
  return (value, state.calls)

def Check.run' (check : Check α) (calls : Array Record) : Except String α :=
  Prod.fst <$> check.run calls

def warp (seconds : Nat) : Check Unit := do
  unless seconds < 2 ^ 64 do throw "block time must fit UInt 64 seconds"
  if let some previous := (← get).seconds then
    if seconds < previous then
      throw s!"block time cannot go backwards from {previous} to {seconds} seconds"
  modify fun state => { state with seconds := some seconds }

end Noctium.Testing
