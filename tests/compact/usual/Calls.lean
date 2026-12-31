import Noctium.Testing

namespace UsualContracts
open Noctium Noctium.Testing

structure Subject (contract : Contract) where
  deploy : Lean.Json → Check (Snapshot contract)
  refuseDeploy : Lean.Json → Check Unit
  action : String → Lean.Json → Check (Action contract)

/-- Returns the number that an argument holds as decimal text. -/
def number (arguments : Lean.Json) (name : String) : Check Nat := do
  let text ← liftM (arguments.getObjValAs? String name)
  let some value := text.toNat? | throw s!"{name} is no number"
  return value

/-- Returns the bytes of an argument. -/
def bytes (arguments : Lean.Json) (name : String) : Check (List Nat) :=
  liftM (arguments.getObjValAs? (List Nat) name)

private def clock (step : Lean.Json) : Check Unit := do
  let seconds ← liftM (step.getObjValAs? Nat "time")
  modify fun state => { state with seconds := some seconds }

private def lastRow : Check Lean.Json := do
  let some record := (← get).calls.back? | throw "missing record"
  return record.replayJson

private def answer (row : Lean.Json) (message : Option String) : Lean.Json :=
  .mkObj [("row", row), ("message", Lean.toJson message)]

private def unanswered (reason : String) : Lean.Json := .mkObj [("stopped", .str reason)]

private def start (subject : Subject contract) (arguments : Lean.Json) :
    Check (Option (Snapshot contract) × Lean.Json) :=
  tryCatch (do
    let snapshot ← subject.deploy arguments
    return (some snapshot, answer (← lastRow) none)) fun reason =>
  tryCatch (do
    subject.refuseDeploy arguments
    return (none, answer (← lastRow) (some reason))) fun _ =>
  return (none, unanswered reason)

private def step (subject : Subject contract) (before : Snapshot contract) (call : Lean.Json) :
    Check (Snapshot contract × Lean.Json) :=
  tryCatch (do
    clock call
    let name ← liftM (call.getObjValAs? String "entry")
    let action ← subject.action name (← liftM (call.getObjVal? "inputs"))
    let (done, record) ← performAt { address := List.replicate 32 0 } before action
    return (done.after, answer record.replayJson record.refusalMessage)) fun reason =>
  return (before, unanswered reason)

private def play (subject : Subject contract) (sequence : Lean.Json) : Check (Array Lean.Json) := do
  let (deployed, first) ← start subject (← liftM (sequence.getObjVal? "deploy"))
  let mut answers := #[first]
  let some snapshot := deployed | return answers
  let mut current := snapshot
  for call in ← liftM (sequence.getObjValAs? (Array Lean.Json) "steps") do
    let (after, given) ← step subject current call
    current := after
    answers := answers.push given
  return answers

/-- Runs the call lists of a file and writes the answer to each deployment and call. -/
def run (subject : Subject contract) (calls answers : String) : IO Unit := do
  let sequences ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile calls) >>= (·.getArr?))
  let mut played := #[]
  for sequence in sequences do
    let outcome := Hash.offline (Prod.fst <$> (play subject sequence).recorded { calls := #[] })
    played := played.push (Lean.Json.arr (← IO.ofExcept outcome))
  IO.FS.writeFile answers (Lean.Json.arr played).compress

end UsualContracts
