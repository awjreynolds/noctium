import tests.RandomContracts.Text
import Noctium.Compiler

namespace RandomContracts
open Lean Elab Command

structure Job where
  name : String
  seed : Option Nat := none
  choices : Option (List Nat) := none
  source : Option String := none
  calls : Option (List Json) := none
  deriving FromJson

private def errors : CommandElabM (List String) := do
  let messages := (← get).messages.toList.filter (·.severity == .error)
  messages.mapM fun message => return (← message.data.toString)

private def commandParser (input : Parser.InputContext) (state : Parser.ModuleParserState) :
    CommandElabM (Syntax × Parser.ModuleParserState) := do
  let scope := (← get).scopes.head!
  let context := {env := ← getEnv, options := scope.opts
                  currNamespace := scope.currNamespace, openDecls := scope.openDecls}
  let (command, next, messages) := Parser.parseCommand input context state {}
  modify fun current => {current with messages := current.messages ++ messages}
  return (command, next)

private partial def kinds (source : Syntax) (found : NameSet) : NameSet :=
  match source with
  | .node _ kind children => children.foldl (fun found child => kinds child found)
        (found.insert kind)
  | _ => found

private partial def elaborate (text : String) : CommandElabM NameSet := do
  let input := Parser.mkInputContext text "Subject.lean"
  let mut state : Parser.ModuleParserState := {}
  let mut found := {}
  repeat
    let (command, next) ← commandParser input state
    if Parser.isTerminalCommand command || !(← errors).isEmpty then break
    state := next
    found := kinds command found
    withReader (fun context => {context with fileMap := input.fileMap, fileName :=
        "Subject.lean"}) do
      try elabCommand command catch error => logException error
  return found

private def compile (directory : String) : CommandElabM Unit := do
  let target ← IO.FS.readFile Noctium.TargetProfile.currentManifest
  let roles := (toJson ["ledger", "witness"]).compress
  let command ← `(#noctium_compile_target $(quote directory):str $(quote target):str
    $(quote "artifacts"):str $(quote roles):str)
  try elabCommand command catch error => logException error

private def givenAttempts (contract : Noctium.Contract) (operation : Noctium.Entrypoint)
    (calls : List Json) : Except String (List Attempt) := do
  let own := calls.filter fun call =>
    (call.getObjValAs? String "operation").toOption == some operation.name
  own.mapM fun call => do
    let inputs ← readInputs operation.circuit.inputs (← call.getObjVal? "inputs")
    attempt operation inputs (← readState contract.state (← call.getObjVal? "before"))

private def record (job : Job) (text : String) (contract : Noctium.Contract)
    (promises : List Promise) : CommandElabM (Judged × List (String × Json)) := do
  let hints := Hints.ofText text
  let mut source := Source.seeded (job.seed.getD 0 + 1000003)
  let mut calls : Judged := {}
  let mut accepted := 0
  let mut refused := []
  let mut unjudged := []
  let mut silent := []
  let mut broken := []
  let mut decided := 0
  let mut total := 0
  for declared in contract.entrypoints do
    let operation := Noctium.Passes.pruneEntrypoint declared
    let (tried, failed) ← match job.calls with
      | some given => (do
          let tried ← ofExcept (givenAttempts contract operation given)
          pure (tried, []))
      | none => do
        let (result, next) := (attempts hints contract operation 24).run source
        source := next
        pure result
    for promise in promises.filter (·.entry == declared.name) do
      let answers := tried.filterMap (promise.broken declared)
      decided := decided + answers.length
      broken := broken ++ answers.flatten
    total := total + tried.length
    let (passed, stopped) := chosen tried 3
    if passed.isEmpty then silent := operation.name :: silent
    accepted := accepted + passed.length
    refused := refused ++ stopped.filterMap (·.refusal)
    unjudged := unjudged ++ failed
    calls := calls.join (judged tried)
  return (calls, [("accepted", toJson accepted), ("refused", toJson refused),
    ("unjudged", toJson unjudged), ("silent", toJson silent),
    ("attempts", toJson total), ("decided", toJson decided), ("text", toJson (broken.take 3))])

private unsafe def execute (job : Job) (directory : System.FilePath) : CommandElabM Json := do
  let started := match job.choices with
    | some choices => Source.fixed choices
    | none => Source.seeded (job.seed.getD 0)
  let ((text, promises), source) := match job.source with
    | some text => ((text, []), started)
    | none => RandomContracts.contract.run started
  IO.FS.createDirAll directory
  IO.FS.writeFile (directory / "Subject.lean")
    ("import Noctium.Frontend\nopen scoped Noctium\n\n" ++ text)
  let header := [("name", toJson job.name), ("seed", toJson (job.seed.getD 0)), ("choices", toJson source.choices)]
  elabCommand (← `(open scoped Noctium))
  let found ← elaborate text
  let front ← errors
  unless front.isEmpty do
    return Json.mkObj (header ++ [("stage", .str "frontend"), ("messages", toJson front)])
  let forms := found.toList.map toString
  let contract ← Noctium.Evaluation.evalComplete Noctium.Contract ``Noctium.Contract `Subject
  compile (directory / "artifacts").toString
  let back ← errors
  unless back.isEmpty do
    return Json.mkObj (header ++ [("stage", .str "backend"), ("messages", toJson back)])
  let (calls, counts) ← record job text contract promises
  IO.FS.writeFile (directory / "accepted.json") (toJson calls.accepted).compress
  IO.FS.writeFile (directory / "refused.json") (toJson calls.refused).compress
  return Json.mkObj (header ++ counts ++ [("stage", .str "judge"),
    ("forms", toJson forms)])

private unsafe def isolated (job : Job) (directory : System.FilePath) : CommandElabM Json := do
  let before ← get
  modify fun state => {state with messages := {}}
  let result ← try execute job directory
    catch error => return Json.mkObj [("name", toJson job.name), ("stage", .str "harness"),
      ("messages", toJson [← error.toMessageData.toString])]
  set before
  return result

private unsafe def runJobs (jobs directory : System.FilePath) : CommandElabM Unit := do
  let jobs ← ofExcept (Json.parse (← IO.FS.readFile jobs) >>= fromJson? (α := List Job))
  IO.FS.createDirAll directory
  let output ← IO.FS.Handle.mk (directory / "results.jsonl") .write
  for job in jobs do
    let started ← IO.monoMsNow
    let result ← isolated job (directory / job.name)
    let result := result.setObjVal! "milliseconds" (toJson ((← IO.monoMsNow) - started))
    output.putStrLn result.compress
    output.flush

elab "#random_contracts " jobs:str directory:str : command => do
  unsafe runJobs jobs.getString directory.getString

end RandomContracts
