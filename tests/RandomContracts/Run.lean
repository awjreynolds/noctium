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

private structure Tried where
  attempts : List Attempt := []
  recording : List String := []
  complaints : List String := []
  decided : Nat := 0
  cases : List Json := []

private def given (contract : Noctium.Contract) (operation : Noctium.Entrypoint)
    (steps : Option (List Noctium.Helpers.WitnessStep)) (calls : List Json) : Tried := Id.run do
  let mut tried : Tried := {}
  for call in calls do
    unless (call.getObjValAs? String "operation").toOption == some operation.name do continue
    match reloaded contract operation call steps with
    | .error reason => tried := {tried with recording := reason :: tried.recording}
    | .ok (attempt, complaints) =>
      let decided := tried.decided + if (call.getObjVal? "expected").isOk then 1 else 0
      tried := {tried with
        attempts := tried.attempts ++ [attempt], decided, cases := tried.cases ++ [call]
        complaints := tried.complaints ++ complaints}
  return tried

private def explored (promise : Option Promise) (operation : String)
    (attempts : List Attempt) (recording : List String) : Tried := Id.run do
  let answers := attempts.map fun attempt => (attempt, promise.bind (·.broken attempt))
  let broken := answers.filter fun (_, answer) => answer.any (!·.isEmpty)
  let (accepted, refused) := chosen attempts 4
  let kept := (broken.map (·.1)).take 3 ++ accepted ++ refused
  let expected := fun (attempt : Attempt) => promise.bind (·.expected attempt.inputs attempt.start)
  return {attempts := accepted ++ refused, recording
          complaints := broken.flatMap fun (_, answer) => answer.getD []
          decided := (answers.filter (·.2.isSome)).length
          cases := kept.map fun attempt => attempt.case operation (expected attempt)}

private structure Recorded where
  calls : Judged := {}
  cases : List Json := []
  entries : List Json := []
  complaints : List String := []
  attempts : Nat := 0
  decided : Nat := 0

private unsafe def privateSteps (contract : Noctium.Contract) :
    CommandElabM (List (String × List Noctium.Helpers.WitnessStep)) := do
  let env ← getEnv
  let registered := Noctium.witnessRegistry.getState env
  let mut found := []
  for operation in contract.entrypoints do
    let declaration := Noctium.circuitDeclaration env `Subject operation.circuit.name
    let some info := registered.find? (·.declaration.toString == declaration) | continue
    let program ← Noctium.Evaluation.evalComplete Noctium.Helpers.Program
      ``Noctium.Helpers.Program info.sourceName
    let steps ← ofExcept (Noctium.Testing.Wallet.schedule program info.exportName)
    found := (operation.name, steps) :: found
  return found

private def record (job : Job) (text : String) (contract : Noctium.Contract)
    (promises : List Promise)
    (privately : List (String × List Noctium.Helpers.WitnessStep)) : Recorded := Id.run do
  let hints := Hints.ofText text
  let mut source := Source.seeded (job.seed.getD 0 + 1000003)
  let mut whole : Recorded := {}
  for declared in contract.entrypoints do
    let operation := Noctium.Passes.pruneEntrypoint declared
    let steps := privately.lookup declared.name
    let mut count := 0
    let mut tried : Tried := {}
    match job.calls with
    | some calls =>
      tried := given contract operation steps calls
      count := tried.attempts.length
    | none =>
      let promise := promises.find? (·.entry == declared.name)
      let fixed := (promise.map (·.fixed)).getD []
      let ((attempts, recording), next) := (attempts hints contract operation 24 fixed steps).run source
      source := next
      count := attempts.length
      tried := explored promise operation.name attempts recording
    let (accepted, refused) := chosen tried.attempts tried.attempts.length
    let sealedReads := operation.effects.countP fun effect => match effect with
      | .readCell name .. => contract.state.any fun field => field.sealed && field.name == name
      | _ => false
    let entry := Json.mkObj [("name", toJson operation.name), ("accepted", toJson accepted.length),
      ("sealedReads", toJson sealedReads), ("refused", toJson (refused.filterMap (·.refusal))),
      ("recording", toJson tried.recording)]
    whole := {
      calls := whole.calls.join (judged accepted refused), cases := whole.cases ++ tried.cases
      entries := whole.entries ++ [entry], complaints := whole.complaints ++ tried.complaints
      attempts := whole.attempts + count, decided := whole.decided + tried.decided}
  return whole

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
  let header := [("name", toJson job.name), ("seed", toJson (job.seed.getD 0)),
    ("choices", toJson source.choices)]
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
  let {calls, cases, entries, complaints, attempts, decided} := record job text contract promises
    (← privateSteps contract)
  IO.FS.writeFile (directory / "accepted.json") (toJson calls.accepted).compress
  IO.FS.writeFile (directory / "refused.json") (toJson calls.refused).compress
  IO.FS.writeFile (directory / "cases.json") (toJson cases).compress
  return Json.mkObj (header ++ [("stage", .str "judge"), ("forms", toJson forms),
    ("entries", toJson entries), ("text", toJson complaints.eraseDups),
    ("attempts", toJson attempts), ("decided", toJson decided)])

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
