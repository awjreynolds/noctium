import Noctium.Testing.Failure
import Noctium.Testing.Changes
import Noctium.Testing.Metadata
import Noctium.Testing.Assertions
import Noctium.EntryPointHash
import Noctium.Testing.Check
import Noctium.Testing.Diagnostic
import Noctium.Testing.Wallet
import Noctium.Frontend

namespace Noctium.Testing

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

private def updateCalls (f : Array Record → Array Record) : Check Unit :=
  modify fun state => { state with calls := f state.calls }

private inductive CallFailure where
  | evaluator (reason : String)
  | expectation (diagnostic : String)

private def Call.checked (call : Call) (ctx : EvalContext) (before : LedgerState) (fields : List StateDecl)
    (sites : List RuleLocation) (testSite : String)
    (expect : Except EvaluationFailure (EvalEnv × LedgerState) → Except CallFailure (Option String)) :
    Check (LedgerState × _root_.Bool × EvalEnv × Array PendingCallClaim) := do
  let ctx := { ctx with reportUnsupported := encodeIssue }
  let raw ← liftM (Hash.capture (Entrypoint.evaluate call.entry ctx call.inputs before))
  let claims := (raw.toOption.map (·.2.2)).getD #[]
  let raw := raw.map fun (outputs, after, _) => (outputs, after)
  let result := raw.mapError classify
  if let .error ⟨.missingTime, _⟩ := result then
    throw s!"missing block time: set the time in seconds with warp before {call.publicAction}"
  match expect result with
  | .ok message =>
    let (outputs, after) := result.toOption.getD ([], before)
    let record ← liftM (m := Except String) do
      pure (Lean.Json.mkObj [
        ("operation", .str call.entry.name), ("inputs", ← valuesJson call.inputs),
        ("before", ← stateJson before), ("after", ← stateJson after),
        ("outputs", ← valuesJson outputs), ("refused", Lean.toJson result.toOption.isNone)])
    let mut record := record
    if let .error reason := result then
      let some fields := call.refusalFields ctx before reason.code | throw "missing source refusal location"
      for (name, value) in fields do record := record.setObjVal! name value
    let timed := match ctx.blockTimeSeconds with
      | none => record
      | some seconds => record.setObjVal! "blockTimeSeconds" (Lean.toJson seconds)
    updateCalls (·.push {
      json := timed
      changes := call.changes ctx before fields
      refusalMessage := message
      refusalStart := if result.isOk then none else some before })
    return (after, result.toOption.isNone, outputs, claims)
  | .error failure =>
    let rule : Option FailedRule := if result matches .error ⟨.constraint, _⟩ then call.failedRule ctx sites else none
    let (span, index) := match result with
      | .error ⟨.constraint, _⟩ => ((rule.map FailedRule.span).getD call.entry.circuit.span, none)
      | .error _ => call.failureSite ctx before
      | .ok _ => (call.entry.span, none)
    if let .error reason := result then
      if let .unavailable name := reason.code then
        throw s!"source tests do not provide {name}\n  {call.publicAction} at {span.file}:{span.line}:{span.column}"
    let message := match failure, Disclosure.inputEnvironment call.entry.circuit with
      | .expectation diagnostic, .ok _ => diagnostic
      | .evaluator reason, .ok origins =>
        if origins.all (·.2.isEmpty) then match result with
          | .error failure => failure.code.advice.getD reason
          | _ => reason
        else match result with
          | .error failure => call.privateFailure span failure.code
          | .ok _ => "private call expectation failed"
      | _, .error _ => "invalid disclosure metadata"
    if let .error reason := result then
      if let some text := call.diagnostic ctx before testSite message reason rule span index then throw text
    throw s!"{message}\n  {call.publicAction} at {span.file}:{span.line}:{span.column}"

def Call.check (call : Call) (ctx : EvalContext) (before : LedgerState)
    (expect : Except String (EvalEnv × LedgerState) → Except String Unit) :
    Check (LedgerState × _root_.Bool) := do
  let seconds := (← get).seconds
  if let (some clock, some supplied) := (seconds, ctx.blockTimeSeconds) then
    unless clock == supplied do throw "warp and call context specify different block times"
  let ctx := { ctx with blockTimeSeconds := seconds.orElse fun _ => ctx.blockTimeSeconds }
  let (after, refused, _, _) ← call.checked ctx before [] [] "" fun result => do
    (expect (result.mapError (·.detail))).mapError CallFailure.evaluator
    return none
  return (after, refused)

structure SequenceResult where
  seed : Nat
  runs : Nat
  depth : Nat
  attemptedRuns : Nat
  accepted : Nat
  refused : Nat
  failure : Option String := none
  shortSequence : List String := []
  deriving Lean.ToJson

structure TestBody where
  kind : String
  name : String
  check : Check Unit
  failureReplay : Option (Check Unit) := none
  sequenceResult : Option SequenceResult := none

structure Test where
  authorName : String
  body : Thunk TestBody

def Test.kind (test : Test) := test.body.get.kind
def Test.name (test : Test) := test.body.get.name
def Test.check (test : Test) := test.body.get.check
def Test.failureReplay (test : Test) := test.body.get.failureReplay
def Test.sequenceResult (test : Test) := test.body.get.sequenceResult

private def simpleTest (kind name : String) (check : Check Unit) : Test :=
  ⟨name, Thunk.mk fun _ => { kind, name, check }⟩

private def Test.accept (outcome : Except String Unit) (calls : Array Record) : Except String Unit := do
  outcome
  unless calls.any (!·.isDeployment) do throw "This test makes no call. Use call or refuse at least once."
  if calls.any Record.isPair && calls.any fun row => !row.isPair && !row.isConstructor then
    throw "use callLeft and callRight beside a pair, and a separate test for calls of one contract"

private def Test.runSource (test : Test) (session : Hash.Session) : IO (Except String Unit × TestState) := do
  let (outcome, state) ← Hash.resolve session fun hashes => test.check.recorded { calls := #[], hashes }
  return (Test.accept outcome state.calls, state)

def Test.records (test : Test) (session : Hash.Session) : IO (Except String Unit × Array Record) := do
  let (outcome, state) ← test.runSource session
  return (outcome, state.calls)

def Test.result (test : Test) : Except String Unit := do
  let (_, calls) ← test.check.run #[]
  Test.accept (pure ()) calls

def unit (name : String) (check : Check Unit) : Test :=
  simpleTest "unit" name check

def property (name : String) (cases : List α) (check : α → Check Unit) : Test :=
  simpleTest "property" name do
    if cases.isEmpty then throw "no cases"
    for input in cases, index in [1:cases.length + 1] do
      modify fun state => { state with seconds := none }
      try check input
      catch reason => throw s!"case {index}: {reason}"

def stateMachine (name : String) (initial : σ) (actions : List α)
    (step : σ → α → Check σ) (actionCall : Option (α → Call) := none) : Test :=
  simpleTest "state machine" name do
    if actions.isEmpty then throw "no actions"
    let mut state := initial
    for action in actions, index in [1:actions.length + 1] do
      try state ← step state action
      catch reason =>
        let trace := match actionCall with
          | none => ""
          | some describe =>
            let history := (actions.take index).map fun a => (describe a).publicAction
            "\n  public actions: " ++ String.intercalate " -> " history
        throw s!"step {index}: {reason}{trace}"

def withChanges (calls : Array Record) (runner : String) : IO (Array Lean.Json) := do
  changedCalls calls (← hashSession runner)

private def replayPairs (runner artifacts name : String) (calls : Array Record) (session : Hash.Session) :
    IO (Except String (String × Lean.Json)) := do
  let steps ← pairSteps calls session
  let replay ← IO.Process.output { cmd := runner, args := #["replay-pairs", artifacts] }
    (some (Lean.Json.arr steps).compress)
  if replay.exitCode != 0 then return .error replay.stdout.trimAscii.toString
  let summary ← IO.ofExcept (Lean.Json.parse replay.stderr)
  return .ok (replay.stdout, summary.setObjVal! "test" (.str name))

private structure Step where
  test : String
  number : Nat
  refusal : Option String

private def replaySteps (test : String) (calls : Array Record) : Array Step :=
  (calls.filter (!·.isDeployment)).mapIdx fun index call => ⟨test, index + 1, call.refusalMessage⟩

/-- Returns the failure of the replay with its test, its step and the source condition that refused the call. -/
private def replayFailure (message : String) (steps : Array Step) : String := Id.run do
  let "call" :: number :: _ := message.splitOn " " | return message
  let some index := number.toNat? | return message
  let some step := if index == 0 then none else steps[index - 1]? | return message
  let refusal := match step.refusal with
    | some text => s!" The source refused this call with {repr text}."
    | none => ""
  return s!"test {step.test}, step {step.number}: {message}{refusal}"

private def replayCalls (runner artifacts : String) (calls : Array Lean.Json)
    (steps : Array Step)
    (summary : _root_.Bool := Bool.false) (save : String → Nat → Lean.Json → IO Unit := fun _ _ _ => pure ()) : IO Unit := do
  if calls.isEmpty then
    save "missing" 0 (.mkObj [])
    throw (IO.userError "no typed calls to replay")
  let replay ← IO.Process.output {
    cmd := runner, args := #["replay", artifacts] ++ (if summary then #["--summary"] else #[])
  } (some (Lean.Json.arr calls).compress)
  let checked ← if summary && replay.exitCode == 0 then IO.ofExcept (Lean.Json.parse replay.stderr)
    else pure (Lean.Json.mkObj [])
  let count := (calls.filter fun row =>
    (row.getObjVal? "operation").isOk && !(row.getObjVal? "preparationRefusal").isOk).size
  let deployments := (calls.filter fun row => (row.getObjVal? "refusedDeployment").isOk).size
  let deployed := (calls.filter fun row => (row.getObjVal? "deployed").isOk).size
  let accepted := if deployed == 0 then "" else s!"PASS native constructor replay ({deployed} accepted)\n"
  let header := if deployments == 0 then "" else s!"PASS native constructor replay ({deployments} refused)\n"
  if replay.exitCode == 0 && !replay.stdout.startsWith (accepted ++ header ++ s!"PASS compiled circuit replay ({count} calls).") then
    save "fail" 0 (.mkObj [])
    throw (IO.userError "missing or mismatched compiled replay result")
  if replay.exitCode == 0 then save "pass" count checked else save "fail" 0 checked
  if replay.exitCode != 0 then throw (IO.userError (replayFailure replay.stdout.trimAscii.toString steps))
  IO.print replay.stdout

private def replayCoverage (artifacts : String) (calls : Array Lean.Json) (paired : List String) : IO Lean.Json := do
  let text ← IO.FS.readFile (System.FilePath.mk artifacts / "noctium.json")
  let metadata ← IO.ofExcept (Lean.Json.parse text)
  let mut counts := #[]
  for contract in ← IO.ofExcept (metadata.getObjValAs? (Array Lean.Json) "contracts") do
    let name ← IO.ofExcept (contract.getObjValAs? String "name")
    for op in ← IO.ofExcept (contract.getObjValAs? (Array Lean.Json) "entrypoints") do
      let operation ← IO.ofExcept (op.getObjValAs? String "name")
      let selected := calls.filter fun row =>
        (row.getObjValAs? String "operation").toOption == some operation &&
        (row.getObjValAs? String "contract").toOption.getD name == name
      let early := (selected.filter fun row => (row.getObjVal? "preparationRefusal").isOk).size
      let rejected := (selected.filter fun row => (row.getObjValAs? _root_.Bool "refused").toOption == some Bool.true).size
      let accepted := selected.size - rejected
      let refused := rejected - early
      let label := s!"{name}.{operation}"
      if selected.isEmpty && paired.contains label then
        IO.println s!"{label}: called only in pairs, counted apart"
      else
        IO.println s!"{label} compiled replay: {accepted} accepted, {refused} refused by the circuit, {early} refused before the circuit"
      counts := counts.push (label, Lean.Json.mkObj [
        ("accepted", Lean.toJson accepted), ("refused", Lean.toJson refused), ("refusedBeforeCircuit", Lean.toJson early)])
  return Lean.Json.mkObj counts.toList

private def matchingTests (tests : List Test) (text : String) (exact : _root_.Bool) : List Test :=
  tests.filter fun test => if exact then test.authorName == text else test.authorName.contains text

private def availableTests (tests : List Test) : String :=
  s!"Available tests: {repr (tests.map Test.authorName)}"

def localnetTest (tests : List Test) (name : Option String) : Except String Test := do
  let some text := name
    | let some test := tests.getLast? | throw "expected a localnet test"
      return test
  let selected := matchingTests tests text Bool.true
  let [test] := selected
    | throw s!"{if selected.isEmpty then "unknown" else "ambiguous"} localnet test {repr text}. {availableTests tests}"
  return test

def run (tests : List Test) (artifacts runner : String)
    (evidence : Option String := none) (matchText : Option String := none)
    (assertions : Assertions.Labels := by exact noctiumAssertSites%) : IO Unit := do
  let total := tests.length
  let tests ← match matchText with
    | none => pure tests
    | some text => do
      if evidence.isSome then throw (IO.userError "saving evidence requires the full suite")
      if text.isEmpty then throw (IO.userError "--match requires nonempty text")
      let selected := matchingTests tests text Bool.false
      IO.println s!"Selected {selected.length} of {tests.length} tests"
      if selected.isEmpty then throw (IO.userError s!"no tests matched {repr text}. {availableTests tests}")
      pure selected
  let mut results := #[]
  let mut pairs : Array Lean.Json := #[]
  let mut paired : List String := []
  let mut unchecked := Bool.false
  let save := fun (paired : List String) (pairs rows calls : Array Lean.Json) (replay : String) (count : Nat)
      (checked : Lean.Json) => do
    if matchText.isSome then return ()
    let coverage ← replayCoverage artifacts calls paired
    if let some file := evidence then
      IO.FS.writeFile file (Lean.Json.mkObj [("tests", .arr rows), ("replay", .str replay),
        ("calls", Lean.toJson count), ("pairs", .arr pairs),
        ("refusedBeforeCircuit", Lean.toJson ((calls.filter fun row => (row.getObjVal? "preparationRefusal").isOk).size)),
        ("refusedDeployments", Lean.toJson ((calls.filter fun row => (row.getObjVal? "refusedDeployment").isOk).size)),
        ("compiled", coverage), ("changedValues", (checked.getObjVal? "changedValues").toOption.getD (.mkObj []))]).compress
  if tests.isEmpty then throw (IO.userError "empty test suite")
  let support ← IO.Process.output {
    cmd := runner, args := #["check-tests", artifacts]
  }
  if support.exitCode != 0 then
    let reason := support.stdout.trimAscii.toString
    throw (IO.userError (reason ++ "\nNo source tests ran. The replay check failed before the first test."))
  let session ← hashSession runner
  let mut failures := 0
  let mut calls := #[]
  let mut steps := #[]
  let mut counterexamples := #[]
  let mut removals := []
  for test in tests do
    let (source, state) ← test.runSource session
    let recorded := state.calls
    removals := state.removals ++ removals
    unchecked := unchecked || recorded.any Record.uncheckedWallet
    let mut outcome := source
    let mut report := ""
    let isPaired := recorded.any Record.isPair
    if isPaired then
      paired := paired ++ recorded.toList.flatMap Record.pairOperations
      match ← replayPairs runner artifacts test.name recorded session with
      | .error reason => outcome := .error reason
      | .ok (text, summary) =>
        report := text
        pairs := pairs.push summary
    let mut row := Lean.Json.mkObj [("kind", .str test.kind), ("name", .str test.name),
      ("result", .str (if outcome.isOk then "pass" else "fail"))]
    if let some sequence := test.sequenceResult then
      row := row.setObjVal! "sequence" (Lean.toJson sequence)
    match outcome with
    | .ok () =>
      unless isPaired do
        calls := calls ++ recorded
        steps := steps ++ replaySteps test.name recorded
      IO.println s!"PASS {test.kind} {test.name}"
      IO.print report
    | .error reason =>
      failures := failures + 1
      IO.println s!"FAIL {test.kind} {test.name}: {reason}"
      if let some record := test.failureReplay then
        match ← record.runNative #[] session with
        | .ok (_, shortened) =>
          try
            let trace := shortened.map (·.replayJson)
            replayCalls runner artifacts trace (replaySteps test.name shortened)
            counterexamples := counterexamples ++ trace
            row := row.setObjVal! "counterexampleReplay" (.str "pass")
          catch e =>
            IO.println e.toString
            row := row.setObjVal! "counterexampleReplay" (.str "fail")
        | .error message => IO.println s!"failed to record counterexample: {message}"
    for note in (recorded.toList.flatMap Record.skippedWrites).eraseDups do IO.println note
    results := results.push row
  let omitted := if matchText.isSome then s!", {total - tests.length} not selected" else ""
  IO.println s!"{tests.length - failures} passed, {failures} failed{omitted}"
  if failures != 0 then
    save paired pairs results counterexamples "not run" 0 (.mkObj [])
    throw (IO.userError "source tests failed")

  if matchText.isNone then Assertions.report assertions removals
  if unchecked then
    IO.println "Fixed answers supplied, wallet arguments not checked by the test."
  if calls.isEmpty && !pairs.isEmpty then
    save paired pairs results #[] "pass" 0 (.mkObj [])
    if matchText.isSome then IO.println s!"PARTIAL RUN: {tests.length} of {total} tests"
    return
  replayCalls runner artifacts (← changedCalls calls session) steps evidence.isSome fun status count checked =>
    save paired pairs results (if status == "pass" then calls.map (·.replayJson) else #[]) status count checked
  if matchText.isSome then IO.println s!"PARTIAL RUN: {tests.length} of {total} tests"


structure WalletSnapshot where
  id : Nat
  cells : EvalEnv
  deriving BEq

structure Snapshot (contract : Contract) where
  ledger : LedgerState
  deployment : Option EvalEnv := none
  wallet : WalletSnapshot := { id := 0, cells := [] }
  lastCall : Option (String × EvalEnv) := none

structure Action (contract : Contract) where
  request : Call
  guards : List (Nat × Nat × String)
  constraints : List RuleLocation
  reads : List (String × String)
  stages : List (String × String)
  schedule : Except String (List Helpers.WitnessStep) := .ok []
  expectedWallet : Option (List EvalEnv) := none
  whenSites : WhenSites := []

def expectWallet (args : List EvalEnv) (action : Action contract) : Action contract :=
  {action with expectedWallet := some args}

section
variable {contract : Contract}

private def validateInputs (role : String) (inputs : EvalEnv) : Except String Unit := do
  for ((name, value), i) in inputs.zipIdx do
    let site := s!"{role} input {i + 1} '{name}'"
    match value with
    | .uint limit n => if n > limit then throw s!"{site}: use a UInt from 0 through {limit}."
    | .native n => if n >= context.modulus then
        throw s!"{site}: use a Native from 0 through {context.modulus - 1}."
    | .bytes length bytes =>
      if bytes.length != length then throw s!"{site}: supply exactly {length} bytes."
      for (byte, j) in bytes.zipIdx do
        if byte > 255 then throw s!"{site}, byte {j + 1}: use an integer from 0 through 255."
    | .opaqueString text =>
      fitCell s!"{site}: OpaqueString" text
      if text.endsWith "\x00" then throw s!"{site}: Midnight refuses a text that ends with a zero \
byte. Remove the zero byte at the end."
    | _ => pure ()

private def deployment (contract : Contract) (args wallet : EvalEnv) (ctx : EvalContext) :
    Check (Except EvaluationFailure LedgerState) := do
  let _ ← liftM ((contract.validate .source).mapError fun _ => "invalid contract")
  liftM (validateInputs "constructor" args)
  liftM (validateInputs "wallet" wallet)
  let admission ← liftM (Hash.capture (Native.validatePoints ctx (args ++ wallet)))
  liftM admission
  let result ← liftM (Hash.capture (Metadata.deploy (contract.constructor.getD {}) ctx args contract.state encodeIssue))
  return result.mapError classify

def deployContract (contract : Contract) (args wallet : EvalEnv)
    (sites : List RuleLocation := []) : Check (Snapshot contract) := do
  let ctx := Hash.supply context (← get).hashes
  let result ← deployment contract args wallet ctx
  let state ← liftM (result.mapError fun reason =>
    if reason.code == .guardFailed then constructorFailure contract args sites ctx else reason.detail)
  let encoded ← liftM (argumentsJson args)
  let after ← liftM (stateJson state)
  let row := Lean.Json.mkObj [("deployed", .str contract.name), ("constructor", encoded), ("after", after)]
  let id := (← get).calls.size
  updateCalls (·.push { json := row, changes := fun _ _ => pure ([], []) })
  return { ledger := state, deployment := some args, wallet := { id, cells := wallet } }

def refuseDeployment (name : String) (contract : Contract) (args wallet : EvalEnv)
    (sites : List RuleLocation := []) : Check Unit := do
  let ctx := Hash.supply context (← get).hashes
  match ← deployment contract args wallet ctx with
  | .ok _ => throw "The deployment was accepted. Check the arguments and constructor assertions."
  | .error reason =>
    unless reason.code == .guardFailed || reason.code == .counterUnderflow do throw reason.detail
    if reason.code == .guardFailed then Assertions.checkDeployment contract ctx args sites
    let encoded ← liftM (argumentsJson args)
    let record := Lean.Json.mkObj [("refusedDeployment", .str name), ("constructor", encoded)]
    let record := if reason.code == .counterUnderflow then
      record.setObjVal! "reason" (.str "counterUnderflow") else record
    updateCalls (·.push { json := record, changes := fun _ _ => pure ([], []) })

private def Action.message (action : Action contract) (ctx : EvalContext) (before : LedgerState) (code : FailureCode) :
    Option String := do
  if code == .invalidPoint then return "no such point"
  let request := action.request
  if code == .guardFailed || code == .duplicateKey then
    let span := request.failureSpan ctx before
    let (_, _, message) ← action.guards.find? fun (l, c, _) => span.line == l && span.column == c
    return message
  if code == .constraint then return (← request.failedRule ctx action.constraints).message
  none

private inductive Expectation where
  | accept
  | reject (message : String)
  | either

structure Scope where
  address : List Nat
  caller : Option CallerAddress := none

structure Performed (contract : Contract) where
  before : Snapshot contract
  after : Snapshot contract
  refused : _root_.Bool
  request : Call
  ctx : EvalContext
  claims : Array PendingCallClaim

private def performIn (scope : Option Scope) (before : Snapshot contract) (action : Action contract)
    (expected : Expectation) (testSite : String := "") : Check (Performed contract) := do
  let some operation := contract.entrypoints.find? (·.name == action.request.entry.name)
    | throw s!"unknown call {action.request.entry.name}"
  let mut inputs := action.request.inputs
  liftM ((validateInputs "call" inputs).mapError fun reason => s!"{reason}\n  {action.request.publicAction}")
  for (slot, key) in action.reads do
    let some value := before.wallet.cells.lookup key | throw "missing private state"
    inputs := (slot, value) :: inputs
  let ctx := Hash.supply { context with
    blockTimeSeconds := (← get).seconds
    ownContractAddress := scope.map (·.address)
    caller := scope.bind (·.caller) } (← get).hashes
  let admission ← liftM (Hash.capture (Native.validatePoints ctx inputs))
  liftM admission
  let recorded ← liftM (Hash.capture (Wallet.trace ctx operation.circuit inputs action.schedule valuesJson))
  let trace ← liftM recorded
  if let some wanted := action.expectedWallet then
    unless wanted == trace.providers do throw "wallet argument mismatch"
  inputs := trace.inputs
  let action : Action contract := {action with request := ⟨operation, inputs⟩}
  let (after, refused, outputs, claims) ← action.request.checked ctx before.ledger contract.state
      action.constraints testSite fun result => do
    if let some rule := trace.failure then
      unless (result matches .error ⟨.expressionAssertion, _⟩) ||
          ((result matches .error ⟨.constraint, _⟩) && action.message ctx before.ledger .constraint == some rule) do
        throw (.evaluator "wallet assertion mismatch")
      match expected with
      | .accept => throw (.expectation s!"unexpected refusal: {rule}")
      | .reject wanted => unless wanted == rule do throw (.expectation s!"expected refusal: {wanted}, actual: {rule}")
      | .either => pure ()
      return some rule
    let message : Option String ← match result with
      | .ok _ => pure none
      | .error reason => do
        let found := action.message ctx before.ledger reason.code
        if reason.code == .constraint && found.isNone then
          throw (.expectation "The circuit refused, but the test tool cannot tell which rule. Break one rule at a time.")
        pure found
    match expected, result with
    | .reject wanted, .ok _ => throw (.expectation s!"expected refusal: {wanted}, actual: accepted\nhelp: Check the test inputs and confirm the entry asserts the expected rule.")
    | _, .ok _ => return none
    | .either, .error reason =>
      unless reason.code.isRefusal do throw (.evaluator reason.detail)
      return some ((message <|> reason.code.preparation).getD reason.detail)
    | _, .error reason =>
      let some actual := message <|>
          (if expected matches .reject _ then reason.code.preparation else none)
        | throw (.evaluator reason.detail)
      let .reject wanted := expected | throw (.expectation s!"unexpected refusal: {actual} (expected acceptance)\nhelp: Compare the test caller, inputs and starting state with the failing check.")
      unless wanted == actual do throw (.expectation s!"expected refusal: {wanted}, actual: {actual}")
      return some actual
  if refused then
    let observed := (← get).calls.back?.bind (·.refusalMessage)
    let wanted := match expected with
      | .reject text => some text
      | _ => if scope.isSome then observed else none
    Assertions.checkCall action.request ctx before.ledger action.constraints wanted fun changed =>
      ({ action with request := changed } : Action contract).message ctx before.ledger
  let skippedWrites := if refused then [] else
    action.request.skippedWrites ctx before.ledger outputs action.whenSites
  updateCalls fun rows => rows.modify (rows.size - 1) fun row =>
    { row with contractName := some contract.name, skippedWrites, json := trace.record action.expectedWallet row.json }
  if let some args := before.deployment then
    let encoded ← liftM (argumentsJson args)
    updateCalls fun rows => rows.modify (rows.size - 1) fun row =>
      { row with json := row.json.setObjVal! "constructor" encoded }
  let mut wallet := before.wallet.cells
  unless refused do
    for (key, slot) in action.stages do
      let some value := inputs.lookup slot | throw "missing staged value"
      wallet := updateAssoc key value wallet
  unless before.wallet.cells.isEmpty && wallet.isEmpty do
    let prior ← liftM (valuesJson before.wallet.cells)
    let next ← liftM (valuesJson wallet)
    updateCalls fun rows => rows.modify (rows.size - 1) fun row =>
      { row with
        walletId := some before.wallet.id,
        json := (row.json.setObjVal! "wallet" prior).setObjVal! "walletAfter" next }
  let lastCall := if refused then none else some (operation.name, outputs)
  let snapshot : Snapshot contract := { ledger := after, wallet := { before.wallet with cells := wallet }, lastCall }
  return { before, after := snapshot, refused, request := action.request, ctx, claims }

private def perform (before : Snapshot contract) (action : Action contract) (expected : Expectation)
    (testSite : String := "") : Check (Snapshot contract × _root_.Bool) := do
  let done ← performIn none before action expected testSite
  return (done.after, done.refused)

def performAt (scope : Scope) (before : Snapshot contract) (action : Action contract) :
    Check (Performed contract × Record) := do
  let done ← performIn (some scope) before action .either
  let calls := (← get).calls
  let some row := calls.back? | throw "missing pair call"
  modify fun state => { state with calls := calls.pop }
  return (done, row)

def call (before : Snapshot contract) (action : Action contract) (site : String := by exact noctiumTestSite%) :=
  Prod.fst <$> perform before action .accept site

def refuse (before : Snapshot contract) (message : String) (action : Action contract)
    (site : String := by exact noctiumTestSite%) :=
  Prod.fst <$> perform before action (.reject message) site

def scenario (name : String) (initial : Check (Snapshot contract)) (actions : List α)
    (step : Snapshot contract → α → Check (Snapshot contract))
    (describe : α → Action contract) : Test :=
  simpleTest "state machine" name do
    let start ← initial
    (stateMachine name start actions step (some fun a => (describe a).request)).check

structure SequenceConfig (contract : Contract) where
  seed : Nat
  runs : Nat
  depth : Nat
  replayRun : Nat := 1
  calls : List (StdGen → Action contract)
  invariants : List (String × (Snapshot contract → _root_.Bool))

private structure History where
  removals : List (SourceSpan × Removal) := []
  accepted : List String := []
  refused : Nat := 0
  failure : Option String := none

private def exercise (initial : Snapshot contract) (seconds : Option Nat) (config : SequenceConfig contract)
    (calls : List (Action contract)) : Except String History := do
  let mut state := initial
  let mut history : History := {}
  for action in calls do
    let ((after, refused), observations) ← (Hash.offline do
      let (outcome, recorded) ← (perform state action .either).recorded { calls := #[], seconds }
      return outcome.map (·, recorded.removals)).mapError fun reason =>
      s!"evaluation failed at {action.request.publicAction}: {reason}"
    state := after
    if refused then
      history := { history with refused := history.refused + 1, removals := observations ++ history.removals }
    else
      history := { history with accepted := action.request.entry.name :: history.accepted }
      for (label, holds) in config.invariants do
        unless holds state do return { history with failure := some label }
  return history

private def shrink (initial : Snapshot contract) (seconds : Option Nat) (config : SequenceConfig contract)
    (calls : List (Action contract)) (label : String) : List (Action contract) := Id.run do
  let mut best := calls
  for _ in [:calls.length] do
    let mut changed := Bool.false
    for i in [:best.length] do
      let candidate := best.eraseIdx i
      let .ok result := exercise initial seconds config candidate | continue
      if result.failure == some label then
        best := candidate.take (result.accepted.length + result.refused)
        changed := Bool.true
        break
    unless changed do break
  return best

private def recordSequence (initial : Snapshot contract) (seconds : Option Nat)
    (calls : List (Action contract)) : Check Unit := do
  modify fun state => { state with seconds }
  let mut state := initial
  let mut previous : Option Lean.Json := none
  for (action, i) in calls.zipIdx do
    state := (← perform state action .either).1
    let some row := (← get).calls.back?.map (·.json) | throw "missing sequence call"
    if let some prior := previous then
      let site := s!"Replay step {i + 1} ({action.request.entry.name})"
      unless (prior.getObjVal? "after").toOption == (row.getObjVal? "before").toOption do
        throw s!"{site}: ledger state changed between calls. Use the preceding snapshot."
      unless (prior.getObjVal? "walletAfter").toOption == (row.getObjVal? "wallet").toOption do
        throw s!"{site}: wallet changed between calls. Use the preceding wallet."
      if (row.getObjVal? "constructor").isOk then
        throw s!"{site}: second deployment. Deploy once before the sequence."
    previous := some row

private def campaign (deploy : Check (Snapshot contract)) (config : SequenceConfig contract) :
    Except String (String × Check Unit × Option String × SequenceResult) := do
  if config.runs == 0 then throw "Sequence runs is zero. Set runs to at least 1."
  if config.depth == 0 then throw "Sequence depth is zero. Set depth to at least 1."
  if config.replayRun == 0 then throw "Sequence replayRun starts at 1. Choose a positive run number."
  if config.replayRun > config.runs then throw "Sequence replayRun exceeds runs. Choose a run from 1 through runs."
  let (initial, { seconds, calls := setup, removals := initialRemovals, .. }) ← Hash.offline do
    let (outcome, state) ← deploy.recorded { calls := #[] }
    return outcome.map (·, state)
  if setup.any Record.isPair then throw "deploy a fresh contract for sequences, without a pair before it"
  let names := config.calls.map fun gen => (gen (mkStdGen config.seed)).request.entry.name
  let labels := config.invariants.map Prod.fst
  if names.isEmpty then throw "Sequence calls is empty. Add a call generator."
  if labels.isEmpty then throw "Sequence invariants is empty. Add an invariant."
  for (name, i) in names.zipIdx do
    if (names.take i).contains name then throw s!"Sequence call {i + 1} repeats an entry. Use one generator per entry."
  for (label, i) in labels.zipIdx do
    if label.isEmpty then throw s!"Sequence invariant {i + 1} needs a nonempty label."
    if (labels.take i).contains label then throw s!"Sequence invariant {i + 1} repeats a label. Choose a unique label."
  for name in names do
    unless contract.entrypoints.any (·.name == name) do throw s!"unknown call {name}"
  let generators := names.zip config.calls
  let mut rng := mkStdGen config.seed
  let mut accepted := 0
  let mut refused := 0
  let mut missing := names
  let mut selected := []
  let mut removals := initialRemovals
  for index in [:config.runs] do
    let mut batch := #[]
    for _ in [:config.depth] do
      let (i, next) := randNat rng 0 (generators.length - 1)
      let some (name, generate) := generators[i]? | throw "invalid generator index"
      let (args, rest) := stdSplit next
      rng := rest
      let action := generate args
      unless action.request.entry.name == name do throw "generator changed operation"
      batch := batch.push action
    let calls := batch.toList
    let result ← exercise initial seconds config calls
    removals := result.removals ++ removals
    accepted := accepted + result.accepted.length
    refused := refused + result.refused
    missing := missing.filter (!result.accepted.contains ·)
    let evidence : SequenceResult := {
      seed := config.seed, runs := config.runs, depth := config.depth
      attemptedRuns := index + 1, accepted, refused }
    if let some label := result.failure then
      let length := result.accepted.length + result.refused
      let short := shrink initial seconds config (calls.take length) label
      let actions := String.intercalate " -> " (short.map (·.request.publicAction))
      let lengths := if index == 0 then s!"1 sequence of length {length}"
        else s!"{index + 1} sequences (first {index} length {config.depth}, last {length})"
      let stats := s!"{lengths}, {accepted} accepted, {refused} refused"
      return (stats, (updateCalls (· ++ setup) *> recordSequence initial seconds short),
        some s!"invariant {label} failed, shortened to {short.length} calls: {actions}",
        { evidence with failure := some label, shortSequence := short.map (·.request.publicAction) })
    if index + 1 == config.replayRun then selected := calls
  let noun := if config.runs == 1 then "sequence" else "sequences"
  let stats := s!"{config.runs} {noun} of length {config.depth}, {accepted} accepted, {refused} refused"
  let evidence : SequenceResult := {
    seed := config.seed, runs := config.runs, depth := config.depth
    attemptedRuns := config.runs, accepted, refused }
  unless missing.isEmpty do
    let reason := s!"{stats}, never accepted: {String.intercalate ", " missing}"
    return ("", pure (), some reason, { evidence with failure := some reason })
  let replay : Check Unit := do
    modify fun state => { state with calls := state.calls ++ setup, removals := removals ++ state.removals }
    recordSequence initial seconds selected
  return (stats ++ s!", replay run {config.replayRun}", replay, none, evidence)

def sequences (name : String) (deploy : Check (Snapshot contract)) (config : SequenceConfig contract) :
    Test :=
  ⟨name, Thunk.mk fun _ =>
    let title := s!"{name} (seed {config.seed})"
    match campaign deploy config with
    | .error reason => { kind := "sequences", name := title, check := throw reason }
    | .ok (stats, replay, failure, evidence) =>
      { kind := "sequences", name := if stats.isEmpty then title else title ++ " source: " ++ stats
        check := match failure with
          | some reason => throw reason
          | none => replay
        failureReplay := if evidence.shortSequence.isEmpty then none else some replay
        sequenceResult := some evidence }⟩

end

open Lean Elab Command

private def scalarTerm : Ty → CommandElabM Term
  | .native => `(Noctium.Ty.native)
  | .bool => `(Noctium.Ty.bool)
  | .uint n => `(Noctium.Ty.uint $(quote n))
  | .bytes n => `(Noctium.Ty.bytes $(quote n))
  | .opaqueString => `(Noctium.Ty.opaqueString)
  | .jubjubPoint => `(Noctium.Ty.jubjubPoint)
  | .jubjubScalar => `(Noctium.Ty.jubjubScalar)
  | ty => throwError "unsupported test scalar: {repr ty}"

private def arguments (fields : List (String × Ty)) (labels : List (String × String) := []) :
    CommandElabM (Array (TSyntax `Lean.Parser.Term.bracketedBinder) × Term) := do
  let mut binders := #[]
  let mut values := #[]
  for (name, ty) in fields do
    let label := (labels.lookup name).getD name
    if label != name && fields.any (·.1 == label) then
      throwError "generated parameter {label}: input {label} and wallet answer {label} conflict"
    if (labels.filter (·.2 == label)).length > 1 then
      throwError "generated parameter {label}: multiple wallet slots {labels.filter (·.2 == label) |>.map Prod.fst}"
    let id := mkIdent (Name.mkSimple label)
    let type ← scalarTerm ty
    binders := binders.push (← `(bracketedBinder| ($id : Noctium.Ty.Denote $type)))
    values := values.push (← `(($(quote name), Noctium.Value.pack $type $id)))
  return (binders, ← `([$values,*]))

def lookupTree {contract : Contract} (s : Snapshot contract) (name : String) (keys : List Value) : Option LedgerValue := do
  let mut current ← s.ledger.trees.lookup name
  for key in keys do
    let .map entries := current | none
    current ← entries.lookup key
  return current

private def treeReaders (source : Ident) (field : String → Ident) (name : String)
    (schema : LedgerValueType) (keys : List (String × Ty) := []) : CommandElabM Unit := do
  let (params, args) ← arguments keys
  let lookup ← `(fun (s : Snapshot $source) => lookupTree s $(quote name) (List.map Prod.snd ($args : Noctium.EvalEnv)))
  match schema with
  | .map key child =>
    treeReaders source field name child (keys ++ [(s!"key{keys.length}", key)])
  | .scalar ty =>
    let t ← scalarTerm ty
    elabCommand (← `(def $(field name):ident (s : Snapshot $source) $params:bracketedBinder* :=
      match ($lookup s) with
      | some (.scalar value) => Noctium.Value.as $t value
      | _ => none))
  | .composite env type =>
    let .ok fields := LedgerValueType.ledgerRecordFields env type
      | throwError "unsupported record: {name}"
    for (component, ty) in fields, index in [:fields.length] do
      let t ← scalarTerm ty
      elabCommand (← `(def $(field (name ++ "_" ++ component)):ident (s : Snapshot $source) $params:bracketedBinder* :=
        match ($lookup s) with
        | some (.composite _ values) => values[$(quote index)]?.bind (Noctium.Value.as $t)
        | _ => none))
  | .set key =>
    let k ← scalarTerm key
    elabCommand (← `(def $(field name):ident (s : Snapshot $source) $params:bracketedBinder* (key : Noctium.Ty.Denote $k) :=
      match ($lookup s) with
      | some (.map entries) => (entries.lookup (Noctium.Value.pack $k key)).isSome
      | _ => Bool.false))
  | .counter =>
    elabCommand (← `(def $(field name):ident (s : Snapshot $source) $params:bracketedBinder* : Option Nat :=
      match ($lookup s) with
      | some (.scalar (.uint _ n)) => some n
      | _ => none))
  | .list env type =>
    let .ok fields := LedgerValueType.listElementFields env type
      | throwError "unsupported test list: {name}"
    for (component, ty) in fields, index in [:fields.length] do
      let t ← scalarTerm ty
      let reader := if type matches .scalar _ then name else name ++ "_" ++ component
      elabCommand (← `(def $(field reader):ident (s : Snapshot $source) $params:bracketedBinder* :
          Option (List (Noctium.Ty.Denote $t)) :=
        match ($lookup s) with
        | some (.list entries) => entries.mapM fun row => row[$(quote index)]?.bind (Noctium.Value.as $t)
        | _ => none))
  | _ => throwError "unsupported test state {name}: {repr schema}"

private def privateName (key : String) : String :=
  String.intercalate "_" ((key.splitOn "/").drop 1 |>.map fun part => (part.splitOn ".").getLast!)

elab "test_interface " source:ident : command => do
  let name ← liftCoreM <| resolveGlobalConstNoOverload source
  let contract ← unsafe Evaluation.evalComplete Contract ``Contract name
  let field := fun component => mkIdentFrom source (source.getId ++ Name.mkSimple component)
  let sites := ruleSites.getState (← getEnv)
  let rules := fun (decl : Name) => ((sites.find? (·.1 == decl)).map Prod.snd).getD []
  let assertions := assertionRegistry.getState (← getEnv)
  let messages := fun (decl : Name) (op : Option String) =>
    ((assertions.find? fun row => row.1 == decl && row.2.1 == op).map (·.2.2)).getD []
  let parameters ← (contract.constructor.toList.flatMap (·.parameters)).mapM fun p => do
    match p.type with
    | .scalar ty => pure (p.name, ty)
    | .opaqueString => pure (p.name, Ty.opaqueString)
    | _ => throwError "unsupported constructor argument: {p.name}"
  let (params, args) ← arguments parameters
  let declared := fun (circuit : Circuit) => return circuitDeclaration (← getEnv) name circuit.name
  let plans ← contract.entrypoints.mapM fun op => do Wallet.hosted op.circuit (← declared op.circuit)
  let cells := (plans.flatMap (·.cells)).eraseDups
  for (key, _) in cells do
    let label := privateName key
    if parameters.any (·.1 == label) then
      throwError "generated parameter {label}: constructor argument {label} and wallet cell {label} conflict"
  let (walletParams, wallet) ← arguments cells (cells.map fun (key, _) => (key, privateName key))
  let deployParams := params ++ walletParams
  elabCommand (← `(def $(field "deploy"):ident $deployParams:bracketedBinder* :=
    deployContract $source $args $wallet $(quote (rules name))))
  elabCommand (← `(def $(field "refuseDeploy"):ident $deployParams:bracketedBinder* :=
    refuseDeployment $(quote name.toString) $source $args $wallet $(quote (rules name))))
  Assertions.register (contract.name ++ ".constructor") (rules name)
  for (key, ty) in cells do
    let t ← scalarTerm ty
    elabCommand (← `(def $(field (privateName key)):ident (s : Snapshot $source) :=
      (s.wallet.cells.lookup $(quote key)).bind (Noctium.Value.as $t)))
  for «entry» in contract.entrypoints, plan in plans, index in [:contract.entrypoints.length] do
    for published in «entry».circuit.outputs ++ «entry».returns do
      let reader := mkIdentFrom source ((field «entry».name).getId ++ Name.mkSimple published.name)
      let ty ← scalarTerm published.ty
      elabCommand (← `(def $reader:ident (s : Snapshot $source) : Option (Noctium.Ty.Denote $ty) := do
        let (op, outputs) ← s.lastCall
        guard (op == $(quote «entry».name))
        (outputs.lookup $(quote published.name)).bind (Noctium.Value.as $ty)))
    let visible := «entry».circuit.inputs.filter fun i => (plan.reads.lookup i.name).isNone
    let (params, args) ← arguments (visible.map fun i => (i.name, i.ty)) plan.providers
    let operation := contract.name ++ "." ++ «entry».name
    let mut guards := #[]
    for row in messages name (some «entry».name) do
      let .ok span := row.getObjVal? "span" | throwError "missing assertion span"
      let .ok line := span.getObjValAs? Nat "line" | throwError "missing assertion line"
      let .ok column := span.getObjValAs? Nat "column" | throwError "missing assertion column"
      let .ok msg := row.getObjValAs? String "message" | throwError "missing assertion message"
      let .ok file := span.getObjValAs? String "file" | throwError "missing assertion file"
      Assertions.register operation [(0, msg, file, line, column)]
      guards := guards.push (← `(($(quote line), $(quote column), $(quote msg))))
    let declaration ← declared «entry».circuit
    let constraints := if plan.assertions.isEmpty then rules declaration.toName
      else plan.assertions
    Assertions.register operation constraints
    let schedule := plan.schedule?.getD (← `(Except.ok []))
    let sites := (whenRegistry.getState (← getEnv)).find? fun row =>
      row.1 == name && row.2.1 == «entry».name
    let whens := ((sites.map (·.2.2)).getD []).filter fun (i, _) =>
      («entry».effects[i]?.bind Effect.writeTarget).isSome
    elabCommand (← `(def $(field «entry».name):ident $params:bracketedBinder* : Action $source :=
      { request := { «entry» := ($source).entrypoints[$(quote index)]'(by decide), inputs := $args }
        guards := [$guards,*]
        constraints := $(quote constraints)
        reads := $(quote plan.reads)
        stages := $(quote plan.stages)
        schedule := $schedule
        whenSites := $(quote whens) }))
  for state in contract.state do
    let reader := if contract.entrypoints.any (·.name == state.name) then "state_" ++ state.name else state.name
    if reader != state.name && (contract.state.any (·.name == reader) ||
        contract.entrypoints.any (·.name == reader)) then
      throwError "generated state reader {reader} conflicts with an existing declaration for {state.name}"
    match state.kind with
    | .opaqueString =>
      elabCommand (← `(def $(field reader):ident (s : Snapshot $source) :=
        (s.ledger.cells.lookup $(quote state.name)).bind (Noctium.Value.as .opaqueString)))
    | .cell ty =>
      let type ← scalarTerm ty
      elabCommand (← `(def $(field reader):ident (s : Snapshot $source) :=
        (s.ledger.cells.lookup $(quote state.name)).bind (Noctium.Value.as $type)))
    | .map key value =>
      let k ← scalarTerm key
      let v ← scalarTerm value
      elabCommand (← `(def $(field reader):ident (s : Snapshot $source) (key : Noctium.Ty.Denote $k) :=
        ((s.ledger.maps.lookup $(quote state.name)).getD []).lookup (Noctium.Value.pack $k key)
          |>.bind (Noctium.Value.as $v)))
    | .tree schema => treeReaders source (fun suffix => field (reader ++ (suffix.drop state.name.length).toString)) state.name schema
    | _ => throwError "unsupported test state {state.name}: {repr state.kind}"

end Noctium.Testing
