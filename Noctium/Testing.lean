import Noctium.Testing.Failure
import Noctium.Testing.Changes
import Noctium.Testing.Metadata
import Noctium.EntryPointHash
import Noctium.Testing.Check
import Noctium.Testing.Wallet
import Noctium.Frontend

namespace Noctium.Testing

private def Call.publicAction (call : Call) : String := Id.run do
  let .ok origins := Disclosure.inputEnvironment call.entry.circuit | return call.entry.name ++ "()"
  let mut args := #[]
  for input in call.entry.circuit.inputs do
    let some [] := origins.lookup input.name | continue
    let some value := call.inputs.lookup input.name | continue
    match input.ty, value with
    | .uint bound, .uint actual n =>
      if bound == actual && n <= bound then args := args.push s!"{input.name}={n}"
    | .native, .native n => args := args.push s!"{input.name}={n}"
    | .bool, .bool b => args := args.push s!"{input.name}={b}"
    | _, _ => continue
  return call.entry.name ++ "(" ++ String.intercalate ", " args.toList ++ ")"

private def Call.failureSite (call : Call) (ctx : EvalContext) (before : LedgerState) :
    SourceSpan × Option Nat := Id.run do
  let «entry» := call.entry
  let .ok _ := Disclosure.entrypoint «entry» | return («entry».span, none)
  let .ok outputs := «entry».circuit.run ctx call.inputs | return («entry».circuit.span, none)
  if «entry».effects.length != «entry».effectSpans.length then return («entry».span, none)
  if !«entry».effectGuards.isEmpty && «entry».effectGuards.length != «entry».effects.length then
    return («entry».span, none)
  let mut env := outputs ++ call.inputs
  let mut state := before.resetCallEffects
  for effect in «entry».effects, span in «entry».effectSpans, i in [0:«entry».effects.length] do
    let guards := «entry».effectGuards[i]?.toList
    match runEffectsWithGuardsAndEnv ctx [effect] guards env state with
    | .error _ => return (span, some i)
    | .ok (nextEnv, nextState) =>
      env := nextEnv
      state := nextState
  return («entry».span, none)

private def Call.failureSpan (call : Call) (ctx : EvalContext) (before : LedgerState) : SourceSpan :=
  (call.failureSite ctx before).1

private def refusalField (kind : String) (effect : Effect) : Option String :=
  match kind, effect with
  | "duplicateKey", .requireAbsent name .. | "missingKey", .readMap name ..
  | "emptyList", .listHead name .. | "counterUnderflow", .counterAdjust name _ Bool.true _ => some name
  | _, _ => none

private def Call.refusalSite (call : Call) (ctx : EvalContext) (before : LedgerState)
    (kind : String) : Option Lean.Json := do
  let i ← (call.failureSite ctx before).2
  let field ← refusalField kind (← call.entry.effects[i]?)
  let number := ((call.entry.effects.take i).filterMap (refusalField kind)).length + 1
  return Lean.Json.mkObj [("field", .str field), ("number", Lean.toJson number)]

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

private def updateCalls (f : Array Record → Array Record) : Check Unit :=
  modify fun state => { state with calls := f state.calls }

private def valueJson : Value → Except String Lean.Json
  | .native n | .uint _ n => pure (Lean.toJson (toString n))
  | .bool b => pure (Lean.toJson b)
  | .bytes _ bs => pure (Lean.Json.mkObj [("kind", .str "bytes"), ("values", Lean.toJson bs)])
  | .opaqueString text => pure (.str text)
  | value => Native.pointJson value

private def valuesJson (values : EvalEnv) : Except String Lean.Json := do
  unless uniqueNames (values.map Prod.fst) do throw "duplicate replay field"
  return Lean.Json.mkObj (← values.mapM fun (name, value) => do pure (name, ← valueJson value))

mutual
private def treeJson : LedgerValue → Except String Lean.Json
  | .null => pure .null
  | .scalar value => valueJson value
  | .map entries => do
    return Lean.toJson (← entriesJson entries)
  | .composite _ fields => do return Lean.toJson (← fields.mapM valueJson)
  | .list items => do return Lean.toJson (← items.mapM (List.mapM valueJson))
  | _ => throw "unsupported native replay: MerkleTree"

termination_by value => sizeOf value

private def entriesJson : List (Value × LedgerValue) → Except String (List Lean.Json)
  | [] => pure []
  | (key, child) :: rest => do
    return Lean.Json.arr #[← valueJson key, ← treeJson child] :: (← entriesJson rest)
termination_by entries => sizeOf entries
decreasing_by all_goals simp_wf <;> omega
end

private def stateJson (state : LedgerState) : Except String Lean.Json := do
  unless state == state.resetCallEffects do throw "unsupported native replay: call effects"
  let maps := state.maps.map fun (name, entries) =>
    (name, LedgerValue.map (entries.map fun (k, v) => (k, .scalar v)))
  let roots := maps ++ state.trees
  unless uniqueNames (state.cells.map Prod.fst ++ roots.map Prod.fst) do throw "duplicate state field"
  let mut result ← valuesJson state.cells
  for (name, root) in roots do
    result := result.setObjVal! name (← treeJson root)
  return result


private def Call.duplicateStates (call : Call) (ctx : EvalContext) (before : LedgerState)
    (fields : List StateDecl) : List (Nat × Option (String × LedgerState)) := Id.run do
  unless call.entry.effects.any (fun effect => effect matches .requireAbsent ..) do return []
  let .ok outputs := call.entry.circuit.run ctx call.inputs | return []
  let mut env := outputs ++ call.inputs
  let mut current := before.resetCallEffects
  let mut trials := []
  for effect in call.entry.effects, i in [:call.entry.effects.length] do
    if let .requireAbsent name keyTy key := effect then
      if let some guard := call.entry.effectGuards[i]?.join then
        if let .ok Bool.false := guard.eval ctx env then
          trials := (i, none) :: trials
          continue
      let some field := fields.find? (·.name == name) | continue
      let .map _ valueTy := field.kind | continue
      let .ok value := defaultValue valueTy | continue
      let .ok raw := key.eval ctx env | continue
      let some entries := before.maps.lookup name | continue
      let k := Value.pack keyTy raw
      if (entries.lookup k).isNone then
        let maps := updateAssoc name ((k, value) :: entries) before.maps
        let start := { before with maps }
        if (call.failureSite ctx start).2 == some i then
          trials := (i, some (name, start)) :: trials
    let guards := call.entry.effectGuards[i]?.toList
    let .ok (nextEnv, nextState) := runEffectsWithGuardsAndEnv ctx [effect] guards env current | break
    env := nextEnv
    current := nextState
  return trials.reverse

private def Call.changes (call : Call) (ctx : EvalContext) (before : LedgerState) (fields : List StateDecl)
    (sample : Option (List LedgerState)) (session : Hash.Session) : IO (List Lean.Json) := do
  let isolated := call.duplicateStates ctx before (if sample.isSome then fields else [])
  let mut number := 0
  for (effect, i) in call.entry.effects.zipIdx do
    if let .requireAbsent field .. := effect then
      number := number + 1
      unless isolated.any (·.1 == i) do
        IO.println s!"{call.entry.name}: duplicate rule not judged for {field} (check {number}). Add a call where this check fails first."
  let some refusals := sample | return []
  let given := (changedInputs call.inputs).map fun (names, inputs) =>
    (names, inputs, before, (none : Option String))
  let states := (changedStates before).filter (·.2 != before)
  let starts := ([], call.inputs) :: (call.inputs.map fun (changed, _) =>
    ([changed], call.inputs.map fun (name, value) =>
      (name, if name == changed then least value else value))).filter (·.2 != call.inputs)
  let stored := states.flatMap fun (field, state) =>
    starts.map fun (names, inputs) => (names, inputs, state, some field)
  let probe := fun (field : String) (state : LedgerState) =>
    (([] : List String), call.inputs, state, some field)
  let duplicates := (isolated.filterMap Prod.snd).map fun (field, state) => probe field state
  let refusedStarts := refusals.map fun state => probe (changedFields before state) state
  let trials := duplicates ++ refusedStarts ++ given ++ stored
  trials.zipIdx.mapM fun (trial, i) => do
    let (names, inputs, start, state) := trial
    let result ← Hash.resolve session fun table =>
      Hash.capture do
        let trial := Hash.supply ctx table
        Native.validatePoints trial inputs
        call.entry.run trial inputs start encodeIssue
    let (outputs, after) := result.toOption.getD ([], start)
    let refused : Lean.Json := match result with
      | .ok _ => .bool Bool.false
      | .error reason => (classify reason).code.changed
    let row := Lean.Json.mkObj [
      ("names", Lean.toJson names), ("state", Lean.toJson state), ("inputs", ← IO.ofExcept (valuesJson inputs)),
      ("before", ← IO.ofExcept (stateJson start)), ("after", ← IO.ofExcept (stateJson after)),
      ("outputs", ← IO.ofExcept (valuesJson outputs)), ("refused", refused)]
    return if i < duplicates.length then row.setObjVal! "duplicate" (.bool Bool.true)
      else if i < duplicates.length + refusedStarts.length then row.setObjVal! "refusalStart" (.bool Bool.true)
      else row

private inductive CallFailure where
  | evaluator (reason : String)
  | expectation (diagnostic : String)

private def Call.checked (call : Call) (ctx : EvalContext) (before : LedgerState) (fields : List StateDecl)
    (expect : Except EvaluationFailure (EvalEnv × LedgerState) → Except CallFailure (Option String)) :
    Check (LedgerState × _root_.Bool × EvalEnv) := do
  let ctx := { ctx with reportUnsupported := encodeIssue }
  let raw ← liftM (Hash.capture (call.entry.run ctx call.inputs before encodeIssue))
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
    if let .error ⟨.invalidPoint, _⟩ := result then record := record.setObjVal! "invalidPoint" (.bool Bool.true)
    if let .error reason := result then
      if let some kind := reason.code.preparation then
        let some site := call.refusalSite ctx before kind | throw "missing source refusal location"
        record := (record.setObjVal! "preparationRefusal" (.str kind)).setObjVal! "refusalSite" site
    let timed := match ctx.blockTimeSeconds with
      | none => record
      | some seconds => record.setObjVal! "blockTimeSeconds" (Lean.toJson seconds)
    updateCalls (·.push ⟨timed, call.changes ctx before fields, message, none, if result.isOk then none else some before⟩)
    return (after, result.toOption.isNone, outputs)
  | .error failure =>
    let span := match result with
      | .error _ => call.failureSpan ctx before
      | .ok _ => call.entry.span
    if let .error reason := result then
      if let .unavailable name := reason.code then
        throw s!"source tests do not provide {name}\n  {call.publicAction} at {span.file}:{span.line}:{span.column}"
    let message := match failure, Disclosure.inputEnvironment call.entry.circuit with
      | .expectation diagnostic, .ok _ => diagnostic
      | .evaluator reason, .ok origins =>
        if origins.all (·.2.isEmpty) then reason
        else match result with
          | .error failure => call.privateFailure span failure.code
          | .ok _ => "private call expectation failed"
      | _, .error _ => "invalid disclosure metadata"
    throw s!"{message}\n  {call.publicAction} at {span.file}:{span.line}:{span.column}"

def Call.check (call : Call) (ctx : EvalContext) (before : LedgerState)
    (expect : Except String (EvalEnv × LedgerState) → Except String Unit) :
    Check (LedgerState × _root_.Bool) := do
  let seconds := (← get).seconds
  if let (some clock, some supplied) := (seconds, ctx.blockTimeSeconds) then
    unless clock == supplied do throw "warp and call context specify different block times"
  let ctx := { ctx with blockTimeSeconds := seconds.orElse fun _ => ctx.blockTimeSeconds }
  let (after, refused, _) ← call.checked ctx before [] fun result => do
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

private def Test.checked (test : Test) : Check Unit := do
  let start := (← get).calls.size
  test.check
  unless ((← get).calls.extract start).any (!·.isDeployment) do throw "no typed calls recorded"

def Test.result (test : Test) : Except String Unit := test.checked.run' #[]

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

private def replayFailure (message : String) (ends : Array (String × Nat)) : String := Id.run do
  let "call" :: number :: _ := message.splitOn " " | return message
  let some index := number.toNat? | return message
  let mut start := 0
  for (name, stop) in ends do
    if start < index && index ≤ stop then return s!"test {name}, step {index - start}: {message}"
    start := stop
  return message

private def replayCalls (runner artifacts : String) (calls : Array Lean.Json)
    (ends : Array (String × Nat))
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
  save (if replay.exitCode == 0 then "pass" else "fail") count checked
  if replay.exitCode != 0 then throw (IO.userError (replayFailure replay.stdout.trimAscii.toString ends))
  IO.print replay.stdout

private def replayCoverage (artifacts : String) (calls : Array Lean.Json) : IO Lean.Json := do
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
    (evidence : Option String := none) (matchText : Option String := none) : IO Unit := do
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
  let save := fun (rows calls : Array Lean.Json) (replay : String) (count : Nat) (checked : Lean.Json) => do
    if matchText.isSome then return ()
    let coverage ← replayCoverage artifacts calls
    if let some file := evidence then
      IO.FS.writeFile file (Lean.Json.mkObj [("tests", .arr rows), ("replay", .str replay),
        ("calls", Lean.toJson count),
        ("refusedBeforeCircuit", Lean.toJson ((calls.filter fun row => (row.getObjVal? "preparationRefusal").isOk).size)),
        ("refusedDeployments", Lean.toJson ((calls.filter fun row => (row.getObjVal? "refusedDeployment").isOk).size)),
        ("compiled", coverage), ("changedValues", checked)]).compress
  if tests.isEmpty then throw (IO.userError "empty test suite")
  let support ← IO.Process.output {
    cmd := runner, args := #["check-replay", artifacts]
  }
  if support.exitCode != 0 then
    let reason := support.stdout.trimAscii.toString
    throw (IO.userError (reason ++ "\nNo source tests ran. The replay check failed before the first test."))
  let session ← hashSession runner
  let mut failures := 0
  let mut calls := #[]
  let mut ends := #[]
  let mut counterexamples := #[]
  for test in tests do
    let outcome ← test.checked.runNative calls session
    let mut row := Lean.Json.mkObj [("kind", .str test.kind), ("name", .str test.name),
      ("result", .str (if outcome.isOk then "pass" else "fail"))]
    if let some sequence := test.sequenceResult then
      row := row.setObjVal! "sequence" (Lean.toJson sequence)
    match outcome with
    | .ok (_, next) =>
      calls := next
      ends := ends.push (test.name, (next.filter (!·.isDeployment)).size)
      IO.println s!"PASS {test.kind} {test.name}"
    | .error reason =>
      failures := failures + 1
      IO.println s!"FAIL {test.kind} {test.name}: {reason}"
      if let some record := test.failureReplay then
        match ← record.runNative #[] session with
        | .ok (_, shortened) =>
          try
            let trace := shortened.map (·.replayJson)
            replayCalls runner artifacts trace #[(test.name, trace.size)]
            counterexamples := counterexamples ++ trace
            row := row.setObjVal! "counterexampleReplay" (.str "pass")
          catch e =>
            IO.println e.toString
            row := row.setObjVal! "counterexampleReplay" (.str "fail")
        | .error message => IO.println s!"failed to record counterexample: {message}"
    results := results.push row
  let omitted := if matchText.isSome then s!", {total - tests.length} not selected" else ""
  IO.println s!"{tests.length - failures} passed, {failures} failed{omitted}"
  if failures != 0 then
    save results counterexamples "not run" 0 (.mkObj [])
    throw (IO.userError "source tests failed")

  if calls.any (fun row => (row.json.getObjVal? "uncheckedWallet").isOk) then
    IO.println "Fixed answers supplied, wallet arguments not checked by the test."
  replayCalls runner artifacts (← changedCalls calls session) ends evidence.isSome fun status count checked =>
    save results (if status == "pass" then calls.map (·.replayJson) else #[]) status count checked
  if matchText.isSome then IO.println s!"PARTIAL RUN: {tests.length} of {total} tests"


structure Snapshot (contract : Contract) where
  ledger : LedgerState
  deployment : Option EvalEnv := none
  wallet : EvalEnv := []
  lastCall : Option (String × EvalEnv) := none

structure Action (contract : Contract) where
  request : Call
  guards : List (Nat × Nat × String)
  constraints : List (Nat × String)
  reads : List (String × String)
  stages : List (String × String)
  schedule : Except String (List Helpers.WitnessStep) := .ok []
  expectedWallet : Option (List EvalEnv) := none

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
    (sites : List (Nat × String) := []) : Check (Snapshot contract) := do
  let ctx := Hash.supply context (← get).hashes
  let result ← deployment contract args wallet ctx
  let state ← liftM (result.mapError fun reason =>
    if reason.code == .guardFailed then constructorFailure contract args sites ctx else reason.detail)
  let encoded ← liftM (valuesJson args)
  let after ← liftM (stateJson state)
  let row := Lean.Json.mkObj [("deployed", .str contract.name), ("constructor", encoded), ("after", after)]
  updateCalls (·.push ⟨row, fun _ _ => pure [], none, none, none⟩)
  return ⟨state, some args, wallet, none⟩

def refuseDeployment (name : String) (contract : Contract) (args wallet : EvalEnv) : Check Unit := do
  let ctx := Hash.supply context (← get).hashes
  match ← deployment contract args wallet ctx with
  | .ok _ => throw "expected deployment refusal, actual: accepted"
  | .error reason =>
    unless reason.code == .guardFailed || reason.code == .counterUnderflow do throw reason.detail
    let encoded ← liftM (valuesJson args)
    let record := Lean.Json.mkObj [("refusedDeployment", .str name), ("constructor", encoded)]
    let record := if reason.code == .counterUnderflow then
      record.setObjVal! "reason" (.str "counterUnderflow") else record
    updateCalls (·.push ⟨record, fun _ _ => pure [], none, none, none⟩)

private def Action.message (action : Action contract) (ctx : EvalContext) (before : LedgerState) (code : FailureCode) :
    Option String := do
  if code == .invalidPoint then return "no such point"
  let request := action.request
  if code == .guardFailed || code == .duplicateKey then
    let span := request.failureSpan ctx before
    let (_, _, message) ← action.guards.find? fun (l, c, _) => span.line == l && span.column == c
    return message
  if code == .constraint then
    let conditions := request.entry.circuit.constraints
    for condition in conditions, i in [:conditions.length] do
      unless ← (condition.eval ctx request.inputs).toOption do
        let [(_, message)] := action.constraints.filter (·.1 == i) | return ← none
        return message
  none

private inductive Expectation where
  | accept
  | reject (message : String)
  | either

private def perform (before : Snapshot contract) (action : Action contract)
    (expected : Expectation) : Check (Snapshot contract × _root_.Bool) := do
  let some operation := contract.entrypoints.find? (·.name == action.request.entry.name)
    | throw s!"unknown call {action.request.entry.name}"
  let mut inputs := action.request.inputs
  liftM ((validateInputs "call" inputs).mapError fun reason => s!"{reason}\n  {action.request.publicAction}")
  for (slot, key) in action.reads do
    let some value := before.wallet.lookup key | throw "missing private state"
    inputs := (slot, value) :: inputs
  let ctx := Hash.supply { context with blockTimeSeconds := (← get).seconds } (← get).hashes
  let admission ← liftM (Hash.capture (Native.validatePoints ctx inputs))
  liftM admission
  let recorded ← liftM (Hash.capture (Wallet.trace ctx operation.circuit inputs action.schedule valuesJson))
  let trace ← liftM recorded
  if let some wanted := action.expectedWallet then
    unless wanted == trace.providers do throw "wallet argument mismatch"
  inputs := trace.inputs
  let action : Action contract := {action with request := ⟨operation, inputs⟩}
  let (after, refused, outputs) ← action.request.checked ctx before.ledger contract.state fun result => do
    if let some rule := trace.failure then
      unless (result matches .error ⟨.helperAssertion, _⟩) || (result matches .error ⟨.constraint, _⟩) do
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
          throw (.expectation "Circuit refused the call, but cannot tell which rule. Check the entry assertions.")
        pure found
    match expected, result with
    | .reject wanted, .ok _ => throw (.expectation s!"expected refusal: {wanted}, actual: accepted\nhelp: Check the test inputs and confirm the entry asserts the expected rule.")
    | _, .ok _ => return none
    | .either, .error reason =>
      unless reason.code.isRefusal do throw (.evaluator reason.detail)
      return some (message.getD reason.detail)
    | _, .error reason =>
      let some actual := message <|>
          (if expected matches .reject _ then reason.code.preparation else none)
        | throw (.evaluator reason.detail)
      let .reject wanted := expected | throw (.expectation s!"unexpected refusal: {actual} (expected acceptance)\nhelp: Compare the test caller, inputs and starting state with the failing check.")
      unless wanted == actual do throw (.expectation s!"expected refusal: {wanted}, actual: {actual}")
      return some actual
  updateCalls fun rows => rows.modify (rows.size - 1) fun row =>
    { row with contractName := some contract.name, json := trace.record action.expectedWallet row.json }
  if let some args := before.deployment then
    let encoded ← liftM (valuesJson args)
    updateCalls fun rows => rows.modify (rows.size - 1) fun row =>
      { row with json := row.json.setObjVal! "constructor" encoded }
  let mut wallet := before.wallet
  unless refused do
    for (key, slot) in action.stages do
      let some value := inputs.lookup slot | throw "missing staged value"
      wallet := updateAssoc key value wallet
  unless before.wallet.isEmpty && wallet.isEmpty do
    let prior ← liftM (valuesJson before.wallet)
    let next ← liftM (valuesJson wallet)
    updateCalls fun rows => rows.modify (rows.size - 1) fun row =>
      { row with json := (row.json.setObjVal! "wallet" prior).setObjVal! "walletAfter" next }
  let lastCall := if refused then none else some (operation.name, outputs)
  return (⟨after, none, wallet, lastCall⟩, refused)

def call (before : Snapshot contract) (action : Action contract) := Prod.fst <$> perform before action .accept

def refuse (before : Snapshot contract) (message : String) (action : Action contract) :=
  Prod.fst <$> perform before action (.reject message)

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
  accepted : List String := []
  refused : Nat := 0
  failure : Option String := none

private def exercise (initial : Snapshot contract) (seconds : Option Nat) (config : SequenceConfig contract)
    (calls : List (Action contract)) : Except String History := do
  let mut state := initial
  let mut history : History := {}
  for action in calls do
    let (after, refused) ← (Hash.offline (StateT.run' (perform state action .either) { calls := #[], seconds }).run).mapError fun reason =>
      s!"evaluation failed at {action.request.publicAction}: {reason}"
    state := after
    if refused then
      history := { history with refused := history.refused + 1 }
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
    let some ⟨row, _, _, _, _⟩ := (← get).calls.back? | throw "missing sequence call"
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
  let (initial, { seconds, calls := setup, .. }) ← Hash.offline (StateT.run deploy { calls := #[] }).run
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
  return (stats ++ s!", replay run {config.replayRun}", (updateCalls (· ++ setup) *> recordSequence initial seconds selected), none, evidence)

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
    refuseDeployment $(quote name.toString) $source $args $wallet))
  for (key, ty) in cells do
    let t ← scalarTerm ty
    elabCommand (← `(def $(field (privateName key)):ident (s : Snapshot $source) :=
      (s.wallet.lookup $(quote key)).bind (Noctium.Value.as $t)))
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
    let mut guards := #[]
    for row in messages name (some «entry».name) do
      let .ok span := row.getObjVal? "span" | throwError "missing assertion span"
      let .ok line := span.getObjValAs? Nat "line" | throwError "missing assertion line"
      let .ok column := span.getObjValAs? Nat "column" | throwError "missing assertion column"
      let .ok msg := row.getObjValAs? String "message" | throwError "missing assertion message"
      guards := guards.push (← `(($(quote line), $(quote column), $(quote msg))))
    let declaration ← declared «entry».circuit
    let constraints := if plan.assertions.isEmpty then rules declaration.toName
      else plan.assertions.zipIdx.map Prod.swap
    let schedule := plan.schedule?.getD (← `(Except.ok []))
    elabCommand (← `(def $(field «entry».name):ident $params:bracketedBinder* : Action $source :=
      ⟨⟨($source).entrypoints[$(quote index)]'(by decide), $args⟩, [$guards,*], $(quote constraints), $(quote plan.reads), $(quote plan.stages), $schedule, none⟩))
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
