import Noctium.EntryPointHash
import Noctium.Compile.Witness
import Noctium.Frontend

namespace Noctium.Testing

structure Call where
  «entry» : Entrypoint
  inputs : EvalEnv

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

private def Call.failureSpan (call : Call) (ctx : EvalContext) (before : LedgerState) :
    SourceSpan := Id.run do
  let «entry» := call.entry
  let .ok _ := Disclosure.entrypoint «entry» | return «entry».span
  let .ok outputs := «entry».circuit.run ctx call.inputs | return «entry».circuit.span
  if «entry».effects.length != «entry».effectSpans.length then return «entry».span
  if !«entry».effectGuards.isEmpty && «entry».effectGuards.length != «entry».effects.length then
    return «entry».span
  let mut env := outputs ++ call.inputs
  let mut state := before.resetCallEffects
  for effect in «entry».effects, span in «entry».effectSpans, i in [0:«entry».effects.length] do
    let guards := «entry».effectGuards[i]?.toList
    match runEffectsWithGuardsAndEnv ctx [effect] guards env state with
    | .error _ => return span
    | .ok (nextEnv, nextState) =>
      env := nextEnv
      state := nextState
  return «entry».span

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

abbrev Check := StateT TestState (Except String)

def Check.run (check : Check α) (calls : Array Record) : Except String (α × Array Record) := do
  let (result, state) ← StateT.run check { calls }
  return (result, state.calls)

def Check.run' (check : Check α) (calls : Array Record) : Except String α :=
  Prod.fst <$> check.run calls

def warp (seconds : Nat) : Check Unit := do
  unless seconds < 2 ^ 64 do throw "block time must fit UInt 64 seconds"
  if let some previous := (← get).seconds then
    if seconds < previous then
      throw s!"block time cannot go backwards from {previous} to {seconds} seconds"
  modify fun state => { state with seconds := some seconds }

private def updateCalls (f : Array Record → Array Record) : Check Unit :=
  modify fun state => { state with calls := f state.calls }

private def valueJson : Value → Except String Lean.Json
  | .native n | .uint _ n => pure (Lean.toJson (toString n))
  | .bool b => pure (Lean.toJson b)
  | .bytes _ bs => pure (Lean.Json.mkObj [("kind", .str "bytes"), ("values", Lean.toJson bs)])
  | _ => throw "unsupported native replay scalar"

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

private inductive FailureCode where
  | guardFailed | constraint | duplicateKey | emptyList | counterUnderflow | missingKey
  | missingTime | unsupported | unavailable (operation : String)
  | subtraction | castRange | missingInput (name : String)
  | missingMap | mapType | mapValue | evaluation
  deriving BEq

private structure EvaluationFailure where
  code : FailureCode
  detail : String

private inductive SourceOperation where
  | jubjub_pointValid
  | jubjubFromCoordinates
  | jubjubMulGenerator
  | jubjubMul
  | jubjubAdd
  | jubjubNeg
  | hashToCurve
  | foreign_pointAdd
  | curveMul
  | curveMulGenerator
  | foreign_pointToBytes
  | foreign_pointFromBytes
  | transientHash
  | opaqueBytesCompress
  | sha512
  | keccak256
  | jubjubToBytes32
  | jubjubFromBytes32
  | poseidon2
  deriving Lean.ToJson, Lean.FromJson

private def SourceOperation.label : SourceOperation → String
  | .jubjub_pointValid => "jubjub.pointValid"
  | .jubjubFromCoordinates => "jubjubFromCoordinates"
  | .jubjubMulGenerator => "jubjubMulGenerator"
  | .jubjubMul => "jubjubMul"
  | .jubjubAdd => "jubjubAdd"
  | .jubjubNeg => "jubjubNeg"
  | .hashToCurve => "hashToCurve"
  | .foreign_pointAdd => "foreign.pointAdd"
  | .curveMul => "curveMul"
  | .curveMulGenerator => "curveMulGenerator"
  | .foreign_pointToBytes => "foreign.pointToBytes"
  | .foreign_pointFromBytes => "foreign.pointFromBytes"
  | .transientHash => "transientHash"
  | .opaqueBytesCompress => "opaqueBytesCompress"
  | .sha512 => "sha512"
  | .keccak256 => "keccak256"
  | .jubjubToBytes32 => "jubjubToBytes32"
  | .jubjubFromBytes32 => "jubjubFromBytes32"
  | .poseidon2 => "poseidon2"

private def unavailable (op : SourceOperation) : Except String α :=
  .error ("noctium.unavailable:" ++ (Lean.toJson op).compress)

private def unavailableFunction (raw : String) : Option String := do
  let json ← raw.dropPrefix? "noctium.unavailable:"
  let value ← (Lean.Json.parse json.toString).toOption
  let op : SourceOperation ← (Lean.fromJson? value).toOption
  return op.label

private def encodeIssue (issue : EvaluationIssue) : String :=
  "noctium.issue:" ++ (Lean.toJson issue).compress

private def decodeIssue (raw : String) : Option EvaluationIssue := do
  let json ← raw.dropPrefix? "noctium.issue:"
  let value ← (Lean.Json.parse json.toString).toOption
  (Lean.fromJson? value).toOption

private def classify (raw : String) : EvaluationFailure := Id.run do
  if let some issue := decodeIssue raw then
    let code : FailureCode := match issue with
      | .unsupportedKey | .unsupportedField => .unsupported
      | .guardFailed => .guardFailed
      | .constraint => .constraint
      | .duplicateKey => .duplicateKey
      | .emptyList => .emptyList
      | .counterUnderflow => .counterUnderflow
      | .missingTime => .missingTime
      | .claim => .unavailable "claimContractCall"
      | .address => .unavailable "readSelf"
      | .missingInput name => .missingInput name
      | .missingKey _ => .missingKey
      | .missingMap _ => .missingMap
      | .mapType _ => .mapType
      | .mapValue _ => .mapValue
    return ⟨code, issue.message⟩
  let code : FailureCode := match raw with
    | "unsigned subtraction underflow" => .subtraction
    | "scalar conversion exceeds unsigned bound" => .castRange
    | _ => (unavailableFunction raw).map FailureCode.unavailable |>.getD .evaluation
  return ⟨code, raw⟩

private def FailureCode.preparation : FailureCode → Option String
  | .duplicateKey => some "duplicateKey"
  | .emptyList => some "emptyList"
  | .counterUnderflow => some "counterUnderflow"
  | .missingKey => some "missingKey"
  | _ => none

private def FailureCode.isRefusal (code : FailureCode) : _root_.Bool :=
  code == .guardFailed || code == .constraint || code.preparation.isSome

private def FailureCode.changed : FailureCode → Lean.Json
  | .unsupported | .missingTime | .unavailable _ => .null
  | _ => .bool Bool.true

private def otherValues : Value → List Value
  | .native n => [n + 1, n + Field.modulus - 1, 0].map fun m => .native (m % Field.modulus)
  | .bool b => [.bool !b]
  | .uint maximum n => ([n + 1, n - 1, 0, maximum].filter (· ≤ maximum)).map (.uint maximum)
  | .bytes size values =>
    let raise := fun i => values.modify i fun b => (b + 1) % 256
    [.bytes size (raise 0), .bytes size (raise (size - 1))]
  | _ => []

private def raised (amount : Nat) : Value → Value
  | .native n => .native ((n + amount) % Field.modulus)
  | .uint maximum n => .uint maximum (min (n + amount) maximum)
  | value => value

private def lowered : Value → Value
  | .native n => .native ((n + Field.modulus - 1) % Field.modulus)
  | .uint maximum n => .uint maximum (n - 1)
  | value => value

private def farStep (values : List Value) : Nat :=
  values.foldl (fun step value => match value with
    | .uint maximum _ => min step (maximum / 4)
    | _ => step) (2 ^ 64)

private def least : Value → Value
  | .native _ => .native 0
  | .uint maximum _ => .uint maximum 0
  | value => value

private def changedInputs (inputs : EvalEnv) : List (List String × EvalEnv) :=
  let replace := fun (names : List String) (change : Value → Value) =>
    inputs.map fun (name, value) => (name, if names.contains name then change value else value)
  let single := inputs.flatMap fun (name, value) =>
    (otherValues value).map fun other => ([name], replace [name] fun _ => other)
  let names := inputs.map Prod.fst
  let few := names.take 8
  let pairs := few.flatMap fun a => (few.filter (a < ·)).map fun b => [a, b]
  let several := (names :: pairs).flatMap fun group =>
    let far := farStep ((inputs.filter (group.contains ·.1)).map Prod.snd)
    [raised 1, lowered, raised far].map fun move => (group, replace group move)
  ((single ++ several).filter fun (_, changed) => changed != inputs).eraseDups

private def eachOther (change : α → List α) : List α → List (List α)
  | [] => []
  | first :: rest => (change first).map (· :: rest) ++ (eachOther change rest).map (first :: ·)

private def otherTrees : Nat → LedgerValue → List LedgerValue
  | _, .scalar value => (otherValues value).map .scalar
  | _, .composite type fields => (eachOther otherValues fields).map (.composite type)
  | _, .list (_ :: rest) => [.list rest]
  | depth + 1, .map entries =>
    let few := entries.take 2
    let rest := entries.drop 2
    let changed := eachOther (fun (key, child) => (otherTrees depth child).map (key, ·)) few
    (changed ++ few.map (fun row => few.filter (· != row))).map fun some => .map (some ++ rest)
  | _, _ => []

private def changedStates (state : LedgerState) : List (String × LedgerState) :=
  let one := fun {α : Type} (change : α → List α) (fields : List (String × α)) =>
    fields.flatMap fun (name, _) =>
      (eachOther (fun (other, value) =>
        if other == name then (change value).map (other, ·) else []) fields).map (name, ·)
  let maps := fun (entries : List (Value × Value)) =>
    eachOther (fun (key, value) => (otherValues value).map (key, ·)) (entries.take 2)
      |>.map (· ++ entries.drop 2) |>.append [entries.drop 1]
  ((one otherValues state.cells).map fun (name, cells) => (name, { state with cells })) ++
  ((one maps state.maps).map fun (name, maps) => (name, { state with maps })) ++
  ((one (otherTrees 3) state.trees).map fun (name, trees) => (name, { state with trees }))

private def Call.changes (call : Call) (ctx : EvalContext) (before : LedgerState) :
    List Lean.Json :=
  let given := (changedInputs call.inputs).map fun (names, inputs) =>
    (names, inputs, before, (none : Option String))
  let states := (changedStates before).filter (·.2 != before)
  let starts := ([], call.inputs) :: (call.inputs.map fun (changed, _) =>
    ([changed], call.inputs.map fun (name, value) =>
      (name, if name == changed then least value else value))).filter (·.2 != call.inputs)
  let stored := states.flatMap fun (field, state) =>
    starts.map fun (names, inputs) => (names, inputs, state, some field)
  (given ++ stored).filterMap fun (names, inputs, start, state) => (Except.toOption <| show Except String Lean.Json from do
    let result := (call.entry.run ctx inputs start encodeIssue).mapError classify
    let (outputs, after) := result.toOption.getD ([], start)
    let refused : Lean.Json := match result with
      | .ok _ => .bool Bool.false
      | .error reason => reason.code.changed
    return Lean.Json.mkObj [
      ("names", Lean.toJson names), ("state", Lean.toJson state), ("inputs", ← valuesJson inputs),
      ("before", ← stateJson start), ("after", ← stateJson after),
      ("outputs", ← valuesJson outputs), ("refused", refused)])

private inductive CallFailure where
  | evaluator (reason : String)
  | expectation (diagnostic : String)

private def Call.privateFailure (call : Call) (span : SourceSpan) (code : FailureCode) : String := Id.run do
  match code with
  | .guardFailed => return EvaluationIssue.guardFailed.message
  | .constraint => return EvaluationIssue.constraint.message
  | .missingInput name =>
    if call.entry.circuit.inputs.any (·.name == name) then return (EvaluationIssue.missingInput name).message
    return "Missing private input. Supply all declared arguments."
  | .subtraction =>
    return "Subtraction below zero. Assert b <= a and guard the write with 'when b <= a' for sub(a, b)."
  | _ => pure ()
  let some (_, effect) := (call.entry.effectSpans.zip call.entry.effects).find? (·.1 == span)
    | return if span == call.entry.circuit.span then
        "Private input or circuit evaluation failed. Check the declared argument types and circuit expressions."
      else "Private entry evaluation failed. Check the entry arguments and starting state."
  match code, effect with
  | .castRange, .writeMap name .. =>
    return s!"private call failed writing map '{name}'.\nhelp: Check the cast range. Assert the bound and guard the write with the same condition."
  | _, .readMap name .. =>
    let help := match code with
      | .missingKey => "Key absent. Check membership with 'member' and guard the read with 'when'."
      | .missingMap => "Map absent. Initialize the map before this call."
      | .mapType => "Stored value has the wrong type. Match the declared map value type."
      | .mapValue => "Invalid stored value. Check the declared range and test setup."
      | _ => "Check the read condition and key expression against the map declaration."
    return s!"private call failed reading map '{name}'.\nhelp: {help}"
  | _, _ => return "Private state operation failed. Check the expression types and starting state."

private def Call.checked (call : Call) (ctx : EvalContext) (before : LedgerState)
    (expect : Except EvaluationFailure (EvalEnv × LedgerState) → Except CallFailure (Option String)) :
    Check (LedgerState × _root_.Bool × EvalEnv) := do
  let ctx := { ctx with reportUnsupported := encodeIssue }
  let result := (call.entry.run ctx call.inputs before encodeIssue).mapError classify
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
    let record := match result with
      | .error reason => match reason.code.preparation with
        | some kind => record.setObjVal! "preparationRefusal" (.str kind)
        | none => record
      | .ok _ => record
    let record := match ctx.blockTimeSeconds with
      | none => record
      | some seconds => record.setObjVal! "blockTimeSeconds" (Lean.toJson seconds)
    updateCalls (·.push ⟨record, fun _ => call.changes ctx before, message⟩)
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
  let (after, refused, _) ← call.checked ctx before fun result => do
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

structure Test where
  kind : String
  name : String
  check : Check Unit
  failureReplay : Option (Check Unit) := none
  sequenceResult : Option SequenceResult := none

private def Test.checked (test : Test) : Check Unit := do
  let start := (← get).calls.size
  test.check
  unless (← get).calls.size > start do throw "no typed calls recorded"

def Test.result (test : Test) : Except String Unit := test.checked.run' #[]

def unit (name : String) (check : Check Unit) : Test :=
  ⟨"unit", name, check, none, none⟩

def property (name : String) (cases : List α) (check : α → Check Unit) : Test :=
  ⟨"property", name, do
    if cases.isEmpty then throw "no cases"
    for input in cases, index in [1:cases.length + 1] do
      modify fun state => { state with seconds := none }
      try check input
      catch reason => throw s!"case {index}: {reason}", none, none⟩

def stateMachine (name : String) (initial : σ) (actions : List α)
    (step : σ → α → Check σ) (actionCall : Option (α → Call) := none) : Test :=
  ⟨"state machine", name, do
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
        throw s!"step {index}: {reason}{trace}", none, none⟩

def sampleSize := 4

def withChanges (calls : Array Record) : Array Lean.Json := Id.run do
  let mut sampled : List (String × String) := []
  let mut result := #[]
  for call in calls do
    let field := fun name => ((call.json.getObjVal? name).toOption.getD .null).compress
    let operation := field "operation"
    let key := field "before" ++ field "inputs" ++ field "blockTimeSeconds"
    let known := sampled.filter (·.1 == operation)
    if field "refused" == "false" && known.length < sampleSize && !known.any (·.2 == key) then
      sampled := (operation, key) :: sampled
      result := result.push (call.json.setObjVal! "changes" (.arr (call.changes ()).toArray))
    else
      result := result.push call.json
  return result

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
  let count := (calls.filter fun row => (row.getObjVal? "operation").isOk).size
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
      let selected := calls.filter fun row => (row.getObjValAs? String "operation").toOption == some operation
      let refused := (selected.filter fun row => (row.getObjValAs? _root_.Bool "refused").toOption == some Bool.true).size
      let accepted := selected.size - refused
      let label := s!"{name}.{operation}"
      IO.println s!"{label} compiled replay: {accepted} accepted, {refused} refused"
      counts := counts.push (label, Lean.Json.mkObj [
        ("accepted", Lean.toJson accepted), ("refused", Lean.toJson refused)])
  return Lean.Json.mkObj counts.toList

private def matchingTests (tests : List Test) (text : String) (exact : _root_.Bool) : List Test :=
  tests.filter fun test => if exact then test.name == text else test.name.contains text

def localnetTest (tests : List Test) (name : Option String) : Except String Test := do
  let some text := name
    | let some test := tests.getLast? | throw "expected a localnet test"
      return test
  let selected := matchingTests tests text Bool.true
  let [test] := selected
    | throw s!"{if selected.isEmpty then "unknown" else "ambiguous"} localnet test {repr text}. Available tests: {repr (tests.map Test.name)}"
  return test

def run (tests : List Test) (artifacts runner : String)
    (evidence : Option String := none) (matchText : Option String := none) : IO Unit := do
  let tests ← match matchText with
    | none => pure tests
    | some text => do
      if evidence.isSome then throw (IO.userError "saving evidence requires the full suite")
      let selected := matchingTests tests text Bool.false
      IO.println s!"Selected {selected.length} of {tests.length} tests"
      if selected.isEmpty then throw (IO.userError s!"no tests matched {repr text}")
      pure selected
  let mut results := #[]
  let save := fun (rows calls : Array Lean.Json) (replay : String) (count : Nat) (checked : Lean.Json) => do
    if matchText.isSome then return ()
    let coverage ← replayCoverage artifacts calls
    if let some file := evidence then
      IO.FS.writeFile file (Lean.Json.mkObj [("tests", .arr rows), ("replay", .str replay),
        ("calls", Lean.toJson count),
        ("refusedDeployments", Lean.toJson ((calls.filter fun row => (row.getObjVal? "refusedDeployment").isOk).size)),
        ("compiled", coverage), ("changedValues", checked)]).compress
  if tests.isEmpty then throw (IO.userError "empty test suite")
  let support ← IO.Process.output {
    cmd := runner, args := #["check-replay", artifacts]
  }
  if support.exitCode != 0 then
    let reason := support.stdout.trimAscii.toString
    throw (IO.userError (reason ++ "\nNo source tests ran. The replay check failed before the first test."))
  let mut failures := 0
  let mut calls := #[]
  let mut ends := #[]
  let mut counterexamples := #[]
  for test in tests do
    let outcome := test.checked.run calls
    let mut row := Lean.Json.mkObj [("kind", .str test.kind), ("name", .str test.name),
      ("result", .str (if outcome.isOk then "pass" else "fail"))]
    if let some sequence := test.sequenceResult then
      row := row.setObjVal! "sequence" (Lean.toJson sequence)
    match outcome with
    | .ok (_, next) =>
      calls := next
      ends := ends.push (test.name, next.size)
      IO.println s!"PASS {test.kind} {test.name}"
    | .error reason =>
      failures := failures + 1
      IO.println s!"FAIL {test.kind} {test.name}: {reason}"
      if let some record := test.failureReplay then
        match record.run #[] with
        | .ok (_, shortened) =>
          try
            let trace := shortened.map (·.json)
            replayCalls runner artifacts trace #[(test.name, trace.size)]
            counterexamples := counterexamples ++ trace
            row := row.setObjVal! "counterexampleReplay" (.str "pass")
          catch e =>
            IO.println e.toString
            row := row.setObjVal! "counterexampleReplay" (.str "fail")
        | .error message => IO.println s!"failed to record counterexample: {message}"
    results := results.push row
  IO.println s!"{tests.length - failures} passed, {failures} failed"
  if failures != 0 then
    save results counterexamples "not run" 0 (.mkObj [])
    throw (IO.userError "source tests failed")

  replayCalls runner artifacts (withChanges calls) ends evidence.isSome fun status count checked =>
    save results (if status == "pass" then calls.map (·.json) else #[]) status count checked


def context : EvalContext := {
  modulus := Field.modulus
  persistentHash32 := fun bytes =>
    pure ((EntryPointHash.sha256Bytes ⟨(bytes.map UInt8.ofNat).toArray⟩).map UInt8.toNat)
  poseidon2 := fun _ _ _ => unavailable .poseidon2
  jubjub := {
    pointValid := fun _ => unavailable .jubjub_pointValid
    fromCoordinates := fun _ _ => unavailable .jubjubFromCoordinates
    mulGenerator := fun _ => unavailable .jubjubMulGenerator
    mul := fun _ _ => unavailable .jubjubMul
    add := fun _ _ => unavailable .jubjubAdd
    neg := fun _ => unavailable .jubjubNeg
    hashToCurve := fun _ => unavailable .hashToCurve
  }
  foreign := {
    pointAdd := fun _ _ _ => unavailable .foreign_pointAdd
    pointMul := fun _ _ _ => unavailable .curveMul
    mulGenerator := fun _ _ => unavailable .curveMulGenerator
    pointToBytes := fun _ _ => unavailable .foreign_pointToBytes
    pointFromBytes := fun _ _ => unavailable .foreign_pointFromBytes
  }
  transientHash := fun _ => unavailable .transientHash
  opaqueBytesCompress := fun _ => unavailable .opaqueBytesCompress
  sha512 := fun _ => unavailable .sha512
  keccak256 := fun _ => unavailable .keccak256
  jubjubToBytes32 := fun _ => unavailable .jubjubToBytes32
  jubjubFromBytes32 := fun _ => unavailable .jubjubFromBytes32
}

structure Snapshot (contract : Contract) where
  ledger : LedgerState
  deployment : Option EvalEnv := none
  wallet : EvalEnv := []
  lastCall : Option (String × EvalEnv) := none

structure Action (contract : Contract) where
  request : Call
  guards : List (Nat × Nat × String)
  constraints : List String
  reads : List (String × String)
  stages : List (String × String)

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

private def deployment (contract : Contract) (args wallet : EvalEnv) :
    Except EvaluationFailure (Snapshot contract) := do
  let _ ← (contract.validate .source).mapError fun _ => EvaluationFailure.mk .evaluation "invalid contract"
  (validateInputs "constructor" args).mapError classify
  (validateInputs "wallet" wallet).mapError classify
  let state ← ((contract.constructor.getD {}).run context args contract.state encodeIssue).mapError classify
  return ⟨state, some args, wallet, none⟩

def deployContract (contract : Contract) (args wallet : EvalEnv) :
    Check (Snapshot contract) :=
  liftM ((deployment contract args wallet).mapError (·.detail))

def refuseDeployment (name : String) (contract : Contract) (args wallet : EvalEnv) : Check Unit := do
  match deployment contract args wallet with
  | .ok _ => throw "expected deployment refusal, actual: accepted"
  | .error ⟨.guardFailed, _⟩ =>
    let encoded ← liftM (valuesJson args)
    let record := Lean.Json.mkObj [("refusedDeployment", .str name), ("constructor", encoded)]
    updateCalls (·.push ⟨record, fun _ => [], none⟩)
  | .error reason => throw reason.detail

private def Action.message (action : Action contract) (ctx : EvalContext) (before : LedgerState) (code : FailureCode) :
    Option String := do
  let request := action.request
  if code == .guardFailed || code == .duplicateKey then
    let span := request.failureSpan ctx before
    let (_, _, message) ← action.guards.find? fun (l, c, _) => span.line == l && span.column == c
    return message
  if code == .constraint then
    let conditions := request.entry.circuit.constraints
    guard (conditions.length == action.constraints.length)
    for condition in conditions, message in action.constraints do
      unless ← (condition.eval ctx request.inputs).toOption do return message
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
  let action : Action contract := {action with request := ⟨operation, inputs⟩}
  let ctx := { context with blockTimeSeconds := (← get).seconds }
  let (after, refused, outputs) ← action.request.checked ctx before.ledger fun result => do
    match expected, result with
    | .reject wanted, .ok _ => throw (.expectation s!"expected refusal: {wanted}, actual: accepted\nhelp: Check the test inputs and confirm the entry asserts the expected rule.")
    | _, .ok _ => return none
    | .either, .error reason =>
      unless reason.code.isRefusal do throw (.evaluator reason.detail)
      return some ((action.message ctx before.ledger reason.code).getD reason.detail)
    | _, .error reason =>
      let some actual := action.message ctx before.ledger reason.code <|>
          (if expected matches .reject _ then reason.code.preparation else none)
        | throw (.evaluator reason.detail)
      let .reject wanted := expected | throw (.expectation s!"unexpected refusal: {actual} (expected acceptance)\nhelp: Compare the test caller, inputs and starting state with the failing check.")
      unless wanted == actual do throw (.expectation s!"expected refusal: {wanted}, actual: {actual}")
      return some actual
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
  { kind := "state machine", name, check := do
      let start ← initial
      (stateMachine name start actions step (some fun a => (describe a).request)).check }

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
    let (after, refused) ← (StateT.run' (perform state action .either) { calls := #[], seconds }).mapError fun reason =>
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
    let some ⟨row, _, _⟩ := (← get).calls.back? | throw "missing sequence call"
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
  let (initial, { seconds, .. }) ← StateT.run deploy { calls := #[] }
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
      return (stats, recordSequence initial seconds short,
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
  return (stats ++ s!", replay run {config.replayRun}", recordSequence initial seconds selected, none, evidence)

def sequences (name : String) (deploy : Check (Snapshot contract)) (config : SequenceConfig contract) :
    Test :=
  let title := s!"{name} (seed {config.seed})"
  match campaign deploy config with
  | .error reason => { kind := "sequences", name := title, check := throw reason }
  | .ok (stats, replay, failure, evidence) =>
    { kind := "sequences", name := if stats.isEmpty then title else title ++ " source: " ++ stats
      check := match failure with
        | some reason => throw reason
        | none => replay
      failureReplay := if evidence.shortSequence.isEmpty then none else some replay
      sequenceResult := some evidence }

end

open Lean Elab Command

private def scalarTerm : Ty → CommandElabM Term
  | .native => `(Noctium.Ty.native)
  | .bool => `(Noctium.Ty.bool)
  | .uint n => `(Noctium.Ty.uint $(quote n))
  | .bytes n => `(Noctium.Ty.bytes $(quote n))
  | ty => throwError "unsupported test scalar: {repr ty}"

private def arguments (fields : List (String × Ty)) (labels : List (String × String) := []) :
    CommandElabM (Array (TSyntax `Lean.Parser.Term.bracketedBinder) × Term) := do
  let mut binders := #[]
  let mut values := #[]
  for (name, ty) in fields do
    let id := mkIdent (Name.mkSimple ((labels.lookup name).getD name))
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

private structure Hosted where
  cells : List (String × Ty) := []
  reads : List (String × String) := []
  stages : List (String × String) := []
  providers : List (String × String) := []
  assertions : List String := []

private def privateName (key : String) : String :=
  String.intercalate "_" ((key.splitOn "/").drop 1 |>.map fun part => (part.splitOn ".").getLast!)

private def hosted (circuit : Circuit) (declaration : String) : CommandElabM Hosted := do
  let some info := (witnessRegistry.getState (← getEnv)).find? (·.declaration.toString == declaration)
    | if circuit.privateOrigins.isEmpty then return {}
      else throwError "unsupported private state: {circuit.name}"
  let program ← unsafe Evaluation.evalComplete Helpers.Program ``Helpers.Program info.sourceName
  let .ok compiled := Witness.compile program info.exportName circuit.name info.outputName
    | throwError "unsupported witness: {circuit.name}"
  let some exported := program.exports.find? (·.name == info.exportName)
    | throwError "missing witness export"
  let some decl := program.declarations.find? (·.id == exported.target)
    | throwError "missing witness declaration"
  let mut plan : Hosted := {}
  let mut bindings := exported.inputs.map fun input => (input.name, input.name)
  for stmt in decl.body do
    match stmt with
    | .bind localName (.scalar ty) (.at _ (.witnessCall site provider _)) =>
      let some binding := compiled.calls.find? (·.site == site) | throwError "missing witness site {site}"
      let [slot] := binding.inputs | throwError "unsupported witness result: {provider}"
      let some signature := program.witnesses.find? (·.name == provider)
        | throwError "missing witness signature: {provider}"
      bindings := (localName, slot) :: bindings
      if let some key := signature.privateKey then
        plan := { plan with cells := (key, ty) :: plan.cells, reads := (slot, key) :: plan.reads }
      else
        let label := (provider.splitOn ".").getLast!
        plan := { plan with providers := (slot, label) :: plan.providers }
    | .stage _ key (.scalar ty) (.at _ (.ref source)) =>
      let some slot := bindings.lookup source | throwError "unsupported private stage source: {source}"
      plan := { plan with cells := (key, ty) :: plan.cells, stages := plan.stages ++ [(key, slot)] }
    | .assert _ (some msg) => plan := { plan with assertions := plan.assertions ++ [msg] }
    | .return .. => pure ()
    | _ => throwError "unsupported private state statement in {circuit.name}"
  unless compiled.calls.length == plan.reads.length + plan.providers.length do
    throwError "unsupported private calls: {circuit.name}"
  return plan

elab "test_interface " source:ident : command => do
  let name ← liftCoreM <| resolveGlobalConstNoOverload source
  let contract ← unsafe Evaluation.evalComplete Contract ``Contract name
  let field := fun component => mkIdentFrom source (source.getId ++ Name.mkSimple component)
  let assertions := assertionRegistry.getState (← getEnv)
  let messages := fun (decl : Name) (op : Option String) =>
    ((assertions.find? fun row => row.1 == decl && row.2.1 == op).map (·.2.2)).getD []
  let parameters ← (contract.constructor.toList.flatMap (·.parameters)).mapM fun p => do
    let .scalar ty := p.type | throwError "unsupported constructor argument: {p.name}"
    return (p.name, ty)
  let (params, args) ← arguments parameters
  let declared := fun (circuit : Circuit) => return circuitDeclaration (← getEnv) name circuit.name
  let plans ← contract.entrypoints.mapM fun op => do hosted op.circuit (← declared op.circuit)
  let cells := (plans.flatMap (·.cells)).eraseDups
  let (walletParams, wallet) ← arguments cells (cells.map fun (key, _) => (key, privateName key))
  let deployParams := params ++ walletParams
  elabCommand (← `(def $(field "deploy"):ident $deployParams:bracketedBinder* :=
    deployContract $source $args $wallet))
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
    let mut constraints : Array Term := plan.assertions.toArray.map quote
    for row in messages (← declared «entry».circuit).toName none do
      let .ok msg := row.getObjValAs? String "message" | throwError "missing assertion message"
      constraints := constraints.push (quote msg)
    elabCommand (← `(def $(field «entry».name):ident $params:bracketedBinder* : Action $source :=
      ⟨⟨($source).entrypoints[$(quote index)]'(by decide), $args⟩, [$guards,*], [$constraints,*], $(quote plan.reads), $(quote plan.stages)⟩))
  for state in contract.state do
    match state.kind with
    | .cell ty =>
      let type ← scalarTerm ty
      elabCommand (← `(def $(field state.name):ident (s : Snapshot $source) :=
        (s.ledger.cells.lookup $(quote state.name)).bind (Noctium.Value.as $type)))
    | .map key value =>
      let k ← scalarTerm key
      let v ← scalarTerm value
      elabCommand (← `(def $(field state.name):ident (s : Snapshot $source) (key : Noctium.Ty.Denote $k) :=
        ((s.ledger.maps.lookup $(quote state.name)).getD []).lookup (Noctium.Value.pack $k key)
          |>.bind (Noctium.Value.as $v)))
    | .tree schema => treeReaders source field state.name schema
    | _ => throwError "unsupported test state {state.name}: {repr state.kind}"

end Noctium.Testing
