import tests.RandomContracts.Calls

namespace RandomContracts
open Lean (Json toJson)
open Noctium (Entrypoint EvalEnv LedgerState LedgerValue Value)

private def meaningOf : Value → Meaning
  | .native held | .uint _ held => .number held
  | .bool held => .flag held
  | .bytes _ held => .bytes held
  | _ => .unknown

private partial def heldOf : LedgerValue → Held
  | .scalar value => .leaves [meaningOf value]
  | .null => .leaves []
  | .composite _ fields => .leaves (fields.map meaningOf)
  | .list rows => .rows (rows.map (·.map meaningOf))
  | .map entries => .entries (entries.map fun (key, item) => (meaningOf key, heldOf item))
  | _ => .leaves [.unknown]

private def stateOf (state : LedgerState) : List (String × Held) :=
  state.cells.map (fun (name, value) => (name, .leaves [meaningOf value])) ++
  state.maps.map (fun (name, entries) =>
    (name, .entries (entries.map fun (key, value) => (meaningOf key,
        .leaves [meaningOf value])))) ++
  state.trees.map fun (name, value) => (name, heldOf value)

private def Promise.circuit (promise : Promise) (inputs : Environment) : Outcome :=
  let required := promise.required.map (· inputs)
  let all := required ++ (promise.steps ++ promise.outputs.map (·.2)).map (· inputs)
  if required.contains (.number 0) || all.contains .fails then .refused
  else if all.contains .unknown then .lost
  else .running

structure Expected where
  refused : Bool
  outputs : Json := .mkObj []
  state : Json := .mkObj []
  deriving Lean.ToJson, Lean.FromJson

private def object (values : List (String × α)) (json : α → Json) : Json :=
  Json.mkObj (values.map fun (name, value) => (name, json value))

def Promise.expected (promise : Promise) (inputs : EvalEnv) (start : LedgerState) :
    Option Expected :=
  let inputs := inputs.map fun (name, value) => (name, meaningOf value)
  match promise.circuit inputs with
  | .refused => some {refused := true}
  | .lost => none
  | .running =>
    let world := promise.act {names := promise.start inputs, state := stateOf start}
    let returns := promise.returns.map fun (name, meaning) => (name, meaning world.names)
    let failed := (returns.map (·.2)).contains .fails
    match world.outcome, failed with
    | .lost, _ => none
    | .refused, _ | .running, true => some {refused := true}
    | .running, false =>
      let outputs := promise.outputs.map fun (name, meaning) => (name, meaning inputs)
      some {refused := false, outputs := object (outputs ++ returns) Meaning.json
            state := object world.state Held.json}

private def names (values : Json) : List String :=
  match values.getObj? with
  | .ok fields => fields.toList.map (·.1)
  | .error _ => []

private def differences (label : String) (wanted found : Json) : List String :=
  let missing := (names wanted).filter (!(names found).contains ·)
  let extra := (names found).filter (!(names wanted).contains ·)
  missing.map (s!"text: {label} {·} is missing") ++ extra.map (s!"text: {label} {·} is extra") ++
    (names wanted).filterMap fun name => do
      let expected ← (wanted.getObjVal? name).toOption
      let held ← (found.getObjVal? name).toOption
      guard (expected != .null && held != .null && expected != held)
      s!"text: {label} {name} is {held.compress.take 80}, the text means {expected.compress.take 80}"

def Expected.against (expected : Expected) (attempt : Attempt) : List String :=
  match attempt.refusal, expected.refused with
  | some _, true => []
  | none, true => ["text: accepted, the text means a refusal"]
  | some reason, false => [s!"text: refused by {reason}, the text means no refusal"]
  | none, false =>
    differences "output" expected.outputs (object attempt.outputs (meaningOf · |>.json)) ++
      differences "state" expected.state (object (stateOf attempt.after) Held.json)

def Promise.outputNames (promise : Promise) (attempt : Attempt) : List String :=
  if !attempt.accepted then [] else
    let unknown := (promise.outputs ++ promise.returns).map fun (name, _) => (name, Json.null)
    differences "output" (Json.mkObj unknown) (object attempt.outputs (meaningOf · |>.json))

def Promise.broken (promise : Promise) (attempt : Attempt) : Option (List String) :=
  match promise.expected attempt.inputs attempt.start with
  | some expected => some (expected.against attempt)
  | none =>
    let wrong := promise.outputNames attempt
    if wrong.isEmpty then none else some wrong

def Attempt.case (attempt : Attempt) (operation : String) (expected : Option Expected) : Json :=
  let call := attempt.json none
  let kept := ["inputs", "before", "constructor"].filterMap fun name =>
    ((call.getObjVal? name).toOption).map (name, ·)
  Json.mkObj ([("operation", .str operation)] ++ kept ++
    (expected.map fun expected => ("expected", toJson expected)).toList)

private def readDeployed (contract : Noctium.Contract) (source : Json) : Except String EvalEnv := do
  let some constructor := contract.constructor | throw "the contract has no constructor"
  constructor.parameters.mapM fun parameter => do
    let .scalar type := parameter.type | throw "unsupported constructor argument"
    return (parameter.name, ← readValue type (← source.getObjVal? parameter.name))

def reloaded (contract : Noctium.Contract) (operation : Entrypoint) (source : Json)
    (steps : Option (List Noctium.Helpers.WitnessStep) := none) :
    Except String (Attempt × List String) := do
  let inputs ← readInputs operation.circuit.inputs (← source.getObjVal? "inputs")
  let tried ← attempt operation inputs (← readState contract.state (← source.getObjVal? "before"))
    steps
  let deployed ← match source.getObjVal? "constructor" with
    | .ok arguments => some <$> readDeployed contract arguments
    | .error _ => pure none
  let complaints ← match source.getObjVal? "expected" with
    | .ok expected => return ({tried with deployed}, (← Lean.fromJson? (α := Expected) expected).against tried)
    | .error _ => pure []
  return ({tried with deployed}, complaints)

end RandomContracts
