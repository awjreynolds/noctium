import tests.RandomContracts.Calls

namespace RandomContracts
open Lean (Json toJson)
open Noctium (Entrypoint EvalEnv LedgerState LedgerValue Value)

private def meaningOf : Value → Meaning
  | .native held | .uint _ held => .number held
  | .bool held => .flag held
  | .bytes _ held => .bytes held
  | _ => .unknown

private def shown : Meaning → String
  | .unknown => "unknown"
  | .fails => "a refusal"
  | .number held => toString held
  | .bytes held => toString held

private def wrongResults (inputs : Environment) (expected : List (String × Known))
    (found : EvalEnv) :
    List String :=
  expected.filterMap fun (name, meaning) =>
    let wanted := meaning inputs
    let held := ((found.lookup name).map meaningOf).getD .unknown
    if wanted == .unknown || held == .unknown || wanted == held then none
    else some s!"text: {name} is {shown held}, the text means {shown wanted}"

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

private def wrongState (expected found : List (String × Held)) : List String :=
  expected.filterMap fun (name, held) =>
    if (found.lookup name).any held.same then none
    else some s!"text: {name} is not what the text means"

private def Promise.circuit (promise : Promise) (inputs : Environment) : Outcome :=
  let required := promise.required.map (· inputs)
  let all := required ++ (promise.steps ++ promise.outputs.map (·.2)).map (· inputs)
  if required.any (· matches .fails | .number 0) then .refused
  else if all.any (· matches .unknown | .fails) then .lost
  else .running

private def Promise.call (promise : Promise) (inputs : Environment) (attempt : Attempt) :
    Option (List String) :=
  let world := promise.act {names := promise.start inputs, state := stateOf attempt.start}
  let results := promise.returns.map fun (_, meaning) => meaning world.names
  let refused := world.outcome == .refused || results.contains .fails
  if world.outcome == .lost || (world.outcome == .running && results.contains .unknown) then none
  else some <| match attempt.refusal, refused with
    | some _, true => []
    | none, true => ["text: accepted, the text means a refusal"]
    | some reason, false => [s!"text: refused by {reason}, the text means no refusal"]
    | none, false => wrongResults world.names promise.returns attempt.outputs ++
      wrongState world.state (stateOf attempt.after)

def Promise.broken (promise : Promise) (operation : Entrypoint) (attempt : Attempt) :
    Option (List String) :=
  let inputs := attempt.inputs.map fun (name, value) => (name, meaningOf value)
  match operation.circuit.run Noctium.Testing.context attempt.inputs, promise.circuit inputs with
  | .ok outputs, .refused =>
    some ("text: accepted, the text means a refusal" :: wrongResults inputs promise.outputs outputs)
  | .ok outputs, .running =>
    (promise.call inputs attempt).map (wrongResults inputs promise.outputs outputs ++ ·)
  | .ok outputs, .lost =>
    let wrong := wrongResults inputs promise.outputs outputs
    if wrong.isEmpty then none else some wrong
  | .error reason, .running => some [s!"text: refused by {reason}, the text means no refusal"]
  | .error _, .refused => some []
  | .error _, .lost => none

end RandomContracts
