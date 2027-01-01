import tests.RandomContracts.Contract
import tests.RandomContracts.Values
import Noctium.Testing

namespace RandomContracts
open Lean (Json toJson)
open Noctium (Contract Entrypoint LedgerState EvalEnv)

structure Attempt where
  start : LedgerState
  inputs : EvalEnv
  after : LedgerState
  refusal : Option String
  record : Json
  changes : List Json
  outputs : EvalEnv
  deployed : Option EvalEnv := none

def Attempt.accepted (attempt : Attempt) : Bool := attempt.refusal.isNone

private def ledgerSite : Noctium.Effect → Option (String × String × String)
  | .counterAdjust name _ false _ => some ("counterOverflow", name, "Counter addition overflow")
  | .mapSize name _ (_ :: _) =>
    some ("missingSizeParent", name, s!"size path does not address a map or set '{name}'")
  | .removePath name (_ :: _ :: _) =>
    some ("missingRemoveParent", name, s!"nested map or set parent is missing or not a map '{name}'")
  | _ => none

private def asserts : Noctium.Effect → Bool
  | .require .. | .requireAbsent .. => true
  | _ => false

private def ledgerRefusal (call : Noctium.Testing.Call) (start : LedgerState)
    (reason : String) : Option Json := do
  let index ← (call.failureSite Noctium.Testing.context start).2
  let (kind, field, expected) ← ledgerSite (← call.entry.effects[index]?)
  guard (reason == expected)
  let prior := (call.entry.effects.take index).filterMap ledgerSite
  let number := (prior.filter (·.1 == kind)).length + 1
  let site := Json.mkObj [("field", .str field), ("number", toJson number)]
  let later := (call.entry.effects.drop (index + 1)).countP asserts
  return Json.mkObj [("kind", .str kind), ("site", site), ("laterAssertions", toJson later)]

private def events (start after : LedgerState) : Json :=
  toJson ((after.events.drop start.events.length).map fun (kind, payload) =>
    Json.mkObj [("tag", toJson kind.tag), ("payload", toJson payload)])

private def changedCall (operation : Entrypoint) (trial : Noctium.Testing.Trial) : Option Json := do
  let result := Noctium.Testing.Entrypoint.evaluate operation Noctium.Testing.context
    trial.inputs trial.start
  let record ← (trial.json result).toOption
  let .ok (_, after, _) := result | return record
  return record.setObjVal! "events" (events trial.start after)

private def privateRule (operation : Entrypoint) (inputs : EvalEnv)
    (steps : Option (List Noctium.Helpers.WitnessStep)) (record : Json) : Json :=
  let traced := steps.bind fun steps =>
    (Noctium.Testing.Wallet.trace Noctium.Testing.context operation.circuit inputs (.ok steps)
      Noctium.Testing.valuesJson).toOption
  traced.elim record (·.record none record)

private def laterRefusal (operation : Entrypoint) (inputs : EvalEnv) (start : LedgerState) :
    Option Json := do
  let context := Noctium.Testing.context
  let unasserted := {operation with
    circuit := {operation.circuit with constraints := []}
    effects := operation.effects.map fun (effect : Noctium.Effect) => match effect with
      | .require _ => Noctium.Effect.require (.bool true)
      | effect => effect}
  let .error reason := unasserted.run context inputs start Noctium.Testing.encodeIssue | none
  let call : Noctium.Testing.Call := ⟨unasserted, inputs⟩
  let failure := Noctium.Testing.classify reason
  let fields ← call.refusalFields context start failure.code
  return Json.mkObj (("reason", .str failure.detail) :: fields)

private def withCause (operation : Entrypoint) (inputs : EvalEnv) (start : LedgerState)
    (reason : String) (record : Json) : Json := Id.run do
  if (record.getObjVal? "preparationRefusal").isOk then return record
  let record := record.setObjVal! "sourceReason" (.str reason)
  let some later := laterRefusal operation inputs start | return record
  return record.setObjVal! "laterRefusal" later

def attempt (operation : Entrypoint) (inputs : EvalEnv) (start : LedgerState)
    (steps : Option (List Noctium.Helpers.WitnessStep) := none) : Except String Attempt := do
  let result := operation.run Noctium.Testing.context inputs start
  let call : Noctium.Testing.Call := ⟨operation, inputs⟩
  let ((after, _), records) ← (call.check Noctium.Testing.context start fun _ => pure ()).run #[]
  let some record := records[0]? | throw "no record"
  let refusal := match result with
    | .ok _ => none
    | .error reason => some reason
  let changes := (call.trials start).filterMap (changedCall operation)
  let record := match refusal with
    | none => record.json.setObjVal! "events" (events start after)
    | some reason => match ledgerRefusal call start reason with
      | some found => record.json.setObjVal! "ledgerRefusal" found
      | none => withCause operation inputs start reason record.json
  return {start, inputs, after, refusal, changes
          record := privateRule operation inputs steps record
          outputs := (result.toOption.map (·.1)).getD []}

private def recorded (attempt : Attempt) (name : String) : Json :=
  (attempt.record.getObjVal? name).toOption.getD .null

private def offeredFrom (honest other : Attempt) : Option Json := do
  let names := other.inputs.map Prod.fst
  let same := recorded honest "before" == recorded other "before"
  guard !(same && recorded honest "inputs" == recorded other "inputs")
  let refused : Json := match other.refusal with
    | none => .bool false
    | some reason => if reason.startsWith "unsupported" then .null else .bool true
  return Json.mkObj [("names", toJson names),
    ("state", if same then .null else .str "state"), ("inputs", recorded other "inputs"),
    ("before", recorded other "before"), ("after", recorded other "after"),
    ("outputs", recorded other "outputs"), ("events", recorded other "events"),
    ("refused", refused)]

private def sample (limit : Nat) (values : List α) : List α :=
  if values.length ≤ limit then values else
    let step := values.length / limit + 1
    (values.zipIdx.filter fun (_, index) => index % step == 0).map (·.1)

private def onlyArgument (change : Json) : Option String := do
  let sameStart := (← (change.getObjVal? "state").toOption) == .null
  let .arr #[.str name] ← (change.getObjVal? "names").toOption | none
  if sameStart then some name else none

private def triedChanges (changes : List Json) : List Json := Id.run do
  let mut seen : List String := []
  let mut first := []
  let mut rest := []
  for change in changes do
    match onlyArgument change with
    | some name =>
      if seen.contains name then rest := change :: rest
      else
        seen := name :: seen
        first := change :: first
    | none => rest := change :: rest
  return first.reverse ++ sample 24 rest.reverse

def Attempt.json (attempt : Attempt) (others : Option (List Attempt)) : Json := Id.run do
  let mut record := attempt.record
  if let some arguments := attempt.deployed then
    record := record.setObjVal! "constructor"
      (Json.mkObj (arguments.map fun (name, item) => (name, valueJson item)))
  let some others := others | return record
  let changes := triedChanges attempt.changes ++ others.filterMap (offeredFrom attempt)
  return record.setObjVal! "changes" (.arr changes.toArray)

private def deployment (hints : Hints) (contract : Contract) : Gen (Option
    (EvalEnv × LedgerState)) := do
  let some constructor := contract.constructor | return none
  let mut arguments := []
  for parameter in constructor.parameters do
    let .scalar type := parameter.type | return none
    arguments := arguments ++ [(parameter.name, ← value hints type)]
  match constructor.run Noctium.Testing.context arguments contract.state with
  | .ok state => return some (arguments, state)
  | .error _ => return none

def attempts (hints : Hints) (contract : Contract) (operation : Entrypoint) (count : Nat)
    (fixed : List FixedCell := [])
    (steps : Option (List Noctium.Helpers.WitnessStep) := none) :
    Gen (List Attempt × List String) := do
  let mut kept := []
  let mut failed := []
  let mut previous := none
  for _ in [0:count] do
    let deployed ← deployment hints contract
    for cell in fixed do
      let some (args, state) := deployed | failed := "missing sealed deployment" :: failed
      let expected := (cell.constant.map Noctium.Value.native).orElse fun _ =>
        args.lookup s!"init_{cell.name}"
      if expected.isNone || state.cells.lookup cell.name != expected then
        failed := s!"wrong constructor value for {cell.name}" :: failed
    let start ← match ← below 3, previous, deployed with
      | 0, some state, _ => pure state
      | 1, _, some (_, state) => pure state
      | _, _, _ => startingState hints contract.state
    let inputs ← operation.circuit.inputs.mapM fun input =>
      return (input.name, ← value hints input.ty)
    match attempt operation inputs start steps with
    | .error reason => failed := reason :: failed
    | .ok result =>
      if result.refusal.any (·.startsWith "unsupported") then
        failed := result.refusal.toList ++ failed
        continue
      let constructed := deployed.filter (·.2 == start) |>.map (·.1)
      kept := {result with deployed := constructed} :: kept
      if result.accepted then previous := some result.after
  return (kept.reverse, failed.eraseDups)

def chosen (attempts : List Attempt) (limit : Nat) : List Attempt × List Attempt :=
  ((attempts.filter (·.accepted)).take limit, (attempts.filter (!·.accepted)).take limit)

structure Judged where
  accepted : List Json := []
  refused : List Json := []

def Judged.join (left right : Judged) : Judged :=
  ⟨left.accepted ++ right.accepted, left.refused ++ right.refused⟩

def judged (accepted refused : List Attempt) : Judged :=
  let direct := refused.map fun attempt =>
    (attempt.json none).setObjVal! "anyConstraint" (.bool true)
  match accepted with
  | [] => {refused := direct}
  | first :: rest => ⟨first.json (some (rest ++ refused)) :: rest.map (·.json none), direct⟩

end RandomContracts
