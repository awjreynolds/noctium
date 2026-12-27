import proofs.SDKConstructorInspectImpact
import proofs.SDKConstructorInspectVerification

open Lean Noctium Noctium.Verification Noctium.SDKConstructorInspectVerification

run_cmd do
  let env ← getEnv
  for root in [``source_layout, ``initialized_iff, ``inspect_result, ``accepted, ``no_repeat,
      ``functional, ``privacy] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing ConstructorPreflight.inspect theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def context : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

-- Spent states remain in the invariant, outside the initialized subfamily.
example (amount : Fin 65536) :
    invariant (ledger amount Bool.true) ∧ ¬ initial (ledger amount Bool.true) := by
  refine ⟨⟨amount, Bool.true, rfl⟩, ?_⟩
  rintro ⟨seed, same⟩
  have cells := congrArg LedgerState.cells same
  simp [ledger] at cells

private def checkSource : Except String Unit := do
  let inspect := subject.entry.run context
  for amount in ([0, 19, 65535] : List (Fin 65536)) do
    let before := ledger amount Bool.false
    let (out, after) ← inspect (inputs Bool.true) before
    unless out == [("amountResult", .uint 65535 amount.val)] &&
        after.cells == [("spent", .bool Bool.true), ("initialAmount", .uint 65535 amount.val)] do
      throw "wrong inspection return or write"
    let .error "state transition guard failed" := inspect (inputs Bool.true) after |
      throw "repeat inspection did not fail at the spent guard"
    for state in [before, after] do
      let .error "circuit constraint failed" := inspect (inputs Bool.false) state |
        throw "false allowCall did not fail before the spent check"
  let env := inputs Bool.true
  let start := ledger 19 Bool.false
  for (invalid, reason) in [([], "missing input 'allowCall'"), (env ++ env, "duplicate input value"),
      ([("allowCall", .uint 1 1)], "input type mismatch for 'allowCall'")] do
    match inspect invalid start with
    | .ok _ => throw "accepted invalid inspection input"
    | .error message => unless message == reason do throw message
  for (cells, reason) in [
      ([("spent", .bool Bool.false)], "missing state cell 'initialAmount'"),
      ([("initialAmount", .uint 65535 19)], "missing state cell 'spent'"),
      ([("spent", .bool Bool.false), ("initialAmount", .uint 65535 65536)], "noncanonical state cell 'initialAmount'"),
      ([("spent", .uint 1 0), ("initialAmount", .uint 65535 19)], "state cell type mismatch 'spent'"),
      ([("spent", .bool Bool.false), ("initialAmount", .native 19)], "state cell type mismatch 'initialAmount'")] do
    match inspect env {cells} with
    | .ok _ => throw "accepted missing, mistyped or out-of-range state"
    | .error message => unless message == reason do throw message

/-- Check the generated source interface, including constructor metadata.
The decoded native operation and deployment have separate obligations. -/
private def layout (plan : Json) : Except String Unit := do
  let fields := json% {
    "contractName":"ConstructorPreflight","entrypoint":"inspect",
    "nativeCircuitFile":"ConstructorPreflight.inspect.zkir",
    "target":"midnight-ledger-10-zkir-4.0.0-rc.2",
    "state":[{"name":"initialAmount","kind":{"cell":"UIntRange<65536>"},"sealed":true},
      {"name":"spent","kind":{"cell":"Bool"}}],
    "constructor":{"parameters":[{"name":"seedValue","type":"UIntRange<65536>"}],
      "initializers":[{"state":"initialAmount","type":"UIntRange<65536>","value":{
        "kind":"scalarExpression","expression":{"name":"seedValue","tag":"reference"}}},
        {"state":"spent","type":"Bool","value":{
        "kind":"scalarExpression","expression":{"tag":"bool","value":false}}}]},
    "circuit":{"sharedBindings":[],"name":"constructorPreflightInputs","inputs":[
      {"name":"allowCall","type":"Bool","visibility":"public"}],"outputs":[],
      "constraints":[{"tag":"eq","left":{"name":"allowCall","tag":"reference"},
        "right":{"tag":"bool","value":true}}]},
    "reads":[{"name":"allowCall","type":"Bool"},{"name":"observedAmount","type":"UIntRange<65536>"},
      {"name":"wasSpent","type":"Bool"}],
    "guards":[{"tag":"eq","left":{"name":"wasSpent","tag":"reference"},
      "right":{"tag":"bool","value":false}}],
    "returns":[{"name":"amountResult","visibility":"public","type":"UIntRange<65536>",
      "expression":{"name":"observedAmount","tag":"reference"}}]}
  for (name, value) in (← fields.getObj?) do
    unless (← plan.getObjVal? name) == value do throw s!"unexpected inspect interface field {name}"
  if (plan.getObjVal? "callInputs").isOk then throw "unexpected inspect arguments"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected ConstructorPreflight artifact directory")
  let path := System.FilePath.mk dir / "ConstructorPreflight.inspect.impact.json"
  let plan ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  unless Noctium.SDKConstructorInspectImpact.matchesPlan plan do
    throw (IO.userError "unexpected ConstructorInspect plan")
  IO.ofExcept checkSource
  IO.ofExcept (layout plan)
  let cells ← IO.ofExcept (plan.getObjValAs? (Array Json) "state")
  let ctor ← IO.ofExcept (plan.getObjVal? "constructor")
  let init ← IO.ofExcept (ctor.getObjValAs? (Array Json) "initializers")
  let spent := init[1]!.setObjVal! "value"
    (json% {"kind":"scalarExpression","expression":{"tag":"bool","value":true}})
  let wrong := [
    plan.setObjVal! "entrypoint" (json% "constructor"),
    plan.setObjVal! "state" (.arr (cells.swapIfInBounds 0 1)),
    plan.setObjVal! "state" (.arr (cells.set! 0 (cells[0]!.setObjVal! "sealed" (json% false)))),
    plan.setObjVal! "constructor" (ctor.setObjVal! "initializers" (.arr (init.set! 1 spent))),
    plan.setObjVal! "callInputs" (json% ["allowCall"]),
    plan.setObjVal! "guards" (json% []), plan.setObjVal! "returns" (json% [])]
  let reasons := ["unexpected inspect interface field entrypoint", "unexpected inspect interface field state",
    "unexpected inspect interface field state", "unexpected inspect interface field constructor",
    "unexpected inspect arguments", "unexpected inspect interface field guards", "unexpected inspect interface field returns"]
  unless wrong.length == reasons.length do throw (IO.userError "missing inspect refusal")
  for changed in wrong, reason in reasons do
    match layout changed with
    | .ok _ => throw (IO.userError "accepted a changed inspect interface")
    | .error message => unless message == reason do throw (IO.userError message)
  IO.println s!"ConstructorPreflight.inspect checked 7 source theorems, seeds 0, 19 and 65535 and {wrong.length} interface mutations."
