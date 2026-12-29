import tests.CompositionInventory

open Noctium (Effect Entrypoint LedgerState LedgerValue LedgerValueType EvalContext EvalEnv
  StateKind Value Ty runEffectsWithGuardsAndEnv runEffectWithEnv defaultValue)
open Noctium.Backend
open CompositionInventory

namespace OperationCoverage

open Lean Elab Term in
elab "constructorNames% " type:ident : term => do
  let info ← getConstInfoInduct (← resolveGlobalConstNoOverload type)
  return toExpr (info.ctors.map Name.getString!)

private def effectNames : List String := constructorNames% Effect
private def opNames : List String := constructorNames% Impact.Op

private def context : EvalContext := {
  modulus := Noctium.Field.modulus
  poseidon2 := fun _ _ _ => .error "unexpected poseidon2"
  ownContractAddress := some (List.replicate 32 1)
  caller := some (.contract (List.replicate 32 0))
  blockTimeSeconds := some 1
}

private def leaves : List Value := [.native 3, .uint 255 4]
private def recordKey : Value := .record [(.native, [0]), (.uint 255, [0])]

private def tree : LedgerValueType → Except String LedgerValue
  | .scalar ty => return .scalar (← defaultValue ty)
  | .map key child => return .map [(← defaultValue key, ← tree child)]
  | .set _ | .recordSet .. => return .map []
  | .numberedSet _ => return .map [
      (.uint 255 0, .scalar (.uint uint64 0)), (.uint 255 1, .map [])]
  | .recordMapKey _ _ ty => return .map [(recordKey, .scalar (← defaultValue ty))]
  | .recordMapComposite _ _ _ ty => return .map [(recordKey, .composite ty leaves)]
  | .composite _ ty => return .composite ty leaves
  | .list .. => return .list [leaves]
  | .counter => return .scalar (.uint uint64 2)
  | .merkleTree depth historic =>
    return if historic then .emptyHistoricMerkleTree depth else .merkleTree depth 0

private def initial : StateKind → Except String LedgerState
  | .cell ty => return {cells := [("s", ← defaultValue ty)]}
  | .map key value => return {maps := [("s", [(← defaultValue key, ← defaultValue value)])]}
  | .tree schema => return {trees := [("s", ← tree schema)]}
  | .merkleTree depth => return {trees := [("s", .merkleTree depth 0)]}
  | .historicMerkleTree depth => return {trees := [("s", .emptyHistoricMerkleTree depth)]}
  | .opaqueString => return {}

private def activeRefusal (effect : Effect) (message : String) : Bool :=
  match effect with
  | .claimContractCall .. => message == "reference evaluator does not execute cross-contract claims"
  | .merkleTreeInsertHash .. | .merkleTreeInsertHashIndex .. |
    .merkleTreeInsertHashAt .. | .merkleTreeInsertHashIndexAt .. =>
    message == "qualified transient_hash oracle is unavailable"
  | .shielded .. => message == "qualified Bytes32 persistent-hash oracle is unavailable"
  | _ => false

private def gate : Noctium.Expr .bool := .ref "active"

private def checkGuard (effect : Effect) (kind : StateKind) (inputs : List (String × Ty))
    (plan : Impact.Plan) : Except String Unit := do
  let state ← initial kind
  let env : EvalEnv ← inputs.mapM fun (name, ty) => do
    let value ← defaultValue ty
    return (name, if ty == .bool then Value.bool true else value)
  for active in [false, true] do
    let bindings := ("active", Value.bool active) :: env
    for guard in plan.activityGuards ++ plan.reads.map (·.guard) do
      let some condition := guard | throw "missing activity"
      unless (← condition.eval context bindings) == active do throw "wrong activity"
    unless plan.activityGuards.length == plan.operations.length do throw "missing operation guard"
    if effect matches .require .. then
      let [required] := plan.guards | throw "missing require condition"
      let failing := ("active", Value.bool active) :: inputs.map fun input => (input.1, Value.bool false)
      unless (← required.eval context failing) == !active do throw "wrong require activity"
    let result := runEffectsWithGuardsAndEnv context [effect] [some gate] bindings state
    if active then
      match runEffectWithEnv context effect bindings state, result with
      | .ok direct, .ok enabled => unless direct == enabled do throw "active result differs"
      | .error direct, .error enabled =>
        unless direct == enabled && activeRefusal effect direct do throw s!"active: {enabled}"
      | .error e, .ok _ | .ok _, .error e => throw s!"active mismatch: {e}"
    else
      let (skipped, after) ← result
      unless after == state do throw "inactive state changed"
      let reads := if effect matches .requireContractCaller .. then [] else
        plan.reads.flatMap Impact.Read.scalarReads
      unless skipped.length == bindings.length + reads.length do throw "inactive binding count"
      for read in reads do
        unless skipped.lookup read.name == some (← defaultValue read.ty) do
          throw s!"wrong inactive binding {read.name}"

private def missing (names : List String) (seen : List Nat) : List String :=
  names.zipIdx.filterMap fun (name, index) => if seen.contains index then none else some name

private def checkExamples (names : List String) (seen : List Nat) : Except String Unit := do
  let absent := missing names seen
  unless absent.isEmpty do throw s!"no compiled example: {absent}"
  for (name, index) in names.zipIdx do
    unless missing names (seen.filter (· != index)) == [name] do
      throw s!"omission of {name} went unnoticed"

private def coverage : Except String String := do
  let mut covered : List Nat := []
  let mut emitted : List Nat := []
  let candidates ← schemas false
  let probes ← effects {constructor := "", binder := ""}
  for built in probes do
    if !(built.path ++ built.types).all (· == .native) then continue
    let effect := built.value
    let guarded := !(effect matches .requireAbsent ..)
    let guard := if guarded then some gate else none
    let entry : Entrypoint := {
      name := "probe", circuit := {name := "probe", inputs := publicInputs (("active", .bool) :: built.inputs)}
      effects := [effect], effectGuards := [guard]}
    let preludePlan ← Impact.publicInputPlan entry.circuit.inputs
    let choices := if built.usesState then candidates else candidates.take 1
    for schema in choices do
      if schema.sealed || !schema.fits built.path built.types then continue
      let .ok preview := Impact.lower schema.state entry | continue
      let tags := (preview.operations.drop preludePlan.operations.length).map Impact.Op.ctorIdx
      if covered.contains effect.ctorIdx && tags.all emitted.contains then continue
      let .ok (compiled, _) := Zkir.lowerPrunedEntrypoint schema.state
        (Noctium.Passes.pruneEntrypoint entry) | continue
      let plan := {compiled with
        operations := compiled.operations.drop preludePlan.operations.length
        activityGuards := compiled.activityGuards.drop preludePlan.operations.length
        reads := compiled.reads.drop preludePlan.reads.length}
      unless plan.operations.map Impact.Op.ctorIdx == tags do throw s!"{built.op}: changed lowering"
      if guarded then
        (checkGuard effect schema.kind built.inputs plan).mapError fun e => s!"{built.op}: {e}"
      else
        let .error d := Impact.lower schema.state {entry with effectGuards := [some gate]}
          | throw "unexpected guarded requireAbsent"
        unless d.message.contains "native guards" do throw d.message
      covered := effect.ctorIdx :: covered
      emitted := tags ++ emitted
  checkExamples effectNames covered
  checkExamples opNames emitted
  return s!"{effectNames.length} effects, {opNames.length} operations"

#eval show IO Unit from do
  IO.println (← IO.ofExcept coverage)

end OperationCoverage
