import examples.EitherKey.Contract
import proofs.EffectCallKernel

namespace EitherKeyPlan

open Lean Elab Tactic
open Noctium Noctium.EffectCall Noctium.Verification

artifact_bytes file "EITHER_KEY_PLANS" "EitherKey.stop.impact.json"

def stop : Entrypoint := EitherKey.entrypoints[0]'(by decide)

structure Meaning where
  reads : List Taken
  tests : List (Expr .bool)
  instructions : List Item
  returns : List Returned

def ofFile (bytes : ArtifactBytes.Bytes) : Except String Meaning :=
  (hostPlan stop bytes).map fun plan => ⟨plan.reads, plan.tests, plan.items, plan.returns⟩

def ofContract : Except String Meaning :=
  ((Backend.Impact.lower EitherKey.state (Passes.pruneEntrypoint stop)).mapError (·.message)).map
    fun plan => {
      reads := plan.reads.map fun row => ⟨row.name, row.ty, row.guard⟩
      tests := plan.guards
      instructions := plan.operations.zipIdx.map fun (op, i) =>
        ⟨plan.activityGuards[i]?.getD none, op⟩
      returns := stop.returns.map fun row => ⟨row.name, row.ty, row.value⟩ }

def instructions : List Item := List.map (⟨none, ·⟩) [
  .dup, .index 0, .popeq (.bytes32 (.ref "a")),
  .dup, .index 1, .popeq (.bytes32 (.ref "b")),
  .dup, .index 2, .popeq (.sized 1 (.cast .native (.ref (ty := .bool) "already"))),
  .push (.sized 1 (.native 2)),
  .push (.sized 1 (.select (.bool Bool.true) (.native 1) (.native 0))) (storage := Bool.true),
  .insert 1]

kernel_copy fast of ofFile using sameText_eq, spelled_eq keeping String.instOrd

elab "by_kernel" : tactic => do
  let goal ← getMainGoal
  let some (_, left, _) := (← goal.getType').eq? | throwError "expected an equation"
  goal.assign (← Meta.mkEqRefl left)
  replaceMainGoal []

def row (name : String) (ty : Ty) (more : List (String × Json)) : Json :=
  Json.mkObj ([("name", .str name), ("type", .str (NativeExpression.typeName ty))] ++ more)

/-- The plan fields that `Meaning` leaves out, from the typed contract and our target. -/
def otherFields : List (String × Json) := [
  ("schemaVersion", toJson (2 : Nat)),
  ("contractName", .str EitherKey.name),
  ("entrypoint", .str stop.name),
  ("nativeCircuitFile", .str (EitherKey.name ++ "." ++ stop.name ++ ".zkir")),
  ("target", .str TargetProfile.current.name),
  ("targetProfile", toJson TargetProfile.current),
  ("stateLayout", StateLayout.json),
  ("state", toJson (EitherKey.state.map Compiler.stateJson)),
  ("constructor", (EitherKey.constructor.map Compiler.constructorJson).getD .null),
  ("circuit", Json.mkObj [
    ("name", .str stop.circuit.name),
    ("inputs", toJson (stop.circuit.inputs.map fun input => row input.name input.ty
      [("visibility", .str (if input.visibility == .«public» then "public" else "private"))])),
    ("outputs", toJson (stop.circuit.outputs.map fun out => row out.name out.ty [])),
    ("constraints", toJson (stop.circuit.constraints.map NativeExpression.toJson)),
    ("sharedBindings", .arr #[])])]

def fieldNames : List String := ["circuit", "constructor", "contractName", "entrypoint", "guards",
  "nativeCircuitFile", "operations", "reads", "returns", "schemaVersion", "state", "stateLayout",
  "target", "targetProfile"]

/-- The file has exactly the fourteen fields, and `otherFields` gives ten of them. -/
def hasOtherFields (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  match ArtifactBytes.parseWithLimit (1024 * 1024) bytes with
  | .ok (.obj fields) => fields.toList.map Prod.fst == fieldNames &&
      otherFields.all fun field => (fields.get? field.1).any
        (NativeRelationJson.sameJson 64 · field.2)
  | _ => Bool.false

kernel_copy fastFields of hasOtherFields using sameText_eq, spelled_eq keeping String.instOrd,
  Types.instDecidableEqCompositeType, Types.checkedExpansion, Types.CompositeType.fingerprint

theorem other_fields : hasOtherFields file = Bool.true := by
  rw [fastFields.EitherKeyPlan.hasOtherFields.equal]
  by_kernel

theorem same_meaning : ofFile file = ofContract := by
  rw [fast.EitherKeyPlan.ofFile.equal]
  by_kernel

theorem contract_instructions :
    ofContract.toOption.map Meaning.instructions = some instructions := by by_kernel

theorem file_is_the_plan_of_stop : stop.name = "stop" ∧ hasOtherFields file = Bool.true ∧
    ∃ plan, ofFile file = .ok plan ∧ ofContract = .ok plan ∧ plan.instructions = instructions := by
  refine ⟨rfl, other_fields, ?_⟩
  have listed := contract_instructions
  cases found : ofContract with
  | error => rw [found] at listed; cases listed
  | ok plan =>
    rw [found] at listed
    exact ⟨plan, same_meaning.trans found, rfl, Option.some.inj listed⟩

run_cmd do
  let used ← collectAxioms ``file_is_the_plan_of_stop
  for assumed in used do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains assumed do
      throwError "unapproved axiom {assumed}"
  logInfo m!"KERNEL {``file_is_the_plan_of_stop}: {used}"

end EitherKeyPlan
