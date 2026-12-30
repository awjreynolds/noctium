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

theorem same_meaning : ofFile file = ofContract := by
  rw [fast.EitherKeyPlan.ofFile.equal]
  by_kernel

theorem contract_instructions :
    ofContract.toOption.map Meaning.instructions = some instructions := by by_kernel

theorem file_is_the_plan_of_stop : stop.name = "stop" ∧ ∃ plan, ofFile file = .ok plan ∧
    ofContract = .ok plan ∧ plan.instructions = instructions := by
  refine ⟨rfl, ?_⟩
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
