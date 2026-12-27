import proofs.BoundedScalarsIdentity
import Noctium.Verification.BoundedScalarsImpact
import Noctium.Verification.BoundedScalarsRelation

open Noctium.Verification

#print axioms BoundedScalarsIdentity.selected
#print axioms BoundedScalarsIdentity.check_sound

open NativeRelation BoundedScalarsRelation

/-- Keep the same assignment and sum. Swapping the private stream must fail
even though the arithmetic constraint is commutative. -/
example (hash : Hash) :
    ∃ w, CircuitSatisfies hash program (streams 3 1 2 0) w (groups 3 0) ∧
      ¬ CircuitSatisfies hash program (streams 3 2 1 0) w (groups 3 0) := by
  obtain ⟨w, accepted⟩ := completeness hash 3 1 2 0
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  refine ⟨w, accepted, ?_⟩
  intro swapped
  have impossible := accepted.privateInputs.symm.trans swapped.privateInputs
  exact (by decide : (streams 3 1 2 0).privateValues ≠ (streams 3 2 1 0).privateValues) impossible

private def verify (plan call : ByteArray) : _root_.Bool :=
  BoundedScalarsIdentity.check BoundedScalarsRelation.program
    BoundedScalarsImpact.referencePlan plan.data.toList call.data.toList

private def change (bytes : ByteArray) (before after : String) : IO ByteArray := do
  let some text := String.fromUTF8? bytes | throw <| IO.userError "invalid artifact text"
  let changed := text.replace before after
  if changed == text then throw <| IO.userError s!"mutation did not match {before}"
  return changed.toUTF8

private def reject (name : String) (plan call : ByteArray) : IO Unit := do
  if verify plan call then throw <| IO.userError s!"accepted altered {name}"
  IO.println s!"Rejected altered {name}"

/-- Run the same checker used as the premise of the operation theorem on the
two files from a fresh ledger-only emission. File I/O is outside the kernel. -/
def main (args : List String) : IO Unit := do
  let [directory] := args
    | throw <| IO.userError "expected the directory containing BoundedScalars.apply artifacts"
  let root := System.FilePath.mk directory
  let plan ← IO.FS.readBinFile (root / "BoundedScalars.apply.impact.json")
  let call ← IO.FS.readBinFile (root / "BoundedScalars.apply.zkir")
  unless verify plan call do
    throw <| IO.userError "BoundedScalars.apply failed production byte or decoded identity checks"
  IO.println "BoundedScalars.apply matched the production ledger emission, decoded plan and 35 instructions."
  reject "sum assertion" plan (← change call "\"cond\": \"%v6\"" "\"cond\": \"%v4\"")
  reject "initial read" plan (← change call "\"cond\": \"%v8\"" "\"cond\": \"%v4\"")
  reject "public input" plan (← change call "\"public_input\"" "\"private_input\"")
  let swapped ← change call "%input_left" "%temporary"
  let swapped ← change swapped "%input_right" "%input_left"
  reject "private roles" plan (← change swapped "%temporary" "%input_right")
  reject "write" (← change plan "\"storage\":true" "\"storage\":false") call
  reject "plan profile" (← change plan "\"zkir\":\"4.0.0-rc.2\"" "\"zkir\":\"4.0.0\"") call
  let layout := "\"stateLayout\":{\"name\":\"noctium-ledger-state\",\"version\":2},"
  reject "plan without a state layout" (← change plan layout "") call
  reject "state layout version" (← change plan layout (layout.replace ":2}" ":1}")) call
  reject "plan with an unknown field" (← change plan layout (layout ++ "\"unknown\":null,")) call
  reject "circuit header" plan (← change call "\"do_communications_commitment\": true"
    "\"do_communications_commitment\": false")
  reject "plan bytes" (plan.push 32) call
  reject "substituted artifacts" call plan
