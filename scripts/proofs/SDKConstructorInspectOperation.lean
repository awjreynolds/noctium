import proofs.SDKConstructorInspectOperation
import Noctium.Compiler

namespace Noctium.SDKConstructorInspectChecks

open Lean Verification NativeRelation SDKConstructorInspectVerification SDKConstructorInspectImpact

run_cmd do
  let env ← getEnv
  for root in [``SDKConstructorInspectRelation.sound, ``SDKConstructorInspectRelation.complete,
      ``SDKConstructorInspectRelation.decode_checked, ``SDKConstructorInspectImpact.evaluate_return,
      ``SDKConstructorInspectImpact.execute_iff, ``SDKConstructorInspectImpact.accepted_iff,
      ``native_iff, ``no_second_inspection, ``soundness, ``completeness] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing inspect theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

section
variable {plan call : Json} (matched : Matches plan)
  (checked : SDKConstructorInspectRelation.checked call = Bool.true) (hash : Hash)

include matched checked in
example (n : Fin 65536) :
    Accepted plan call hash Bool.true n Bool.false
      ⟨embed n, zero, Bool.true, n, Bool.false, [], [embed n]⟩ (successor (embed n)) :=
  (native_iff plan call matched checked hash _ n _ _ _).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩

include matched checked in
example (n : Fin 65536) (allow spent : _root_.Bool) (obs : Observation) (after : NativeState.Machine)
    (wrong : allow = Bool.false ∨ spent = Bool.true ∨ obs.amountRead ≠ embed n ∨ obs.spentRead ≠ zero ∨
      obs.planAllow = Bool.false ∨ obs.planAmount ≠ n ∨ obs.planSpent = Bool.true ∨ obs.hidden ≠ [] ∨
      obs.returns ≠ [embed n] ∨ after ≠ successor (embed n)) :
    ¬ Accepted plan call hash allow n spent obs after := by
  intro sat
  obtain ⟨rfl, rfl, rfl, _, rfl⟩ := (native_iff plan call matched checked hash allow n spent obs after).mp sat
  simp [observed] at wrong

include matched checked in
example (n : Fin 65536) (obs : Observation) (after : NativeState.Machine)
    (bad : 65536 ≤ obs.amountRead.val) :
    ¬ Accepted plan call hash Bool.true n Bool.false obs after := by
  intro sat
  have eq := ((native_iff plan call matched checked hash Bool.true n Bool.false obs after).mp sat).2.2.1
  rw [eq] at bad
  exact (Nat.not_le.mpr n.isLt) bad

end

private def production : Except String (ByteArray × ByteArray) := do
  let contract := subject.contract
  let ep := Passes.pruneEntrypoint subject.entry
  let (plan, call) ← (Backend.Zkir.lowerPrunedEntrypoint contract.state ep .rangeAndAssertions).mapError
    (·.message)
  let raw ← Compiler.nativePlanJsonChecked TargetProfile.current ``ConstructorPreflight
    contract.state contract.constructor ep plan Bool.false
  pure ((raw.compress ++ "\n").toUTF8, (call.pretty ++ "\n").toUTF8)

private def controls (plan call : Json) : Except String Nat := do
  unless matchesPlan plan && SDKConstructorInspectRelation.checked call do
    throw "inspect decoded circuit or Impact plan mismatch"
  let rows ← call.getObjValAs? (Array Json) "instructions"
  let replaceRows := fun rs => call.setObjVal! "instructions" (.arr rs)
  let omitted := [3, 9]
  for idx in omitted do
    unless (← rows[idx]!.getObjValAs? String "op") == "assert" do throw "wrong inspect assertion position"
    if SDKConstructorInspectRelation.checked (replaceRows (rows.eraseIdx! idx)) then
      throw "accepted missing inspect assertion"
  let mutations := [(0, "op", json% "private_input"), (2, "b", json% "0x00"),
      (5, "bits", json% 17), (8, "b", json% "0x01"), (14, "guard", json% "0x00"),
      (19, "a", json% "0x00"), (22, "vals", json% ["%input_wasSpent"])]
  for (idx, key, value) in mutations do
    if SDKConstructorInspectRelation.checked
        (replaceRows (rows.set! idx (rows[idx]!.setObjVal! key value))) then
      throw s!"accepted changed inspect instruction {idx}"
  let calls := [replaceRows (rows.swapIfInBounds 4 6), replaceRows (rows.swapIfInBounds 13 16),
      call.setObjVal! "inputs" (json% [{"type":"Scalar<BLS12-381>","name":"%input_observedAmount"}]),
      call.setObjVal! "do_communications_commitment" (json% false),
      call.setObjVal! "outputs" (json% [])]
  for changed in calls do
    if SDKConstructorInspectRelation.checked changed then throw "accepted changed inspect CALL ABI"
  let ops ← plan.getObjValAs? (Array Json) "operations"
  let returns ← plan.getObjValAs? (Array Json) "returns"
  let reads ← plan.getObjValAs? (Array Json) "reads"
  let state ← plan.getObjValAs? (Array Json) "state"
  let replaceOp := fun (i : Nat) key val =>
    plan.setObjVal! "operations" (.arr (ops.set! i (ops[i]!.setObjVal! key val)))
  let changedReturn := returns[0]!.setObjVal! "expression" (json% {"tag":"reference","name":"wasSpent"})
  let plans := [plan.setObjVal! "contractName" (json% "TypedWitness.PairWitness"),
      plan.setObjVal! "entrypoint" (json% "constructor"),
      plan.setObjVal! "nativeCircuitFile" (json% "ConstructorPreflight.constructor.zkir"),
      plan.setObjVal! "callInputs" (json% ["allowCall"]),
      plan.setObjVal! "circuit" (json% {}), plan.setObjVal! "guards" (json% []),
      plan.setObjVal! "state" (.arr (state.swapIfInBounds 0 1)),
      plan.setObjVal! "state" (.arr (state.set! 0 (state[0]!.setObjVal! "sealed" (json% false)))),
      plan.setObjVal! "reads" (.arr (reads.swapIfInBounds 1 2)),
      plan.setObjVal! "returns" (json% []), plan.setObjVal! "returns" (.arr #[changedReturn]),
      plan.setObjVal! "returns" (.arr #[returns[0]!.setObjVal! "type" (.str "Native")]),
      plan.setObjVal! "operations" (.arr (ops.swapIfInBounds 4 7)),
      replaceOp 3 "slot" (json% 1), replaceOp 6 "slot" (json% 0),
      replaceOp 8 "expression" (json% {"tag":"constant","value":"0"}),
      replaceOp 9 "expression" (json% {"tag":"constant","value":"0"}),
      replaceOp 9 "storage" (json% false), replaceOp 10 "n" (json% 2)]
  for changed in plans do
    if matchesPlan changed then throw "accepted changed inspect plan, state, call ABI or return"
  NativeRelationJson.refuseLayouts matchesPlan plan
  pure (omitted.length + mutations.length + calls.length + plans.length + 4)

def replay (root : System.FilePath) : IO Unit := do
  let plan ← IO.FS.readBinFile (root / "ConstructorPreflight.inspect.impact.json")
  let call ← IO.FS.readBinFile (root / "ConstructorPreflight.inspect.zkir")
  let (planBytes, callBytes) ← IO.ofExcept production
  unless plan == planBytes do throw (IO.userError "inspect Impact bytes differ from production")
  unless call == callBytes do throw (IO.userError "inspect ZKIR bytes differ from production")
  let parse := fun bytes => IO.ofExcept (Json.parse (String.fromUTF8! bytes))
  let count ← IO.ofExcept (controls (← parse plan) (← parse call))
  IO.println s!"ConstructorPreflight.inspect matched production bytes, 23 instructions and 11 Impact operations. Rejected {count} mutations."

end Noctium.SDKConstructorInspectChecks

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected constructor fixture directory")
  Noctium.SDKConstructorInspectChecks.replay dir
