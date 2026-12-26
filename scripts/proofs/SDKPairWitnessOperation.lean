import proofs.SDKPairWitnessOperation
import Noctium.Compiler

namespace Noctium.SDKPairWitnessChecks

open Lean Verification NativeRelation SDKPairWitnessVerification SDKPairWitnessImpact

run_cmd do
  let env ← getEnv
  for root in [``SDKPairWitnessRelation.sound, ``SDKPairWitnessRelation.complete,
      ``SDKPairWitnessRelation.decode_checked, ``SDKPairWitnessImpact.accepted_iff,
      ``SDKPairWitnessImpact.wide_operand_refused,
      ``native_iff, ``soundness, ``completeness] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing PairWitness native theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

section
variable {plan call : Json} (matched : Matches plan) (checked : SDKPairWitnessRelation.checked call = Bool.true)
  (hash : Hash)

private def request (answer : Fin 256) (flag : _root_.Bool) : Request :=
  ⟨255, ⟨0, Bool.false⟩, ⟨answer, flag⟩⟩

include matched checked in
example : Accepted plan call hash (embed 255) (embed 17) (embed 255) (embed 255)
    (request 255 Bool.true).privateFields (successor (embed 255)) :=
  (native_iff plan call matched checked hash (request 255 Bool.true) 17 _ _ _).mpr
    ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩

-- Vary each candidate independently. No assignment or final machine fixes a
-- wrong amount, false reply, crossed public operand or different write.
include matched checked in
example (after : NativeState.Machine) (answer : Fin 256) (supplied proposed : Scalar)
    (flag : _root_.Bool)
    (wrong : answer ≠ 255 ∨ flag = Bool.false ∨ supplied ≠ embed 255 ∨ proposed ≠ embed 255) :
    ¬ Accepted plan call hash (embed 255) (embed 17) supplied proposed
      (request answer flag).privateFields after := by
  intro sat
  obtain ⟨⟨a, b⟩, c, d, _⟩ :=
    (native_iff plan call matched checked hash (request answer flag) 17 supplied proposed after).mp sat
  rcases wrong with h | h | h | h
  · exact h a
  · exact Bool.false_ne_true (h.symm.trans b)
  · exact h c
  · exact h d

end

/-- Re-emit the registered contract's pruned entry with the production rewrite
mode. Compare complete bytes before the independent JSON decoders run. -/
private def production : Except String (ByteArray × ByteArray) := do
  let contract := subject.contract
  let ep := Passes.pruneEntrypoint subject.entry
  let (plan, call) ← (Backend.Zkir.lowerPrunedEntrypoint contract.state ep .rangeAndAssertions).mapError
    (·.message)
  let raw ← Compiler.nativePlanJsonChecked TargetProfile.current ``TypedWitness.PairWitness
    contract.state contract.constructor ep plan Bool.false
  pure ((raw.compress ++ "\n").toUTF8, (call.pretty ++ "\n").toUTF8)

private def matchesPlan (plan : Json) : _root_.Bool :=
  identified plan && ImpactScheduleComparison.«matches» 4 plan referencePlan

private def controls (plan call : Json) : Except String Unit := do
  unless matchesPlan plan && SDKPairWitnessRelation.checked call do
    throw "PairWitness decoded circuit or Impact plan mismatch"
  let rows ← call.getObjValAs? (Array Json) "instructions"
  let replaceRows := fun rs => call.setObjVal! "instructions" (.arr rs)
  for idx in [25, 29] do
    unless (← rows[idx]!.getObjValAs? String "op") == "assert" do throw "wrong assertion position"
    if SDKPairWitnessRelation.checked (replaceRows (rows.eraseIdx! idx)) then
      throw "accepted an omitted PairWitness assertion"
  for (idx, key, value) in [(2, "op", json% "public_input"), (7, "bits", json% 9),
      (19, "bits", json% 2), (23, "a", json% "%input_request.amount"),
      (26, "a", json% "%input_request.okay"), (30, "guard", json% "0x00")] do
    let changed := rows[idx]!.setObjVal! key value
    if SDKPairWitnessRelation.checked (replaceRows (rows.set! idx changed)) then
      throw s!"accepted changed PairWitness instruction {idx}"
  for changed in [replaceRows (rows.swapIfInBounds 4 5),
      call.setObjVal! "inputs" (json% [{"name":"%input_request.amount","type":"Scalar<BLS12-381>"}]),
      call.setObjVal! "outputs" (json% ["Scalar<BLS12-381>"])] do
    if SDKPairWitnessRelation.checked changed then throw "accepted changed PairWitness call ABI"
  let ops ← plan.getObjValAs? (Array Json) "operations"
  let badWrite := ops[3]!.setObjVal! "expression" (json% {"tag":"reference","name":"result.amount"})
  for changed in [plan.setObjVal! "contractName" (json% "TypedWitness.PairCallArguments"),
      plan.setObjVal! "callInputs" (json% ["request.amount","request.okay"]),
      plan.setObjVal! "returns" (json% [{"name":"amount"}]),
      plan.setObjVal! "operations" (.arr (ops.swapIfInBounds 0 1)),
      plan.setObjVal! "operations" (.arr (ops.set! 3 badWrite))] do
    if matchesPlan changed then throw "accepted changed PairWitness identity, ABI, order or write"
  NativeRelationJson.refuseLayouts matchesPlan plan
  let evaluate := fun supplied proposed => ImpactPlanAgreement.evaluatePlan 3 context
    (environment (scalar supplied) (scalar proposed)) plan
  unless (evaluate 255 255).isSome && (evaluate 0 0).isSome do
    throw "rejected a bounded PairWitness plan operand"
  if (evaluate 255 256).isSome || (evaluate 256 255).isSome then
    throw "accepted a non-byte PairWitness plan operand"

def replay (root : System.FilePath) : IO Unit := do
  let plan ← IO.FS.readBinFile (root / "TypedWitness.PairWitness.claim.impact.json")
  let call ← IO.FS.readBinFile (root / "TypedWitness.PairWitness.claim.zkir")
  let (planBytes, callBytes) ← IO.ofExcept production
  unless plan == planBytes do throw (IO.userError "PairWitness Impact bytes differ from production")
  unless call == callBytes do throw (IO.userError "PairWitness ZKIR bytes differ from production")
  let parse := fun bytes => IO.ofExcept (Json.parse (String.fromUTF8! bytes))
  IO.ofExcept (controls (← parse plan) (← parse call))
  IO.println "PairWitness.claim matched production bytes, 36 instructions and 5 Impact operations. Rejected 20 changes and 2 out-of-range operands."

end Noctium.SDKPairWitnessChecks

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  Noctium.SDKPairWitnessChecks.replay dir
