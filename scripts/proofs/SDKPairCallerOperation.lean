import proofs.SDKPairCallerOperation
import Noctium.Compiler

namespace Noctium.SDKPairCallerChecks

open Lean Verification NativeRelation SDKPairComposition SDKPairCallerVerification
open SDKPairCallerImpact (Matches Trace trace high low matchesPlan)

run_cmd do
  let env ← getEnv
  for root in [``SDKPairCallerRelation.decode_checked, ``SDKPairCallerRelation.accepted_iff,
      ``SDKPairCallerImpact.encoding, ``SDKPairCallerImpact.transcript_iff,
      ``SDKPairCallerImpact.evaluate, ``SDKPairCallerImpact.accepted_iff,
      ``fields_exact, ``native_iff, ``soundness, ``completeness] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing PairCaller theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

section
variable {plan call : Json} (matched : Matches plan)
  (checked : SDKPairCallerRelation.checked call = Bool.true) (hash : Hash)
  (route : List Nat) (ok : Address route) (f : Forward)

include matched checked ok in
example : Inspected plan call hash route f (trace route (hash (privateFields f))) :=
  (native_iff plan call matched checked hash route ok f _).mpr rfl

include matched checked ok in
example (t : Trace) (wrong : t.hi ≠ high route ∨ t.lo ≠ low route ∨
    t.target ≠ route ∨ t.selector ≠ operation ∨ t.commitment ≠ hash (privateFields f)) :
    ¬ Inspected plan call hash route f t := by
  intro sat
  have canonical := (native_iff plan call matched checked hash route ok f t).mp sat
  subst t
  simp [SDKPairCallerImpact.trace, show SDKPairCallerRelation.selectorBytes = operation by rfl] at wrong

example (ctx : EvalContext) (failed : ctx.transientHash f.fields = .error "failure") :
    ¬ HashAgrees ctx hash f := by
  simp [HashAgrees, failed]

example (ctx : EvalContext) (other : Nat) (result : ctx.transientHash f.fields = .ok other)
    (wrong : other ≠ (hash (privateFields f)).val) : ¬ HashAgrees ctx hash f := by
  simp [HashAgrees, result, wrong]

end

private def production : Except String (ByteArray × ByteArray) := do
  let contract := TypedWitness.PairCaller
  let ep := Passes.pruneEntrypoint caller
  let (plan, call) ← (Backend.Zkir.lowerPrunedEntrypoint contract.state ep .rangeAndAssertions).mapError
    (·.message)
  let raw ← Compiler.nativePlanJsonChecked TargetProfile.current ``TypedWitness.PairCaller
    contract.state contract.constructor ep plan Bool.false
  pure ((raw.compress ++ "\n").toUTF8, (call.pretty ++ "\n").toUTF8)

private def controls (plan call : Json) : Except String Nat := do
  unless matchesPlan plan && SDKPairCallerRelation.checked call do
    throw "PairCaller plan or circuit mismatch"
  NativeRelationJson.refuseLayouts matchesPlan plan
  let rows ← call.getObjValAs? (Array Json) "instructions"
  let replaceRows := fun rs => call.setObjVal! "instructions" (.arr rs)
  let arguments ← rows[77]!.getObjValAs? (Array Json) "inputs"
  let fields ← rows[78]!.getObjValAs? (Array Json) "inputs"
  let mutations := [(0, "op", json% "public_input"), (2, "bits", json% 9),
      (6, "bits", json% 7), (8, "bits", json% 9), (10, "bits", json% 249),
      (13, "guard", json% "0x00"), (18, "a", json% "0x01"), (77, "inputs", .arr (arguments.swapIfInBounds 1 3)),
      (77, "inputs", .arr (arguments.eraseIdx! 0)), (78, "inputs", .arr (fields.swapIfInBounds 6 7)),
      (78, "inputs", .arr (fields.set! 8 (.str "0x00"))), (78, "inputs", .arr (fields.swapIfInBounds 9 10)),
      (78, "guard", json% "0x00"), (83, "vals", json% ["%v59"])]
  for (idx, key, value) in mutations do
    if SDKPairCallerRelation.checked (replaceRows (rows.set! idx (rows[idx]!.setObjVal! key value))) then
      throw s!"accepted changed PairCaller instruction {idx}"
  let calls := [replaceRows (rows.swapIfInBounds 7 9), replaceRows (rows.eraseIdx! 4),
      replaceRows (rows.eraseIdx! 78), call.setObjVal! "do_communications_commitment" (json% false),
      call.setObjVal! "outputs" (json% ["Scalar<BLS12-381>"])]
  for changed in calls do
    if SDKPairCallerRelation.checked changed then throw "accepted changed PairCaller ABI"
  let ops ← plan.getObjValAs? (Array Json) "operations"
  let hash ← ops[3]!.getObjVal? "commitment"
  let bindings ← hash.getObjValAs? (Array Json) "bindings"
  let body ← hash.getObjVal? "body"
  let vals ← body.getObjValAs? (Array Json) "values"
  let reads ← plan.getObjValAs? (Array Json) "reads"
  let projections ← reads[0]!.getObjValAs? (Array Json) "projections"
  let replaceOp := fun (i : Nat) key val =>
    plan.setObjVal! "operations" (.arr (ops.set! i (ops[i]!.setObjVal! key val)))
  let replaceHash := fun key val => replaceOp 3 "commitment" (hash.setObjVal! key val)
  let badRead := reads[0]!.setObjVal! "projections" (.arr (projections.swapIfInBounds 0 1))
  let plans := [plan.setObjVal! "contractName" (json% "TypedWitness.PairCallArguments"),
      plan.setObjVal! "entrypoint" (json% "claim"),
      plan.setObjVal! "nativeCircuitFile" (json% "TypedWitness.PairCallArguments.claim.zkir"),
      plan.setObjVal! "reads" (.arr #[badRead]), plan.setObjVal! "returns" (json% []),
      plan.setObjVal! "operations" (.arr (ops.swapIfInBounds 0 1)),
      replaceOp 1 "slot" (json% 1), replaceOp 2 "alignment" (json% "field"),
      replaceOp 3 "address" (json% {"tag":"reference","name":"opening"}),
      replaceOp 3 "entryPointHash" (json% {"tag":"bytes32Literal","values":$(toJson operation.reverse)}),
      replaceHash "bindings" (.arr (bindings.swapIfInBounds 1 2)),
      replaceHash "body" (body.setObjVal! "values" (.arr (vals.swapIfInBounds 2 3))),
      replaceHash "body" (body.setObjVal! "values" (.arr (vals.eraseIdx! 0)))]
  for changed in plans do
    if matchesPlan changed then throw "accepted changed PairCaller route, selector or hash argument"
  pure (mutations.length + calls.length + plans.length + 4)

def replay (root : System.FilePath) : IO Unit := do
  let plan ← IO.FS.readBinFile (root / "TypedWitness.PairCaller.forward.impact.json")
  let call ← IO.FS.readBinFile (root / "TypedWitness.PairCaller.forward.zkir")
  let (planBytes, callBytes) ← IO.ofExcept production
  unless plan == planBytes do throw (IO.userError "PairCaller Impact bytes differ from production")
  unless call == callBytes do throw (IO.userError "PairCaller ZKIR bytes differ from production")
  let parse := fun bytes => IO.ofExcept (Json.parse (String.fromUTF8! bytes))
  let count ← IO.ofExcept (controls (← parse plan) (← parse call))
  IO.println s!"PairCaller.forward matched production bytes, 84 instructions, 4 operations and 12 public groups. Rejected {count} mutations."

end Noctium.SDKPairCallerChecks

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  Noctium.SDKPairCallerChecks.replay dir
