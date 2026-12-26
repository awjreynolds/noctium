import proofs.SDKPairArgumentsOperation
import Noctium.Compiler

namespace Noctium.SDKPairArgumentsChecks

open Lean Verification NativeRelation SDKPairArgumentsVerification SDKPairArgumentsImpact

run_cmd do
  let env ← getEnv
  for root in [``SDKPairArgumentsRelation.sound, ``SDKPairArgumentsRelation.complete,
      ``SDKPairArgumentsRelation.decode_checked, ``SDKPairArgumentsImpact.evaluate_return,
      ``SDKPairArgumentsImpact.accepted_iff, ``SDKPairArgumentsImpact.wide_operand_refused,
      ``header_iff, ``return_iff, ``native_iff, ``soundness, ``completeness] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing PairCallArguments theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

section
variable {plan call : Json} (matched : Matches plan)
  (checked : SDKPairArgumentsRelation.checked call = Bool.true) (hash : Hash)

private def request (answer : Fin 256) (flag : _root_.Bool) : Request :=
  ⟨255, ⟨0, Bool.false⟩, ⟨answer, flag⟩⟩

include matched checked in
example : HeaderMatches (request 255 Bool.true) [embed 0, zero] ∧
    Accepted plan call hash (embed 255) (embed 17) (embed 255) (embed 255)
      [embed 0, zero] [embed 255, one] [embed 255] (successor (embed 255)) :=
  (native_iff plan call matched checked hash (request 255 Bool.true) 17 _ _ _ _ _).mpr
    ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

-- A different, well-formed request still satisfies the circuit. The caller
-- must check the committed fields against its own request in declaration order.
include matched checked in
example : Accepted plan call hash (embed 255) (embed 17) (embed 255) (embed 255)
      [embed 7, one] [embed 255, one] [embed 255] (successor (embed 255)) ∧
    ¬ HeaderMatches (request 255 Bool.true) [embed 7, one] := by
  let other : Request := ⟨255, ⟨7, Bool.true⟩, ⟨255, Bool.true⟩⟩
  refine ⟨((native_iff plan call matched checked hash other 17 _ _ _ _ _).mpr
    ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩).2, ?_⟩
  rw [header_iff]
  decide

include matched checked in
example (after : NativeState.Machine) (answer : Fin 256) (supplied proposed : Scalar)
    (flag : _root_.Bool) (header returns : List Scalar)
    (wrong : header ≠ [embed 0, zero] ∨ answer ≠ 255 ∨ flag = Bool.false ∨
      returns ≠ [embed 255] ∨ supplied ≠ embed 255 ∨ proposed ≠ embed 255) :
    ¬ (HeaderMatches (request answer flag) header ∧
      Accepted plan call hash (embed 255) (embed 17) supplied proposed
        header [embed answer, bit flag] returns after) := by
  intro sat
  obtain ⟨args, ⟨a, b⟩, ret, c, d, _⟩ :=
    (native_iff plan call matched checked hash (request answer flag) 17 supplied proposed
      header returns after).mp sat
  rcases wrong with h | h | h | h | h | h
  · exact h args
  · exact h a
  · exact Bool.false_ne_true (h.symm.trans b)
  · exact h ret
  · exact h c
  · exact h d

end

/-- Even before matching a caller, the raw relation fixes the header length,
both private reply fields and the single return for this public input. -/
example {plan call : Json} (matched : Matches plan) (checked : SDKPairArgumentsRelation.checked call = Bool.true)
    (hash : Hash) (args inputs returns : List Scalar) (after : NativeState.Machine)
    (bad : args.length ≠ 2 ∨ inputs ≠ [scalar 14, one] ∨ returns ≠ [scalar 14]) :
    ¬ Accepted plan call hash (scalar 14) zero (scalar 14) (scalar 14) args inputs returns after := by
  intro accepted
  obtain ⟨_, ⟨_, _, _, _, order⟩, replies, returned, _⟩ :=
    (accepted_iff plan call matched checked hash _ _ _ _ _ _ _ _).mp accepted
  exact bad.elim (fun h => h (by rw [order]; rfl)) (fun h => h.elim (· replies) (· returned))

private def production : Except String (ByteArray × ByteArray) := do
  let contract := subject.contract
  let ep := Passes.pruneEntrypoint subject.entry
  let (plan, call) ← (Backend.Zkir.lowerPrunedEntrypoint contract.state ep .rangeAndAssertions).mapError
    (·.message)
  let raw ← Compiler.nativePlanJsonChecked TargetProfile.current ``TypedWitness.PairCallArguments
    contract.state contract.constructor ep plan Bool.false
  pure ((raw.compress ++ "\n").toUTF8, (call.pretty ++ "\n").toUTF8)

private def controls (plan call : Json) : Except String Nat := do
  unless matchesPlan plan && SDKPairArgumentsRelation.checked call do
    throw "PairCallArguments decoded circuit or Impact plan mismatch"
  let rows ← call.getObjValAs? (Array Json) "instructions"
  let arguments ← call.getObjValAs? (Array Json) "inputs"
  let replaceRows := fun rs => call.setObjVal! "instructions" (.arr rs)
  let replaceArgs := fun xs => call.setObjVal! "inputs" (.arr xs)
  let omitted := [23, 27]
  for idx in omitted do
    unless (← rows[idx]!.getObjValAs? String "op") == "assert" do throw "wrong assertion position"
    if SDKPairArgumentsRelation.checked (replaceRows (rows.eraseIdx! idx)) then
      throw "accepted missing PairCallArguments assertion"
  let mutations := [(2, "op", json% "public_input"), (5, "bits", json% 9),
      (17, "bits", json% 2), (21, "a", json% "%input_request.amount"),
      (24, "a", json% "%input_request.okay"), (28, "guard", json% "0x00"),
      (33, "vals", json% ["%input_request.amount"])]
  for (idx, key, value) in mutations do
    let changed := rows[idx]!.setObjVal! key value
    if SDKPairArgumentsRelation.checked (replaceRows (rows.set! idx changed)) then
      throw s!"accepted changed PairCallArguments instruction {idx}"
  let calls := [replaceRows (rows.swapIfInBounds 2 3),
      replaceArgs (arguments.swapIfInBounds 0 1), replaceArgs (arguments.eraseIdx! 1),
      replaceArgs (arguments.set! 1 arguments[0]!), replaceArgs #[],
      call.setObjVal! "do_communications_commitment" (json% false),
      call.setObjVal! "outputs" (json% [])]
  for changed in calls do
    if SDKPairArgumentsRelation.checked changed then throw "accepted changed PairCallArguments CALL ABI"
  let ops ← plan.getObjValAs? (Array Json) "operations"
  let returns ← plan.getObjValAs? (Array Json) "returns"
  let badWrite := ops[3]!.setObjVal! "expression" (json% {"tag":"reference","name":"result.amount"})
  let badReturn := returns[0]!.setObjVal! "expression" (json% {"tag":"reference","name":"expected"})
  let plans := [plan.setObjVal! "contractName" (json% "TypedWitness.PairWitness"),
      plan.setObjVal! "nativeCircuitFile" (json% "TypedWitness.PairWitness.claim.zkir"),
      plan.setObjVal! "callInputs" (json% ["request.okay","request.amount"]),
      plan.setObjVal! "callInputs" (json% []),
      plan.setObjVal! "returns" (json% []),
      plan.setObjVal! "returns" (.arr #[badReturn]),
      plan.setObjVal! "returns" (.arr #[returns[0]!.setObjVal! "type" (.str "Native")]),
      plan.setObjVal! "operations" (.arr (ops.swapIfInBounds 0 1)),
      plan.setObjVal! "operations" (.arr (ops.set! 3 badWrite))]
  for changed in plans do
    if matchesPlan changed then throw "accepted changed PairCallArguments identity, ABI, order or write"
  NativeRelationJson.refuseLayouts matchesPlan plan
  pure (omitted.length + mutations.length + calls.length + plans.length + 4)

def replay (root : System.FilePath) : IO Unit := do
  let plan ← IO.FS.readBinFile (root / "TypedWitness.PairCallArguments.claim.impact.json")
  let call ← IO.FS.readBinFile (root / "TypedWitness.PairCallArguments.claim.zkir")
  let (planBytes, callBytes) ← IO.ofExcept production
  unless plan == planBytes do throw (IO.userError "PairCallArguments Impact bytes differ from production")
  unless call == callBytes do throw (IO.userError "PairCallArguments ZKIR bytes differ from production")
  let parse := fun bytes => IO.ofExcept (Json.parse (String.fromUTF8! bytes))
  let count ← IO.ofExcept (controls (← parse plan) (← parse call))
  IO.println s!"PairCallArguments.claim matched production bytes, 34 instructions, two arguments, two private reply fields, one return and five Impact operations. Rejected {count} mutations."

end Noctium.SDKPairArgumentsChecks

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  Noctium.SDKPairArgumentsChecks.replay dir
