import Noctium.Verification.RangeDedupAcceptedEntrypoint
import proofs.BoundedScalarsOperation

/-! Byte-bound comparison of the two production modes for BoundedScalars.apply.
The same assignments, streams, public groups and returns are used in both
directions. Native sizing is a separate observation by the replay script. -/

namespace Noctium.BoundedScalarsCost

open Lean Backend Verification NativeRelation NativeRelationJson
open BoundedScalarsVerification
open BoundedScalarsRelation (program streams)
open BoundedScalarsIdentity (fileBytes planJson)
open ScalarCellZkirByteBinding (decodeScalarCallBytes)
open ScalarValidationOpcodeProfile (checkedScalarOpcodeProfile)

abbrev FileBytes := ArtifactBytes.Bytes

private def decodes (result : Except String ScalarCall) (call : ScalarCall) : _root_.Bool :=
  result.toOption == some call

private theorem decoded {result : Except String ScalarCall} {call : ScalarCall}
    (h : decodes result call = Bool.true) : result = .ok call := by
  cases result <;> simp_all [decodes, Except.toOption]

private def ep := Passes.pruneEntrypoint applyEntry

def check (plan base newPlan optimized : FileBytes) : _root_.Bool :=
  BoundedScalarsIdentity.check program BoundedScalarsImpact.referencePlan plan base &&
  (newPlan == plan) &&
  match Zkir.lowerEntrypoint BoundedScalars.state applyEntry .rangeAndAssertions,
      Zkir.lowerPrunedEntrypoint BoundedScalars.state ep .includingComparisons,
      Native.expectedEntrypoint BoundedScalars.state ep with
  | .ok before, .ok (impact, after), .ok source =>
    match Native.arrayField before "instructions", decodeScalarCall after with
    | .ok rows, .ok call =>
      (base == fileBytes before.pretty) &&
      (optimized == fileBytes after.pretty) &&
      (newPlan == fileBytes (planJson impact).compress) &&
      decodes (decodeScalarCall before) ⟨[], program⟩ &&
      decodes (decodeScalarCallBytes optimized) call &&
      checkedScalarOpcodeProfile rows.toList.zipIdx program.instructions &&
      (source.rawInputs ++ source.inputs).all (fun r => !r.ty.isForeign)
    | _, _ => Bool.false
  | _, _, _ => Bool.false

structure Certified (plan base newPlan optimized : FileBytes) (call : ScalarCall) : Prop where
  baseline : BoundedScalarsOperation.certifiedBytes plan base
  identical : newPlan = plan
  emitted : ∃ impact after,
    Zkir.lowerPrunedEntrypoint BoundedScalars.state ep .includingComparisons = .ok (impact, after) ∧
    newPlan = fileBytes (planJson impact).compress ∧ optimized = fileBytes after.pretty
  parsed : decodeScalarCallBytes optimized = .ok call
  arguments : call.arguments = []
  same : ∀ hash inputs assignment groups returns,
    Satisfies hash program inputs assignment groups returns ↔
    Satisfies hash call.body inputs assignment groups returns

variable {plan base newPlan optimized : FileBytes} {call : ScalarCall}

theorem check_sound (ok : check plan base newPlan optimized = Bool.true) :
    ∃ call, Certified plan base newPlan optimized call := by
  obtain ⟨initial, more⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨baseline, samePlan⟩ := Bool.and_eq_true_iff.mp initial
  split at more <;> try contradiction
  next before impact after source beforeOk afterOk expected =>
    split at more <;> try contradiction
    next rows comparison rowEq cmpDecoded =>
      simp only [Bool.and_eq_true, beq_iff_eq] at more
      obtain ⟨⟨⟨⟨⟨⟨baseEq, optEq⟩, impactEq⟩, baseDecoded⟩, cmpParsed⟩, profile⟩, schema⟩ := more
      have optLowered : Zkir.lowerEntrypoint BoundedScalars.state applyEntry
          .includingComparisons = .ok after := by
        unfold Zkir.lowerEntrypoint
        unfold ep at afterOk
        rw [afterOk]
        rfl
      have baseParsed : decodeScalarCallBytes base = .ok ⟨[], program⟩ :=
        (BoundedScalarsIdentity.check_sound baseline).decoded
      obtain ⟨_, _, _, _, _, args, same, _⟩ :=
        RangeDedupAcceptedEntrypoint.lowerEntrypoint_comparison_preserves_scalarCall_bytes
          beforeOk optLowered baseEq optEq (decoded baseDecoded) cmpDecoded baseParsed
          (decoded cmpParsed) rowEq profile (by
            intro actual success r mem
            cases Except.ok.inj (expected.symm.trans success)
            simpa using List.all_eq_true.mp schema r mem)
      exact ⟨comparison, baseline, beq_iff_eq.mp samePlan,
        ⟨impact, after, afterOk, impactEq, optEq⟩, decoded cmpParsed, args.symm, same⟩


/-- Every optimized satisfying assignment gives the same successful source
transition and the same ordered Impact execution as the certified baseline. -/
theorem soundness (cert : Certified plan base newPlan optimized call)
    (hash : Hash) (input : Inputs) (total : Nat)
    (he : input.expected ≤ 510) (hl : input.left ≤ 255) (hr : input.right ≤ 255)
    (ht : total ≤ 510) (w : Assignment) (groups : List (List Scalar))
    (sat : CircuitSatisfies hash call.body
      (streams input.expected input.left input.right total) w groups) :
    input.expected = input.left + input.right ∧ total = 0 ∧
    policy.subject.entry.run context (inputEnvironment input) (state total) =
      .ok ([("result", .uint 510 input.expected)], state input.expected) ∧
    call.body.returns w = [] ∧ BoundedScalarsOperation.Execution newPlan input total groups := by
  have original := (cert.same _ _ _ _ _).mpr sat.withObservedReturns
  obtain ⟨sum, zero, ran, _, _, _, execution⟩ := BoundedScalarsOperation.soundness
    plan base cert.baseline hash input total he hl hr ht ⟨[], program⟩
    (BoundedScalarsIdentity.check_sound cert.baseline).decoded w groups original.circuit
  exact ⟨sum, zero, ran, original.outputs.symm.trans (BoundedScalarsRelation.no_returns _),
    cert.identical.symm ▸ execution⟩

theorem completeness (cert : Certified plan base newPlan optimized call)
    (hash : Hash) (input : Inputs) (total : Nat)
    (he : input.expected ≤ 510) (hl : input.left ≤ 255) (hr : input.right ≤ 255)
    (ht : total ≤ 510) (outputs : EvalEnv) (after : LedgerState)
    (ran : policy.subject.entry.run context (inputEnvironment input) (state total) =
      .ok (outputs, after)) :
    outputs = [("result", .uint 510 input.expected)] ∧ after = state input.expected ∧
    ∃ w groups, Satisfies hash call.body (streams input.expected input.left input.right total)
      w groups [] ∧ BoundedScalarsOperation.Execution newPlan input total groups := by
  obtain ⟨result, next, _, original, w, groups, parsed, _, accepted, empty, execution⟩ :=
    BoundedScalarsOperation.completeness plan base cert.baseline hash input total he hl hr ht
      outputs after ran
  have same : original = ⟨[], program⟩ :=
    Except.ok.inj (parsed.symm.trans (BoundedScalarsIdentity.check_sound cert.baseline).decoded)
  subst original
  have baseline := accepted.withObservedReturns
  rw [empty] at baseline
  exact ⟨result, next, w, groups, (cert.same _ _ _ _ _).mp baseline, cert.identical.symm ▸ execution⟩

/-- The largest valid sum is accepted and changing only the public expected
value to 509 rejects every assignment, including one chosen by an adversary. -/
theorem controls (cert : Certified plan base newPlan optimized call) (hash : Hash) :
    (∃ w groups, Satisfies hash call.body (streams 510 255 255 0) w groups []) ∧
    (∀ w groups, ¬ CircuitSatisfies hash call.body (streams 509 255 255 0) w groups) ∧
    (∀ w groups, ¬ CircuitSatisfies hash call.body (streams 510 255 255 1) w groups) := by
  constructor
  · obtain ⟨w, sat⟩ := BoundedScalarsRelation.completeness hash 510 255 255 0 (by decide)
      (by decide) (by decide) (by decide) rfl rfl
    exact ⟨w, BoundedScalarsRelation.groups 510 0, (cert.same _ _ _ _ _).mp sat.withObservedReturns⟩
  constructor
  · intro w groups sat
    exact (by decide : 509 ≠ 255 + 255) (soundness cert hash ⟨509, 255, 255⟩ 0 (by decide)
      (by decide) (by decide) (by decide) w groups sat).1
  · intro w groups sat
    exact (by decide : 1 ≠ 0) (soundness cert hash ⟨510, 255, 255⟩ 1 (by decide)
      (by decide) (by decide) (by decide) w groups sat).2.1

run_cmd do
  for root in [``check_sound, ``soundness, ``completeness, ``controls] do
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"


/-- Keep the native JSON schema valid in both mutations. Remove the assertion
of sum equality, or replace the final storage operand by the old total. -/
private def mutants (input : FileBytes) : Except String (List FileBytes) := do
  let json ← ArtifactBytes.parse input
  let fields ← json.getObj?
  let rows ← Native.arrayField json "instructions"
  let some assertion := rows[19]? | throw "missing sum assertion"
  let some writeRow := rows[32]? | throw "missing storage group"
  unless (← assertion.getObjValAs? String "cond") == "%v6" &&
      (← assertion.getObjValAs? String "op") == "assert" do
    throw "sum assertion changed"
  let payload ← Native.arrayField writeRow "inputs"
  unless payload[4]? == some (.str "%input_expected") &&
      (← writeRow.getObjValAs? String "op") == "impact" do
    throw "storage binding changed"
  let altered := Json.obj ((← writeRow.getObj?).insert "inputs"
    (.arr (payload.set! 4 (.str "%input_old"))))
  let encodeRows := fun rs => fileBytes (Json.obj (fields.insert "instructions" (.arr rs))).pretty
  let original ← decodeScalarCallBytes input
  let removed := encodeRows (rows.eraseIdx! 19)
  let rebound := encodeRows (rows.set! 32 altered)
  let diagnose : ScalarCall → Except String Unit := fun (changed : ScalarCall) => do
    let before := original.body.instructions
    let after := changed.body.instructions
    if after = before.eraseIdx 19 then throw "missing sum assertion"
    if after[32]? ≠ before[32]? && after.eraseIdx 32 = before.eraseIdx 32 then
      throw "changed storage binding"
    pure ()
  for (variant, reason) in [(removed, "missing sum assertion"), (rebound, "changed storage binding")] do
    let changed ← decodeScalarCallBytes variant
    let .error message := diagnose changed | throw "unchanged scalar relation"
    unless message == reason do throw message
  pure [removed, rebound]

def replay (before after : System.FilePath) : IO Unit := do
  let bytes := fun (dir : System.FilePath) (suffix : String) => do
    pure (← IO.FS.readBinFile (dir / ("BoundedScalars.apply." ++ suffix))).data.toList
  let plan ← bytes before "impact.json"
  let base ← bytes before "zkir"
  let newPlan ← bytes after "impact.json"
  let optimized ← bytes after "zkir"
  unless check plan base newPlan optimized do
    throw (IO.userError "paired compiler emission or comparison certificate failed")
  if base == optimized then throw (IO.userError "no comparison rewrite measured")
  for bad in ← IO.ofExcept (mutants base) do
    if check plan bad newPlan optimized then throw (IO.userError "accepted altered baseline")
  for bad in ← IO.ofExcept (mutants optimized) do
    if check plan base newPlan bad then throw (IO.userError "accepted altered optimized relation")
  IO.println "BoundedScalars.apply byte certificate passed. Both dropped checks and changed writes rejected."

end Noctium.BoundedScalarsCost

def main (args : List String) : IO Unit := do
  let [before, after] := args | throw (IO.userError "expected baseline and optimized directories")
  Noctium.BoundedScalarsCost.replay before after
