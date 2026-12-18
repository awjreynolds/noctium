import proofs.BoundedScalarsABI

/-! The parsed frame and the ordered ZKIR input streams describe the claimed
invocation. Execute the decoded Impact plan from the separately supplied
actual cell. Rust parsing, native proof verification and authenticity of
the actual cell remain external to this modeled implication. -/
namespace Noctium.BoundedScalarsObservedSoundness

open Verification NativeRelation BoundedScalarsVerification
open BoundedScalarsABI (Frame encode project project_iff decode_iff)
open BoundedScalarsOperation (certifiedBytes ledgerEnv)
open BoundedScalarsReconstruction (invocation reconstruct)
open BoundedScalarsImpact (initial successor operations rejectChangedRead)

def applyPlan (plan : ArtifactBytes.Bytes) (frame : Frame) (observed actual : Nat) :
    Option NativeState.Machine := do
  let input ← BoundedScalarsABI.decode frame
  let program ← ImpactPlanAgreement.evaluatePlan 2 context (ledgerEnv input observed)
    (ArtifactBytes.tree plan)
  NativeState.run program (initial actual)

/-- A verified model execution from an independently supplied prior cannot
reuse an earlier zero read. The source output and actual machine successor
are recovered from the same accepted assignment and plan. -/
theorem soundness {plan call : ArtifactBytes.Bytes} (checked : certifiedBytes plan call)
    {hash : Hash} {frame : Frame} {observed actual : Nat} (actualBound : actual ≤ 510)
    {raw : InputStreams} (projected : project frame observed = some raw)
    {target : NativeRelationJson.ScalarCall} (parsed : BoundedScalarsOperation.decode call = .ok target)
    {w : Assignment} {groups : List (List Scalar)} (satisfies : CircuitSatisfies hash target.body raw w groups)
    {after : NativeState.Machine} (executed : applyPlan plan frame observed actual = some after) :
    ∃ input, frame = encode input ∧ observed = actual ∧ actual = 0 ∧
      policy.subject.admissible (invocation input actual) ∧
      policy.subject.execute (invocation input actual) =
        .ok ([("result", .uint 510 input.expected)], state input.expected) ∧
      target.arguments = [] ∧ target.body.returns w = [] ∧
      groups = NativeState.groups (operations input.expected actual) ∧
      after = successor input.expected actual := by
  obtain ⟨input, frameEq, encoded⟩ := (project_iff frame observed raw).mp projected
  obtain ⟨other, prior, _, unique, admitted, _, zero, source, args, returns, modeled⟩ :=
    reconstruct checked parsed satisfies
  obtain ⟨rfl, rfl⟩ := unique input observed encoded
  have decoded := (decode_iff frame input).mpr ⟨frameEq, encoded.expected, encoded.left, encoded.right⟩
  unfold applyPlan at executed
  rw [decoded] at executed
  change (ImpactPlanAgreement.evaluatePlan 2 context (ledgerEnv input observed)
    (ArtifactBytes.tree plan) >>= fun program => NativeState.run program (initial actual)) = some after at executed
  rw [modeled.evaluated] at executed
  change NativeState.run (operations input.expected observed) (initial actual) = some after at executed
  have same : observed = actual := by
    by_cases equal : observed = actual
    · exact equal
    · rw [rejectChangedRead input.expected observed actual encoded.old actualBound equal] at executed
      contradiction
  subst actual
  rw [modeled.executed] at executed
  exact ⟨input, frameEq, rfl, zero, admitted, source, args, returns, modeled.transcript,
    (Option.some.inj executed).symm⟩

/-- A satisfying proof-side assignment cannot rescue a stale modeled read. -/
theorem stale {plan call : ArtifactBytes.Bytes} (checked : certifiedBytes plan call)
    {hash : Hash} {frame : Frame} {observed actual : Nat} (actualBound : actual ≤ 510)
    {raw : InputStreams} (projected : project frame observed = some raw)
    {target : NativeRelationJson.ScalarCall} (parsed : BoundedScalarsOperation.decode call = .ok target)
    {w : Assignment} {groups : List (List Scalar)} (satisfies : CircuitSatisfies hash target.body raw w groups)
    (changed : observed ≠ actual) : applyPlan plan frame observed actual = none := by
  cases executed : applyPlan plan frame observed actual with
  | none => rfl
  | some after =>
    obtain ⟨_, _, same, _, _, _, _, _, _, _⟩ :=
      soundness checked actualBound projected parsed satisfies executed
    exact False.elim (changed same)

#print axioms soundness
#print axioms stale

end Noctium.BoundedScalarsObservedSoundness
