import proofs.BoundedScalarsVerification
import Noctium.Verification.BoundedScalarsRelation
import Noctium.Verification.BoundedScalarsImpact
import proofs.BoundedScalarsIdentity

namespace Noctium.BoundedScalarsOperation

open Verification NativeRelation BoundedScalarsVerification
open BoundedScalarsRelation (program streams)
open BoundedScalarsImpact (operations)

/-- The executable certificate compares both byte strings to the selected production
lowering and checks the independent decoders. The auditor authenticates the file
digests, compiler build and source revision outside the kernel. -/
def certifiedBytes (plan call : ArtifactBytes.Bytes) : Prop :=
  BoundedScalarsIdentity.check program BoundedScalarsImpact.referencePlan plan call = Bool.true

def decode (call : ArtifactBytes.Bytes) : Except String NativeRelationJson.ScalarCall :=
  (ArtifactBytes.parse call).bind NativeRelationJson.decodeScalarCall

/-- The named source read, internal result, public input and ordered private operands.
The on-chain reader must compare its aligned value with the actual pre-state. -/
def ledgerEnv (input : Inputs) (total : Nat) : EvalEnv :=
  ("old", .uint 510 total) :: ("result", .uint 510 input.expected) :: inputEnvironment input

/-- Observe the actual decoded operations, activity at each position, aligned reads
and complete terminal stack. The transcript includes every group boundary. -/
structure Execution (plan : ArtifactBytes.Bytes) (input : Inputs) (total : Nat)
    (publicGroups : List (List Scalar)) : Prop where
  parsed : ArtifactBytes.parse plan = .ok (ArtifactBytes.tree plan)
  schedule : ImpactTranscriptSchedule.evaluateSchedule 2 context (ledgerEnv input total)
    (fun _ => none) (ArtifactBytes.tree plan) = some (List.replicate 8 none)
  evaluated : ImpactPlanAgreement.evaluatePlan 2 context (ledgerEnv input total)
    (ArtifactBytes.tree plan) = some (operations input.expected total)
  transcript : publicGroups = NativeState.groups (operations input.expected total)
  executed : NativeState.run (operations input.expected total) (BoundedScalarsImpact.initial total) =
    some (BoundedScalarsImpact.successor input.expected total)

private theorem execution (input : Inputs) (total : Nat) (plan call : ArtifactBytes.Bytes)
    (checked : certifiedBytes plan call) (he : input.expected ≤ 510) (ht : total ≤ 510) :
    Execution plan input total (BoundedScalarsRelation.groups input.expected total) := by
  have cert := BoundedScalarsIdentity.check_sound checked
  exact ⟨cert.parsed,
    BoundedScalarsImpact.activity _ cert.matched (ledgerEnv input total),
    BoundedScalarsImpact.evaluate _ cert.matched input.expected input.left input.right total he ht,
    rfl, BoundedScalarsImpact.execution input.expected total⟩

/-- Every successful run of the registered entry has a witness for the program
decoded from these exact bytes, with the same state transition and public groups.
The internal source result does not become a committed return. -/
theorem completeness (plan call : ArtifactBytes.Bytes) (checked : certifiedBytes plan call)
    (hash : Hash) (input : Inputs) (total : Nat)
    (he : input.expected ≤ 510) (hl : input.left ≤ 255) (hr : input.right ≤ 255)
    (ht : total ≤ 510) (outputs : EvalEnv) (after : LedgerState)
    (ran : policy.subject.entry.run context (inputEnvironment input) (state total) =
      .ok (outputs, after)) :
    outputs = [("result", .uint 510 input.expected)] ∧ after = state input.expected ∧
    total = 0 ∧
    ∃ (decoded : NativeRelationJson.ScalarCall) (w : Assignment) (groups : List (List Scalar)),
      decode call = .ok decoded ∧ decoded.arguments = [] ∧
      CircuitSatisfies hash decoded.body (streams input.expected input.left input.right total) w groups ∧
      decoded.body.returns w = [] ∧ Execution plan input total groups := by
  obtain ⟨sum, zero, outputEq, successor⟩ :=
    (apply_success_iff input total outputs after ht he hl hr).mp ran
  obtain ⟨w, sat⟩ := BoundedScalarsRelation.completeness hash input.expected input.left
    input.right total he hl hr ht sum zero
  exact ⟨outputEq, successor, zero, ⟨[], program⟩, w, _,
    (BoundedScalarsIdentity.check_sound checked).decoded, rfl, sat,
    BoundedScalarsRelation.no_returns w, execution input total plan call checked he ht⟩

/-- Arbitrary native assignments, without an assumed source run or generated
witness. The ordered streams bind the call and its read to the supplied state.
The sum and the required zero read follow from the constraints. -/
theorem soundness (plan call : ArtifactBytes.Bytes) (checked : certifiedBytes plan call)
    (hash : Hash) (input : Inputs) (total : Nat)
    (he : input.expected ≤ 510) (hl : input.left ≤ 255) (hr : input.right ≤ 255)
    (ht : total ≤ 510) (decoded : NativeRelationJson.ScalarCall)
    (parsed : decode call = .ok decoded) (w : Assignment) (groups : List (List Scalar))
    (sat : CircuitSatisfies hash decoded.body
      (streams input.expected input.left input.right total) w groups) :
    input.expected = input.left + input.right ∧ total = 0 ∧
    policy.subject.entry.run context (inputEnvironment input) (state total) =
      .ok ([("result", .uint 510 input.expected)], state input.expected) ∧
    policy.subject.specification.postcondition context (inputEnvironment input) (state total)
      [("result", .uint 510 input.expected)] (state input.expected) ∧
    decoded.arguments = [] ∧ decoded.body.returns w = [] ∧
    Execution plan input total groups := by
  have exactCall : decoded = ⟨[], program⟩ :=
    Except.ok.inj (parsed.symm.trans (BoundedScalarsIdentity.check_sound checked).decoded)
  subst decoded
  obtain ⟨sum, zero, transcript⟩ := BoundedScalarsRelation.soundness hash input.expected
    input.left input.right total w groups he hl hr ht sat
  subst groups
  refine ⟨sum, zero, ?_, ?_, rfl, BoundedScalarsRelation.no_returns w,
    execution input total plan call checked he ht⟩
  · exact (apply_success_iff input total _ _ ht he hl hr).mpr ⟨sum, zero, rfl, rfl⟩
  · exact ⟨input, rfl, sum, congrArg state zero, rfl, rfl⟩

end Noctium.BoundedScalarsOperation
