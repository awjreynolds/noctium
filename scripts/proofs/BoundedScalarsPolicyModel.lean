import proofs.BoundedScalarsOperation

/-! Independent statements for the registered BoundedScalars policy. The
model imports neither the candidate bridge nor the candidate's predicates.
Review these definitions and their exported dependencies before pinning. -/
namespace Noctium.BoundedScalarsPolicyModel

open Verification NativeRelation BoundedScalarsVerification
open BoundedScalarsOperation (certifiedBytes Execution)

private def assignmentFits (call : ArtifactBytes.Bytes) (hash : Hash) (inv : Invocation)
    (target : NativeRelationJson.ScalarCall) (assignment : Assignment)
    (transcript : List (List Scalar)) : Prop :=
  BoundedScalarsOperation.decode call = .ok target ∧
  ∃ (args : Inputs) (prior : Nat),
    inv.inputs = inputEnvironment args ∧ inv.state = state prior ∧
    CircuitSatisfies hash target.body
      ⟨[scalar args.expected, scalar prior], [scalar args.left, scalar args.right]⟩
      assignment transcript

private def preserves (plan : ArtifactBytes.Bytes) (inv : Invocation)
    (result : EvalEnv) (final : LedgerState) (target : NativeRelationJson.ScalarCall)
    (assignment : Assignment) (transcript : List (List Scalar)) : Prop :=
  postcondition inv.context inv.inputs inv.state result final ∧ invariant final ∧
  target.arguments = [] ∧ target.body.returns assignment = [] ∧
  ∃ args, inv.inputs = inputEnvironment args ∧ inv.state = state 0 ∧
    result = [("result", .uint 510 args.expected)] ∧ final = state args.expected ∧
    Execution plan args 0 transcript

def soundness : Prop :=
  ∀ {plan call hash inv target assignment transcript}, certifiedBytes plan call →
    policy.subject.admissible inv → assignmentFits call hash inv target assignment transcript →
    ∃ result final, policy.subject.execute inv = .ok (result, final) ∧
      preserves plan inv result final target assignment transcript

def completeness : Prop :=
  ∀ {plan call inv}, certifiedBytes plan call → ∀ hash, policy.subject.admissible inv →
    ∀ {result final}, policy.subject.execute inv = .ok (result, final) →
    ∃ target assignment transcript, assignmentFits call hash inv target assignment transcript ∧
      preserves plan inv result final target assignment transcript

def rejected : Prop :=
  ∀ {plan call hash inv target assignment transcript}, certifiedBytes plan call →
    policy.subject.admissible inv → ∀ {reason}, policy.subject.execute inv = .error reason →
    ¬ assignmentFits call hash inv target assignment transcript

def progress : Prop :=
  ∀ {plan call inv}, certifiedBytes plan call → ∀ hash, policy.subject.admissible inv →
    policy.subject.specification.enabled inv.context inv.inputs inv.state →
    ∃ target assignment transcript, assignmentFits call hash inv target assignment transcript

def public_transcript : Prop :=
  ∀ {plan call hash left first a xs}, certifiedBytes plan call →
    ∀ {right second b ys}, policy.subject.admissible left → policy.subject.admissible right →
    policy.subject.publicEquivalent left right →
    assignmentFits call hash left first a xs → assignmentFits call hash right second b ys →
    policy.subject.execute left = policy.subject.execute right ∧ xs = ys

end Noctium.BoundedScalarsPolicyModel
