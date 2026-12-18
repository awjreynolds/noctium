import proofs.BoundedScalarsOperation

/-! Relate the registered policy's invocation domain to the decoded call.
The caller still authenticates the supplied state and certifies both byte
strings. This model excludes host encoding, proof verification and finality. -/
namespace Noctium.BoundedScalarsPolicyBridge

open Verification NativeRelation BoundedScalarsVerification
open BoundedScalarsOperation (certifiedBytes Execution)
open BoundedScalarsRelation (streams)

/-- Bind the arbitrary assignment to the invocation's ordered private operands,
public expected value and actual prior cell. No source success or enabledness
assumption enters the native relation. -/
def Accepted (call : ArtifactBytes.Bytes) (hash : Hash) (inv : Invocation)
    (decoded : NativeRelationJson.ScalarCall) (w : Assignment) (groups : List (List Scalar)) : Prop :=
  BoundedScalarsOperation.decode call = .ok decoded ∧
  ∃ (input : Inputs) (total : Nat),
    inv.inputs = inputEnvironment input ∧ inv.state = state total ∧
    CircuitSatisfies hash decoded.body (streams input.expected input.left input.right total) w groups

/-- The internal result, exact state successor and public Impact transcript
belong to the same invocation. No committed return carries the internal result. -/
def OutcomeMatches (plan : ArtifactBytes.Bytes) (inv : Invocation)
    (outputs : EvalEnv) (after : LedgerState) (decoded : NativeRelationJson.ScalarCall)
    (w : Assignment) (groups : List (List Scalar)) : Prop :=
  policy.subject.specification.postcondition inv.context inv.inputs inv.state outputs after ∧
  policy.subject.specification.invariant after ∧
  decoded.arguments = [] ∧ decoded.body.returns w = [] ∧
  ∃ input, inv.inputs = inputEnvironment input ∧ inv.state = state 0 ∧
    outputs = [("result", .uint 510 input.expected)] ∧ after = state input.expected ∧
    Execution plan input 0 groups

private theorem input_unique {a b : Inputs} (eq : inputEnvironment a = inputEnvironment b) : a = b := by
  cases a
  cases b
  simpa [inputEnvironment] using eq

private theorem state_unique {a b : Nat} (eq : state a = state b) : a = b := by
  simpa [state] using congrArg LedgerState.cells eq

variable {plan call : ArtifactBytes.Bytes} {hash : Hash} {inv : Invocation}
  {decoded : NativeRelationJson.ScalarCall} {w : Assignment} {groups : List (List Scalar)}

theorem soundness (checked : certifiedBytes plan call) (admitted : policy.subject.admissible inv)
    (accepted : Accepted call hash inv decoded w groups) :
    ∃ outputs after, policy.subject.execute inv = .ok (outputs, after) ∧
      OutcomeMatches plan inv outputs after decoded w groups := by
  obtain ⟨parsed, input, total, inputsEq, beforeEq, sat⟩ := accepted
  obtain ⟨⟨old, ht, oldEq⟩, ctxEq, supplied, suppliedEq, he, hl, hr⟩ := admitted
  have inputs := input_unique (suppliedEq.symm.trans inputsEq)
  have prior := state_unique (oldEq.symm.trans beforeEq)
  subst supplied old
  obtain ⟨_, zero, ran, post, args, returns, executed⟩ :=
    BoundedScalarsOperation.soundness plan call checked hash input total he hl hr ht
      decoded parsed w groups sat
  subst total
  refine ⟨_, _, ?_, ?_, ⟨input.expected, he, rfl⟩, args, returns,
    input, inputsEq, beforeEq, rfl, rfl, executed⟩
  · rw [Subject.execute, ctxEq, inputsEq, beforeEq]
    exact ran
  · rw [ctxEq, inputsEq, beforeEq]
    exact post

theorem completeness (checked : certifiedBytes plan call) (hash : Hash)
    (admitted : policy.subject.admissible inv) {outputs : EvalEnv} {after : LedgerState}
    (ran : policy.subject.execute inv = .ok (outputs, after)) :
    ∃ decoded w groups, Accepted call hash inv decoded w groups ∧
      OutcomeMatches plan inv outputs after decoded w groups := by
  obtain ⟨⟨total, ht, beforeEq⟩, ctxEq, input, inputsEq, he, hl, hr⟩ := admitted
  rw [Subject.execute, ctxEq, inputsEq, beforeEq] at ran
  obtain ⟨resultEq, afterEq, zero, target, assignment, transcript, parsed, args, sat, returns, executed⟩ :=
    BoundedScalarsOperation.completeness plan call checked hash input total he hl hr ht outputs after ran
  subst total
  refine ⟨target, assignment, transcript, ⟨parsed, input, 0, inputsEq, beforeEq, sat⟩,
    ?_, ⟨input.expected, he, afterEq⟩, args, returns, input, inputsEq, beforeEq,
    resultEq, afterEq, executed⟩
  rw [ctxEq, inputsEq, beforeEq]
  exact (functional.preservation _ _ _ _ _ ⟨0, ht, rfl⟩ ⟨rfl, input, rfl, he, hl, hr⟩ ran).1

/-- A failed admitted source execution rules out every satisfying assignment,
including ones supplied independently of the witness generator. -/
theorem rejected (checked : certifiedBytes plan call) (admitted : policy.subject.admissible inv)
    {reason : String} (failed : policy.subject.execute inv = .error reason) :
    ¬ Accepted call hash inv decoded w groups := by
  intro accepted
  obtain ⟨_, _, success, _⟩ := soundness checked admitted accepted
  rw [failed] at success
  contradiction

theorem progress (checked : certifiedBytes plan call) (hash : Hash)
    (admitted : policy.subject.admissible inv)
    (enabled : policy.subject.specification.enabled inv.context inv.inputs inv.state) :
    ∃ decoded w groups, Accepted call hash inv decoded w groups := by
  obtain ⟨_, _, ran⟩ := functional.progress _ _ _ admitted.1 admitted.2 enabled
  obtain ⟨target, assignment, transcript, accepted, _⟩ := completeness checked hash admitted ran
  exact ⟨target, assignment, transcript, accepted⟩

/-- Successful decoded calls agree on the ordered public groups whenever
the registered policy identifies their public inputs and starting state.
This observer excludes failure signals, proofs, timing and host traffic. -/
theorem public_transcript (checked : certifiedBytes plan call)
    {other : Invocation} {right : NativeRelationJson.ScalarCall}
    {otherW : Assignment} {otherGroups : List (List Scalar)}
    (leftDomain : policy.subject.admissible inv)
    (rightDomain : policy.subject.admissible other)
    (equivalent : policy.subject.publicEquivalent inv other)
    (leftAccepted : Accepted call hash inv decoded w groups)
    (rightAccepted : Accepted call hash other right otherW otherGroups) :
    policy.subject.execute inv = policy.subject.execute other ∧ groups = otherGroups := by
  obtain ⟨out, next, leftRan, _, _, _, _, a, _, _, _, first, leftVM⟩ :=
    soundness checked leftDomain leftAccepted
  obtain ⟨otherOut, otherNext, rightRan, _, _, _, _, b, _, _, _, second, rightVM⟩ :=
    soundness checked rightDomain rightAccepted
  have same := privacy inv other leftDomain rightDomain equivalent trivial
    ⟨⟨out, next, leftRan⟩, ⟨otherOut, otherNext, rightRan⟩⟩
  have states := congrArg Prod.snd (Except.ok.inj (leftRan.symm.trans (same.trans rightRan)))
  have expected := state_unique (first.symm.trans (states.trans second))
  exact ⟨same, leftVM.transcript.trans (by rw [expected, rightVM.transcript])⟩

end Noctium.BoundedScalarsPolicyBridge
