import Lean
import proofs.EligibilityEscrowLinkedPrivacy

/-! A raw source error reveals whether the registry authorized before the
linked vault checked its child. Both refusals have the same supplied child,
no published claim or successor, and unchanged modeled owner ledgers. -/
namespace Noctium.EligibilityEscrowLinkedRefusal

open Verification NativeRelation EligibilityEscrowPair EligibilityEscrowAuthenticated
open EligibilityEscrowLinkedPrivacy (observe refused)
open EligibilityEscrowCompositionProof (attempt)

private def fixtureHash : Hash := fun words => scalar ((words.map Fin.val).sum)

private def fixtureContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun domain credential beneficiary => .ok (scalar (domain + credential + beneficiary)).val
  transientHash := fun words => .ok (scalar words.sum).val }

private def fixtureState : State :=
  ⟨⟨List.replicate 32 2, by simp, by simp⟩, scalar 7, scalar 33, Bool.false, scalar 42,
    .cell (NativeState.field zero)⟩

private def eligibleRequest : Request := ⟨scalar 11, scalar 7, scalar 33, scalar 9⟩
private def ineligibleRequest : Request := {eligibleRequest with credential := scalar 8}
private def linked : Child := linkedChild fixtureState eligibleRequest fixtureHash
private def mismatched : Child := {linked with commitment := 52}

private theorem fixture_agreement (request : Request) : Agreement fixtureContext fixtureHash request :=
  ⟨⟨rfl, fun d c b => by simp [fixtureContext, fixtureHash, Nat.add_comm, Nat.add_left_comm]⟩,
    rfl, rfl, rfl⟩

private def outcome (request : Request) (child : Child) : Except String Owners :=
  submit fixtureContext request child fixtureState.before.1 fixtureState.before.2

set_option maxRecDepth 6000 in
/-- Two requests differ only in the private registry credential. The supplied
child is fixed at commitment 52. The eligible request would pay with the
correct child at commitment 51. Publishing the raw errors distinguishes the
two refusals even though both composed state changes are discarded. -/
theorem linked_refusal_messages :
    ineligibleRequest.credential ≠ eligibleRequest.credential ∧
    outcome ineligibleRequest mismatched = .error "circuit constraint failed" ∧
    outcome eligibleRequest mismatched = .error "child differs from source claim or supplied call" ∧
    observe fixtureContext fixtureState ineligibleRequest mismatched = none ∧
    observe fixtureContext fixtureState eligibleRequest mismatched = none ∧
    attempt (submit fixtureContext ineligibleRequest mismatched) fixtureState.before =
      (Bool.false, fixtureState.before) ∧
    attempt (submit fixtureContext eligibleRequest mismatched) fixtureState.before =
      (Bool.false, fixtureState.before) ∧
    outcome eligibleRequest linked = .ok (publicPayout fixtureState) := by
  have left : outcome ineligibleRequest mismatched = .error "circuit constraint failed" := by
    with_unfolding_all rfl
  have right : outcome eligibleRequest mismatched =
      .error "child differs from source claim or supplied call" := by
    with_unfolding_all rfl
  exact ⟨by decide, left, right, refused left, refused right,
    attempt_error_is_atomic (operation := submit fixtureContext ineligibleRequest mismatched)
      (before := fixtureState.before) left,
    attempt_error_is_atomic (operation := submit fixtureContext eligibleRequest mismatched)
      (before := fixtureState.before) right,
    by with_unfolding_all rfl⟩

/-- The admitted observer's refusal does not determine the raw outcome, even
with canonical funded state, a shared context and oracles, and the same
opening, beneficiary, tag and supplied child on both runs. -/
theorem raw_linked_refusal_policy_rejected :
    ¬ ∀ (ctx : EvalContext) (h : Hash) (s : State) (q r : Request) (child : Child),
      Agreement ctx h q → Agreement ctx h r →
      0 < s.locked.val → s.locked.val < 2 ^ 64 →
      q.opening = r.opening → q.beneficiary = r.beneficiary → q.tag = r.tag →
      observe ctx s q child = none → observe ctx s r child = none →
      submit ctx q child s.before.1 s.before.2 = submit ctx r child s.before.1 s.before.2 := by
  intro policy
  obtain ⟨_, left, right, leftRefused, rightRefused, _, _, _⟩ := linked_refusal_messages
  have equal := policy fixtureContext fixtureHash fixtureState ineligibleRequest eligibleRequest
    mismatched (fixture_agreement ineligibleRequest) (fixture_agreement eligibleRequest)
    (by decide) (by decide) rfl rfl rfl leftRefused rightRefused
  change outcome ineligibleRequest mismatched = outcome eligibleRequest mismatched at equal
  rw [left, right] at equal
  exact (by decide : "circuit constraint failed" ≠ "child differs from source claim or supplied call")
    (Except.error.inj equal)

open Lean in
run_cmd do
  let env ← getEnv
  for root in [``linked_refusal_messages, ``raw_linked_refusal_policy_rejected] do
    unless (env.find? root).any (·.isTheorem) do throwError "missing linked refusal theorem {root}"
    let axioms ← collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"{root}: {axioms}"

end Noctium.EligibilityEscrowLinkedRefusal
