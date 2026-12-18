import proofs.EligibilityEscrowAtomicPairExamples

namespace Noctium.EligibilityEscrowAtomicPairNegative

open Verification AtomicPair NativeRelation
open EligibilityEscrowPair (Request)
open EligibilityEscrowAuthenticated (admitted fundedChild funded_child_matches registryStateFor)
open EligibilityEscrowCompositionProof (approved registry registryBefore registryInputs testContext)
open EligibilityEscrowAtomicPair (Owners pair)
open EligibilityEscrowAtomicPairExamples (before identifier paid)

private def request : Request := ⟨scalar 11, scalar 7, scalar 33, scalar 9⟩

private def fundedPair := pair testContext request fundedChild

private theorem stages_payout :
    fundedPair.first before.caller = some (approved, paid.caller) := by
  with_unfolding_all rfl

private def differentRegistration : Owners :=
  { before with callee := registryStateFor 8 33 Bool.false }

/-- The vault stages its full payout and the call matches the intended child.
Registry authorization fails on the different stored beneficiary. Both
entering ledgers and the spent list survive the refusal. -/
theorem late_registry_failure :
    identifier ∉ differentRegistration.spent ∧
    fundedPair.first differentRegistration.caller = some (approved, paid.caller) ∧
    admitted testContext 11 7 33 approved fundedChild = Bool.true ∧
    registry.run testContext registryInputs differentRegistration.callee =
      .error "state transition guard failed" ∧
    fundedPair.second approved differentRegistration.callee = none ∧
    commit fundedPair identifier Bool.true differentRegistration = none ∧
    settle fundedPair identifier Bool.true differentRegistration = differentRegistration := by
  have fresh : identifier ∉ differentRegistration.spent := by decide
  have ran : registry.run testContext registryInputs differentRegistration.callee =
      .error "state transition guard failed" := by
    with_unfolding_all rfl
  have second : fundedPair.second approved differentRegistration.callee = none := by
    change (if admitted testContext 11 7 33 approved fundedChild = Bool.true then
      (registry.run testContext registryInputs differentRegistration.callee).toOption.map Prod.snd
      else none) = none
    rw [funded_child_matches, ite_eq_left rfl, ran]
    rfl
  have failed : commit fundedPair identifier Bool.true differentRegistration = none := by
    have first : fundedPair.first differentRegistration.caller = some (approved, paid.caller) :=
      stages_payout
    simp [commit, guard, fresh, first, second]
  exact ⟨fresh, stages_payout, funded_child_matches, ran, second, failed, unchanged _ failed⟩

private def alreadySpent : Owners := {before with spent := identifier :: before.spent}

/-- Both source calls succeed from the same entering ledgers with a fresh ID.
Prepending only that identifier to the spent list blocks the pair before any
ledger or replay metadata changes. -/
theorem spent_intent_refused :
    commit fundedPair identifier Bool.true before = some paid ∧
    commit fundedPair identifier Bool.true alreadySpent = none ∧
    settle fundedPair identifier Bool.true alreadySpent = alreadySpent := by
  have second : fundedPair.second approved before.callee = some paid.callee := by
    change (if admitted testContext 11 7 33 approved fundedChild = Bool.true then
      (registry.run testContext registryInputs registryBefore).toOption.map Prod.snd
      else none) = some paid.callee
    rw [funded_child_matches, ite_eq_left rfl, EligibilityEscrowCompositionProof.registry_authorizes]
    rfl
  have paidFromFresh : commit fundedPair identifier Bool.true before = some paid :=
    (committed _).mpr ⟨rfl, by decide, rfl, approved, stages_payout, second⟩
  have refused : commit fundedPair identifier Bool.true alreadySpent = none := by
    simp [commit, guard, alreadySpent]
  exact ⟨paidFromFresh, refused, unchanged _ refused⟩

end Noctium.EligibilityEscrowAtomicPairNegative
