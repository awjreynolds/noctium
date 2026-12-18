import proofs.EligibilityEscrowLinkedFunctional

namespace Noctium.EligibilityEscrowLinkedAdequacy

open Verification NativeRelation EligibilityEscrowPair EligibilityEscrowAuthenticated
open EligibilityEscrowLinkedFunctional
open EligibilityEscrowCompositionProof (observedCredit)

abbrev Guard := Hash → Request → State → Child → Prop

/-- These two obligations use the linked functional scope, run and payout
unchanged. Only the enabled predicate varies in the negative controls. -/
def GuardProgress (enabled : Guard) : Prop :=
  ∀ ctx h q s child, Scope ctx h q s → enabled h q s child →
    Run ctx q s child = (Bool.true, s.after q)

def GuardNonvacuity (enabled : Guard) : Prop :=
  ∃ ctx h q s child, Scope ctx h q s ∧ enabled h q s child ∧
    Run ctx q s child = (Bool.true, s.after q) ∧ Postcondition s (s.after q)

theorem reviewed_guard_satisfies_both (artifacts : Artifacts) :
    GuardProgress Enabled ∧ GuardNonvacuity Enabled := by
  let proof := functional artifacts
  exact ⟨proof.progress, proof.nonvacuity⟩

/-- A mutant asks for zero locked funding in the funded linked scope. -/
def RequiresZeroFunding : Guard := fun h q s child =>
  Enabled h q s child ∧ s.locked.val = 0

private theorem zeroFundingOutsideScope {ctx h q s child}
    (scope : Scope ctx h q s) (enabled : RequiresZeroFunding h q s child) : False :=
  (Nat.ne_of_gt scope.positive) enabled.2

theorem impossible_guard_progress_is_vacuous : GuardProgress RequiresZeroFunding := by
  intro ctx h q s child scope enabled
  exact (zeroFundingOutsideScope scope enabled).elim

theorem impossible_guard_invalidates_nonvacuity : ¬ GuardNonvacuity RequiresZeroFunding := by
  rintro ⟨ctx, h, q, s, child, scope, enabled, _, _⟩
  exact zeroFundingOutsideScope scope enabled

/-- The checked 42-unit payout gives a scoped execution that the mutant
excludes. An empty enabled domain is a property of the mutant guard. -/
theorem impossible_guard_excludes_funded_witness (artifacts : Artifacts) :
    ∃ ctx h q s child, Scope ctx h q s ∧ Enabled h q s child ∧
      Run ctx q s child = (Bool.true, s.after q) ∧
      observedCredit (s.after q).2 = some 42 ∧ ¬ RequiresZeroFunding h q s child := by
  obtain ⟨ctx, h, q, s, child, scope, eligible, committed, _, credited⟩ := funded_witness artifacts
  exact ⟨ctx, h, q, s, child, scope, eligible, committed, credited, zeroFundingOutsideScope scope⟩

/-- Model the guard that checks all child fields except the target. The
replacement affects only this predicate. Execution still receives the
independently supplied child. -/
def OmitsChildTarget : Guard := fun h q s child =>
  Enabled h q s {child with target := s.address.bytes}

theorem omitted_child_target_preserves_nonvacuity (artifacts : Artifacts) :
    GuardNonvacuity OmitsChildTarget := by
  obtain ⟨ctx, h, q, s, child, scope, enabled, committed, post, _⟩ := funded_witness artifacts
  have correctTarget : OmitsChildTarget h q s child :=
    ⟨enabled.1, congrArg (fun supplied : Child => {supplied with target := s.address.bytes}) enabled.2⟩
  exact ⟨ctx, h, q, s, child, scope, correctTarget, committed, post⟩

private def otherTarget (current : List Nat) : List Nat :=
  if current = List.replicate 32 0 then List.replicate 32 1 else List.replicate 32 0

private theorem otherTarget_is_valid (current : List Nat) :
    (otherTarget current).length = 32 ∧
      (∀ byte ∈ otherTarget current, byte < 256) ∧ otherTarget current ≠ current := by
  by_cases same : current = List.replicate 32 0
  · rw [otherTarget, ite_eq_left same, same]
    exact ⟨rfl, by simp, by decide⟩
  · rw [otherTarget, ite_eq_right same]
    exact ⟨rfl, by simp, Ne.symm same⟩

/-- Redirect the actual authorized child to a different well-formed address,
keeping selector, commitment and both ordered arguments. The weakened
guard admits it and the linked evaluator refuses it, retaining both owners. -/
theorem redirected_child_refutes_targetless_progress (artifacts : Artifacts) :
    ∃ ctx h q s linked redirected, Scope ctx h q s ∧ Enabled h q s linked ∧
      Run ctx q s linked = (Bool.true, s.after q) ∧ observedCredit (s.after q).2 = some 42 ∧
      redirected.target.length = 32 ∧ (∀ byte ∈ redirected.target, byte < 256) ∧
      redirected.target ≠ linked.target ∧
      redirected.selector = linked.selector ∧ redirected.commitment = linked.commitment ∧
      redirected.beneficiary = linked.beneficiary ∧ redirected.tag = linked.tag ∧
      OmitsChildTarget h q s redirected ∧ Run ctx q s redirected = (Bool.false, s.before) := by
  obtain ⟨ctx, h, q, s, child, scope, enabled, committed, _, credited⟩ := funded_witness artifacts
  let redirected := {child with target := otherTarget s.address.bytes}
  obtain ⟨length, bytes, different⟩ := otherTarget_is_valid s.address.bytes
  have genuineTarget : child.target = s.address.bytes := congrArg Child.target enabled.2
  have targetChanged : redirected.target ≠ child.target := by
    rw [genuineTarget]
    exact different
  have weakened : OmitsChildTarget h q s redirected := by
    refine ⟨enabled.1, ?_⟩
    exact congrArg (fun supplied : Child => {supplied with target := s.address.bytes}) enabled.2
  have rejected : ¬ Enabled h q s redirected := by
    intro admitted
    exact different (congrArg Child.target admitted.2)
  exact ⟨ctx, h, q, s, child, redirected, scope, enabled, committed, credited,
    length, bytes, targetChanged, rfl, rfl, rfl, rfl, weakened, refusal artifacts scope rejected⟩

theorem omitted_child_target_invalidates_progress (artifacts : Artifacts) :
    ¬ GuardProgress OmitsChildTarget := by
  intro claimed
  obtain ⟨ctx, h, q, s, _, redirected, scope, _, _, _, _, _, _, _, _, _, _, enabled, refused⟩ :=
    redirected_child_refutes_targetless_progress artifacts
  have demanded := claimed ctx h q s redirected scope enabled
  have contradiction := congrArg Prod.fst (refused.symm.trans demanded)
  exact Bool.false_ne_true contradiction

/-- The impossible guard passes the implication alone. The targetless
guard still has a funded witness. Each fails the other obligation. -/
theorem guard_mutations_fail_distinct_obligations (artifacts : Artifacts) :
    GuardProgress RequiresZeroFunding ∧ ¬ GuardNonvacuity RequiresZeroFunding ∧
      GuardNonvacuity OmitsChildTarget ∧ ¬ GuardProgress OmitsChildTarget :=
  ⟨impossible_guard_progress_is_vacuous, impossible_guard_invalidates_nonvacuity,
    omitted_child_target_preserves_nonvacuity artifacts, omitted_child_target_invalidates_progress artifacts⟩

end Noctium.EligibilityEscrowLinkedAdequacy
