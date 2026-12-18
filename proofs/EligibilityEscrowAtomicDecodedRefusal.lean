import proofs.EligibilityEscrowAtomicDecoded
import proofs.EligibilityEscrowLinkedAdequacy

namespace Noctium.EligibilityEscrowAtomicDecodedRefusal

open Verification
open EligibilityEscrowAtomicDecoded (commit_iff_decoded snapshot)
open EligibilityEscrowAtomicPair (commit_fresh_iff pair)
open EligibilityEscrowAuthenticated (Child)
open EligibilityEscrowCompositionProof (attempt observedCredit)
open EligibilityEscrowLinkedAdequacy (OmitsChildTarget redirected_child_refutes_targetless_progress)
open EligibilityEscrowLinkedFunctional (Run Scope)
open EligibilityEscrowPair (Artifacts Verified expectedChild submit)

variable {ctx : EvalContext} {h q s child} {id : AtomicPair.IntentId}
  {spent : List AtomicPair.IntentId}

/-- Under fresh host acceptance, lack of matching checked execution rules out
a commit. The absence concerns the independently supplied child. -/
theorem commit_none_iff_no_decoded (artifacts : Artifacts) (scope : Scope ctx h q s)
    (fresh : id ∉ spent) :
    AtomicPair.commit (pair ctx q child) id Bool.true (snapshot s.before spent) = none ↔
      ¬ ∃ evidence, Verified artifacts h q s evidence ∧ child = expectedChild s q evidence := by
  constructor
  · rintro denied ⟨evidence, verified, matched⟩
    have accepted := (commit_iff_decoded (next := snapshot (s.after q) (id :: spent))
      artifacts scope fresh).mpr ⟨⟨evidence, verified, matched⟩, rfl⟩
    rw [denied] at accepted
    contradiction
  · intro noExecution
    cases committed : AtomicPair.commit (pair ctx q child) id Bool.true (snapshot s.before spent) with
    | none => rfl
    | some next => exact (noExecution ((commit_iff_decoded artifacts scope fresh).mp committed).1).elim

/-- The unchanged settlement includes both ledgers and the spent-intent list.
A successful fresh commit would extend the list. -/
theorem settle_unchanged_iff_no_decoded (artifacts : Artifacts) (scope : Scope ctx h q s)
    (fresh : id ∉ spent) :
    AtomicPair.settle (pair ctx q child) id Bool.true (snapshot s.before spent) =
        snapshot s.before spent ↔
      ¬ ∃ evidence, Verified artifacts h q s evidence ∧ child = expectedChild s q evidence := by
  constructor
  · rintro same ⟨evidence, verified, matched⟩
    have accepted := (commit_iff_decoded (next := snapshot (s.after q) (id :: spent))
      artifacts scope fresh).mpr ⟨⟨evidence, verified, matched⟩, rfl⟩
    rw [AtomicPair.settle, accepted] at same
    have spentEq : id :: spent = spent := congrArg AtomicPair.Snapshot.spent same
    have length := congrArg List.length spentEq
    simp at length
  · intro noExecution
    exact AtomicPair.unchanged (pair ctx q child)
      ((commit_none_iff_no_decoded artifacts scope fresh).mpr noExecution)

/-- The funded pilot commits with its linked child. Redirecting just the
target still passes the guard that omits this field, yet the checked pair
refuses and preserves both ledgers and every prior spent identifier. -/
theorem redirected_child_rolls_back (artifacts : Artifacts) (id : AtomicPair.IntentId)
    (spent : List AtomicPair.IntentId) (fresh : id ∉ spent) :
    ∃ ctx h q s linked redirected, Scope ctx h q s ∧
      OmitsChildTarget h q s redirected ∧
      redirected.target.length = 32 ∧ (∀ byte ∈ redirected.target, byte < 256) ∧
      redirected.target ≠ linked.target ∧ redirected.selector = linked.selector ∧
      redirected.commitment = linked.commitment ∧ redirected.beneficiary = linked.beneficiary ∧
      redirected.tag = linked.tag ∧ observedCredit (s.after q).2 = some 42 ∧
      AtomicPair.commit (pair ctx q linked) id Bool.true (snapshot s.before spent) =
        some (snapshot (s.after q) (id :: spent)) ∧
      AtomicPair.commit (pair ctx q redirected) id Bool.true (snapshot s.before spent) = none ∧
      AtomicPair.settle (pair ctx q redirected) id Bool.true (snapshot s.before spent) =
        snapshot s.before spent := by
  obtain ⟨ctx, h, q, s, linked, redirected, scope, enabled, ran, credited, length, bytes, different,
    selector, commitment, beneficiary, tag, weakened, _⟩ :=
    redirected_child_refutes_targetless_progress artifacts
  have source : submit ctx q linked s.before.1 s.before.2 = .ok (s.after q) := by
    unfold Run attempt at ran
    cases result : submit ctx q linked s.before.1 s.before.2 with
    | error _ => simp [result] at ran
    | ok after => simpa [result] using ran
  have committed : AtomicPair.commit (pair ctx q linked) id Bool.true (snapshot s.before spent) =
      some (snapshot (s.after q) (id :: spent)) :=
    (commit_fresh_iff fresh).mpr ⟨source, rfl⟩
  have noExecution : ¬ ∃ evidence, Verified artifacts h q s evidence ∧
      redirected = expectedChild s q evidence := by
    rintro ⟨evidence, _, matched⟩
    have target : linked.target = s.address.bytes := congrArg Child.target enabled.2
    exact different ((congrArg Child.target matched).trans target.symm)
  have denied := (commit_none_iff_no_decoded artifacts scope fresh).mpr noExecution
  exact ⟨ctx, h, q, s, linked, redirected, scope, weakened, length, bytes, different, selector,
    commitment, beneficiary, tag, credited, committed, denied,
    (settle_unchanged_iff_no_decoded artifacts scope fresh).mpr noExecution⟩

end Noctium.EligibilityEscrowAtomicDecodedRefusal
