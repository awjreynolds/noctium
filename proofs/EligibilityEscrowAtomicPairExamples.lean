import proofs.EligibilityEscrowAtomicPair
import proofs.EligibilityEscrowLinkedFunctional

namespace Noctium.EligibilityEscrowAtomicPairExamples

open Verification NativeRelation AtomicPair EligibilityEscrowPair EligibilityEscrowAuthenticated
open EligibilityEscrowCompositionProof (attempt observedCredit)
open EligibilityEscrowLinkedFunctional (Enabled Postcondition Run Scope)
open EligibilityEscrowAtomicPair (pair commit_fresh_iff source_success_iff)

private def word (n : Nat) : List Nat := n :: List.replicate 31 0

private def fixtureHash : Hash := fun values => scalar ((values.map Fin.val).sum)

private def context : EvalContext :=
  { modulus := Field.modulus
    poseidon2 := fun domain credential beneficiary => .ok (scalar (domain + credential + beneficiary)).val
    transientHash := fun values => .ok (scalar values.sum).val }

private def funded : State :=
  ⟨⟨word 2, by decide, by decide⟩, scalar 7, scalar 33, Bool.false, scalar 42,
    .cell (NativeState.field zero)⟩

private def request : Request := ⟨scalar 11, scalar 7, scalar 33, scalar 9⟩

def identifier : IntentId := word 41

def before : Snapshot LedgerState LedgerState :=
  ⟨funded.before.2, funded.before.1, [word 40]⟩

def paid : Snapshot LedgerState LedgerState :=
  ⟨vaultStateAfterFor (word 2) 42 7, registryStateFor 7 33 Bool.true, [identifier, word 40]⟩

private theorem scope : Scope context fixtureHash request funded :=
  ⟨⟨⟨rfl, fun d c b => by simp [context, fixtureHash, Nat.add_comm, Nat.add_left_comm]⟩,
    rfl, rfl, rfl⟩, by decide, by decide⟩

private theorem funded_enabled : Enabled fixtureHash request funded fundedChild :=
  ⟨⟨rfl, rfl, rfl, rfl, by decide, by decide⟩, rfl⟩

private theorem source_paid (artifacts : Artifacts) :
    Run context request funded fundedChild = (Bool.true, (paid.callee, paid.caller)) :=
  EligibilityEscrowLinkedFunctional.progress artifacts scope funded_enabled

private def crossed : Child := {fundedChild with target := word 3}

private theorem source_crossed (artifacts : Artifacts) :
    Run context request funded crossed = (Bool.false, (before.callee, before.caller)) := by
  apply EligibilityEscrowLinkedFunctional.refusal artifacts scope
  intro enabled
  have targets := congrArg Child.target enabled.2
  exact (by decide : word 3 ≠ word 2) targets

private theorem source_replay (artifacts : Artifacts) (retry : Request) (supplied : Child) :
    attempt (submit context retry supplied) (paid.callee, paid.caller) =
      (Bool.false, (paid.callee, paid.caller)) :=
  EligibilityEscrowLinkedFunctional.replay_refused artifacts scope (source_paid artifacts) retry supplied

private theorem source_success (artifacts : Artifacts) :
    submit context request fundedChild before.callee before.caller = .ok (paid.callee, paid.caller) := by
  have committed := source_paid artifacts
  change attempt (submit context request fundedChild) (before.callee, before.caller) =
    (Bool.true, (paid.callee, paid.caller)) at committed
  cases evaluated : submit context request fundedChild before.callee before.caller <;>
    simp [attempt, evaluated] at committed ⊢
  exact committed

/-- Vault release is the caller. Registry authorization is the callee. One
fresh accepted intent installs the complete paid ledgers and prepends its ID. -/
theorem funded_transition (artifacts : Artifacts) :
    commit (pair context request fundedChild) identifier Bool.true before = some paid ∧
    Postcondition funded (paid.callee, paid.caller) ∧ observedCredit paid.caller = some 42 := by
  have fresh : identifier ∉ before.spent := by decide
  exact ⟨(commit_fresh_iff fresh).mpr ⟨source_success artifacts, rfl⟩,
    (EligibilityEscrowLinkedFunctional.preservation artifacts scope (source_paid artifacts)).2,
    rfl⟩

private theorem refuse {q : Request} {child : Child} {owners : Snapshot LedgerState LedgerState}
    {id : IntentId} (failed : attempt (submit context q child) (owners.callee, owners.caller) =
      (Bool.false, (owners.callee, owners.caller))) :
    commit (pair context q child) id Bool.true owners = none ∧
      settle (pair context q child) id Bool.true owners = owners := by
  have empty : commit (pair context q child) id Bool.true owners = none := by
    cases result : commit (pair context q child) id Bool.true owners with
    | none => rfl
    | some next =>
      have called := (source_success_iff owners next.callee next.caller).mpr
        (((committed _).mp result).2.2.2)
      simp [attempt, called] at failed
  exact ⟨empty, unchanged _ empty⟩

/-- The vault successfully stages the payout, but the supplied child points
at a different registry. The accepted host bit installs neither ledger. -/
theorem crossed_target (artifacts : Artifacts) :
    (∃ claim, (pair context request crossed).first before.caller = some (claim, paid.caller)) ∧
    commit (pair context request crossed) identifier Bool.true before = none ∧
    settle (pair context request crossed) identifier Bool.true before = before := by
  obtain ⟨claim, proposed, _⟩ :=
    (source_success_iff before paid.callee paid.caller).mp (source_success artifacts)
  exact ⟨⟨claim, proposed⟩, refuse (source_crossed artifacts)⟩

/-- Even a fresh identifier with an accepted host bit cannot pay from the
returned ledgers. The failure preserves both owners and the entire spent list. -/
theorem fresh_replay_refused (artifacts : Artifacts) (retry : Request) (supplied : Child)
    (id : IntentId) (fresh : id ∉ paid.spent) :
    commit (pair context retry supplied) id Bool.true paid = none ∧
    settle (pair context retry supplied) id Bool.true paid = paid ∧
    id ∉ (settle (pair context retry supplied) id Bool.true paid).spent := by
  obtain ⟨blocked, same⟩ := refuse (id := id) (source_replay artifacts retry supplied)
  refine ⟨blocked, same, ?_⟩
  simpa only [same] using fresh

end Noctium.EligibilityEscrowAtomicPairExamples
