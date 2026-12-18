import proofs.EligibilityEscrowAtomicPair
import proofs.EligibilityEscrowLinkedFunctional

namespace Noctium.EligibilityEscrowAtomicDecoded

open Verification
open EligibilityEscrowAuthenticated (Child)
open EligibilityEscrowAtomicPair (pair commit_fresh_iff)
open EligibilityEscrowLinkedFunctional (Enabled Run Scope success_iff)
open EligibilityEscrowPair (Artifacts Evidence Owners Request State Verified expectedChild linkedChild
  native_successors submit verified_iff)
open EligibilityEscrowCompositionProof (attempt)

/-- Source results list the registry first. AtomicPair's caller is the vault. -/
def snapshot (owners : Owners) (spent : List AtomicPair.IntentId) :
    AtomicPair.Snapshot LedgerState LedgerState :=
  ⟨owners.2, owners.1, spent⟩

private theorem source_attempt_iff {ctx : EvalContext} {q : Request} {s : State} {child : Child}
    (after : Owners) :
    submit ctx q child s.before.1 s.before.2 = .ok after ↔
      Run ctx q s child = (Bool.true, after) := by
  unfold Run attempt
  cases submitted : submit ctx q child s.before.1 s.before.2 <;> simp

private theorem decoded_iff_enabled {h q s child} (artifacts : Artifacts) :
    (∃ evidence, Verified artifacts h q s evidence ∧ child = expectedChild s q evidence) ↔
      Enabled h q s child := by
  have childExact (evidence : Evidence) (verified : Verified artifacts h q s evidence) :
      expectedChild s q evidence = linkedChild s q h := by
    have decoded := (EscrowVaultOperation.preservation artifacts.vaultChecked
      h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp verified.release
    simp only [expectedChild, linkedChild, decoded.2.2.1]
  rw [Enabled, ← verified_iff artifacts h q s]
  constructor
  · rintro ⟨evidence, verified, matched⟩
    exact ⟨⟨evidence, verified⟩, matched.trans (childExact evidence verified)⟩
  · rintro ⟨⟨evidence, verified⟩, matched⟩
    exact ⟨evidence, verified, matched.trans (childExact evidence verified).symm⟩

variable {ctx : EvalContext} {h q s child} {id : AtomicPair.IntentId}
  {spent : List AtomicPair.IntentId} {next : AtomicPair.Snapshot LedgerState LedgerState}

/-- In the funded linked scope, fresh host acceptance commits exactly when
the checked artifact relations have a successful execution for the supplied
child. The result fixes both source ledgers and the spent-intent list.
Host authentication of installed calls and intent remains an AtomicPair premise. -/
theorem commit_iff_decoded (artifacts : Artifacts) (scope : Scope ctx h q s)
    (fresh : id ∉ spent) :
    AtomicPair.commit (pair ctx q child) id Bool.true (snapshot s.before spent) = some next ↔
      (∃ evidence, Verified artifacts h q s evidence ∧ child = expectedChild s q evidence) ∧
      next = snapshot (s.after q) (id :: spent) := by
  rcases next with ⟨caller, callee, spentAfter⟩
  rw [commit_fresh_iff fresh]
  change (submit ctx q child s.before.1 s.before.2 = .ok (callee, caller) ∧
    spentAfter = id :: spent) ↔ _
  rw [source_attempt_iff, success_iff artifacts scope, ← decoded_iff_enabled artifacts]
  cases post : s.after q
  simp [snapshot, and_assoc, and_left_comm, and_comm]

/-- Recover the two exact native successors and the registry's decoded
Impact execution from the same verified evidence used in the commit. The
vault's checked plan evaluation and native run are in Verified.release. -/
theorem committed_decoded_successors (artifacts : Artifacts) (scope : Scope ctx h q s)
    (fresh : id ∉ spent)
    (committed : AtomicPair.commit (pair ctx q child) id Bool.true (snapshot s.before spent) =
      some next) :
    ∃ evidence, Verified artifacts h q s evidence ∧ child = expectedChild s q evidence ∧
      evidence.registryAfter = EligibilityRegistryImpact.successor s.registered s.registeredTag s.used ∧
      evidence.vaultAfter =
        EscrowVaultPayout.successor s.frame s.locked Verification.NativeRelation.zero q.beneficiary ∧
      EligibilityRegistryOperation.Execution artifacts.registryPlan s.registered s.registeredTag
        s.used evidence.groups ∧
      next = snapshot (s.after q) (id :: spent) := by
  obtain ⟨⟨evidence, verified, matched⟩, sourceState⟩ :=
    (commit_iff_decoded artifacts scope fresh).mp committed
  obtain ⟨_, registryState, vaultState, _, _, _, registryRun⟩ :=
    native_successors scope.agreement verified
  exact ⟨evidence, verified, matched, registryState, vaultState, registryRun, sourceState⟩

end Noctium.EligibilityEscrowAtomicDecoded
