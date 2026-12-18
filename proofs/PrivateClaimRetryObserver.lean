import proofs.PrivateClaimNativeHistory
import proofs.PrivateClaimNativePrivacy

namespace Noctium.PrivateClaimRetryObserver

open PrivateClaimProofs PrivateClaimLowering PrivateClaimNativeState PrivateClaimNativeHistory
open Verification Verification.NativeRelation

/-- Proposed public source outcome. A successful call exposes its outputs and
resulting state. Every source error projects to the same refusal. -/
def observe : Outcome → Option (EvalEnv × LedgerState)
  | .ok result => some result
  | .error _ => none

/-- A retry of a spent key has the same refusal for every private witness,
even if the circuit rejects one witness before the map check. -/
theorem linked_retry_observation {ctx : EvalContext} {hash : Hash}
    (agreement : HashAgreement ctx hash)
    {a : Artifacts} {first left right : Inputs} {before next final : Frame}
    (accepted : Step a hash first before next) (history : History a hash next final)
    (leftKey : left.nullifier = first.nullifier) (rightKey : right.nullifier = first.nullifier) :
    observe (claimEntry.run ctx (inputEnvironment left.source) final.source) = none ∧
    observe (claimEntry.run ctx (inputEnvironment right.source) final.source) = none := by
  rw [source_retry agreement accepted history leftKey, source_retry agreement accepted history rightKey]
  exact ⟨rfl, rfl⟩

private def context : EvalContext :=
  {fixtureContext with poseidon2 := fun domain left _ => .ok (if domain == 3 then left else 0)}

private theorem agreement : HashAgreement context sampleHash := by
  refine ⟨rfl, ?_⟩
  intro domain left right
  change Except.ok (if domain.val == 3 then left.val else 0) =
    Except.ok (if domain.val == 3 then left else zero).val
  split <;> rfl

private def good := sample 1
private def bad : Inputs := {good with secret := zero}
private def spent : Frame := ⟨zero, zero, [(scalar 2, Bool.true), (one, Bool.true)]⟩
private def empty : Frame := ⟨zero, zero, []⟩

private def goodRun (f : Frame) := claimEntry.run context (inputEnvironment good.source) f.source
private def badRun (f : Frame) := claimEntry.run context (inputEnvironment bad.source) f.source

/-- After two accepted decoded executions, changing only the retry secret
changes the source diagnostic while both public projections are refusals. -/
theorem linked_diagnostics_distinguish (a : Artifacts) :
    History a sampleHash empty spent ∧
    PrivateClaimNativePrivacy.publicEquivalent good bad ∧ good.secret ≠ bad.secret ∧
    goodRun spent = .error "state map key already present" ∧
    badRun spent = .error "circuit constraint failed" ∧
    observe (goodRun spent) = observe (badRun spent) ∧ goodRun spent ≠ badRun spent := by
  obtain ⟨first, second, links, _, _⟩ := nonempty_history a
  have retry := linked_retry_observation agreement first (.step second (.empty spent))
    (left := good) (right := bad) rfl rfl
  have goodError : goodRun spent = .error "state map key already present" := by
    with_unfolding_all rfl
  have badError : badRun spent = .error "circuit constraint failed" := by
    with_unfolding_all rfl
  refine ⟨links, ⟨rfl, rfl, rfl⟩, by decide, goodError, badError, retry.1.trans retry.2.symm, ?_⟩
  rw [goodError, badError]
  intro same
  exact (by decide : "state map key already present" ≠ "circuit constraint failed")
    (Except.error.inj same)

/-- Refusal remains observable. Equal public inputs alone do not imply equal
projected outcomes on a fresh key that one witness proves and the other fails. -/
theorem fresh_decision_distinguishes :
    PrivateClaimNativePrivacy.publicEquivalent good bad ∧
    observe (goodRun empty) =
      some ([("nullifier", .native 1)], state 0 0 [(1, Bool.true)]) ∧
    observe (badRun empty) = none ∧
    observe (goodRun empty) ≠ observe (badRun empty) := by
  have goodResult : observe (goodRun empty) =
      some ([("nullifier", .native 1)], state 0 0 [(1, Bool.true)]) := by
    with_unfolding_all rfl
  have badResult : observe (badRun empty) = none := by with_unfolding_all rfl
  refine ⟨⟨rfl, rfl, rfl⟩, goodResult, badResult, ?_⟩
  rw [goodResult, badResult]
  simp

/-- Replacing the registered scope with all outcomes fails for the original
source observer, even on equivalent admissible calls. -/
theorem raw_all_outcomes_fails (a : Artifacts) :
    ¬ PrivacyCorrect PrivateClaimVerification.subject
      {PrivateClaimVerification.policy.privacy with scope := .allOutcomes} := by
  let left := PrivateClaimNativePrivacy.invocation context good spent.root spent.campaign spent.entries
  let right := PrivateClaimNativePrivacy.invocation context bad spent.root spent.campaign spent.entries
  have invariant : StateInvariant fixtureContext spent.root.val spent.campaign.val
      (sourceValues spent.entries) := by
    exact recorded_state_preserves_invariant fixtureContext 0 0 2 [(1, Bool.true)] (by decide)
      (recorded_state_preserves_invariant fixtureContext 0 0 1 [] (by decide)
        (initial_state_invariant fixtureContext 0 0 (by decide) (by decide)))
  obtain ⟨_, publicEq, _, _, _, _, rawNe⟩ := linked_diagnostics_distinguish a
  intro allOutcomes
  apply rawNe
  exact allOutcomes left right
    (PrivateClaimNativePrivacy.admitted_source context sampleHash agreement good _ _ _ invariant)
    (PrivateClaimNativePrivacy.admitted_source context sampleHash agreement bad _ _ _ invariant)
    (PrivateClaimNativePrivacy.source_equivalent context good bad _ _ _ publicEq)
    trivial trivial

end Noctium.PrivateClaimRetryObserver
