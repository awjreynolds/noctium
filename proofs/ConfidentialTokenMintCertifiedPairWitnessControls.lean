import proofs.ConfidentialTokenMintCertifiedPair

/-! The caller and mint evaluators take separate witness records. The staged
output passed between pair branches is the public Claim. The coordinator also
checks equality of the private shared arguments. The fixture uses deterministic
hash and curve models and does not attest provenance or transcript privacy. -/
namespace OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.WitnessControls

open Noctium Noctium.Verification AtomicPair
open ConfidentialTokenMintInputCompleteness (Inputs)
open ConfidentialTokenMintCaller (Claim run)
open ConfidentialTokenMintPair (agrees matchesClaim)
open ConfidentialTokenMintPairExamples (ctx intent request inputs identifier before after claim)
open ConfidentialTokenMintRunExamples (expectedOutputs)
open ConfidentialTokenMintSupply (mintEntry mintCircuitOutputs mintPendingCiphertext)
open ConfidentialTokenMintNativeMeaning (ValidDigest)
open Controls (certified expected operations)

private def word (n : Nat) : List Nat := n :: List.replicate 31 0

/-- Change the two mint randomness outputs for seed 18. Seed zero produces
a zero balance scalar and exercises the mint circuit's nonzero check. -/
private def seedContext : EvalContext :=
  {ctx with persistentHash32 := fun bytes =>
    if bytes.length == 128 then
      match bytes[0]?, bytes[39]? with
      | some 18, some 98 => .ok (word 4)
      | some 18, some 109 => .ok (word 5)
      | some 0, some 98 => .ok (word 0)
      | _, _ => ctx.persistentHash32 bytes
    else ctx.persistentHash32 bytes}

private def otherSeed : Inputs := {inputs with seed := word 18}
private def zeroSeed : Inputs := {inputs with seed := word 0}

private def otherOutputs : EvalEnv := mintCircuitOutputs (5, 13) (24, 34) (5, 10) 8

private def reencrypted : Snapshot LedgerState LedgerState :=
  let account := Value.bytes 32 inputs.recipient
  let history := [[Value.native 5, .native 10, .native 8], [.native 11, .native 12, .native 13]]
  let memos := updateAssoc "memos" (.map [(account, .list history)]) after.callee.trees
  let trees := updateAssoc "pending" (.map [(account, mintPendingCiphertext 5 13 24 34)]) memos
  {after with callee := {after.callee with trees}}

private theorem caller_exact :
    run seedContext (fun _ => .ok ()) request before.caller = .ok (claim, after.caller) := by
  with_unfolding_all rfl

private theorem staged (mintWitness : Inputs) :
    (transition certified seedContext intent request mintWitness).first before.caller =
      some (claim, after.caller) := by
  simp [transition, certified, operations, caller_exact, Except.toOption]

private theorem commit_with_seed (mintWitness : Inputs) (outputs : EvalEnv) (next : LedgerState)
    (same : agrees intent request mintWitness = Bool.true)
    (matched : matchesClaim seedContext intent mintWitness claim = Bool.true)
    (minted : mintEntry.run seedContext mintWitness.source before.callee = .ok (outputs, next)) :
    commitCertified certified seedContext intent request mintWitness identifier Bool.true before =
      some {after with callee := next} := by
  apply (committed _).mpr
  refine ⟨rfl, by decide, rfl, claim, staged mintWitness, ?_⟩
  simp [transition, certified, operations, same, matched, minted, Except.toOption]

/-- Changing only the mint's private seed leaves the claim and caller
successor fixed. Each mint run and pair commit yields the predicted full
snapshot with its own ciphertext and memo. -/
theorem separate_mint_seeds_commit :
    inputs.seed ≠ otherSeed.seed ∧ inputs.arguments = otherSeed.arguments ∧
    inputs.publicValues = otherSeed.publicValues ∧
    (transition certified seedContext intent request inputs).first before.caller =
      some (claim, after.caller) ∧
    (transition certified seedContext intent request otherSeed).first before.caller =
      some (claim, after.caller) ∧
    mintEntry.run seedContext inputs.source before.callee = .ok (expectedOutputs, after.callee) ∧
    mintEntry.run seedContext otherSeed.source before.callee =
      .ok (otherOutputs, reencrypted.callee) ∧
    commitCertified certified seedContext intent request inputs identifier Bool.true before =
      some after ∧
    commitCertified certified seedContext intent request otherSeed identifier Bool.true before =
      some reencrypted ∧ after.callee ≠ reencrypted.callee := by
  have original : mintEntry.run seedContext inputs.source before.callee =
      .ok (expectedOutputs, after.callee) := by with_unfolding_all rfl
  have changed : mintEntry.run seedContext otherSeed.source before.callee =
      .ok (otherOutputs, reencrypted.callee) := by with_unfolding_all rfl
  refine ⟨by decide, rfl, rfl, staged inputs, staged otherSeed, original, changed,
    commit_with_seed _ _ _ rfl rfl original, commit_with_seed _ _ _ rfl rfl changed, ?_⟩
  intro same
  let pendingX := fun state : LedgerState => do
    let .map [(_, .composite _ (.native x :: _))] ← state.trees.lookup "pending" | none
    some x
  have x := congrArg pendingX same
  change some 3 = some 5 at x
  contradiction

/-- The alternative seed alone makes the mint circuit fail. The public
claim and private shared arguments still agree with the caller, so refusal
comes from the mint operation after the caller has staged its successor. -/
theorem mint_seed_refusal_preserves_pair :
    ValidDigest zeroSeed.seed ∧ agrees intent request zeroSeed = Bool.true ∧
    matchesClaim seedContext intent zeroSeed claim = Bool.true ∧
    (transition certified seedContext intent request zeroSeed).first before.caller =
      some (claim, after.caller) ∧
    mintEntry.run seedContext zeroSeed.source before.callee = .error "circuit constraint failed" ∧
    (transition certified seedContext intent request zeroSeed).second claim before.callee = none ∧
    commitCertified certified seedContext intent request zeroSeed identifier Bool.true before = none ∧
    settleCertified certified seedContext intent request zeroSeed identifier Bool.true before = before := by
  have rejected : mintEntry.run seedContext zeroSeed.source before.callee =
      .error "circuit constraint failed" := by with_unfolding_all rfl
  have same : agrees intent request zeroSeed = Bool.true := rfl
  have matched : matchesClaim seedContext intent zeroSeed claim = Bool.true := rfl
  have second : (transition certified seedContext intent request zeroSeed).second claim before.callee =
      none := by simp [transition, certified, operations, same, matched, rejected, Except.toOption]
  have failed : commitCertified certified seedContext intent request zeroSeed identifier Bool.true before =
      none := by
    change commit (transition certified seedContext intent request zeroSeed) identifier
      Bool.true before = none
    have fresh : identifier ∉ before.spent := by decide
    simp [commit, guard, fresh, staged, second]
  have validSeed : ValidDigest zeroSeed.seed := by decide
  exact ⟨validSeed, same, matched, staged zeroSeed, rejected, second, failed, unchanged _ failed⟩

/-- Even on successful fresh commits with fixed public mint values and
arguments, the staged claim does not determine the mint's full successor. -/
theorem claim_does_not_determine_callee_successor :
    ¬ ∃ predict : Claim → LedgerState,
      ∀ (mintWitness : Inputs) (observed : Claim) (result : Snapshot LedgerState LedgerState),
        mintWitness.arguments = inputs.arguments →
        mintWitness.publicValues = inputs.publicValues →
        (transition certified seedContext intent request mintWitness).first before.caller =
          some (observed, result.caller) →
        commitCertified certified seedContext intent request mintWitness identifier Bool.true before =
          some result →
        predict observed = result.callee := by
  rintro ⟨predict, predicted⟩
  obtain ⟨_, arguments, publicValues, first, second, _, _, left, right, different⟩ :=
    separate_mint_seeds_commit
  exact different ((predicted inputs claim after rfl rfl first left).symm.trans
    (predicted otherSeed claim reencrypted arguments.symm publicValues.symm second right))

end OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.WitnessControls
