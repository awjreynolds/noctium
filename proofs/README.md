# Proofs about compiled contracts

Start with [EffectCallExact.lean](EffectCallExact.lean): it holds the [main theorem](../docs/compiler.md#the-main-theorem).

Run `lake build Proofs` at the repository root for every module under `Noctium/`, including modules nobody imports, and for every proof except those marked local only below. Plain `lake build` skips these files. For one theorem, run `lake script run proof proofs.PrivateClaim` or run `lake script run proof proofs.EffectCallExact`. The [runner](../scripts/check-unrun-lean.py) writes fresh modules and preserves relative source positions.

For readers of `NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR`, the target emits fresh ledger and witness files for [ConfidentialToken](../examples/openzeppelin/ConfidentialToken.lean). The [registration tests](../tests/Verification.lean#L75) expect warnings for two unfinished proofs.

Keep running the scripts below for artifact and axiom checks. Proofs import the library, `examples/` and `tests/`. The compiler imports no proofs.

| Subject | Files | One theorem | Its script |
| --- | --- | --- | --- |
| Any call that passes the whole-call check | `EffectCall*.lean`, `ZkirMeaningAgreement.lean`, `KernelTerms.lean` (local replay only, with `--kernel`), `HelperCalls.lean`, `BooleanCalls.lean` | [`iff_source`](EffectCallExact.lean) | [replay-effect-calls.sh](../scripts/proofs/replay-effect-calls.sh) |
| One contract and its exact circuit file against [its rules](EitherKeyRules.lean) | [Blind test](../docs/development/either-key.md), `SlotTrace.lean`, `EitherKeyRules.lean`, `EitherKeySource.lean`, `EitherKeyBytes.lean`, `EitherKeyBytesFront.lean`, `EitherKeyBytesBack.lean`. Local replay only, with `--kernel`: `EitherKeyKernel.lean`, `EitherKeyView.lean`, `EitherKeyCircuit.lean`, `EitherKeyReader.lean`, `EitherKeyProof.lean` | [`rules`](EitherKeyProof.lean) | [replay-either-key.sh](../scripts/proofs/replay-either-key.sh) |
| Contracts with scalar state | `ShippedOperations.lean` | [`bounded_apply_exact`](ShippedOperations.lean) | [replay-shipped-operations.sh](../scripts/proofs/replay-shipped-operations.sh) |
| Helper functions | `HelperLowering.lean` | [`transfer_decides`](HelperLowering.lean) | [replay-helper-lowering.sh](../scripts/proofs/replay-helper-lowering.sh) |
| Confidential token. `ConfidentialTokenNative*.lean` also holds general parts that the whole-call check uses. | `ConfidentialToken*.lean`, `StoredOperands.lean` | [`iff_source`](ConfidentialTokenNativeExact.lean) | [replay-confidential-token-transfer.sh](../scripts/proofs/replay-confidential-token-transfer.sh) |
| Private claim | `PrivateClaim*.lean`, `PrivateClaim*.sha256` | [`recorded_state_preserves_invariant`](PrivateClaim.lean) | [check-private-claim.sh](../scripts/proofs/check-private-claim.sh) |
| Bounded scalars | `BoundedScalars*.lean`, `RangeDedupDecision.lean` | [`soundness`](BoundedScalarsOperation.lean) | [replay-bounded-scalars.sh](../tests/scalars/replay-bounded-scalars.sh) |
| Eligibility and escrow | `Eligibility*.lean`, `Escrow*.lean` | [`authorize_iff`](EligibilityRegistryVerification.lean) | [replay-eligibility-workbench.sh](../scripts/proofs/replay-eligibility-workbench.sh) |
| Calls with a private value from the host | `GuardedWitness*.lean`, `OpaqueByte*.lean`, `ObserverPolicy.lean`, `LedgerReadTranscript.lean` | [`membership_exact`](ObserverPolicy.lean) | [replay-observer-policy.sh](../scripts/proofs/replay-observer-policy.sh) |
| Operations and recovery of the client | `SDK*.lean`, `Journal*.lean` | [`run_preserves_authorizedWritesFrom`](JournalLifecycle.lean) | [replay-journal-lifecycle.sh](../scripts/proofs/replay-journal-lifecycle.sh) |
| Accepted contract declarations | `FoundationSource*.lean` | [`claim_decision`](FoundationSourceExecution.lean) | [replay-foundation-syntax.sh](../scripts/proofs/replay-foundation-syntax.sh) |

These files have no script of their own: `ByteTotalMigration.lean`, `IndependentCalleeAdvance.lean`, and the tests of what a theorem can read, `*ArtifactReaders.lean`, `ArtifactCheckDomains.lean` and `EmittedPlan.lean`. The [long Lean check](../scripts/check-lean.sh) compiles them. **A rule of EitherKey that was changed later.** The [rules](EitherKeyRules.lean) were fixed before the contract was written, except circuit rule (d): the public reads and instruction fields of a stop depend on the state alone. It was changed on 29 December 2026, after the contract was written, with the owner's approval. Before, `ViewDependsOnStateAlone` asked for one view for all hash functions. Now `ViewDependsOnStateForEachHash` asks for one view for each hash function. The reason is `two_views`, a theorem about [the public control](../tests/EitherKey/): a public condition on a hash gives two views for two hash functions, although it tells nothing about the code. The contract meets both forms: `rules_with_the_earlier_form`.
