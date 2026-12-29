# Proofs about compiled contracts

Start with [EffectCallExact.lean](EffectCallExact.lean): it holds the [main theorem](../docs/compiler.md#the-main-theorem).

Run `lake build Proofs` at the repository root for every proof and every module under `Noctium/`, including modules nobody imports. Plain `lake build` skips proofs and does not cover every library module. For one proof module, run `lake script run proof proofs.PrivateClaim` or run `lake script run proof proofs.EffectCallExact`. The [runner](../scripts/check-unrun-lean.py) writes fresh modules and preserves relative source positions.

When proof files read `NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR`, the runner compiles [ConfidentialToken](../examples/openzeppelin/ConfidentialToken.lean), writes fresh ledger and witness files, and sets the variable for those proofs. The runner expects two warnings for unfinished proofs in the [verification test](../tests/Verification.lean#L17). The test checks that the audit refuses both proofs.

Keep running the scripts below for artifact and axiom checks. Some proof files import modules from `examples/` and `tests/`. The compiler imports no proofs.

| Subject | Files | One theorem | Its script |
| --- | --- | --- | --- |
| Any call that passes the whole-call check, under the premises of the theorem | `EffectCall*.lean`, `ZkirMeaningAgreement.lean`, `HelperCalls.lean`, `BooleanCalls.lean` | [`iff_source`](EffectCallExact.lean) | [replay-effect-calls.sh](../scripts/proofs/replay-effect-calls.sh) |
| Contracts with scalar state | `ShippedOperations.lean` | [`bounded_apply_exact`](ShippedOperations.lean) | [replay-shipped-operations.sh](../scripts/proofs/replay-shipped-operations.sh) |
| Helper functions | `HelperLowering.lean` | [`transfer_decides`](HelperLowering.lean) | [replay-helper-lowering.sh](../scripts/proofs/replay-helper-lowering.sh) |
| Confidential token. `ConfidentialTokenNative*.lean` also holds general parts that the whole-call check uses. | `ConfidentialToken*.lean`, `StoredOperands.lean` | [`iff_source`](ConfidentialTokenNativeExact.lean) | [replay-confidential-token-transfer.sh](../scripts/proofs/replay-confidential-token-transfer.sh) |
| Private claim | `PrivateClaim*.lean`, `PrivateClaim*.sha256` | [`recorded_state_preserves_invariant`](PrivateClaim.lean) | [check-private-claim.sh](../scripts/proofs/check-private-claim.sh) |
| Bounded scalars | `BoundedScalars*.lean`, `RangeDedupDecision.lean` | [`soundness`](BoundedScalarsOperation.lean) | [replay-bounded-scalars.sh](../tests/scalars/replay-bounded-scalars.sh) |
| Eligibility and escrow | `Eligibility*.lean`, `Escrow*.lean` | [`authorize_iff`](EligibilityRegistryVerification.lean) | [replay-eligibility-workbench.sh](../scripts/proofs/replay-eligibility-workbench.sh) |
| Calls with a private value from the host | `GuardedWitness*.lean`, `OpaqueByte*.lean`, `ObserverPolicy.lean`, `LedgerReadTranscript.lean` | [`membership_exact`](ObserverPolicy.lean) | [replay-observer-policy.sh](../scripts/proofs/replay-observer-policy.sh) |
| Operations and recovery of the client | `SDK*.lean`, `Journal*.lean` | [`run_preserves_authorizedWritesFrom`](JournalLifecycle.lean) | [replay-journal-lifecycle.sh](../scripts/proofs/replay-journal-lifecycle.sh) |
| Accepted contract declarations | `FoundationSource*.lean` | [`claim_decision`](FoundationSourceExecution.lean) | [replay-foundation-syntax.sh](../scripts/proofs/replay-foundation-syntax.sh) |

These files have no script of their own: `ByteTotalMigration.lean`, `IndependentCalleeAdvance.lean`, and the tests of what a theorem can read, `*ArtifactReaders.lean`, `ArtifactCheckDomains.lean` and `EmittedPlan.lean`. The [long Lean check](../scripts/check-lean.sh) compiles them.
