# Proofs about compiled contracts

Start with [EffectCallExact.lean](EffectCallExact.lean): it holds the [main theorem](../docs/compiler.md#the-main-theorem).

`lake build` does not check these files. Each script below compiles the files that it needs, and most first make the circuits that the proofs read. Proofs may import the library, `examples/` and `tests/`. The compiler imports none of them.

| Subject | Files | A script to start with |
| --- | --- | --- |
| Any call that passes the whole-call check | `EffectCall*.lean`, `HelperCalls.lean`, `BooleanCalls.lean` | [replay-effect-calls.sh](../scripts/proofs/replay-effect-calls.sh) |
| Contracts with scalar state | `ShippedOperations.lean`, `RangeDedupDecision.lean` | [replay-shipped-operations.sh](../scripts/proofs/replay-shipped-operations.sh) |
| Helper functions | `HelperLowering.lean` | [replay-helper-lowering.sh](../scripts/proofs/replay-helper-lowering.sh) |
| Confidential token. `ConfidentialTokenNative*.lean` also holds general parts that the whole-call check uses. | `ConfidentialToken*.lean`, `StoredOperands.lean` | [replay-confidential-token-transfer.sh](../scripts/proofs/replay-confidential-token-transfer.sh) |
| Private claim | `PrivateClaim*.lean`, `PrivateClaim*.sha256` | [check-private-claim.sh](../scripts/proofs/check-private-claim.sh) |
| Bounded scalars | `BoundedScalars*.lean` | [replay-bounded-scalars-cost.sh](../scripts/proofs/replay-bounded-scalars-cost.sh) |
| Eligibility and escrow | `Eligibility*.lean`, `Escrow*.lean` | [replay-eligibility-workbench.sh](../scripts/proofs/replay-eligibility-workbench.sh) |
| Calls with a private value from the host | `GuardedWitness*.lean`, `OpaqueByte*.lean`, `ObserverPolicy.lean`, `LedgerReadTranscript.lean` | [replay-observer-policy.sh](../scripts/proofs/replay-observer-policy.sh) |
| Operations and recovery of the client | `SDK*.lean`, `Journal*.lean`, `IndependentCalleeAdvance.lean` | [replay-journal-lifecycle.sh](../scripts/proofs/replay-journal-lifecycle.sh) |
| Whether an artifact fits what a theorem reads | `*ArtifactReaders.lean`, `ArtifactCheckDomains.lean`, `EmittedPlan.lean` | [reader_assumptions.py](../scripts/proofs/reader_assumptions.py) |
| Source identity and layout migration | `FoundationSource*.lean`, `ByteTotalMigration.lean` | [replay-foundation-syntax.sh](../scripts/proofs/replay-foundation-syntax.sh) |
