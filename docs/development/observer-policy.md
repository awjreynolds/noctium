# Guarded disclosures and private journals

[Issue 98](https://github.com/awjreynolds/noctium/issues/98) covers selected
observers. Each row below identifies a recipient and an observation.
An observer describes information visible at a boundary. It does not grant
network access, authenticate an address or enforce a storage permission.

## Replay from source

Run from the repository root with the pinned Lean toolchain. The optional
NOCTIUM_PROOF_JOBS setting accepts 1 through 4. The default uses one job.

```sh
mkdir -p build/experiments
NOCTIUM_PROOF_JOBS=3 bash scripts/proofs/replay-observer-policy.sh >build/experiments/observers.json
jq -r '.evidence[] | [.channel, .declaration] | @tsv' build/experiments/observers.json
jq '.evidence[] | select(.channel == "pair.peer-preview")' build/experiments/observers.json
```

The [driver](../../scripts/proofs/replay-observer-policy.sh) builds the
compiler dependencies through Lake and elaborates the local proof modules
in a fresh directory. It also runs the [source disclosure
checks](../../tests/Disclosure.lean). The [evidence
command](../../scripts/proofs/ObserverEvidence.lean) requires each named
declaration to be a theorem, rejects duplicate declarations and checks
transitive axioms against `propext`, `Classical.choice` and `Quot.sound`.
The JSON includes the proposition as printed by Lean and the actual axiom
list for each declaration. A changed report fails the SHA-256 check before
the driver writes JSON to stdout.

The report pin covers the printed propositions, channel assignments and
axioms. Definitions referenced by name still require source review. This
check uses the Lean kernel during elaboration. It supplies no independent
kernel export, production artifact identity or release approval.

## Who sees each result

The [policy](../../proofs/ObserverPolicy.lean) separates the public result
from a peer preview, provider callbacks, staged writes and caller returns.
The same person might see multiple channels. Equal observations in one
channel imply no secrecy for the others.

| Report channel | Recipient and permitted observation | Main evidence |
| --- | --- | --- |
| claim.successful-public-transcript | Chain observer of successful PrivateClaim.claim. Equal root, campaign and nullifier under the same public state and host context. No additional private release. Refusals excluded. | [Decoded and bound native observations](../../proofs/PrivateClaimNativePrivacy.lean) |
| mint.decision-and-membership | Public decision on every reviewed mint. Only success exposes the bound recipient and the memo and credit epoch presence bits through this projection. | [Source decisions](../../proofs/ConfidentialTokenMintFailureRelease.lean) and [accepted native fields](../../proofs/ConfidentialTokenMintNativeRelease.lean) |
| pair.committed-event | Public result of TokenMinter.claimMint and mint. A commit exposes the reviewed target, selector and disclosed commitment. A refusal exposes the decision alone. This event models the call claim, without an extra log. | [Commit guard](../../proofs/ConfidentialTokenMintPairRelease.lean) and [callee rollback](../../proofs/ConfidentialTokenMintPairRollback.lean) |
| pair.peer-preview | The reviewed token peer projection includes the evaluated route and digest even on refusal. No other peer receives this projection. Actual delivery lies outside the model. | [Preview and destination](../../proofs/ObserverPolicy.lean) |
| pair.chain-state | A chain observer also sees the ordered caller and token states on commit. Public supply changes reveal the amount. The counter, membership and opaque ciphertext bytes are public here. | [State projection](../../proofs/ConfidentialTokenMintChainObserver.lean) |
| guarded.return-and-state | GuardedWitness.claim returns expected and writes total only after both checks. The caller learns success or failure. Inactive branch slots use zeros. | [Source and native correspondence](../../proofs/GuardedWitnessOperation.lean) and [published fields](../../proofs/GuardedWitnessDisclosure.lean) |
| guarded.provider | Callback names and completion reveal the disclosed branch choice and rejection phase. This projection omits arguments and replies. | [Callback schedule](../../proofs/GuardedWitnessControl.lean) |
| guarded.staged-writes | The journal also sees the pending value after the amount check, even if the tail check later fails. Failure drops staged writes. | [Handoff and failure suffix](../../proofs/GuardedWitnessJournal.lean) |
| journal.finality | The local host issues compare-and-swap only with authorized evidence matching the frozen journal. Rejection and cancellation discard pending state. | [Lifecycle and correlation](../../proofs/JournalLifecycle.lean) |
| sdk.private-store | Store callers see refusal, conflict or commit and revision. Paired histories require corresponding digests, identical schedules and acceptance decisions. | [Retry and history proofs](../../proofs/SDKJournal.lean) |
| sdk.caller-failure | A recovery caller sees the outcome class and read permission. Crossed targets fail. Late callbacks leave the latest decision unchanged. | [Recovery](../../proofs/SDKRecovery.lean) |

## Negative cases and assumptions

The [mint caller](../../examples/openzeppelin/ConfidentialTokenComposition.lean)
uses the existing disclosure syntax. Removing the disclosure around the
commitment makes the source checker reject the call. Lean verifies this in
`undeclared_call_rejected`. A different
recipient cannot match the accepted membership fields. A different peer
gets no preview. Publishing the preview as the public event would distinguish
two refused calls. Overflow of a private amount changes the visible success
bit. The provider distinguishes branches with identical successful returns.

The lifecycle checks cover out-of-scope writes, stale revisions and crossed
digests. The [host replay](typescript-sdk-replay.md) separately exercises
Rust directory storage and browser IndexedDB. The models assume honest
persistence and finality evidence, atomic storage, retained receipts, and
binding digests. They do not prove the Rust or browser implementations
refine Lean, nor do they establish hiding or collision resistance.

Payer identity, fees, cost, timing, logs, error text, proof bytes and proof
metadata lie outside these projections. No claim covers indistinguishability
of those signals. The public state view explicitly includes supply and
ciphertext bytes, even when the narrower membership projection agrees.
