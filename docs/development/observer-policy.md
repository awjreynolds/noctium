# Guarded disclosures and private journals

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.

[Issue 98](https://github.com/awjreynolds/noctium/issues/98) covers selected
observers. Each row below identifies a recipient and an observation.
An observer describes information visible at a boundary. It does not grant
network access, authenticate an address or enforce a storage permission.

## Funded mint settlement on Ledger 9

The [public capture](mint-settled-release-public.txt) records one synthetic run
at revision `77b3171baa8821c55f276948640bc5de59fa1fe0`. The development node
finalized registration at height 13 and the linked claim and mint at height 18.
The replay verified both proofs and compared each binding with its own frozen
call. Swapping the two binding fields failed the check.

The membership check used the frozen token snapshot, which matched the
finalized registration state. This run provides no independent proof of
the state immediately before the call within its block. The offline check
verifies the capture digest and links the claim, membership and DUST records
to the same mint receipt. It grants no release approval.

```sh
python3 -B scripts/proofs/check-funded-mint-settled-release.py \
  docs/development/mint-settled-release-public.txt \
  --sha256 276cdae6d008919aadb2cb57f756c76f0b338dbfbc76eba2a15ee52aac220112
```

## Replay from source

The current driver also checks three separate kernel exports. The
[DUST report](mint-dust-evidence.json) covers eight theorems. The
[membership report](mint-membership-evidence.json) covers two refusals
for an admitted mint at the same entering state. The same recipient
cannot have different reset activity. A different recipient cannot use
the same observed groups. Four further theorems compare source diagnostics
with the refusal view. In a deterministic mint fixture, changing only the
private recipient produces three distinct errors with identical public inputs
and ledger state. All three yield refusal without a claim. Publishing the
raw error would distinguish these attempts. This check covers the source
observer only. Host logs and timing stay outside the proof.

The [SDK witness test](../../sdk/typescript/test/binding-witness-refusals.test.mjs)
injects the same three diagnostics into a synthetic provider through the real
TypeScript dispatcher. Both `prove` and `submit` return a fresh
`provider_failed` error without the provider message or cause. The test
checks callback rejection only. It does not run the mint circuit. A recovery
provider's rejected promise follows a separate contract and preserves its error.

The [committed release report](mint-committed-release-evidence.json)
checks that the decoded claim and membership match the same settled source attempt.
Its two-run theorem compares the effective commit decision and, on commitment,
the authorized claim and membership. Different causes of refusal give the same view.
The main JSON output keeps its 157 declarations. Historical replay skips the supplements.

Run from the repository root with the pinned Lean toolchain. The optional
NOCTIUM_PROOF_JOBS setting accepts 1 through 4. The default uses one job.

```sh
mkdir -p build/experiments
NOCTIUM_PROOF_JOBS=3 bash scripts/proofs/replay-observer-policy.sh >build/experiments/observers.json
jq -r '.evidence[] | [.channel, .declaration] | @tsv' build/experiments/observers.json
jq '.evidence[] | select(.channel == "pair.peer-preview")' build/experiments/observers.json
jq '.evidence[] | select(.channel == "sdk.receipt-identity" or .channel == "sdk.scalar-handoff")' build/experiments/observers.json
jq '.evidence[] | select(.channel == "sdk.attempt-journal")' build/experiments/observers.json
jq '.evidence[] | select(.channel == "sdk.persistence-driver")' build/experiments/observers.json
jq '.evidence[] | select(.channel == "sdk.commit-recovery")' build/experiments/observers.json
jq '.evidence[] | select(.channel | startswith("sdk.pair-"))' build/experiments/observers.json
jq '.evidence[] | select(.channel | startswith("sdk.scalar-"))' build/experiments/observers.json
jq '.evidence[] | select(.channel == "sdk.caller-transcript")' build/experiments/observers.json
```

The [driver](../../scripts/proofs/replay-observer-policy.sh) builds the
compiler dependencies through Lake and elaborates the local proof modules
in a fresh directory. It also runs the [source disclosure
checks](../../tests/Disclosure.lean). The [evidence
command](../../scripts/proofs/ObserverEvidence.lean) requires each named
declaration to be a theorem, rejects duplicate declarations and checks
transitive axioms against `propext`, `Classical.choice` and `Quot.sound`.
The JSON includes the proposition as printed by Lean and the actual axiom
list for each of 157 declarations across 35 channels. The driver checks
separate SHA-256 digests for the report and the 54 journal schedules
before writing JSON to stdout.

The replay also compiles [WitnessSource](../../tests/WitnessSource.lean)
in the temporary directory. The
[pair observer checks](../../scripts/proofs/SDKPairObservers.lean),
[commit recovery checks](../../scripts/proofs/SDKCommitRecovery.lean),
[scalar controls](../../scripts/proofs/SDKScalarControl.lean) and
[caller comparisons](../../scripts/proofs/SDKCallerObservers.lean)
consume this fresh emission. They need no wallet, node or browser.

The [export checker](../../scripts/proofs/check-observer-export.py) pins
the complete report, then exports its exact theorem list and all dependencies.
A [separate process](../../scripts/proofs/AuditObserverExport.lean) replays
the 159,376,862-byte closure in an empty Lean kernel. The trusted model
contains the three allowed axioms and their dependencies. The checker
walks each proof body and compares the actual axioms with its report row.
Both export hashes and the report must still match after replay.

The [current report](../../scripts/proofs/ObserverCurrentEvidence.lean)
adds one token accounting theorem and four processor activity theorems.
Use `bash scripts/proofs/replay-observer-policy.sh --historical` for the
earlier 152 declarations across 33 channels. The historical and current
reports share the trusted model and use separate report and proof hashes.

Run `python3 -B tests/check-observer-export.py` for a small independent
fixture. To check saved files first, pass `--current REPORT MODEL PROOFS SCHEDULES`
or omit `--current` for the historical pins. The controls reject a dropped report row, crossed pins, an ordinary
definition offered as a theorem, a missing proof and an unapproved axiom.

The report pin covers the printed propositions, channel assignments and
axioms. Definitions referenced by name still require source review.
The report alone establishes neither production artifact identity nor
release approval.

## Trace a privacy claim to its observer

A source policy, decoded execution and host journal expose different data.
Use the row matching the observation under review. The escrow checks run
separately from the 157-declaration export.

| Subject | What the theorem compares | Scope and replay |
| --- | --- | --- |
| PrivateClaim | [`successful_public_observations_equal`](../../proofs/PrivateClaim.lean) compares returns and public state. [`observe` and `decoded_privacy`](../../proofs/PrivateClaimNativePrivacy.lean) cover the decoded transcript under the stated host assumptions. | [Successful executions](private-claim-native-privacy-proofs.md) exclude proof bytes and timing. |
| ScalarWitness | [`SDKScalarVerification.privacy`](../../proofs/SDKScalarVerification.lean) compares successful outputs and final state with matching public input, context and prior ledger. | [SDK replay](typescript-sdk-replay.md) checks callback behavior separately. The provider sees the seed. |
| Linked mint | [`observe`](../../proofs/ConfidentialTokenMintChainObserver.lean) exposes the decision and, on commit, the claim, membership release and ordered state pairs. [`committed_two_run_iff`](../../proofs/ConfidentialTokenMintChainPrivacy.lean) characterizes equality of committed views. | [Linked replay](#linked-native-mint-observations) assumes authenticated inputs. Public supply changes reveal the mint amount. |
| Standalone escrow | [`EligibilityEscrowVerification.privacy`](../../proofs/EligibilityEscrowVerification.lean) compares successful returns and public state. [`observe_eq_iff_same_decision`](../../proofs/EligibilityEscrowSourceRefusal.lean) adds a decision bit. | [Authoring replay](eligibility-escrow-authoring.md) shows why raw errors exceed the decision policy. |
| Decoded escrow | [`observe` and `successful_only`](../../proofs/EligibilityEscrowArtifactPrivacy.lean) compare public inputs, 22 groups and their skip entries, returns and final modeled state. | [Artifact replay](eligibility-escrow.md) assumes hash agreement and excludes failures, commitments, proof bytes and host behavior. |

## Review changes to a public report

Compare a new public report with a pinned development snapshot before
updating any digest. Use the matching profile name. For example, run

```sh
python3 -B scripts/proofs/diff-observer-evidence.py escrow-linked-evidence path/to/report.json
```

The command also accepts `foundation-supplement` and `sdk-supplement`.
It matches declarations by name and prints each changed channel, rendered
proposition and axiom list. Added and removed roots appear separately.
The output includes public proposition text. Supply public reports only.

Exit 0 means identical bytes. Exit 1 reports a difference, including order
or formatting alone. Exit 2 means invalid input or a changed baseline pin.
The comparison does not replay proofs or establish semantic equivalence.
A definition used by an unchanged proposition may change. Run the matching
kernel replay to check the exported definitions and proofs.

## Linked vault evidence

The [linked vault report](escrow-linked-evidence.json) lists 17 declarations
across three channels. Run `bash scripts/proofs/replay-eligibility-escrow-composition.sh`
to rebuild the [report](../../scripts/proofs/EscrowLinkedEvidence.lean), check
its pinned bytes and replay the full theorem dependencies in a fresh kernel.
The 157-declaration observer export runs separately.
The three linked vault results below assume zero prior credit and a zero initial payee.

| Channel | Observation and refusal | Theorems |
| --- | --- | --- |
| `vault.linked-transition` | Given checked registry and vault artifacts, positive UInt64 funding, hash agreement and an eligible linked child, the modeled pair pays the registered beneficiary. A disabled attempt or a retry after payout preserves both owner ledgers. | [`EligibilityEscrowLinkedFunctional.progress`, `preservation`, `refusal`, `replay_refused`](../../proofs/EligibilityEscrowLinkedFunctional.lean) |
| `vault.successful-source-claim-and-ledgers` | A successful source run exposes the evaluated registry destination, selector, and admitted commitment with both final owner ledgers. From the same entering state, with agreement for each run, successful views agree exactly when the child commitments agree. Refusal yields no claim or post-state in this view. | [`EligibilityEscrowLinkedPrivacy.successful_observation`, `successful_two_run_iff`, `refused`](../../proofs/EligibilityEscrowLinkedPrivacy.lean) |
| `vault.committed-pair` | Each history has a qualifying first commit and a checked linked statement report. The statement fields and both final ledgers agree exactly when the standalone outcomes, registry addresses, and both calls’ binding fields and communication digests agree. | [`EligibilityEscrowCommittedComparison.committed_observations_eq_iff`](../../proofs/EligibilityEscrowCommittedComparison.lean) |

Native statement headers fall outside the source view. Both comparisons
exclude proof bytes, receipt data, timing, oracle traffic, and refusal
diagnostics. The host supplies authentication of the child and atomic
settlement. [Linked escrow assumptions](eligibility-escrow.md#joined-authorization-and-payout)

In one synthetic run on a disposable development node, the funded audit
verified both sealed proofs against the installed keys and reconstructed
all 87 vault and 40 registry statement fields. The retained receipt records
the two ordered statement digests.
[Funded audit](eligibility-escrow-funded-audit.md) · [Retained receipt](eligibility-escrow-funded-receipt.json)

## Who sees each result

The [policy](../../proofs/ObserverPolicy.lean) separates the public result
from a peer preview, provider callbacks, staged writes and caller returns.
The same person might see multiple channels. Equal observations in one
channel imply no secrecy for the others.

| Report channel | Recipient and permitted observation | Main evidence |
| --- | --- | --- |
| claim.successful-public-transcript | Chain observer of successful PrivateClaim.claim. Equal root, campaign and nullifier under the same public state and host context. The proof binding input must depend only on public call data and that context. No additional private release. Refusals excluded. | [Decoded and bound native observations](../../proofs/PrivateClaimNativePrivacy.lean) |
| claim.linked-retry | The source outcome projection exposes successful outputs and final state. A retry of a spent nullifier exposes only refusal, including when a private witness changes the raw diagnostic. A fresh nullifier still exposes the success or refusal decision. | [Linked retry and counterexamples](../../proofs/PrivateClaimRetryObserver.lean) |
| mint.decision-and-membership | Public decision on every reviewed mint. Only success exposes the bound recipient and the memo and credit epoch presence bits through this projection. | [Source decisions](../../proofs/ConfidentialTokenMintFailureRelease.lean) and [accepted native fields](../../proofs/ConfidentialTokenMintNativeRelease.lean) |
| mint.linked-native | The peer sees a preview. The reviewed claim requires a checked link and settlement. On commit, the chain observer also sees the mint membership release and ordered caller and token state pairs. | [Linked observations](../../proofs/ConfidentialTokenMintNativeObservers.lean) |
| pair.committed-event | Public result of TokenMinter.claimMint and mint. A commit exposes the reviewed target, selector and disclosed commitment. A refusal exposes the decision alone. This event models the call claim, without an extra log. | [Commit guard](../../proofs/ConfidentialTokenMintPairRelease.lean) and [callee rollback](../../proofs/ConfidentialTokenMintPairRollback.lean) |
| mint.linked-successor | A successful pair commit and a complete input match identify the callee successor and ordered Impact reads. | [State correspondence](../../proofs/ConfidentialTokenMintSuccessor.lean) |
| mint.processor-activity | An offer recipient sees the memo and epoch presence bits before settlement. Later refusal does not erase a delivered offer. | [Activity theorem](../../proofs/ConfidentialTokenMintActivityPrivacy.lean) and [offer encoding](../../runtime/src/composition_wire.rs) |
| pair.peer-preview | Only the token address receives the evaluated route and digest in this model, including on refusal. The full offer and actual delivery lie outside this projection. | [Preview and destination](../../proofs/ObserverPolicy.lean) |
| pair.chain-state | A chain observer also sees the ordered caller and token states on commit. Public supply changes reveal the amount. The counter, membership and opaque ciphertext bytes are public here. | [State projection](../../proofs/ConfidentialTokenMintChainObserver.lean) and [two-run proof](../../proofs/ConfidentialTokenMintChainPrivacy.lean) |
| guarded.return-and-state | GuardedWitness.claim returns expected and writes total only after both checks. The caller learns success or failure. Inactive branch slots use zeros. | [Source and native correspondence](../../proofs/GuardedWitnessOperation.lean) and [published fields](../../proofs/GuardedWitnessDisclosure.lean) |
| guarded.provider | Callback names and completion reveal the disclosed branch choice and rejection phase. This projection omits arguments and replies. | [Callback schedule](../../proofs/GuardedWitnessControl.lean) |
| guarded.staged-writes | The journal also sees the pending value after the amount check, even if the tail check later fails. Failure drops staged writes. | [Handoff and failure suffix](../../proofs/GuardedWitnessJournal.lean) |
| journal.finality | The local host issues compare-and-swap only with authorized evidence matching the frozen journal. Rejection and cancellation discard pending state. | [Lifecycle and correlation](../../proofs/JournalLifecycle.lean) |
| sdk.private-store | Store callers see refusal, conflict or commit and revision. Paired histories require corresponding digests, identical schedules and acceptance decisions. | [Retry and history proofs](../../proofs/SDKJournal.lean) |
| sdk.caller-failure | A recovery caller sees the outcome class and read permission. Crossed targets fail. Late callbacks leave the latest decision unchanged. | [Recovery](../../proofs/SDKRecovery.lean) |
| mint.membership-guard | The chain observer's memo presence guard must match the selected operation. Substituting the epoch guard at operation 33 fails even where the two presence bits agree. | [Decoded guard check](../../proofs/ConfidentialTokenMintRelease.lean) |
| mint.refusal-diagnostic | The source observer drops the error reason on every refusal. Three private recipients give distinct raw errors and the same refusal view. | [Mint refusal examples](../../proofs/ConfidentialTokenMintRefusalObserver.lean) |
| journal.execution-retry | A repeated success in the prepared phase preserves the frozen journal and emits no effect. A new digest fails. | [Prepared retry](../../proofs/JournalLifecycle.lean) |
| sdk.precommit | A store receives a fresh write only for a correlated, durable observation and an accepted request with a fresh attempt and current revision. Lost write acknowledgements leave a cached receipt. | [Authorization and retries](../../proofs/SDKFinality.lean) |
| sdk.commit-reply | The caller sees uncertainty after a missing or inconsistent commit receipt, even when the native host already reported a private commit. A recovery reply for a different target grants no read. | [Commit and recovery](../../proofs/SDKFinality.lean) |
| sdk.receipt-identity | The native host supplies the inclusion and the finalized head. Both must match from observation through commit. The application receives only the target and inclusion snapshot. Recovery under a later head permits reads if the target, inclusion height, block hash and state digest still match. | [Receipt identity](../../proofs/SDKReceiptIdentity.lean) |
| sdk.scalar-handoff | A completed ScalarWitness invocation freezes one decimal `cache/last` write. The store rejects pending or failed invocations, changed writes and unauthorized attempts. A fresh authorized attempt against a stale revision records a conflict. | [Frozen batch and retries](../../proofs/SDKScalarFinality.lean) |
| sdk.submission-race | The driver sees ordered initial retry flags and whether the first Submitted acknowledgement succeeded. | [Submission race](../../proofs/SDKSubmissionRace.lean) |
| sdk.attempt-journal | The local journal sees the attempt record bytes and expected revision. It refuses a request, retains the revision for an identical retry or writes a new revision. | [Attempt persistence](../../proofs/SDKPersistence.lean) |
| sdk.persistence-driver | The local driver observer sees the retry kind and stopping status through the first broadcast request or terminal response. A successful handoff still reveals an automatic retry. | [Submission and cancellation](../../proofs/SDKPersistenceDriver.lean) and [two-run comparison](../../proofs/SDKPersistenceObserver.lean) |
| sdk.commit-recovery | The recovering client sees the durable attempt and private receipt separately. A lost CAS response leaves the attempt at AwaitingCas and the private write applied. A retry retrieves the retained receipt. | [Commit recovery](../../proofs/SDKCommitRecovery.lean) |
| sdk.pair-source | The caller sees success or refusal. On success each declaration exposes its own source outputs and ledger. Changing a private reply flag changes the success bit. | [Registered policies and scope](../../proofs/SDKPairObservers.lean) |
| sdk.pair-staged-writes | The PairWitness journal sees one pending `cache/last` write on success and an empty batch on refusal. | [Stage comparison](../../proofs/SDKPairObservers.lean) |
| sdk.pair-provider | The PairWitness provider sees both private pairs, including a reply rejected by the subsequent assertions. | [Provider observation](../../proofs/SDKPairObservers.lean) |
| sdk.pair-opened-header | An observer with the opened PairCallArguments header sees the ordered request amount and flag. This statement excludes an unopened commitment. | [Decoded argument comparison](../../proofs/SDKPairObservers.lean) |
| sdk.scalar-caller | At fixed public input the ScalarWitness caller learns whether the five callback values pass their checks. Success returns the public result and updated ledger. | [Source and native signal](../../proofs/SDKScalarObserver.lean) |
| sdk.scalar-provider | A provider observing all five successful ScalarWitness requests sees the lookup seed twice. Two such request traces agree exactly when the seeds agree. | [Provider requests](../../proofs/SDKScalarControl.lean) |
| sdk.scalar-staged-writes | The completed ScalarWitness journal contains only the last `cache/last` write. Two successful batches agree exactly when the public expected values agree. | [Completed writes](../../proofs/SDKScalarControl.lean) |
| sdk.caller-public-claim | The PairCaller observer sees the public route on every inspection. A successful inspection exposes the destination, claim selector and canonical digest. Refusal hides error text. | [Public observations](../../proofs/SDKCallerObservers.lean) |
| sdk.caller-oracle-input | The transient hash provider sees the opening, request amount, request flag and expected amount in order. The input identifies the full typed invocation even on oracle failure. | [Oracle input equality](../../proofs/SDKCallerObservers.lean) |
| sdk.caller-transcript | For two accepted PairCaller traces the 12 public groups agree exactly when the canonical routes and native hash results agree. | [Decoded transcript and source policy](../../proofs/SDKCallerObservers.lean) |

## Scalar requests and results

The ScalarWitness caller sees a single failure outcome. Changing the final
lookup reply from 14 to 13 at public input 14 changes this decision. The
native comparison uses existence of a satisfying execution for the checked
plan and circuit. A successful proof or settlement lies outside this view.

The provider comparison includes request names, sites and arguments. The
three reads name `cache/last`. Both lookups carry the private seed. This
projection omits request identifiers, the namespace and reply values.
The journal comparison uses the completed
batch after the second stage overwrites the initial value 1. It excludes
intermediate reads and durable persistence.

## Pair requests and replies

The two source policies cover pairs of successful calls with equal public
`expected`, context and prior ledger. Each compares two runs of its own
declaration. PairCallArguments also returns the amount explicitly.
Changing a reply from `(expected, true)` to `(expected, false)` changes the
success signal, ruling out all-outcome privacy for both policies.

At a fixed public input, the staged journal distinguishes success from
failure. The provider also distinguishes two rejected calls with different
request or reply fields. On success the private reply equals
`(expected, true)`. Two aligned PairCallArguments runs then have the same
return and successor. Their opened argument fields agree exactly when the
corresponding PairWitness provider observations agree. The comparison assumes
each opening matches its source request. The model omits hiding, opening
verification and access to the fields.

The focused replay compares 768 ordered pairs of runs. For each public
value 0, 7 and 255, four request pairs combine with four replies to give
16 invocations. The controls vary the amount and flag independently and
include the two well-typed permutations `(1, false)` and `(0, true)`.

## PairCaller claim inspection

The current PairCaller source, including its route constructor, equals the reconstructed declaration. The theorems start from a given 32-byte route state. They do not run the constructor and say nothing about earlier declarations or deployments.

PairCaller.forward reads a public Bytes32 route. The source comparison
includes this route even when the oracle returns an error or a value
outside the field. Both failures expose a refusal without a claim. The
[source policy](../../proofs/SDKPairCallerPolicy.lean) covers successful
inspections at a shared route. The [decoded comparison](../../proofs/SDKCallerObservers.lean)
also allows different routes. It reconstructs the address from both limbs
and checks the selector against the hash of the callee entrypoint name.
Transferring the source policy requires the source and native digest to
agree on each invocation.

The driver compares 1,125 ordered pairs across three routes, five private
input vectors and five synthetic hash functions. A constant result makes
distinct openings agree in the public transcript. Selecting the first
field exposes the opening. An oracle accepting only one input reveals a
match through success alone. These examples establish no production hash
property. Claim inspection excludes foreign dispatch, callee execution,
proof verification and settlement.

## Chain and receipt observations

For two committed calls, the chain views agree exactly when the preview,
ordered caller and token states, and membership releases agree. The token
states determine the public supply change and recovered amount. This
criterion compares the membership results directly. Equal presence bits
alone do not identify a recipient. The full [membership release](../../proofs/ConfidentialTokenMintRelease.lean)
includes the recipient address. Two refusals expose the same decision. A
commit and a refusal always differ. The model assumes authenticated raw
states and makes no ciphertext secrecy claim.

The receipt model starts after the host has decoded canonical heights and
digests. Rust authenticates the transaction, contract state and inclusion
under the finalized head. The handoff model assumes the host binds the
typed journal, namespace and revision to the authenticated attempt. For
the emitted control plan and the separate decoded receipt controls, run
the [ScalarWitness replay](sdk-operation-coverage.md#reproduce-the-review) with
a new report directory. These observer rows grant no release approval.

Attempt revisions track one durable record independently of the private
state revision. The first write has no expected revision and creates
revision 1. An admitted retry with identical bytes retains the revision
when the caller supplies the current revision or its immediate predecessor.
The pre-broadcast Submitted write requires the current token even for
identical bytes. If two clients share the initial acknowledgement, the
first advances the revision and the second fails before broadcast.
Only revision 1 accepts a missing predecessor. Zero always fails. Changed
bytes require the current revision and room to advance within UInt64.

The host must serialize each decision with its write, keep stored revisions
positive and bind the digest to the exact record bytes. Admission includes
phase, immutable body, capacity and any required private receipt checks,
including on retry. The [persistence controls](../../scripts/proofs/SDKPersistence.lean)
exercise changed bytes, stale revisions and exhaustion. The model supplies
no proof of equivalence between Lean and either host store.

## Recovery after a lost private reply

A successful private compare-and-swap atomically retains the receipt with
the write. If the response disappears, the persisted attempt still says
`Accepted` with no CAS receipt. Its public phase is `AwaitingCas`. The
recovering client checks the loaded record and re-observes finality. The
cache returns the original receipt even for different writes under the
same identity. Recovery must compare the decoded writes and namespace
with the authenticated record.

An exact retry retrieves the original receipt even after another private
writer advances the namespace. Persisting `Committed` advances the attempt
revision once. Failure of the subsequent runtime acknowledgement leaves
the committed record intact. Reopening this record requires no new CAS.
The controls start the private revision at both `r0` and `r1` and check
changed bytes, crossed receipts and an exhausted attempt revision.

The proof assumes an unchanged Accepted record, an available attempt
revision, distinct committed bytes, authenticated re-observation and
retained receipts. The Accepted record holds no full inclusion snapshot.
Comparing inclusion across cold starts requires separate evidence.

## Pre-broadcast retries

For a fresh attempt, the driver model starts at the first journal write
after signing. Equal traces reveal the same action, retry kind and success
decisions for the stages reached. An explicit failure reply to the first
Prepared journal write triggers one automatic retry. A pending request or
lost network response never triggers this retry. After a refused cancellation
write, the model assumes a second explicit cancellation command.
A stale revision and a wrong digest on the Submitted write produce the same
error before broadcast. This observer excludes diagnostic text, timing,
private bytes and later chain outcomes.

The [Lean schedules](../../scripts/proofs/SDKPersistenceDriver.lean) include
input fault labels so the [Rust test](../../runtime/src/native_client/persistence_tests.rs)
knows which replies to supply. The observer sees only the retry and result
columns. The separate [journal check](../../sdk/typescript/test/journal.sh)
compares status, phase, durable acknowledgement and detachability with the
native driver. It checks fresh request IDs on retries and refuses late
acknowledgements. A pending broadcast request supplies no network result.

## Compare the journal with Rust

Run the [lifecycle comparison](../../scripts/proofs/replay-journal-lifecycle.sh)
with the pinned Lean and Rust toolchains.

```sh
bash scripts/proofs/replay-journal-lifecycle.sh
lake env lean --run tests/HostCasCorrelation.lean
cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --lib client::tests::host_journal
```

The [Lean generator](../../scripts/proofs/JournalLifecycleReplay.lean) starts
from a staged write. It reaches all 11 phases through 21 histories. Each
history receives 37 independent probes. The [Rust reader](../../scripts/proofs/replay-journal-lifecycle.rs)
rebuilds each history with the runtime lifecycle implementation. The 777
comparisons cover the effect or refusal, phase, transaction binding,
persistence and acceptance flags. Four negative controls alter the retry
effect, compare-and-swap request, crossed attempt and conflict outcome.
The separate host ABI test and Lean test consume the same 15 redacted
compare-and-swap cases.

Rust receives no digest in an execution-success notification. The comparison
uses the original digest and keeps journal construction outside this
projection. Lean separately checks digest equality on retry. The comparison
uses one granted namespace and canonical identities. It groups Rust errors
as refusals and does not establish equivalence for arbitrary traces.

## Negative cases and assumptions

The [mint caller](../../examples/openzeppelin/ConfidentialTokenComposition.lean)
uses the existing disclosure syntax. Removing the disclosure around the
commitment makes the source checker reject the call. Lean verifies this in
`undeclared_call_rejected`. A different
recipient cannot match the accepted membership fields. A different peer
gets no preview. Publishing the preview as the public event would distinguish
two refused calls. Overflow of a private amount changes the visible success
bit. The provider distinguishes branches with identical successful returns.

The [mint branch replay](../../proofs/ConfidentialTokenMintBranches.lean)
recovers the recipient and both presence bits in all four memo and epoch
cases. Changing the low recipient chunk from 9 to 10 produces a valid
header and a different address with the same bits. The new header fails
against the original public groups with the plan and tapes held fixed.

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

## PrivateClaim retries

The replay emits fresh ledger artifacts for PrivateClaim.claim and
checks two decoded VM steps and four refusal cases. After the two
accepted links, retries for the first nullifier differ only in the secret.
One reaches the spent map check and the other fails the circuit. Both
produce the same projected refusal. The raw diagnostics distinguish the
two admissible source invocations, so an all-outcomes policy for the
original raw source observer fails. A fresh key produces success for one
witness and refusal for the other.

These controls use a synthetic hash oracle. The projection describes
source outcomes following decoded histories. Native rejection transcripts,
host diagnostics and proof verification are outside its scope.

## Linked native mint observations

The caller replay and verified callee must agree on the destination,
selector and communication commitment. The [eleven theorems](../../proofs/ConfidentialTokenMintNativeObservers.lean)
also check the private operands directly. A digest match alone does not
establish equality of recipient, amount or opening. Two linked traces
have the same selected view exactly when the previews and membership
releases agree. Comparing committed chain views also requires equality of
the two ordered state pairs. A refusal suppresses the committed event
even when the peer projection contains a preview.

The [processor activity proof](../../proofs/ConfidentialTokenMintActivityPrivacy.lean)
shows the 75 skip slots reveal exactly the entering memo and epoch
presence bits on accepted processor traces. The selected linked view
already includes both bits. Publishing the schedule on a refused
settlement would distinguish traces with different bits even though
the chain view reports refusal for both.

The [mint owner](../../runtime/tests/confidential_token.rs) sends an offer
to the coordinator before receiving the draft. The [checked call](../../runtime/src/assembly.rs)
copies the execution schedule into the offer and checks agreement with the
circuit. The [wire encoder](../../runtime/src/composition_wire.rs) includes
the schedule alongside the program, state and context. An offer recipient
therefore learns both presence bits from slots 33 and 42 (zero based).
For each slot, a skip of four means present and an active operation means
absent. A later refusal does not retract this information. Share the offer
only with recipients authorized to see the full contents.
The [draft encoder](../../runtime/src/proof/composition.rs) embeds each
offer. In the funded mint fixture the coordinator sends this draft to
both owners, so the same disclosure applies to both.

The Rust test round-trips all four schedules with placeholder operations.
The Lean theorem covers accepted processor traces. Neither establishes
delivery to a particular peer or publication on chain after refusal.
A rejection before offer creation is a separate case.

```sh
cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml --lib \
  --features localnet \
  composition_wire::tests::mint_offer_recipient_sees_presence_before_settlement -- --exact
```

The [source token proof](../../proofs/ConfidentialTokenMintChainTokenEffects.lean)
requires the field modulus and a valid starting UInt128 supply. After a successful caller and token pair, all six call-effect lists are empty on both sides. No claim is made that lists from before the call are kept. Wallet funding, payer
identity and DUST fees lie outside this source model.

The [DUST observer](../../proofs/ConfidentialTokenMintDustObserver.lean)
adds spend count and total for a committed pair with a matching receipt
and funding transaction. A refused pair or crossed transaction yields no
observation. The development fixture accepts one through eight positive
contributions within the cap. A host assumption supplies the fee lower
bound. The model identifies no payer. For the same source pair, spends
of three and seven reveal a different count from one spend of ten.

The narrower `reviewedClaim` projection releases the reviewed token address,
mint selector and checked commitment only after both the link and settlement
succeed. The host supplies the settlement decision for the same attempt.
A failed link or refused settlement exposes only a refusal bit through this
projection. The proof compares this result with the source observer after
adding the checked link to admission.

The [committed release controls](../../scripts/proofs/MintCommittedReleaseControls.lean)
require both decisions and check that a changed recipient, memo presence or
epoch presence suppresses the decoded claim and membership despite a valid link.

The theorem assumes a valid mint trace, caller replay, authenticated
states, reviewed identities and the supplied oracle response. The
[decoder controls](../../scripts/proofs/ConfidentialTokenMintNativeObservers.lean)
use padded fields and a small test oracle. They check 64 membership
comparisons and reject 19 link changes and two invalid widths. The driver also
checks a separate two-run theorem. Minimal views agree exactly when both
decisions agree and, on commitment, the destinations and commitments match.
Three controls vary the destination, the commitment and the cause of refusal.
This driver theorem sits outside the 157 exported declarations.

Run the following command with the official parameters already cached
for the [proof-backed comparison](../../scripts/proofs/ConfidentialTokenMintLinkedObservers.lean).

```sh
source scripts/noctium-dev-env.sh
params="$NOCTIUM_CHECKOUT/build/verified-params"
NOCTIUM_CLAIM_MINT_PROOF_SRS="$params/bls_midnight_2p9" \
NOCTIUM_MINT_PROOF_SRS="$params/bls_midnight_2p15" \
bash scripts/proofs/replay-mint-caller-native.sh --linked
```

The script verifies the K9 and K15 proofs, reconstructs both statements
and then compares the selected fields in the same private workspace.
This check covers the linked intent before settlement.

On 18 December 2026 the replay matched 43 caller fields, 300 mint fields
and 18 membership groups. The observer rejected 19 changed cases. The
two calls must carry the same 32-byte parent commitment. Each call keeps
its own binding field. A crossed parent and a shared short parent both
failed. No private tape or opening appears in the report.

The [linked successor check](../../scripts/proofs/ConfidentialTokenMintLinkedSuccessor.lean)
uses the same K9 caller and K15 mint proofs. Rust projects the registered
account before and after the mint. Lean executes the checked Impact plan
and compares 60 active operations, 15 reads and the 12 modeled ledger slots.
The driver rejected 116 changes to the private comparison inputs. Dormant
slots use checked initial values. This fixture covers one new recipient
before settlement.

The [supply conflict check](../../proofs/ConfidentialTokenMintFreshSupply.lean)
models two offers with distinct identifiers on one authenticated snapshot.
After the first positive mint, the second identifier stays fresh but the
supply read is stale. The refusal preserves both modeled ledgers and the
spent list and produces no committed event. The 55-operation fixture checks
15 reads. Supply advances from 16 to 17, the old read fails, and replacing
only the old supply in the tape permits the step to 18. The proof assumes
the host rechecks the entering snapshot before settlement.

## Committed mint state

Matching a caller preview leaves the private seed, epoch, recipient
key and prior ciphertext unspecified. The [successor proof](../../proofs/ConfidentialTokenMintSuccessor.lean)
requires the entire source environment reconstructed from the callee
arguments and streams to equal the environment used by the committed
pair. Determinism then gives the same successor for both runs. The
proof fixes the new supply, recipient ciphertext, memo history and the
state of every other account.

With an encoded initial ledger and authenticated reads, the checked
Impact operations produce the encoded successor and the exact modeled
read sequence. A successful pair result and a verified trace are
premises. The proof establishes no network delivery or finality.

The [decoder controls](../../scripts/proofs/ConfidentialTokenMintSuccessor.lean)
keep the caller claim fixed across 39 alternate input records and reject
crossed inputs. Ten malformed argument or tape cases also fail. This
local test uses padded reads. The separate K9 and K15 run checks the
intent before settlement.
