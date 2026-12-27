# Eligibility escrow pilot

> Current qualification needs evidence from R16-review, R6-c, R6-c2, R9d-Bounded. See the [pending records](../compatibility/pending-evidence.json) before using the historical results.

The [source contract](../../examples/EligibilityEscrow.lean) holds one grant in four cells. A private credential must hash with the public beneficiary under domain 17 to the stored eligibility tag. A successful `release` moves the entire locked UInt64 amount to one public credit and records the payee. A second release fails because the locked cell becomes zero.

The [Lean proof](../../proofs/EligibilityEscrow.lean) covers the actual source entrypoint. `release_iff` characterizes successful execution for any canonical input and any supplied Poseidon oracle, including oracle failure. `release_once` proves the credit, frame and replay property. The kernel checks wrong credential, wrong registration and insufficient funding examples. These statements assume the supplied hash oracle and a canonical four-cell initial state. They do not assert collision resistance or transfer funds outside this contract.

The [standalone verification policies](../../proofs/EligibilityEscrowVerification.lean) check the payout and privacy of successful source executions. The [artifact proof](../../proofs/EligibilityEscrowArtifact.lean) starts from a satisfying circuit assignment and a successful modeled Impact execution. Assuming agreement between the native and source hashes, the proof links all three ledger reads and 22 transcript groups to the same source payout.

In the other direction, [admitted_executes_artifacts](../../proofs/EligibilityEscrowArtifactProgress.lean) starts from the author’s invariant, precondition and enabled predicate. Under the same hash agreement, every such release has a satisfying witness for the decoded circuit. The decoded Impact program produces the paid state with the same 22 public groups.

The [privacy theorem](../../proofs/EligibilityEscrowArtifactPrivacy.lean) compares two successful releases with the same public request and initial ledger. Public inputs, activity, transcript groups, returns and final ledger agree. A test oracle accepts credentials 9 and 11 for the same request. Exposing the private input would distinguish those releases. The theorem excludes failures, commitments, proof bytes and host behavior.

Build the Lean prerequisites listed at the top of the [artifact replay](../../scripts/proofs/replay-eligibility-escrow-artifact.sh). Run `bash scripts/proofs/replay-eligibility-escrow-artifact.sh` to compile the standalone operation, compare the decoded Impact and ZKIR programs and exercise rejection cases. The comparison accepts equivalent JSON encodings. The theorem covers the decoded programs. Rust processor agreement, proof verification and deployment identity require separate checks.

The two tests below run in the groups `emitted` and `proofs` of the [native proofs workflow](../../.github/workflows/native-proofs.yml). It compiles the source again and fails when an expected test did not run.

The [native test](../../runtime/tests/eligibility_escrow.rs) checks the emitted ZKIR and Impact state transition. It rejects a wrong credential, changed beneficiary, wrong registration, existing credit, empty escrow, replay and altered public credit.

The [offline proof test](../../runtime/tests/eligibility_escrow_proof.rs) pins the circuit and official SRS bytes, verifies the native proof for a credit of 42, and rejects a changed public credit and a verifier key for an altered hash domain. The single operation has no deployed verifier or finalized receipt. Independent authors and reviewers are still needed for the roadmap acceptance gate.

## Registry preservation

The [operation proof](../../proofs/EligibilityRegistryOperation.lean) covers
`EligibilityRegistry.authorize` on the earlier 3.2.1 target. For a canonical
three-cell registration, every successful source call has a satisfying
assignment. Conversely, any satisfying assignment whose ledger comparisons
succeed gives the same authorized transition. The credential must match
the tag, the beneficiary and tag must match the stored values, and the
registration must be unused. Only the used flag changes. Replaying the
old reads against a spent registration fails the ledger comparisons.
Supplying the new spent flag instead fails the circuit assertion.

The [byte checker](../../proofs/EligibilityRegistryIdentity.lean) reproduces
the source lowering and compares both files with independent specifications.
The [circuit proof](../../proofs/EligibilityRegistryRelation.lean) separates
two ordered call arguments from the private credential and three public
reads. Its 28 instructions produce 12 active Impact groups with 38 fields.
The [ledger proof](../../proofs/EligibilityRegistryImpact.lean) checks the
operations, reads and final stack. The replay rejects reversed arguments,
each of four missing assertions, a false write, a changed slot and a missing insert.

The default assembly test compares each call's public transcript with its
checked preimage. Vault field 29 must equal the registry commitment. Lean
reconstructs all 87 vault and 40 registry fields for the assembled intent.
The proof run writes a separate pair of statements and repeats the comparison
using the proved intent. The policy-only run skips native execution.

With `--with-proofs`, the [native pair test](../../runtime/tests/eligibility_escrow_proof_pair.rs)
checks the registry inputs, commitment and all 38 transcript fields against
the verified statement. Changing the commitment, old spent flag or new flag
individually invalidates the proof. [Lean](../../scripts/proofs/EligibilityRegistryFields.lean)
compares all 12 operation groups with both models for beneficiary 7 and the
fixture's public tag. This checks one execution.

The model assumes agreement between the source and native hash oracles,
canonical scalar encodings and the selected state layout. The proof does
not cover the Rust implementation, proof verification, the vault circuit
or authentication of the deployed contracts.

## Two-contract composition

The [vault circuit proof](../../proofs/EscrowVaultRelation.lean) checks the
105 instructions emitted for `EscrowVault.release`. For every satisfying
assignment, the locked amount is positive, the previous credit is zero
and both fit in 64 bits. The claim uses the registry address read by the
vault, the [authorize selector](../../proofs/EscrowVaultSelector.lean)
and the supplied hash of the opening, beneficiary and tag. The transcript
clears the locked amount, credits the full balance and records the beneficiary.
The [85 public fields](../../proofs/EscrowVaultGroups.lean) determine the
two address limbs, low selector limb, commitment, funding, prior credit
and beneficiary. The [reverse proof](../../proofs/EscrowVaultCompleteness.lean)
constructs a satisfying assignment for every valid input and the specified
transcript. The replay checks seven altered circuits.

With `--with-proofs`, the replay compares all 85 vault fields against Lean
for the 42-unit payout to beneficiary 7. The verified vault claim and
registry statement share the same commitment. Changing the claim
commitment, credit or payee separately invalidates the vault proof.

### Proof headers and ordered arguments

The [preview proof](../../proofs/EligibilityEscrowPreview.lean) preserves
the ordered fields for any split of these active groups between guaranteed
and fallible transcripts. The [header proof](../../proofs/EligibilityEscrowHeaders.lean)
derives the two statements given successful preview and serialization,
matching addresses and entrypoints, the same parent commitment bytes and
nonzero openings. The registry hashes its opening, beneficiary and tag in
order. The vault hashes its own opening alone. Its claim carries the
registry digest. The proof assumes agreement on the hash observations.

Rust verifies both proofs and recomputes the communications commitments.
Lean uses those commitments and reconstructs each binding field from
the public ledger metadata. The replay compares all 40 registry fields
and 87 vault fields, including both headers. Reversing the registry
arguments or zeroing the vault commitment invalidates the respective
proof. Changing the serialized parent changes only the binding field.
The temporary files contain public tags or commitments, groups,
statements, costs, serialized effects and call identities. Neither
openings nor private tapes enter these files. The host still supplies
the serialized effects and parent point. The check does not validate
the point or prove the Rust serializers correct.

### Vault ledger execution

The [vault certificate](../../proofs/EscrowVaultIdentity.lean) compares
both emitted files with fresh lowering and checks all 19 plan operations
against an independent specification. Seven additional plan mutations
change the target, selector, argument order, claim, credit, payee or final
insert. Each must fail the independent comparison.

The [payout proof](../../proofs/EscrowVaultOperation.lean) evaluates the
last 15 operations from the parsed plan and runs them on the scalar
machine. Successful execution requires the original balances, a positive
locked amount and zero credit. The successor clears the locked amount,
credits the whole balance, sets the payee and preserves slot zero.
Replay from the cleared balance fails. The converse constructs an
execution for every valid input with the specified claim and successor.

The first four operations read a Bytes32 address and issue the claim.
The [address proof](../../proofs/EscrowVaultAddress.lean) reads the registry
from the source vault. For any canonical 32 bytes,
the high byte and little-endian low 31 bytes uniquely recover the address.
When those limbs enter the payout proof and the transient hash agrees,
the observed target, selector and commitment match the evaluated source
claim. A child with a different address fails admission. The native fixture
uses bytes 0 through 31 to expose byte-order errors. Changing either
address limb in both the read and the claim invalidates the proof.
Slot zero stays abstract in the scalar
machine. The proof does not decode a Rust storage object, execute the
kernel claim set or authenticate a deployed child.

### Joined authorization and payout

The [pair proof](../../proofs/EligibilityEscrowPair.lean) checks one request
against both certified operations. The registry starts with a beneficiary,
tag and spent flag. The vault starts with zero credit and payee, a canonical
registry address and a locked amount. The two witnesses share the request's
beneficiary and tag. The registry read values and both machine successors
are independent inputs to the proof.

`verified_iff` proves witnesses exist exactly for a matching credential,
registration and tag, an unused record and a positive 64-bit locked amount.
`native_successors` proves the registry marks the record used and the
vault transfers the whole balance to the beneficiary. For a funded vault,
`funded_iff` proves the source commits exactly when those witnesses exist
and the supplied child matches the address, selector, commitment, beneficiary
and tag. Otherwise the modeled atomic host retains both starting states.

The proof assumes agreement on the registry hash and agreement on the
transient hash for this request. The host must
authenticate the deployed child, bind the shared request to the intent and
commit both states atomically. The theorem does not establish these host
properties or infer equal arguments from equal digests.

The [payout comparison](../../proofs/EligibilityEscrowPayoutBridge.lean) projects
the funded pair onto a standalone escrow with zero prior credit and payee.
Under the checked artifact and hash assumptions, commitment requires standalone
payout success, the registered beneficiary, an unused registry entry and the
exact linked child. Together these conditions suffice. A mismatched child
leaves both ledgers unchanged. A committed pair satisfies the standalone
conservation and replay rules. The standalone circuit witness uses separately
checked artifacts. The two deployments have distinct proof obligations.

The linked vault needs a child call. The ordinary evaluator refuses
`EscrowVault.release` in isolation. The standalone source registrations
belong to `EligibilityEscrow.release`, a different contract.

The [linked functional proof](../../proofs/EligibilityEscrowLinkedFunctional.lean)
starts with a positive UInt64 balance, zero prior credit and a zero payee.
The source and modeled hash operations must agree. A matching eligible child pays the full balance
once. The 42-unit example also checks a changed child commitment. Refusal
preserves both ledgers. No retry from the paid state succeeds.

The [linked privacy proof](../../proofs/EligibilityEscrowLinkedPrivacy.lean)
compares two successes from one starting state. Their evaluated claims and
owner ledgers agree exactly when the supplied child commitments agree. The
observer publishes nothing on refusal. The proof assumes this publication
rule and leaves host authentication and atomic settlement to the host.

Run `bash scripts/proofs/replay-eligibility-escrow-composition.sh --policy-only`
for the [candidate policy](escrow-linked-policy-candidate.json), the 17
[linked statements](escrow-linked-evidence.json) and the five emitted files.
The replay checks the source pins, both operations and the full manifest.
Ten source pins already differed from the candidate before the constructor
checks changed, including both identity files. The candidate covers its
pinned revision only. Current sources need fresh evidence and independent review.

Use `python3 -B scripts/proofs/diff-escrow-linked-policy.py CANDIDATE.json`
to compare a proposed public record with the pinned baseline. The report
separates changes to observers, policy, operation coverage, theorem roles,
sources, artifacts and approval claims. Use the [statement comparison](observer-policy.md#review-changes-to-a-public-report)
for changes to propositions and axioms. Neither command grants approval.

The [sequence fixture](../../tests/fixtures/escrow-linked-reduced-sequence.json)
starts with 42 locked units. A child with commitment 52 fails. Commitment
51 pays beneficiary 7, then the same call fails on replay. The
[source driver](../../scripts/proofs/EscrowLinkedSourceSequence.lean) and
[decoded driver](../../scripts/proofs/EligibilityEscrowLinkedSequence.lean)
also start again from the original state with only the last two calls.
A policy accepting the retry first disagrees at step three in the full
sequence and step two in the reduced sequence.

The decoded run checks concrete ZKIR assignments and the emitted Impact
operations. It checks the vault prefix groups and executes the scalar
payout suffix. A synthetic sum models hashing. Child admission and atomic
installation of both states use the host model. These rows describe public
test inputs and modeled counters, separate from funded ledger receipts.

Two [guard controls](../../proofs/EligibilityEscrowLinkedAdequacy.lean)
separate progress from reachability. Requiring zero funding excludes the
42-unit payout and leaves progress vacuous. Ignoring the child address
admits a redirect whose execution fails. The [refusal control](../../proofs/EligibilityEscrowLinkedRefusal.lean)
changes only the credential. One failure occurs at registry authorization
and the other at child matching. Raw errors reveal the difference even
though both owner ledgers stay unchanged.

The [committed comparison](../../proofs/EligibilityEscrowCommittedComparison.lean)
takes two checked traces with a winning submission in each. Equal standalone
outcomes require the same amount, beneficiary and registration tag. The two
owner ledgers also expose the registry address. Comparing complete committed
reports requires both binding fields and both communication digests to agree.
The [comparison driver](../../scripts/proofs/EligibilityEscrowCommittedComparison.lean)
checks ordered hash operands against decoded ZKIR before applying the synthetic
sum. Swapping operands leaves the sum unchanged, so the order check matters.
Changing the opening from 11 to 12 changes the
registry digest from 51 to 52. Both ledgers and the payout still agree. These
are modeled reports, separate from native proof and receipt bytes.

The [sequence proof](../../proofs/EligibilityEscrowPairHistory.lean)
extends the funded result to any finite list of submissions with no
intervening writes. Each submission supplies a request and a child.
The source commits precisely the first submission with witnesses for
both operations and a matching child. All other submissions leave the
two states unchanged. The proof checks the identity of the winning
submission and both final states, including the case with no winner.
The replay tries a wrong credential, changed beneficiary, changed
commitment and reversed address before a valid request. A second valid
opening and a replay of the winner produce no further payout.
This result uses the same hash and host assumptions for each submission.

The theorem `final_ledgers_eq_iff` compares two histories starting from
the same funded state. Both final ledgers agree exactly when both histories
have a qualifying submission or neither does. A payout empties the locked
balance and credits the registered beneficiary. The initial positive balance
distinguishes a payout from no payout. Credentials, openings and the number
of attempts need not agree. This observer sees only the two final ledgers.
The theorem excludes transaction headers, timing and failure messages.

An observer who reads both ledgers after every attempt learns more.
`ledgerTrace_eq_iff` proves two such traces agree exactly when the attempt
counts and first qualifying positions agree. The position equals the list
length when no attempt qualifies. In `reordered_attempts`, swapping a
rejected request and the winner changes the first observation but leaves
the same final ledgers. This observer needs access to failed attempts.
A chain reader who sees only committed transactions has a different view.

The [committed statement proof](../../proofs/EligibilityEscrowObserver.lean)
fixes the funded starting state and compares two finite histories. Assume
source and hash agreement for every submission and linked, verified
previews for each committed pair. No failed attempt needs a preview.
Then the complete committed statements and both final ledgers agree
if and only if the optional headers agree. No payout gives no headers.
For one payout, the binding and digest of each call determine all 87
vault fields and 40 registry fields. The registry digest also occurs
in the vault claim.

The history test uses a synthetic publisher. Changing the winning opening
changes the test digest even when the final ledgers agree. The native
comparison reconstructs both statements from their four header fields
and the fixture state, then changes each header in turn. The theorem
assumes no hash injectivity and makes no claim about credential secrecy,
transaction metadata, timing or host authentication.

The [registry and vault source](../../examples/EligibilityEscrowComposition.lean) separates private eligibility authorization from the public escrow credit. `EligibilityRegistry.authorize` verifies the credential and marks its record used. `EscrowVault.release` reads the registry address and claims that authorization before it writes the credit. The [Lean proof](../../proofs/EligibilityEscrowComposition.lean) checks the actual effect order and selector, proves that the ordinary single-contract evaluator cannot execute the vault operation alone, and rejects a changed registry address at the evaluated-claim boundary.

The two-attempt pilot commits both owner states only on success. The first attempt sets `used` and credits 42. Replay refuses and retains both post-states. The `droppedCredit` mutation removes the credited write. A typed observer sees a public credit of 42 for the original and 0 for the mutation after one accepted request. This one-request prefix distinguishes the policies.

The [authenticated source proof](../../proofs/EligibilityEscrowAuthenticated.lean) checks the child against the evaluated claim and supplied call. For a funded vault, a matching unused registration and the stated field bounds, the operation credits the full locked amount to the beneficiary and preserves the sum of locked and credited funds. The model uses sum oracles and assumes the host authenticates the installed child and commits both states atomically.

The [history proof](../../proofs/EligibilityEscrowHistory.lean) starts with a canonical three-cell registration and any vault state. Each request supplies field-bounded registry inputs, an opening and a child. Across any finite sequence, either all attempts fail and both states stay unchanged, or exactly one request commits and its entire result survives the suffix. The [registry success criterion](../../proofs/EligibilityRegistryVerification.lean) rules out a second success even if callers change their inputs. For a vault with a 32-byte registry address, positive UInt64 funding, zero initial credit and a zero initial payee, `funded_history` determines the exact final states. Either every request fails, or one eligible request spends the registration, reduces locked funds to zero and credits the registered beneficiary in full. The sum of locked funds and credit stays constant. The proof derives beneficiary agreement from successful authorization. One checked sequence rejects a changed child, credits 42 on the next attempt and retains both states across arbitrary retries. The theorem assumes serial execution without intervening writes. It does not prove that native execution implements the host rule. Independent policy review and verification of the host’s serial commit rule remain open.

Run `bash scripts/proofs/replay-eligibility-escrow-composition.sh` for fresh compiler output and the [native assembly check](../../runtime/tests/eligibility_escrow_composition.rs). The test checks both exact first post-states and one parent-child intent. Each operation rejects a second check from its first post-state; a second pair built from those replay executions is rejected, so no second checked intent is adopted. The replay also compiles a source copy with only `write credited := funded` removed. Its separately pinned ZKIR and Impact files assemble a first pair with public credit 0. The one-request prefix distinguishes the policies in source and native checks. Changed target, committed tag, selector, opening and missing child reject. This local assembly check stops before cryptographic proof or ledger submission. The changed source copy has no funded receipt.

To run the assembly checks and the unfunded [two-proof check](../../runtime/tests/eligibility_escrow_proof_pair.rs) together, use `bash scripts/proofs/replay-eligibility-escrow-composition.sh --with-proofs`. Both checks use the same freshly emitted registry and vault artifacts. The proof test pins both relations and official K9 parameters, attaches a registry proof and a vault proof to one checked intent, and verifies each in its own slot. Swapped proof slots and a changed intent commitment reject. Both keys and proofs come from one local process.

The same command compiles the pair again with `--dedup-range-checks`.
For this example on the earlier 3.2.1 target, both ZKIR files, both
Impact plans and the manifest match the default build byte for byte.
The replay compares the complete directories before reusing one proof
run. Any difference stops the check. This comparison establishes no
cost reduction or general equivalence for other programs.

The [funded localnet test](../../runtime/tests/eligibility_escrow_funded.rs) uses separate registry and vault proof-owner processes and one frozen draft. Run `python3 -B scripts/proofs/replay-eligibility-escrow-funded.py` with the pinned local toolchain and disposable development node images. The test deploys both operations with their pinned verifier keys, rejects crossed proof slots, finalizes one shared intent and compares both complete tagged post-states. The public [receipt report](eligibility-escrow-funded-receipt.json) records the exact operation, parameter, runtime, transaction and state digests for a synthetic Ledger 10 run. At inclusion height 11, the registry is used and the vault has zero locked, 42 credited and payee 7. The node and relay were removed after the run. Independent builders, external authors, public-network deployment and release review remain open.

Both owners replayed the frozen public reads against the entering state and reproduced their complete finalized data. Repeating the reads against the final state failed with `ReadMismatch`. Each owner also prepared the same operation again with the original inputs and the final state. Both native checks rejected replay before a second proof or submission. The node returned unchanged states afterward.

The coordinator rejected the correctly ordered proofs on a second draft with the same calls and a different binding. The [public audit](eligibility-escrow-funded-audit.md) rejected a recorded finality height below inclusion. The auditor reverified both sealed transaction proofs against the installed keys and rejected a changed binding for each. Lean reconstructed all 40 registry and 87 vault fields from the sealed transaction’s public data and the audited addresses. The receipt includes both ordered statement digests. The receipt records finality at height 11. Its bundle entries identify the compiler revision used for this run.

### Atomic pair evidence

[EligibilityEscrowAtomicPair](../../proofs/EligibilityEscrowAtomicPair.lean) models the vault as caller and registry as callee. It stages the vault claim and payout against the entering vault ledger, then stages registry authorization against the entering registry ledger. The source success relation matches both successors. Errors stay outside the equivalence. `AtomicPair.commit` installs both successors and records the intent ID only after host acceptance.

[Examples](../../proofs/EligibilityEscrowAtomicPairExamples.lean) show funded settlement, redirected-target rollback, and replay refusal. The model assumes the host authenticates calls, intent ID, and final decision against one snapshot, plus checked artifact evidence and hash agreement. It does not prove ledger implementation or host behavior.

[Decoded execution](../../proofs/EligibilityEscrowAtomicDecoded.lean) connects
a fresh host-accepted commit to a matching checked child and both native
successors under the linked scope. [Refusal](../../proofs/EligibilityEscrowAtomicDecodedRefusal.lean)
preserves the entering snapshot exactly when no matching execution exists.
[Late failure](../../proofs/EligibilityEscrowAtomicPairNegative.lean) stages
the 42-unit payout and admits the child. The registry then rejects stored
beneficiary 8 for requested beneficiary 7. Neither ledger nor the spent list
changes. A separate check changes only the spent list to block a payable intent.
