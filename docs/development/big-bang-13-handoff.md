# Big Bang 13 maintenance proposals from Node

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

The circuit sizes on this page are from Ledger 9 with ZKIR 3.2.1,
[an earlier target](../guide/README.md#the-target-profile).

Building on [Big Bang 12](big-bang-12-handoff.md), a Node worker now
proposes a verifier replacement or a contract lock. The contract's owner
signs outside JavaScript. The worker then funds, approves, checkpoints and
broadcasts the change. Rust derives and checks every update.

## Not done

- Browser maintenance has no adapter or test. The browser bundle changed
  only through the shared TypeScript driver.
- Schema migration and public networks remain outside these results.

## Flow

1. The host restores the contract and obtains the state token from a
   finalized call.
2. `authorizeNativeMaintenance` asks Rust to describe an unsigned update for
   the held state. The adapter compares the description with the request it
   sent to Rust, including the action, contract, profile and TTL.
3. The owner receives the frozen proposal and signs `signingBytes`.
4. Rust derives the update again and accepts only the current authority's
   signature. Success consumes the state token.
5. `nativeMaintenanceAttempt` funds, asks for approval, checkpoints the
   transaction ID, broadcasts once, observes finality and commits.

The [upgrade guide](staged-verifier-upgrade.md#propose-and-submit-from-node)
has the commands. The [C ABI](native-client-abi.md#propose-maintenance-for-an-outside-signer)
and [Node README](../../sdk/node/README.md#propose-maintenance-for-an-outside-owner)
describe the interfaces.

## Who holds the owner key

In both ledger runs the Rust parent process held the owner key. Node sent the signing bytes
and received a signature. The parent signed only when Node's
bytes equalled the update it derived independently. It also checked that the
serialized key was absent from Node's configuration and report. Localnet
funding uses the public development genesis seed, which has no authority over
the contract.

## What the signature covers

The ledger's signed bytes hold the contract address, the updates and the
maintenance counter. Everything else in the proposal is for information.

- **Contract data is not covered.** An ordinary call changes the data without
  moving the counter. A test signs a replacement before a call and uses the
  signature after that call. The in-memory ledger accepts it and keeps the
  newer data.
- **The TTL is not covered and is not an expiry.** Anyone holding the signature
  can reuse it with a new TTL until the counter moves. Cancelling, aborting or
  denying funding after signing does not revoke it. Only another maintenance
  update moves the counter.
- **The prior verifier is not named in the bytes.** On one ledger history it
  cannot differ at the same counter. The pinned ledger changes an operation's
  verifier only in a maintenance update, and each update advances the counter
  by one. The replacement verifier is in the signed bytes. The bytes also name
  no network, so this reasoning does not cover another chain or fork that holds
  the same contract address.

The ledger defines these bytes, so the SDK cannot add fields to them.

## Local ledger runs

Both runs used macOS and separate development ledgers. Ledger WASM decoded
all five states and both maintenance transactions in each.

| Record | Finalized blocks | Replacement | Lock |
| --- | --- | ---: | ---: |
| [Checkout](sdk-staged-upgrade-proposal.json) | 4, 7, 10, 13, 16 | 10 | 16 |
| [Installed SDK](sdk-staged-upgrade-proposal-installed.json) | 5, 8, 11, 14, 17 | 11 | 17 |

Each worker exited with code 42 after broadcast and before the
acknowledgement. Both the replacement and the lock recovered from `Submitted`. Each recovery made one private commit and no submission.
A replay after the lock made no private write.

The installed run checked all 26 package files against archive
`06a320bff514165b0913349a6509426eb26b1377f1be427f8bd2d3aa4b9736bc`.
The archive and runtime binaries stay local.

## Refusals

No run sent an invalid or repeated transaction to the node.

| Refused | Ledger runs | Fixtures and in-memory tests |
| --- | --- | --- |
| Signature from a foreign key | Both changes | Rust unit test and K6 sequence |
| Owner's signature over altered bytes | Both changes | Rust unit test and K6 sequence |
| Funding or signing approval denied | Both changes | Node fixture, funding only |
| Lock's signature against the earlier replacement and counter (`crossedUpdate`) | Lock | Rust K6 sequence, using a moved counter |
| Spent replacement with its own signature (`spentUpdate`) | Lock, by local ledger validation | None |
| Empty, truncated or extended signature | No | Rust unit test and K6 sequence. The Node fixture covers the empty case. |
| Proposal that differs from the request | No | TypeScript tests and Node fixture |
| Changing action object, extra action fields or `toJSON` | No | TypeScript tests and Node fixture |
| Unknown request field or ABI version | No | Native ABI test |
| Abort before or during the owner's decision | No | Node fixture |
| Approval for another event, contract or attempt | No | Node fixture |
| Failed checkpoint | No | TypeScript tests |
| Proposal for a locked contract | No | Rust K6 sequence |

Rust validates the sealed transaction against the current chain state before
the checkpoint. The spent replacement stopped there. The native status was
`noctium_client_InvalidTransaction`. That status carries no transaction
identity, so the TypeScript driver reports `invalid_reply` instead of a
ledger-specific error. A caller cannot distinguish the two from the SDK
error alone.

The crossed probe changes the action and the counter together. It does not
isolate contract data, which the signature does not cover.

## Independent review

A separate agent reviewed commit `55475f80`. No person reviewed it. The review
found six problems, and all six were fixed before the branch was pushed.

| Finding | Fix |
| --- | --- |
| The adapter read the caller's action again after sending it to Rust. A changing object could show the owner a replacement while Rust prepared a lock. | The adapter shows the parsed copy of the bytes it sent. The driver reads each field once, requires the exact fields and returns `locksContract`. |
| The text said a signature was tied to the state it was made for. | The text now names the covered fields. Two Rust tests pin the behaviour. |
| The text did not say that the TTL is not an expiry. | The adapter, C header and guides say so. |
| CI passed with signature verification disabled. | Two tests without bundles joined the filter of the smoke workflow, which someone must start by hand. The pull-request job checks only retained records. It now includes the prepared submission and both proposal records it skipped. |
| The live `staleState` label claimed more than the probe showed. | The probe is now `crossedUpdate`, with its limits stated. |
| The validator accepted a false signing digest and changed TTLs. | Reports keep the signing bytes and finalized extrinsic. The checks recompute both hashes and match the TTL. The checkout report records its addon and runtime digests. |

Both ledger runs were repeated on the fixed code. Their reports replace the
unpublished ones.

## Input pins

- The constructor conformance replay ran again against the changed
  `native_ffi.rs`. Its report,
  proof and model digests match the retained record. The replay checked all
  65,536 states before the pin changed.
- Two separate installs produced the same browser adapter bundle and rebuilt
  the previous pin from `34765ea1`. The Node adapter pin follows the reviewed
  source. Both pins admit inputs to the hosted replay. They are not replay evidence.
- Earlier records keep their original bytes and identities.

## Regression checks

Each change was introduced alone in a separate worktree with its own Cargo
target directory. The unchanged code passed before and after each set.
In the table, "K6 sequence" means
`post_call_replacement_preserves_storage_and_accepts_successor` and "ABI
test" means `maintenance_proposal_abi_checks_the_request_before_any_handle`.

| Deliberate bug | Test that caught it |
| --- | --- |
| Skip the signature check | `maintenance_authorization_needs_the_owners_exact_signature`, `maintenance_signature_binds_the_counter_but_not_the_state_or_ttl` and K6 sequence |
| Accept trailing signature bytes | `maintenance_authorization_needs_the_owners_exact_signature` |
| Add the state token to the signed bytes | `maintenance_authorization_needs_the_owners_exact_signature` and `maintenance_signature_binds_the_counter_but_not_the_state_or_ttl` |
| Put the wrong TTL in the update | `maintenance_signature_binds_the_counter_but_not_the_state_or_ttl` |
| Sign a fixed counter | `maintenance_authorization_needs_the_owners_exact_signature` and K6 sequence |
| Sign the next counter | K6 sequence |
| Swap the reported state digests | K6 sequence |
| Report the replacement as the prior verifier | K6 sequence |
| Always report an unlocked contract | K6 sequence |
| Lock without an authority update | K6 sequence |
| Take the state token before authorization | K6 sequence |
| Accept any ABI version, or unknown request fields, tested separately | ABI test |
| Leave output set after an error, for each entry point | ABI test |
| Allow authorization on the main thread | Node: maintenance is refused on the main thread |
| Skip the abort check after the owner decides | Node: abort as the signature is handed back stops the start |
| Leave the start entropy in memory | Node: a native refusal wipes entropy |
| Let the caller choose the attempt's event | Node: an attempt funds, approves, checkpoints, submits once and commits |
| Ignore the proposal's TTL, contract or lock flag, tested separately | TypeScript: a proposal for another contract, action, TTL or malformed value never reaches the owner |
| Read the caller's action again, or show the owner the live object | Node: the owner sees the action Rust received when the caller object changes on every read |
| Accept extra action fields | TypeScript: an action must have exactly the fields of its kind |
| Read the reply's fields twice | TypeScript: proposal facts are read once and must be plain values |
| Submit maintenance without authorization | TypeScript: only an explicitly authorized maintenance driver can submit |
| Ignore the reported authority key | `test_proposal_rejects_another_authority_or_malformed_values` |
| Ignore the reported action, counter, states and refusals | `test_proposal_binds_both_changes_to_their_states` |
| Accept the same signing bytes for both changes | `test_proposals_are_distinct_and_share_one_owner` |
| Trust the reported signing digest or ignore the finalized TTL, tested separately | `test_proposal_matches_the_finalized_ttl_and_signing_bytes` |
| Ignore the checkout run's native library digests | `test_checkout_run_records_its_native_libraries` |

With signature verification disabled, the exact filter used by the smoke
workflow fails two of its 16 tests. Replacing the signature decoder with
the ledger's `tagged_deserialize` changes nothing, because that function also
rejects trailing bytes.

On the final code, 243 TypeScript, 89 Node and 32 staged-upgrade tests pass. The
Rust library suite passes 222 tests, with 112 ignored. The two ignored K6
sequences passed separately with their bundles.

One test is unreliable when the whole suite runs in one process.
`maintenance_proposal_abi_checks_the_request_before_any_handle` failed in 3 of 7
later local runs of a branch that contains this code. Tests share the runtime's
two work slots, and the test does not expect `LIMIT` when other tests hold both.
The runtime's answer is correct. The test needs to wait for a slot.

## Hosted runs

These workflows were started by hand on commit `5abb1f15`. After it, only this
document and the smoke workflow changed.

| Workflow | Result |
| --- | --- |
| [Linux SDK qualification](https://github.com/awjreynolds/noctium/actions/runs/51215019646) | Passed. Node and Chrome ran `ScalarWitness.claim` on four new development ledgers. It does not cover maintenance proposals. |
| [Compiler and contract examples](https://github.com/awjreynolds/noctium/actions/runs/51215311935) | Passed |
| [Native proof smoke](https://github.com/awjreynolds/noctium/actions/runs/51215307998) | Cancelled at its 120-minute limit during the last check, the guarded-read proof. Every earlier check passed, including the 16 maintenance signature and recovery tests. |

The smoke workflow now runs the same checks in two parallel jobs. Its result on
the final commit is recorded in the pull request. The pull-request check covers
the diff and retained records only.

## Reproduction

Check the retained records without a ledger.

```sh
python3 -B scripts/proofs/replay-staged-upgrade.py --check-node-proposal
python3 -B scripts/proofs/replay-staged-upgrade.py --check-installed-proposal
python3 -B tests/test_staged_upgrade.py
```

For the ledger runs, follow the
[Node reproduction](big-bang-12-handoff.md#reproduction) and replace
`--live-node-recovery` with `--live-node-proposal`. Use a separate
`CARGO_TARGET_DIR` when another worktree builds the runtime.
