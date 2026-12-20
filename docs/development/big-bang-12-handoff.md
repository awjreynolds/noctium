# Big Bang 12 staged upgrade recovery

[PR #2689](https://github.com/awjreynolds/noctium/pull/2689) merged into `main` on 20 December 2026
at [`8ba79a77`](https://github.com/awjreynolds/noctium/commit/8ba79a77b23781b351c85f612b74b52520f55ba7).
Building on [Big Bang 11](big-bang-11-handoff.md), a Node worker now
submits a verifier replacement or a contract lock prepared, funded and
signed by Rust. After a lost acknowledgement, a fresh worker verifies
the original transaction and commits private state once.

## Hosted checks

- [Linux SDK qualification](https://github.com/awjreynolds/noctium/actions/runs/50648926520) passed
  on `26ec4aef` in 1 h 29 min 28 s. The [TypeScript replay](typescript-sdk-replay.md)
  tested normal submission and dropped acknowledgements on four fresh
  development ledgers, two each for Node and Chrome.
- [Compiler and contract examples](https://github.com/awjreynolds/noctium/actions/runs/50639210492)
  and [native proof verification](https://github.com/awjreynolds/noctium/actions/runs/50639189142)
  passed on `8d24315d`. Only the Linux job timeout changed afterward.

## Contract maintenance on macOS

The funded maintenance tests below used separate local development ledgers.
The Linux SDK run covered `ScalarWitness.claim`. Browser maintenance, schema
migration and production deployment remain outside these results.

The [funded development run](sdk-staged-upgrade-recovery.json) records
deployment, the original call, verifier replacement, the successor call
and locking at one address. The state reader from
`@midnight-ntwrk/ledger-v9` 1.0.2 decoded all five receipts. The saved
value changed from 0 to 14, stayed at 14 through replacement, then reached
15 and stayed there through locking.

## Restart boundaries

For both maintenance actions, the submitting child exited with code 42
after broadcast and before returning the acknowledgement. The parent dropped
the operation handle and deployment target before submission. After the
exit, the parent rebuilt a target from the verified bundles,
constructor and original public key. Its initial address had to differ from
the deployed address. The parent then restored the deployed address from
the committed deployment journal. Both recovery entries identify the same deployment
transaction. The parent checked the maintenance journal at `Submitted`
against the retained immutable digest and signed bytes, then observed
finality without submitting again.

The parent dropped the runtime and journal handle before the private
compare-and-swap. The public Rust method `recover_maintenance_client`
requires the attempt ID and the canonical transaction ID. The client
reloaded at `AwaitingCas` and rejected an immediate commit before any
external write. It then reobserved the original inclusion and committed revision
`r1`. A final reload at `Committed` reproduced the receipt and left the
journal bytes and revision unchanged. A separate node connection checked
all five inclusions and found exactly two maintenance actions at this address
over the scanned blocks.

The process exit covers the submitting child. Later restarts reopen durable
state within the parent process. The parent still holds the owner key,
funding context and original transaction for comparison. The separate Node
run below checks recovery in new processes. The [prepared submission run](#prepared-maintenance-submission) below
adds Node broadcasts.

## Reproduce the checks

Use the [staged upgrade prerequisites](staged-verifier-upgrade.md#check-the-retained-record).
The offline commands check the pinned report and decoded contract states.
They do not repeat the process interruption or query the ledger.

```sh
python3 -B scripts/proofs/replay-staged-upgrade.py --check-recovery
python3 -B tests/test_staged_upgrade.py
node scripts/zkir/check-staged-upgrade.mjs docs/development/sdk-staged-upgrade-recovery.json
```

After [building the verifier bundles](staged-verifier-upgrade.md#reproduce-on-a-fresh-development-ledger),
run the recovery variant with the same bundle directory on a fresh ledger.

```sh
python3 -B scripts/proofs/replay-staged-upgrade.py --live-recovery "$work/bundles" > "$work/recovery.json"
node scripts/zkir/check-staged-upgrade.mjs "$work/recovery.json"
```

## Rust replay regression checks

The confidential-token example now requests a fresh observation when a
reloaded `AwaitingCas` or `Committed` status lacks a receipt. The example
stops polling at its existing deadline and preserves the attempt for recovery.

| Deliberate bug | Test detecting the change |
| --- | --- |
| Accept a call or deployment as maintenance | `maintenance_recovery_requires_a_canonical_id_and_maintenance_event` |
| Check only the ID length | `maintenance_recovery_requires_a_canonical_id_and_maintenance_event` |
| Accept the ID of a different signed update | `insert_and_remove_one_authenticated_ir` |
| Accept extra maintenance after the expected pair | `rejects_extra_maintenance_inclusion` |
| Allow a staged successor missing its sibling operation | `post_call_replacement_preserves_storage_and_accepts_successor` |
| Commit before observing after reload | `recovered_awaiting_cas_observes_before_commit` |
| Retry beyond the deadline | `missing_receipt_stops_at_the_observation_deadline` |
| Accept booleans as counts or unexpected report fields, tested separately | `test_recovery_rejects_wrong_phase_retries_and_unexpected_fields` |
| Trust the reported maintenance ID or skip the lock, tested separately | `test_maintenance_recovery_requires_both_matching_attempts` |
| Allow an out-of-range saved cell after locking | `post_call_replacement_preserves_storage_and_accepts_successor` |
| Accept the wrong deployment ID | `test_recovery_rejects_wrong_phase_retries_and_unexpected_fields` |
| Skip the digest check | `test_recovery_pin_rejects_reformatted_report` |
| Misspell the signed maintenance test filter | Smoke workflow expected eight passing tests and rejected seven |

All 15 changes failed their expected checks when introduced individually.
The restored code passed 214 Rust library tests, three selected K6
maintenance tests, three confidential-token example tests, 15 receipt
tests and five bundle tests. The library run skipped 112 opt-in tests.
The funded run and selected K6 tests ran separately.

## Node maintenance recovery

The [Node development ledger](sdk-staged-upgrade-node.json) used four fresh
Node 24 workers with the TypeScript transaction driver and Rust client.
Rust broadcast the two signed maintenance updates on a disposable chain.
The submitter exited before returning the acknowledgement each time.
Each worker restored the pinned deployment from its journal with the original
bootstrap public key and authenticated prior and successor bundles.

| Action | Inclusion | Journal at first recovery | First private writes | Writes on replay at head 17 |
| --- | ---: | --- | ---: | ---: |
| Replace verifier | 11 | Submitted | 1 | 0 |
| Lock contract | 17 | AwaitingCas | 1 | 0 |

For replacement, a read-only Rust observer waited for inclusion without
advancing the submitted journal. For locking, Rust recorded acceptance
before handing control to Node. Both workers reobserved finality and
committed private revision `r1`. The successor call at block 14 used the
recovered replacement state. The two terminal workers ran after locking.
They returned the original inclusions and left the journal bytes unchanged.

The workers received no wallet seed or funding cache. The probe rejected a
malformed public key, crossed transaction ID, call recovery, early state
access, direct resubmission and a second state token. Rust compared the
intent, inclusion, transaction and state bytes against native observations.
The public report omits private contexts and attempt IDs. The independent
ledger reader checked all five contract states. This evidence covers the
source checkout on macOS. The installed archive has a separate run below.

### Reproduction

Use the local SDK prerequisites and verifier bundles above. Check the
retained record without a running ledger with the following commands.

```sh
python3 -B scripts/proofs/replay-staged-upgrade.py --check-node-recovery
node scripts/zkir/check-staged-upgrade.mjs docs/development/sdk-staged-upgrade-node.json
```

For a funded replay, use Node 24 with development headers, the TypeScript
dependencies and the prepared development funding cache. In the same shell
as the verifier bundle build, run the following from the repository root.

```sh
npm test --prefix sdk/typescript
bash sdk/node/build.sh "$work/noctium_node.node"
cargo +1.100.0 rustc --locked --offline --manifest-path runtime/Cargo.toml --lib \
  --no-default-features --features localnet,zkir-321 --crate-type cdylib
case "$(uname -s)" in
  Darwin) suffix=dylib ;;
  Linux) suffix=so ;;
esac
export NOCTIUM_REPLAY_ADDON="$work/noctium_node.node"
export NOCTIUM_REPLAY_RUNTIME="${CARGO_TARGET_DIR:-$PWD/runtime/target}/debug/libnoctium_runtime.$suffix"
python3 -B scripts/proofs/replay-staged-upgrade.py --live-node-recovery "$work/bundles" > "$work/node.json"
node scripts/zkir/check-staged-upgrade.mjs "$work/node.json"
```

### Node regression checks

The local run passed 226 TypeScript tests, 70 Node tests, 216 Rust library
tests, two native interface tests, three K6 maintenance sequences, 19 staged
upgrade tests and five bundle tests. The default library run for this
profile skipped 112 opt-in tests. One unrelated retained-claim interface
test also stayed out. The transaction driver matched 67 Lean transaction
schedules and 14 progress schedules using the local compiled proof imports.

| Deliberate change, one at a time | Check that caught the change |
| --- | --- |
| Expose submit or accept a missing checkpoint | TypeScript maintenance recovery-only test |
| Ignore the restored event | TypeScript crossed restore identity test |
| Ignore the receipt event | TypeScript crossed observation test |
| Route maintenance to call recovery in JavaScript or C++ | Node binding fixture, separately for each layer |
| Accept uppercase bootstrap key hex | `staged_restore_requires_a_canonical_tagged_bootstrap_key` |
| Permit direct resubmission | `maintenance_recovery_forbids_fresh_commands_before_dispatch` |
| Accept a boolean count, skip phase matching or ignore repeated CAS | `test_only_accepted_recovery_can_commit` |
| Skip extrinsic index comparison or omit the recovery count guard | `test_node_recovery_matches_both_inclusions` |
| Accept a stale terminal head or a different hash at the same height | `test_node_recovery_requires_finality_after_lock` |
| Drop the public key test from the smoke filter | Smoke workflow rejected nine passes instead of ten |

Removing the recovery count guard initially passed because strict pairing
still raised a generic length error. The regression test now requires the
specific count refusal. All 16 mutations were caught after this change.
The restored workflow commands passed locally.

## Installed SDK recovery

The [offline-installed Node replay](sdk-staged-upgrade-installed.json)
used a fresh development ledger and a different deployment address from
the source run. All five transaction IDs differ. Node recovered the
replacement at block 11 from `Submitted` and the lock at block 17 from
`AwaitingCas`. Each first recovery issued one private compare-and-swap.
Both terminal replays observed head 17 and issued none.

The local macOS archive SHA-256 is
`d2d9f292c75ee145abda9f8e719bb05a20dea4a0fc49207e2cd8faf020885dcb`.
The runner checks the archive digest before installation, disables npm
scripts, and builds the TypeScript output independently for comparison.
The worker loads the installed Node adapter, transaction driver and addon.
The runner compares all 26 installed files with the archive before and
after the run and checks the separate runtime library digest for changes.
The retained report carries the digests. The archive and runtime binaries
stay local. This macOS replay used Node.

To inspect the retained receipts and file inventory without a local ledger,
run `python3 -B scripts/proofs/replay-staged-upgrade.py --check-installed-recovery`.
This offline check validates the pinned record. To verify actual package
bytes, run the funded variant below. Start with the bundles and native
runtime from the Node reproduction above. Use the locked WebAssembly build
toolchain for packaging. Supply the reviewed digest of your local archive
as `SDK_SHA256` before starting the replay.

```sh
node sdk/typescript/pack.mjs "$work"
archive="$work/noctium-sdk-0.1.0.tgz"
shasum -a 256 "$archive"
python3 -B sdk/typescript/test/test_installed_archive.py --archive "$archive"
python3 -B scripts/proofs/replay-staged-upgrade.py --live-node-recovery "$work/bundles" \
  --sdk-archive "$archive" --sdk-sha256 "${SDK_SHA256:?Set the reviewed archive digest}" > "$work/installed.json"
node scripts/zkir/check-staged-upgrade.mjs "$work/installed.json"
```

The 11 archive tests and 22 staged upgrade tests passed. Five additional
mutations failed independently. `test_archive_pin_checked_before_installation`
caught omission of the digest check before npm. The test
`test_installed_recovery_checks_all_files_and_receipts` caught extra
identity fields, uppercase digest acceptance, omitted file validation
and skipped Node receipt validation. The restored implementation passed
all four retained record checks.

## Prepared maintenance submission

The earlier records used a Rust submitter. The current
`--live-node-recovery` run starts two separate Node workers to broadcast
the signed verifier replacement and lock. Rust checks the finalized
development runtime and passes a pinned transaction ID and deployment
checkpoint. Each worker inherits PATH and the SDK paths only. The Rust
host prepares, funds and signs the transaction. The Node driver needs
neither a wallet nor access to the owner's signing key.

The checked native handle verifies the target, maintenance event, transaction
ID and Prepared phase at open and reload. One Submit consumes the handle's
dispatch permission. The trusted journal grants one writer the transition
to Submitted. A worker discards the network response and exits with code
42 before the next journal write. The exit alone proves no inclusion.
The independent receipt audit checks actual inclusion at the original
address. Fresh recovery handles allow observation and private commit
without another submission.

The checkout replay finalized at heights 5, 8, 11, 14 and 17.
Ledger WASM 1.0.2 decoded all five states. The first recovery started
from Submitted and the second from AwaitingCas. Both reached Committed.
Neither recovery resubmitted. This covers host-authorized signed bytes
for a same-schema upgrade on a development ledger. The TypeScript host
does not yet construct or sign maintenance proposals.

The [installed submission replay](sdk-staged-upgrade-prepared.json) used a
second fresh address. The five receipts finalized at 7, 10, 13, 16 and 19.
The verifier replacement and lock each recorded one Node submission, no
resubmission and a matching terminal replay. Ledger WASM checked all five
states. Run `python3 -B scripts/proofs/replay-staged-upgrade.py --check-prepared-submission`
to verify the retained report and package inventory offline.

### Prepared submission regression checks

Nine independent mutations failed before restoration.

| Introduced bug | Check which rejected the change |
| --- | --- |
| Ignore the transaction ID in the TypeScript status | Prepared maintenance refuses crossed or incomplete native statuses |
| Accept an unacknowledged journal write | Same status test and the durable rejection test |
| Accept a submitted record for fresh dispatch | Prepared maintenance accepts only the prebroadcast restore phase |
| Resolve the prepared Node entry point to recovery | Node binding keeps native handles and pending replies bound |
| Ignore the reported submission host | `test_submission_requires_both_host_identities` |
| Skip the native phase check during reload | `prepared_maintenance_reload_checks_the_pinned_identity_and_prebroadcast_phase` |
| Restore submit permission after a stale reload | `prepared_maintenance_driver_dispatches_at_most_one_broadcast` |
| Drop the prepared transaction ID during ABI validation | `maintenance_submit_prepared_checked_clears_output_on_error` |
| Misspell the single-dispatch test filter | Workflow count guard rejected 12 of 13 tests |

Restored checks passed 219 Rust library tests with 112 opt-in tests
ignored, 233 TypeScript tests, 70 Node tests and 11 archive tests.
The workflow selection passed 13 maintenance and three token example
tests. The workflow passed actionlint.

All 24 local staged-upgrade tests passed. A changed installed report digest
failed the retained submission test. Separate checks rejected stale hashes
for the Rust ABI source, Node adapter and bundled browser adapter. The
updated hashes apply to the current build. Historical receipts retain
their original identities.
