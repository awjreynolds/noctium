# Upgrading a contract after a call

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.

The [retained development run](sdk-staged-upgrade.json) records five
finalized transactions at one address on a local Ledger 10 node. The deployment uses the
[prior and replacement sources](../../tests/verifier-maintenance).
Only the verifier for `updateValue` changes. The verifier for `readValue`
and the empty balance stay fixed.

| Block | Action | Saved value | Maintenance counter | Owner |
| ---: | --- | ---: | ---: | --- |
| 4 | Deploy | 0 | 0 | Original |
| 7 | Call prior verifier | 14 | 0 | Original |
| 10 | Replace verifier | 14 | 1 | Original |
| 13 | Call successor | 15 | 1 | Original |
| 16 | Lock | 15 | 2 | Empty committee |

The [native runner](../../runtime/src/localnet/staged_upgrade_test.rs)
compares the admitted data with the plan and checks each maintenance
transition. The [replay](../../scripts/proofs/replay-staged-upgrade.py)
checks the chain at inclusion and finalization before disposable node
cleanup. The [WASM reader](../../scripts/zkir/check-staged-upgrade.mjs)
decodes the serialized states independently, checks canonical bytes,
both verifier digests, the authority, balance and the saved cell.

## Check the retained record

Run from the repository root with Python 3.11+ and Node 24.
Use the pinned dependencies in `scripts/zkir`. The Python command checks
the file digest and receipt relationships. The Node command checks state
semantics. Neither command starts a ledger.

```sh
python3 -B scripts/proofs/replay-staged-upgrade.py --check
python3 -B tests/test_staged_upgrade.py
python3 -B tests/test_verifier_maintenance_bundles.py
npm ci --prefix scripts/zkir --ignore-scripts
node scripts/zkir/check-staged-upgrade.mjs docs/development/sdk-staged-upgrade.json
```

## Reproduce on a fresh development ledger

Use a checkout with built Lean `noctium` and debug `noctium-bundle` executables,
the ZKIR 4.0.0-rc.2 build under `build/zkir`, the K9 parameters
`build/verified-params/bls_midnight_2p9` and the
[development funding cache](typescript-sdk-replay.md#run-the-check).
The builder verifies the ABI, source, toolchain, verifier
and manifest digests against the [maintenance record](../compatibility/native-observations.json).
Choose a new bundle destination. Docker and loopback port 39944 are required.

```sh
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/staged-upgrade.XXXXXX")
bash scripts/proofs/build-verifier-maintenance-bundles.sh "$work/bundles"
python3 -B scripts/proofs/replay-staged-upgrade.py --live "$work/bundles" > "$work/report.json"
node scripts/zkir/check-staged-upgrade.mjs "$work/report.json"
```

For the in-memory checks, prefix each of the three assignments printed
by the builder with `export ` and run those lines in the same shell before
running the following command.

```sh
cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
  --features localnet --lib \
  ir_maintenance::tests::sequence -- --include-ignored
```

The ordinary call path requires a locked contract. The in-memory checks
also call the contract before the lock, once with each bundle. Only
these tests can make such a call. They accept the prior or successor bundle
only at its corresponding authority and operation revision. Both use
the same proof parameters. Changed roots must be valid mutable scalar
cells. Sealed data and other storage stay fixed. A final lock after rotation checks the current
signer and the complete successor operation set. This development example
keeps one state layout and does not cover a crash during maintenance. The
[layout migration](layout-migration.md) covers a changed layout, including a
crash between the upgrade and the migration.

## Propose and submit from Node

`authorizeNativeMaintenance` in the [Node adapter](../../sdk/node/transaction.mjs)
describes an unsigned verifier replacement or lock drafted from the held state.
The owner signs the returned bytes in another process. Rust derives the update
again from that state and accepts only the current authority's signature.
`nativeMaintenanceAttempt` then funds, approves, checkpoints, submits and commits.
A Node host can today complete a client attempt only on the local development net,
with a library built with the `localnet` feature.

The signature covers only the contract address, the updates and the counter.
The displayed state digests, prior verifier and TTL are for information. An
ordinary call can change contract data without moving the counter. A signature
made before that call still applies after it. The TTL is not an expiry. Anyone
holding the signature can reuse it with a new TTL until the counter moves.
Cancelling, aborting or denying funding after signing does not revoke it.

The [checkout run](sdk-staged-upgrade-proposal.json) and the
[installed SDK run](sdk-staged-upgrade-proposal-installed.json) used separate
local development ledgers on macOS. In each run a Rust parent kept the owner
key. A Node worker proposed the replacement, then a second worker proposed the
lock. The parent signed only when Node's bytes equalled its own derivation.
Each worker exited after broadcast without the acknowledgement. Recovery
observed the original transaction and made one private commit per change.

| Refused in both runs | Where |
| --- | --- |
| A signature from a foreign key, or the owner's signature over altered bytes | Native start, before the state token is consumed |
| Funding or signing approval denied | Node driver, with the journal unchanged |
| The lock's signature against the earlier replacement and counter (`crossedUpdate`) | Native start, during the lock |
| The spent replacement with its own signature (`spentUpdate`) | Ledger validation, during the lock |
| Another submission of the broadcast attempt | Native recovery handle and the reopened prepared attempt |

The crossed probe changes the action and the counter together. It does not show
that a signature is tied to contract data, because it is not. The spent
replacement stops in the SDK's local ledger validation. The client applies the
funded transaction to the current state first, so a spent update is refused before
the wallet owner is asked to sign. The live checks of both retained runs expected
only the funding request. The reports do not record this order. No run sent an
invalid update to the node. Localnet funding uses the public
development genesis seed, which has no authority over the contract.

Each report keeps the signing bytes and the finalized extrinsic. The Python check
recomputes both hashes and finds the TTL in the extrinsic. The Node check decodes
the transaction and compares its ID, TTL, counter and signing bytes.

Check the retained records offline with these commands.

```sh
python3 -B scripts/proofs/replay-staged-upgrade.py --check-node-proposal
python3 -B scripts/proofs/replay-staged-upgrade.py --check-installed-proposal
node scripts/zkir/check-staged-upgrade.mjs docs/development/sdk-staged-upgrade-proposal.json
node scripts/zkir/check-staged-upgrade.mjs docs/development/sdk-staged-upgrade-proposal-installed.json
```

For a live run, prepare the addon and runtime as in the
[Node reproduction](big-bang-12-handoff.md#reproduction). Then replace
`--live-node-recovery` with `--live-node-proposal`. The mode accepts
`--sdk-archive` and `--sdk-sha256` for an installed package. Use a separate
`CARGO_TARGET_DIR` when another worktree builds the runtime. Cargo gives both
worktrees the same output path, so a shared directory can run the wrong binary.

## Propose and submit from a browser

`authorizeBrowserMaintenance` and `browserMaintenanceAttempt` in the
[browser adapter](../../sdk/web/transaction.mjs) use the same shared driver and
the same Rust checks as Node. The signature has the same limits described above.
See the [web README](../../sdk/web/README.md#propose-maintenance-for-an-outside-owner)
for the interface.

The Chrome check needs a fresh local ledger. A Rust process keeps the owner key
and makes the deployment and both calls. For the replacement and then the lock,
Chrome performs these steps.

1. A worker loads the finalized deployment and calls into IndexedDB, restores
   the staged contract and reads the current state from the finalized call.
2. The worker sends the signing bytes out of the browser. Rust signs only when
   they equal its own derivation.
3. The worker funds, approves, checkpoints and broadcasts. The page ends it
   before it handles the acknowledgement.
4. A fresh worker recovers from `Submitted`, observes finality and makes one
   private commit.
5. Another fresh worker replays the finished change without a private commit.

The refused probes are the same as in Node. Denied approvals must leave no trace
in the journal. The page also checks that its main thread cannot propose or
submit. The test server counts broadcasts and requires one per change. Rust then
reads the exported journal record, compares the finalized transaction with its
own derivation and checks both recoveries against the chain.

The Linux SDK qualification runs this check after its other ledger replays and
fails if any part of it fails. This check needs new evidence on Ledger 10.
To run the same stage, use the work directory from that workflow with `CHROME` set.

```sh
bash sdk/web/tests/qualify-maintenance.sh "$SDK_WORK"
```

The script builds the bundles, checks which staged descriptors WASM accepts and
prints the report. Save it as `REPORT` and check it without a ledger.

```sh
python3 -B scripts/proofs/replay-staged-upgrade.py --check-browser-report "$REPORT"
node scripts/zkir/check-staged-upgrade.mjs "$REPORT"
```
