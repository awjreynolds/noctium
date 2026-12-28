# SDK host conformance

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Swift, Kotlin/Android and standalone C/C++ hosts are [paused until after 1.0](paused-hosts.md). Their results apply only to the recorded targets. Node still uses the shared C ABI.

Rust and Node matched on Ledger 10 with ZKIR 4.0.0-rc.2. The browser comparison is pending.
The other reports cover earlier targets.

The active SDK hosts run one operation, `TypedWitness.ScalarWitness.claim`, from the same
[inputs](../../tests/fixtures/k7-rust-swift-corpus.json), bundle and proving
parameters. Each run writes one report. One command compares the reports.

```sh
python3 -B scripts/proofs/sdk_host_conformance.py \
  docs/development/host-conformance/{rust,node}.json --pending browser --table
```

The command fails on a missing host or case, a difference between hosts, a
transaction used by two reports, or a report whose host source has changed.
Name a host with `--pending` to compare the others. The result then says
`"complete": false`.

## What a report shows

| Part | Check |
| --- | --- |
| Provable statement | A Rust test verifies the host's proof, then changes each of the 22 public fields in turn and requires rejection. Fields 1 and 2 bind the attempt's randomness. The other 20 must equal every other host's. |
| Canonical encoding | The public intent decodes and encodes back to the same bytes. |
| Public call data | The entry point and guaranteed transcript digest are equal on every host. No host has a fallible transcript. |
| Finalized state | The host deploys and calls on its own disposable development ledger. A separate Rust auditor checks both receipts and the call proof. The final state has 1486 bytes and one pinned digest. |
| Wrong artifact | Every host refuses a wrong manifest pin. Rust, Node and the browser also refuse a changed bundle payload. C++, Swift and Android also refuse a changed control plan. |
| Stale request | The host refuses an accepted reply when it is sent again for the next request. |
| Crossed request | The host refuses a reply that names another attempt. |
| Cancellation | A cancelled invocation cannot produce a proof. |
| Uncertain submission | The host loses the reply to its call submit, reports `Uncertain` and recovers the same transaction with one call broadcast. |

The report names the test behind each refusal. The report writer copies a
refusal only when the host test returned its own flag. The Node and browser
scripts assert the cases before they print their result.

A submission that the node rejects outright is not a report case. No host run
exercises it. Every run covers the uncertain outcome instead.

## Kinds of evidence

Each report has a fixed evidence kind. `swift-ios-simulator` is always
`simulator` and `android-emulator` is always `emulator`. The format has no
physical-device kind, and no physical device has run this operation. The
comparison prints an empty `physicalDevices` list to say so.

[Physical-device qualification](device-qualification.md) describes the optional
`swift-ios-device` and `android-device` hosts. They have their own report format,
runner and comparison command. That command lists a phone without a report as
pending.

## Run the hosts

Source `scripts/noctium-dev-env.sh`. Set `NOCTIUM_REPLAY_PARAMETERS` to a
directory with the files below, and `NOCTIUM_TYPED_WITNESS_BUNDLE` to the
ScalarWitness bundle that
[prepare-qualification.py](../../sdk/typescript/test/prepare-qualification.py)
writes. Both paths must be absolute. A run checks these files and the bundle before
it builds anything, and names each missing or different parameter file with its
pinned SHA-256 digest.

| Host | Files |
| --- | --- |
| Every host | `bls_midnight_2p9` |
| Every host except `browser` | `bls_midnight_2p12` and `dust/11/spend.bzkir`, `.prover` and `.verifier` |
| `cpp` | Paused. `bls_midnight_2p10`, which it offers as the wrong parameters |

One command packs the SDK, runs every host that an Apple silicon Mac supports,
replaces the retained reports and compares them.

```sh
python3 -B scripts/proofs/replay-sdk-hosts.py
```

Hosts run in turn because they share local port 39944. The command waits while
another ledger holds the port. `--host` selects one host and `--skip` leaves one
out. `scripts/proofs/replay-sdk-host-conformance.py HOST OUTPUT` runs one host
without replacing a retained report.

All six hosts took 23 minutes on a busy 16-core Mac, including the archive and an
empty Cargo target: 3 minutes to pack, then 1.5 to 6 minutes for each host.

| Host | Also needs |
| --- | --- |
| `rust` | Docker with the pinned node image |
| `node` | `--archive` with the output of `sdk/typescript/pack.mjs` |
| `browser` | `--archive`, `CHROME` and `--live` with the summary that `localnet.py` wrote to stderr for that archive |
| `swift-macos` | Paused. Apple silicon and Xcode |
| `swift-ios-simulator` | Paused. An iOS simulator runtime and the `aarch64-apple-ios-sim` Rust target. The run creates and deletes its own device |
| `android-emulator` | Paused. The project Android tools and the `noctium-api35-arm64` device |

Each run builds in a private Cargo target. In the usual target of the checkout,
another build can replace a library after it was built and before it is linked or
loaded. `replay-sdk-hosts.py` creates one target for the
archive and all its hosts, and removes it at the end. The single-host command
creates one for itself. `--target` names another directory instead. No other build
may write to it until the run ends. The run refuses `runtime/target` in this checkout
and in the main one, also through a link or a directory inside it. A CI job can pass
its own `CARGO_TARGET_DIR`.

A report holds the digest of each app, library and archive. `verifier` is the Rust
test program that checks the host's proof and writes the statement, encoding and call
data of every report. `auditor` is the program that checked the receipts. The run
digests them again after its last step and refuses to write a report if one changed.
The `browser` report takes the auditor digest from the summary of the run that
audited its receipts.

The digest belongs to the file that ran. Both C++ programs load the private copy that
`runtime` names, because Cargo's macOS library names another file in its build
directory. Node opens its copy by path. Chrome loads the served WASM file. Rust,
Swift and Android programs contain the library.

The `node` and `browser` runs refuse an archive whose host files or TypeScript
output differ from the checkout. They also build the native client they use again,
the Node addon or the WASM client, and refuse an archive with different bytes. The
WASM comparison has never run in a browser run. Two builds of that client in separate
targets gave the same bytes on a Mac.

Reports bind to the runtime, the host adapter and the harness. A change to
`runtime/src` makes every report stale. Run the hosts again after such a change.
Reports do not bind to `sdk/typescript/test/scalar_review.py`. It holds the digests of
review signatures, which a person adds after the run.

## Package bindings

`tests/test_package_bindings.py` compiles the same source with Rust, TypeScript
and no bindings. Each package holds only the requested language, its manifest
lists exactly the files present, and its circuits and plans are equal to those
of the other two. The npm archive is different: it always holds both the Node and
browser adapters. `sdk/swift/test-package-targets.sh` checks that a Swift package
holds only the requested Apple targets and no test switch.

## Limits

These are development-ledger runs of one operation. They do not cover other
operations, a physical device, a public network or release approval. The runtime
checks a proof with the same proof library that made it.

The check of a saved report does not prove that a run took place. It checks the form of
the report, its source digest and that hosts agree. A report written by hand with fresh
IDs would pass. Run the host again to see the result yourself.
