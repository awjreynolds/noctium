# Typed-witness qualification

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Swift, Kotlin/Android and standalone C/C++ hosts are [paused until after 1.0](paused-hosts.md). Their results apply only to the recorded targets. Node still uses the shared C ABI.

This page says how each host runs the typed-witness contracts, and which checks exist. A finalized
call needs evidence on Ledger 10, unless its section names a Ledger 10 record. A result with a date
and ZKIR 3.2.1 comes from [an earlier target](../guide/README.md#the-target-profile).

## Source and formal checks

`bash scripts/check-lean.sh` builds the library and runs the standalone Lean tests, with the
[typed-witness contracts](../../tests/WitnessSource.lean) among them.

A review in November 2026 covered the actual invocation wrapper and the input-map preservation theorem at the commit [`b1afd9f`](https://github.com/awjreynolds/noctium/commit/b1afd9f4afa9525a5031820ab7eeaaddbee7e299). The wrapper requires successful recording and replay validation, actual source-boundary admission, and both syntactic preflights. It derives equal results, cursors and tapes, and preserves the replay's initial private store with an empty journal. The reviewed public theorems use `propext`, `Classical.choice` and `Quot.sound`; no `sorryAx` was present. The failure theorem uses a one-shot model. Rejected source-only stage checks and malformed or contradictory callbacks fall outside its admitted runs. Native callback retries have separate runtime tests.

The public Rust integration test is [`witness_execution_public.rs`](../../runtime/tests/witness_execution_public.rs). For setup and build steps, use the [native contract workflow](native-contract.md).

## Native Rust localnet

The Rust host deploys and calls the scalar witness contract. The provider receives
`cache`, `cache`, `lookup`, `cache`, `lookup` in order, and the client commits
`cache/last = 14` after finality.

The host discards the client after one broadcast, before it delivers the
acknowledgement. A new client uses the retained private context and target to
reload the signed transaction from a reopened journal. Both transaction digests
must match, and the host must observe finality before it commits revision `r2`.
This exercises client replacement in one process.

The [four native hosts](native-k7-audit.md) still need evidence on Ledger 10.
Rust and Google Chrome 159.0.8154.113 recovered calls on Ledger 10 using macOS 26.7.3 arm64.
The [host record](k7-host-recovery-receipt.json) covers those two hosts only.

To run the test on Ledger 10 and ZKIR 4, prepare the `TypedWitness.ScalarWitness.claim` bundle with
[prepare-qualification.py](../../sdk/typescript/test/prepare-qualification.py).
Use a trusted parameter cache and a journal directory with
owner-only permissions. [Bundle workflow](portable-artifacts.md)

```sh
NOCTIUM_TYPED_WITNESS_BUNDLE=PATH_TO_BUNDLE \
NOCTIUM_TYPED_WITNESS_MANIFEST_SHA256=TRUSTED_MANIFEST_DIGEST \
NOCTIUM_TYPED_WITNESS_PARAMETER_CACHE=PATH_TO_TRUSTED_PARAMETER_CACHE \
NOCTIUM_TYPED_WITNESS_NODE=http://127.0.0.1:29944 \
NOCTIUM_TYPED_WITNESS_JOURNAL=PATH_TO_OWNER_ONLY_JOURNAL \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --features localnet --test typed_witness_localnet \
  rust_typed_witness_k7_finalizes_and_commits -- --ignored --exact --nocapture
```

## C++ scalar recovery

The [C++ host](../../runtime/tests/witness_cpp_smoke.cpp) used a K7 bundle on Ledger 9.
The [public record](cpp-scalar-k7-recovery.json) shows deployment at block 5
and the call at block 8 with ZKIR 3.2.1. C++ host testing is paused until
after 1.0. Ledger 10 recovery needs new evidence.

Rust drops the client before delivering an acknowledgement. C++ replaces
the acknowledgement with a service failure and checks for `Uncertain`.
The C++ test detaches the client, reopens the local adapter, reloads the
journal and compares the signed transaction byte for byte. The recovered ID
matches the finalized receipt. The private entry stays absent until commit.
Both tests retain the recovery context in process memory.

The `cpp` host of [SDK host conformance](host-conformance.md#run-the-hosts) runs
this recovery on Ledger 10 with K9 parameters. It also proves the shared inputs
offline. The run removes the C++ programs, journal, temporary files and chain on exit.

```sh
python3 -B scripts/proofs/replay-sdk-host-conformance.py cpp NEW_REPORT.json
```

## Guarded calls on one deployment

The [funded GuardedWitness replay](guarded-witnesses.md#funded-guarded-calls)
uses a separate circuit. The Rust host selects a different provider
sequence for each branch. The two calls replace the same ledger cell
and stage a scalar private write. Unit and empty aggregate results occur
inside those calls. This example does not qualify the Pair fixture.

## Rust and C++ offline statement

### Run the comparison

Run the [offline comparison](../../scripts/proofs/replay-cpp-rust-k7.sh) on
macOS ARM64 with Xcode, APFS, Rust 1.100.0 and cached Cargo dependencies.
Supply a runtime dylib and its independently trusted SHA-256. The optional final
argument selects a directory that
[prepare-qualification.py](../../sdk/typescript/test/prepare-qualification.py)
wrote. The default is `build/experiments/scalar-witness/fixture` in the main checkout.

```sh
bash scripts/proofs/replay-cpp-rust-k7.sh "$runtime_dylib" "$trusted_dylib_sha256"
```

The runner refuses a bundle manifest or K9 parameters that differ from the pinned
digests, and a library with another SHA-256. Xcode links through a text stub
so the library bytes stay unchanged. Cargo uses a private build directory.

The C++ host rejects a reply from a different attempt and replays the first
accepted cache reply on the second request. Both rejections must preserve
the pending public and private request bytes. The verifier checks two
22-field statements against the same key, compares the 20 transcript fields
with an independent expected sequence, and rejects each crossed commitment
field separately and both together. This check ends before funding or submission.

## Rust and packaged Swift offline statement

Run the [macOS replay](swift-rust-k7-replay.md) for automated package builds,
input checks and proof comparison on ZKIR 4. It uses the same
[public input corpus](../../tests/fixtures/k7-rust-swift-corpus.json).
The present [receipt](rust-swift-k7-statement-receipt.json) is from ZKIR 3.2.1 and K7
and is not evidence for the current target.

## Rust block-time witness on localnet

After the typed provider completes, `Node::prepare_contract_witness_proof` fetches the verified finalized snapshot. It checks the chain identity and exact contract state against the invocation's checkpoint before using the snapshot's clock. A rejected preparation preserves the completed invocation for retry.

The focused guard test rejects missing block context, a mismatched policy, an independently valid snapshot from a different chain, and mismatched contract state. The same completed invocation then prepares successfully with the matching snapshot.

The live test proves and finalizes `TypedWitnessBlockTime.checkTime`, which writes `total = 14`. It first asks for a proof without the finalized block and requires the refusal. One command compiles the contract, makes its keys and runs the test on a disposable node. `PARAMETERS` is a trusted proof parameter cache:

```sh
python3 -B scripts/replay-live-receipts.py --cache PARAMETERS \
  docs/development/typed-witness-block-time-localnet-receipt.json
```

[Contract](../../tests/TypedWitnessBlockTime.lean) · [Finalized receipt](typed-witness-block-time-localnet-receipt.json)

## Limits

Source stage statements support scalar private writes. The Pair fixture has runtime and checker coverage, without a ledger deployment claim. Unit and empty nominal results have source and runtime checks. These results do not establish general Helpers-to-circuit preservation, a verified Rust or FFI implementation, full ZKIR support, frontend preservation, complete privacy, or completion of project goals G1–G6. Private writes rely on truthful host persistence and are not circuit-proved state transitions. Committed-state reads also rely on the host storage service. A run on a development ledger does not qualify public networks.

## Packed TypeScript and Rust offline K9 statements

On macOS, build the compiler and install the locked TypeScript tools as
in the [SDK replay](typescript-sdk-replay.md). Supply the packed archive,
the debug runtime built with the feature `localnet`, their independently recorded
SHA-256 digests and the public K9 directory. Use a Chrome executable path.

```sh
python3 -B scripts/proofs/replay-typescript-rust-k7.py \
  "$ARCHIVE" "$ARCHIVE_SHA256" "$NOCTIUM_RUNTIME" "$RUNTIME_SHA256" \
  "$NOCTIUM_REPLAY_FIXTURE/web" --chrome "$CHROME"
```

The [runner](../../scripts/proofs/replay-typescript-rust-k7.py) compiles
one pinned generated binding and application for Node and Chrome. The bundle
and parameter pins come from
[`prepare-qualification.py`](../../sdk/typescript/test/prepare-qualification.py),
the binding, application and fixture pins from
[`replay_graph.py`](../../sdk/typescript/test/replay_graph.py). Each
host rejects a stale reply, cancels a pending callback and returns a
fresh public proof through a private temporary directory. The browser
uses a single-use loopback upload outside the served directory. Ordinary
proof tests skip capture.

Rust decodes and reserializes each intent, verifies all three proofs and
compares the entrypoint and both transcripts. Each host matches 20 of
22 public fields with Rust. The two randomized header fields differ
between all three runs. Replacing either field or both with the Rust
values must invalidate the proof. The report includes only digests,
counts and outcomes. This offline comparison covers no ledger submission
or recovery.

The CALL proof alone does not authenticate every intent field. The
independent decoder also requires the fixed TTL of 2000000000 seconds
and the absence of guaranteed offers, fallible offers and dust actions.
Each host must reject four separately re-encoded changes to these fields, and
the Chrome result endpoint must reject two duplicate JSON keys. These restrictions describe this unfunded
fixture. Funded transactions have a separate ledger audit.

On Ledger 10 the
comparison of Rust, Node and Chrome has the status `needs evidence` until
the runner passes with a current archive and the current profile.

## Chrome call read back through the indexer

Row `C-SDK-INTEGRATION` needs a Chrome call whose finalized state the node and the
pinned indexer both report. The browser refused the fresh transaction before deployment.
The indexer receipt and fixture still describe Ledger 9. To collect new evidence, use a separate development ledger.

```sh
python3 -B scripts/localnet/record-browser-indexer-state.py \
  --web "$SDK_WORK/replay/web" \
  --provider "$CARGO_TARGET_DIR/debug/examples/browser_localnet_provider" \
  --parameters "$NOCTIUM_REPLAY_PARAMETERS" --chrome "$CHROME" \
  --bundle "$SDK_WORK/prepared/fixture/bundle" --output "$RUNNER_TEMP/indexer-sdk-state"
```

The job uploads the output directory as `indexer-sdk-state`. The row can be accepted when
the files in that artifact hold all of these records:

| Record | File | Content |
| --- | --- | --- |
| Artifact digests | both | Manifest, circuit, Impact plan, prover key and verifier key of the `claim` bundle. The browser must report the same manifest and plan digests |
| Transactions | fixture `browser.finality` | Address, transaction, extrinsic and block hashes, extrinsic index and heights of the deployment and the call. The recorder finds each extrinsic in its named block |
| Observed state | receipt | The number of state bytes and their SHA-256 digest, equal in Chrome, the node and the indexer at the call's block. The previous block still has the deployment state |
| Host outcome | fixture `browser` | Worker restart, recovery without a dropped acknowledgement, and one private commit |
| Rejections | both | The page refuses crossed approvals and keeps a prepared cancellation. The check refuses an unfinalized receipt, the previous state and another block. An unrelated address has no state |

To use the artifact, copy `indexer-sdk-state-fixture.json` to `tests/` and
`indexer-sdk-state-receipt.json` to this directory without changes, commit both, then
rebind the rows. The circuit and plan digests must equal current compiler output. Until
then the row stays at "needs evidence".

## Record the Rust and Chrome recovery

The row also needs one bundle that both the Rust host and the Chrome page deploy, call
and recover. This command runs both on one disposable development ledger and writes
[the host record](k7-host-recovery-receipt.json). It needs Chrome, a clean checkout, the
built compiler and `npm ci --prefix sdk/typescript --ignore-scripts`.

```sh
bash sdk/web/package.sh "$SDK_WORK/web-package"
cargo +1.100.0 build --locked --manifest-path runtime/Cargo.toml --features localnet \
  --example browser_localnet_provider
python3 -B scripts/localnet/record-host-recovery.py \
  --package "$SDK_WORK/web-package" \
  --provider "$CARGO_TARGET_DIR/debug/examples/browser_localnet_provider" \
  --parameters "$NOCTIUM_REPLAY_PARAMETERS" --chrome "$CHROME" \
  --bundle "$SDK_WORK/prepared/fixture/bundle" \
  --output "$RUNNER_TEMP/k7-host-recovery-receipt.json"
```

The command measures the digests of the bundle, parameters, WebAssembly module and
provider. It finds the four transactions in their blocks and compares the four contract
states with the node. It also records the rows of the finalized events, and the attempt
and contract address that the declined approval named. A half that names another bundle, chain or circuit size is refused.
`scripts/localnet/check-host-recovery.py` then compares the two hosts, and the record is
written only when it passes. It reads the circuit size from the verifier key and the state
sizes and digests from [the state record](../../tests/fixtures/scalar-witness/states.json),
which holds the values for one verifier key and circuit. Each host must decline one
approval without a submission and must show one private exchange after two commits. The
record is public. Both programs therefore accept only
known public fields, and the two private results must equal the synthetic input in
[the shared fixture](../../tests/fixtures/k7-rust-swift-corpus.json). A refusal names the
field and never its value. Copy the record to this directory without changes.

After the restart, the page first changes one bit of the finalized contract state that the
node reports. The client must refuse it with `noctium_client_Receipt`, and the journal and
private value must stay as they were. The page then takes the true state and commits twice.
It counts the exchanges, so `privateCommits` must be 1.
