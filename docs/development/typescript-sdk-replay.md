# TypeScript SDK replay

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

This development check covers the ScalarWitness.claim fixture. Issue
[#95](https://github.com/awjreynolds/noctium/issues/95) still governs release
assurance, and [#2673](https://github.com/awjreynolds/noctium/issues/2673)
tracks the remaining host evidence. The replay carries no release approval.

The [four native K9 hosts](private-claim-receipt-replay.md) exercise a
different operation. `PrivateClaim.claim` stores spent keys in a map from
Native to Bool. The TypeScript generator now exposes this field as
`state.spent.get(key)`. A missing entry returns `undefined`. Stored
`false` and `true` remain distinct. The [binding test](../../tests/typescript-bindings.sh)
checks the generated type and the unmodified native plan. PrivateClaim
has no host witness or control plan. Its native K9 transactions do not
qualify the generated client for live transactions on Node or Chrome.

The generated client requires a well-formed intentSha256 from the prove transport and passes it on. It does not check that the digest belongs to the intent. The offline readbacks use a placeholder digest.

## Runs not repeated on the current build

The funded map-counter run later on this page has Ledger 10 evidence for its
Node and WebAssembly state lookups, recorded in
[typed-witnesses.md](typed-witnesses.md#recovering-a-map-on-two-hosts). The
other Ledger 9 runs on this page remain historical. Pair and named calls from
the TypeScript client on Node and Chrome, Chrome interruptions, and inspection
from an installed bundle still need Ledger 10 evidence. No Chrome run here
uses live-chain parameters.

A Node host can today complete a client attempt only on the local development net, with a
library built with the `localnet` feature. Every Node run on this page uses that adapter.

A new ScalarWitness run counts only after a reviewer has signed it. See the
[two parts of the review](sdk-operation-coverage.md#the-two-parts-of-the-scalarwitness-review).

## Reading a spent key

Run `bash tests/typescript-map-readback.sh` with `CHROME` set to a local
browser executable after building the CLI and installing SDK dependencies.
The test compiles PrivateClaim, checks the native execution against its
circuit and reads the root cells and map from two serialized snapshots.
Node and headless Chrome run the same bundled client against the recorded
Rust responses. Receipt metadata is synthetic. This test does not submit
a transaction or establish network finality.

A [funded map counter](typed-witnesses.md#recovering-a-map-on-two-hosts)
exercises the Node and WebAssembly lookup against finalized Ledger 10 receipts.
The counter uses a typed wallet witness. PrivateClaim uses a different
circuit and has no such witness.

## Reading cells from plans with shared bindings

Node and Web pass the plan and tagged snapshot to the same native
[Cell getter](../../runtime/src/collection_ffi.rs). All Impact plans use schema 2 and carry a `sharedBindings` array.
The request ABI stays at version 1. The getter checks the target profile,
both digests, declared cell type, stored encoding and circuit environment.
An empty binding array supports the full set of collection reads.
With shared bindings, reads support root cells and root maps with Native
keys, Bool values and no parent keys.

The [pair cell tests](../../runtime/tests/sdk_pair_cell.rs) exercise both
generated pair contracts at 0 and 255. They reject 256, mismatched
digests, malformed bindings, schema changes and map size with shared bindings.
These tests exercise the native interface directly. They give no
evidence of deployment, settlement or a browser session.

## Compare a build without a ledger

Build the SDK twice from the same commit, in two checkouts, and compare the descriptions.
Set `NOCTIUM_REPLAY_FIXTURE` as described below and install the SDK dependencies first.
Run from the root of each checkout.

```sh
bash sdk/typescript/test/describe-replay-build.sh > "$out/scalar-sdk.json"
```

This command builds a new archive with the same preparation steps as the live replay.
It describes the installed files, the generated binding, the application graph, the
native runtime, the receipt auditor, the operation profile, the protocol versions and
the tool versions. The [independent builds](#independent-builds-for-the-pair-runs)
section compares two descriptions and records the result. The command starts no ledger
and submits no transaction.

## Check the bundle pins

The replay compares the browser bundles, the host adapters and the workers with pins in
`replay_graph.py` and `replay_corpus.py`. After a change in `sdk/`, build them and list every stale
pin. This takes a few seconds and needs no Lean, Rust or ledger.

```bash
npm ci --prefix sdk/typescript --ignore-scripts
python3 -B sdk/typescript/test/check-bundle-pins.py
```

The client binding is a committed copy of compiler output. After a change in the compiler, run
`lake build noctium` and add `--compile`.

## Run the check

Before importing the installed SDK, the [package checker](../../sdk/typescript/test/check-replay-package.py)
compares nine Node and browser files against the checkout, including both
proof declarations. The checker uses the [Big Bang 19 edition](sdk-scalar-edition-bigbang-19.json)
pins for the binding and transaction host sources, then compiles a private
copy. The JavaScript and declarations for all four TypeScript modules must
match the installed package.

### Write a new edition

An edition holds measured values and the commit, compiler digest and target of the checkout that
measured them. Git gives the commit. The writer refuses a checkout with uncommitted changes outside
`docs`. A changed source, compiler, circuit or key needs a new edition:

```sh
NOCTIUM_SCALAR_EDITION="$PWD/docs/development/NEW_EDITION.json" \
  NOCTIUM_SDK_BOUNDARY_REPORT="$BOUNDARY_REPORT" NOCTIUM_PAIR_WITNESS_PROOF_SRS="$PARAMETERS" \
  NOCTIUM_PAIR_CALLER_PROOF_SRS="$PARAMETERS" \
  bash scripts/proofs/replay-sdk-scalar.sh NEW_REPORT_DIRECTORY
```

The replay writes the file and prints its SHA-256. The circuit size `k` comes from the
processor comparison of the report, and the verifier key from the regeneration. Review the file, then set `CURRENT_RECORD` and `CURRENT_RECORD_PIN` in the
[edition check](../../scripts/proofs/check-sdk-scalar-edition.py). A replay without
`NOCTIUM_SCALAR_EDITION` measures everything again and refuses an edition with another value. Only the commit may differ.

An edition needs no run on a ledger. Before the replay, copy the `manifest.json` of the prepared
bundle, unchanged, to `sdk-scalar-bundle-manifest.json` and update its pin in the
[identity check](../../scripts/proofs/check-sdk-scalar-deployed-identity.py). The check compares the
circuit, plan and witness files of the bundle with the emission, and its verifier key with the
regenerated key. If `CURRENT_RECORD` names the same circuit and target, the writer also requires the
same key and size. The output shows this in `comparedWithEarlier`.

### Linux qualification results

On 20 December 2026, on Ledger 9, both revisions passed the development policy and
the four-ledger replay. Each host ran a normal submission on one fresh
ledger and recovered after a dropped acknowledgement on another.

| Merge | Tested SDK revision | Ubuntu 24.04 run | Job time |
| --- | --- | --- | --- |
| [Big Bang 11](big-bang-11-handoff.md) | `4d48d5bf` | [Node and Chrome](https://github.com/awjreynolds/noctium/actions/runs/50648863712) | 2 h 1 min 34 s |
| [Big Bang 12](big-bang-12-handoff.md) | `26ec4aef` | [Node and Chrome](https://github.com/awjreynolds/noctium/actions/runs/50648926520) | 1 h 29 min 28 s |

Before the transactions, each job replayed the Lean proofs and coverage
checks for all six operations under `sdk-development-v1`. The submitted
transactions cover `ScalarWitness.claim` only. The other five operations
have no Linux transaction run. See the separate
[maintenance replay](big-bang-12-handoff.md#prepared-maintenance-submission)
for the Rust and Node upgrade tests. The strict policy still lists 24
open checks across six operations.

The manual [Linux SDK development qualification workflow](../../.github/workflows/sdk-linux-qualification.yml)
rebuilds the fixture from public inputs before running the same command on
Ubuntu 24.04. The amd64 node variant returned a different genesis on the
hosted runner. The workflow selects the arm64 variant of the same pinned
image index under QEMU. Chrome, the relay and the SDK run natively.
A disposable probe checks the pinned genesis through the
same relay as the four SDK runs, then removes its own containers and
networks. Empty replies and transport errors retry at one-second intervals
for up to 60 attempts. A different block hash fails immediately.
Before building the SDK, the job compiles and archives a
WebAssembly object with Clang 18 and llvm-ar-18. The runner installs the
versioned tools if either is missing. The job needs Google Chrome,
Docker and the public Midnight parameter service. Fixture preparation checks
all five parameter digests before preparing the fixture.

GitHub reports the Lean build, Rust fixture, installed package checks, proof
replay and four-ledger run separately. Lake checks the compiler snapshot
against the current build inputs. A separate cache holds only the
wasm-bindgen executable for the same runner image, architecture, Rust
and CLI versions. A miss or failed version check triggers a locked build
of the CLI. Cargo reuses build outputs only for a
matching runner image, architecture, toolchain and source key. The job
stages native, WebAssembly and ZKIR outputs in order within a 2,500 MiB
limit. If one group exceeds the remaining space, the next group still
gets a size check. Both WebAssembly directories travel together. The cache
excludes the qualification directory with its fixtures, SDK package and
ledger evidence. The job still regenerates the proofs and starts fresh
ledgers. Each worker must pass recovery, receipt and height checks before
the chain and Rust audit. A failed Node check stops the run before Chrome
starts. The final audit still compares all four ledger histories.
Both [20 December runs](#linux-qualification-results) completed this
workflow from build to final audit.

From the repository root, set NOCTIUM_REPLAY_FIXTURE to the absolute K9
fixture directory containing the pinned bundle, web/srs and web/client.json.
Set NOCTIUM_REPLAY_PARAMETERS to the development funding parameter cache and
CHROME to the Chrome executable. Install the tools listed in the
[SDK guide](../../sdk/typescript/README.md#install-the-private-proof-sdk).
Keep loopback port 39944 free and load the development node and relay images
pinned by [the disposable node helper](../../scripts/proofs/replay-bounded-scalars-finality.py).
The helper starts a private Docker network with a loopback RPC relay. Each
scenario uses the public development wallet on its own new ledger.

```sh
sdk/typescript/test/qualify.sh
```

The command builds Lean, checks type errors, builds the package and runs
proof and transaction tests. Before packaging, the generated constructor
must encode all 65,536 UInt16 inputs for Rust. The generated inspection
client also checks three Rust results and six native cell snapshots.
These checks use synthetic receipt metadata and do not qualify a deployed
constructor. Before the live runs, the command rebuilds the
[ScalarWitness proof profile](proof-profiles.md#scalarwitnessclaim-development-profile)
and checks four kernel proof roles. The [qualification policy](sdk-operation-coverage.md)
and all six operation profiles are checked against the prepared build before
the first transaction ledger starts and after both host pairs finish. Each pair must match the same
operation, plan, binding, registry, target and finalized contract state.
Independent ledgers may finalize at different positive heights.

The driver prints both public scenario records after all checks pass.
Standard error includes a development summary with the profile digest and
the SHA-256 of the two records rendered as one JSON array with two-space
indentation and a final newline. The summary sets `releaseApproved` to false.

The installed transaction check generates one
[Lean contract](../../tests/WitnessSource.lean) module. The
[shared build](../../sdk/typescript/test/shared-client.mjs) compiles the
[client](../../sdk/typescript/test/proof/app.ts), [recovery code](../../sdk/typescript/test/proof/recover.ts)
and generated binding once against one installation. Node imports the same
JavaScript files the loopback server serves to Chrome. Each worker supplies
its host setup and providers. Both workers take the state handle from the
finalized deployment. Each subsequent attempt needs the handle returned by
the previous attempt on the same target.

The source workflow and installed transaction replay check the reviewed
SHA-256 digests of all three TypeScript inputs before bundling. Changing a
client requires reviewing its source and updating its pin. The check rejects
a platform branch, a duplicate ABI type and a handwritten binding change.
The only SDK modules in this graph are `index.js`, `binding.js` and
`transaction-host.js`. The graph check requires the exact three entry
outputs and both shared chunks. It rejects external imports. These checks
cover this fixture.

The two clean proof installs still check Node and browser module resolution
separately. The shared `protocolVersions` object describes SDK support.
It does not query a running native library. The proof workers check their
own wire format separately.

## Transaction host

Use the [worker examples](../../sdk/typescript/README.md#use-the-transaction-host-inside-a-worker)
to connect the generated client. The runtime authenticates the artifacts.
The factory checks the versions, address format and generated binding
before dispatch. Pass the generated binding and schema.result to
openTransactionHost, also for a contract without declared returns. The client
checks codec identity before dispatch. The host snapshots and decodes the wire value before submission.
The application receives the decoded value only after a checked receipt.

The [generated inspection replay](sdk-operation-coverage.md#generated-inspection-client)
uses the public transport interface in a separate Node test. Rust submits
the transactions and reads the finalized cells. The generated client
decodes the returned amount. This test leaves the unit check in place.

Each operation uses the signal selected at entry. The factory checks for
cancellation again after the asynchronous open. An abort during a pending
witness callback lets the worker cancel the unprepared witness and retrieve
its original state. Proof preparation consumes that state. Chrome waits
for a pending native proof to settle before freeing the result. Aborting
at this point does not restore the old witness.

A receipt must match the attempt and target and carry a valid inclusion
height and state digest. If validation or detachment fails after submission,
the host reports `uncertain` with the attempt ID. Close the fresh host and
recover from the saved transaction. Starting another recovery revokes
access to the previous reader, even during a pending read.

## Pending lookup cancellation

Node and Chrome each run the same generated submit sequence after deployment. It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build).

1. Answer two cache requests. Abort the first lookup with the callback
   still pending. Check the request IDs, absence of a lookup reply and
   unchanged private journals. Recover the original state handle before
   proof preparation.
2. Use the returned handle on a distinct attempt. Refuse the lookup,
   check the correlated failure and recover the state again.
3. Submit the accepted call with a new attempt ID. Recover the original
   receipt and verify a single private commit.

Each worker checks this in the normal schedule and with the submission
acknowledgement withheld. Offline tests separately hold and release late
callbacks to check native cleanup. The packer assigns permissions to private staging copies
before creating the archive. The installed checker rejects changed modes.

## Independent callback replies

The [installed consumer](../../sdk/typescript/test/installed/consumer.ts)
runs six asynchronous refusal cases in both Node and Chrome. Each changes
a valid byte. The three cache reads return zero in turn. The lookup cases
change only the first reply, only the second or both. The client checks
every callback name and returned value. Cache refusal stops after one,
two or four callbacks. Lookup refusal consumes all five. Each run reports
`invalid_reply` with only witness progress. A fresh worker on the same
adapter then verifies the correct claim.

The [Rust session test](../../runtime/tests/witness_control.rs) uses
freshly emitted control. At each cache read a wrong reply preserves the
pending request, its identifier, private arguments and staged write. Rust
accepts a corrected reply on the same session. The installed proof workers
end the attempt on rejection. With either lookup wrong, Rust refuses
private completion. With both correct, the final private write contains 14.

The negative cases
use local proof workers and require no ledger. They establish no signing,
submission or settlement guarantees. See the
[Lean checks](sdk-operation-coverage.md#independent-callback-replies)
for the difference between supplied replies and a pure provider.

The [512-case replay](../../sdk/typescript/test/scalar-processor-matrix.mjs)
uses Node to load the installed WebAssembly witness with the generated
TypeScript client. It checks the [Lean matrix](sdk-operation-coverage.md#scalar-processor-comparison)
digest and verifies request identities, argument values, staged writes,
callback counts and final status. The test adapter stops before proving.
A native test verifies proofs separately. The live reviewer checks
the matrix again before submission and before printing results.

To replay the installed comparison in a newly prepared SDK directory,
run the following from the repository root.

```sh
NOCTIUM_SCALAR_MATRIX="$work/scalar-profile/sdk-scalar-matrix.tsv" \
  node sdk/typescript/test/scalar-processor-matrix.mjs "$work"
```

## Staged witness refusal

The shared [application](../../sdk/typescript/test/proof/app.ts) exercises
the generated submit path after deployment. It stages a witness on a distinct
refused attempt, then runs the accepted call on its own attempt. Both hosts
check two `private` callbacks followed by `lookup`, with three distinct
request IDs correlated to the refused attempt. The later accepted call keeps
the established five callback sequence.

Node delivers a correlated terminal frame with outcome `error` and code
`provider_failed` for the final lookup. The witness accepts the frame and
reports `failed`. The SDK error keeps the fixed code and message, and omits
the provider diagnostic, cause, stack and attempt ID. Node hashes both
private journals before refusal, confirms neither file changes and checks
the private namespace remains empty.

Chrome exercises the thrown SDK error path. Its instrumented WASM witness
receives the SDK's `provider_failed` error and is abandoned before proof
preparation. The trace rejects any call to `prepareProof`. Chrome also checks
the private state revision and values stay fixed, with no attempt, CAS or
checkpoint records and no increase in journal CAS counts. The later accepted
transaction commits once. The evidence projection requires
`stagedWitnessRefused` from each host, and the publication checker requires
`stagedWitnessRefusedOnBothHosts`.

The Chrome refusal probe uses a separate
witness from the successful proof in the same run. It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build).

## Retrying from the deployed state

Chrome waits for deployment finality and a durable commit before taking the
opaque checkpoint. The first lookup fails after the cache write. The browser
delivers the correlated `provider_failed` reply to WASM, observes
`execution_rejected` twice and cancels the unprepared witness. The next attempt
uses the returned checkpoint. Node exercises the matching native handoff. A worker
that records a private commit for the refused attempt fails.

The scalar witness returns 14 to the circuit. The contract writes 14 to
`total` and has no application return value. The contract adapter keeps the
witness result in WASM and exposes completion alone. It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build).

The proof workers and the WASM transaction driver check ABI 1 on each
advance, including completion. For typed callbacks they compare the public
signature against the authenticated control artifact before reading private
arguments. The stateful Node contract API exposes only request ID, attempt
ID, operation, capability and schema. Its replay checks all five against the
selected provider route, then matches the protected name, namespace, key,
argument names and protocol version before dispatch. The checks depend on
the startup policy, trusted manifest and authentic runtime.

The [Chrome proof replay](../../sdk/web/tests/proof-replay.mjs)
also throws a private diagnostic from the first cache callback. The
client must return the fixed `provider_failed` code and message without
the original cause or diagnostic. The failed call stops before lookup
or proving. A new call on the same host must complete and verify a proof.
This check covers the proof adapter before transaction submission.

The worker checks the public input projection and dispatches five typed
witness requests. The development provider refuses the first signing request.
The next preparation receives approval. Each host submits normally and on a
separate ledger loses the call submission acknowledgement. A new process or
worker reloads the attempt, observes the original transaction and checks
the finalized receipt and state. The typed cell read checks the plan and
state pins. A retry must preserve the private revision. Only the application
journal handles private values. The evidence excludes private data, transaction
bodies, wallet material, recovery bytes and provider arguments.

### Rebuild the public inputs

The [preparation helper](../../sdk/typescript/test/prepare-qualification.py)
recreates the reviewed K9 bundle and the browser client descriptor. From an
ordinary checkout, build the compiler and bundle assembler from the repository
root. The [download helper](../../scripts/zkir/published_tool.py) gets the
`zkir-v4` program 4.0.0-rc.2 that Midnight publishes and checks its digest.
The preparation helper stops if the compiler is older than its sources. It also
stops if the compiler sources, the C header, the contract source, the target
profile or the ZKIR build record has uncommitted changes.

Set `PUBLIC_PARAMS` to a directory containing these five public files.
The helper checks each SHA-256 before calling the compiler or key generator.

| Path under `PUBLIC_PARAMS` | Public object |
| --- | --- |
| `bls_midnight_2p9` | [K9 SRS](https://srs.midnight.network/midnight-srs-2p9) |
| `bls_midnight_2p12` | [K12 SRS](https://srs.midnight.network/midnight-srs-2p12) |
| `dust/11/spend.bzkir` | [Dust spend circuit](https://srs.midnight.network/dust/11/spend.bzkir) |
| `dust/11/spend.prover` | [Dust spend prover key](https://srs.midnight.network/dust/11/spend.prover) |
| `dust/11/spend.verifier` | [Dust spend verifier key](https://srs.midnight.network/dust/11/spend.verifier) |

```sh
lake build noctium
CARGO_TARGET_DIR="$PWD/runtime/target" cargo +1.100.0 build --locked --manifest-path runtime/Cargo.toml \
  --bin noctium-bundle
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/sdk-inputs.XXXXXX")
python3 -B scripts/zkir/published_tool.py "$work/zkir"
python3 -B sdk/typescript/test/prepare-qualification.py \
  --compiler .lake/build/bin/noctium --bundler runtime/target/debug/noctium-bundle \
  --zkir "$work/zkir/zkir-v4" --parameters "$PUBLIC_PARAMS" "$work/prepared"
export NOCTIUM_REPLAY_FIXTURE="$work/prepared/fixture"
export NOCTIUM_REPLAY_PARAMETERS="$work/prepared/parameters"
```

The helper runs offline with the supplied tools and files. It verifies the
pinned bundle digest and payloads, including both regenerated keys. The
`toolchain` entry of the bundle is a [build record](../../tests/fixtures/checkpoint-artifact/native-zkir.json)
of the same ZKIR release. The preparation summary describes the input identities and sets
`releaseApproved` to false.

## Operation identity

The [offline check](../../sdk/typescript/test/operation-profile.mjs) pins the
compiler registry and the K9 bundle manifest independently. It verifies all
payloads against the pinned manifest. The compile step
includes host control plans to match the original fixture. Removing only the
four TypeScript binding rows must reproduce the complete K9 metadata as JSON.
The check verifies each ABI 1 binding file against its registry digest.
For ScalarWitness.claim the fresh circuit, Impact plan, witness binding and
witness control bytes must also match the bundle. The Lean source and Ledger
10 target must match their manifest entries.

Before starting a ledger, the [inventory check](../../scripts/proofs/check-sdk-inventory.sh)
reads the Lean declarations and checks the same WitnessSource compiler output
used by the client. It also checks ConstructorPreflight as part of the pinned
inventory. The replay checks all 22 WitnessSource files against this inventory,
including files for operations outside the transaction.

Each result carries a version 2 `operationProfile` with the registry digest,
Lean declaration, entrypoint index, source digest, target digest and scope
`development-replay`. The runner compares both hosts' manifest pins and the
browser plan pin with the record. PairWitness.claim, PairCallArguments.claim
and PairCaller.forward appear in the registry but have no transaction evidence
from this replay. The record grants no release approval or proof of privacy.

To check identity and the thirteen rejection cases without starting a ledger,
run the following from the repository root after building the compiler.

```sh
(
  set -eu
  mkdir -p build/experiments
  work=$(mktemp -d "$PWD/build/experiments/sdk-profile.XXXXXX")
  trap 'rm -rf "$work"' EXIT
  .lake/build/bin/noctium compile tests/WitnessSource.lean \
    --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
    --emit ledger --emit witness --emit control --bindings typescript \
    --output "$work/compiled"
  bash scripts/proofs/check-sdk-inventory.sh "$work" "$work/compiled"
  node sdk/typescript/test/check-operation.mjs "$work" "$NOCTIUM_REPLAY_FIXTURE/bundle"
  python3 -B sdk/typescript/test/check-replay-evidence.py "$work/operation.json"
  cat "$work/sdk-registry.txt" "$work/operation.json"
)
```

## Cancelling wallet requests

During preparation, aborting a wallet approval asks Rust to cancel the
active attempt. Chrome also stops waiting for an outstanding wallet reply,
clears the private argument buffer and ignores late results. Cancellation
does not undo work the wallet has already performed. If signing has already
bound a transaction, the driver requires a durable cancellation record.

## Recovery and read access

A recovery source supplies the expected contract address, transaction ID,
attempt ID and plan digest. Starting a new recovery immediately disables
reads. Only the latest uncancelled completion matching all identifiers
restores access. The first valid result fixes the block hash, height and
state digest for the lifetime of this transport.

The [finality model](../../proofs/SDKFinality.lean) separates a durable
observation from the later commit response. The store checks the attempt,
transaction, authenticated namespace and digest before applying a fresh
write. A retry after a lost store acknowledgement returns the cached
receipt. The live replay exercises different failures. It withholds
the first attempt-journal acknowledgement before broadcast and then
drops the response from the single submission. The native client retries
only the initial write on explicit service failure. The second request
has a fresh request ID and carries the same record. A crossed reply,
a second failure or a failure on the later Submitted write must stop
the call before broadcast.

Both hosts also lose a private compare-and-exchange response after the
store applies the write. The browser test throws from the IndexedDB
provider after checking the saved bytes. The adapter reports failure on
the original Rust request. The client reports a persistence error for
the same attempt and transaction in `AwaitingCas`. Recovery must use
the cached receipt without another private write or broadcast. A rejected
load during restore or a rejected journal write during observation or
commit follows the same request completion rule.

Rust derives the attempt ID, contract address and event from the prepared
contract and host context. The adapters compare those fields against the
expected request before asking for funding or signing. They also check
the profile, operation, capability and unused decimal request ID. Only
the original callback fields reach the wallet decision provider.

The [approval model](../../proofs/SDKApprovalIdentity.lean) assumes a
faithfully decoded pending request. An abort before the prompt leaves
the ID available. An abort during the prompt consumes the ID and blocks
the wallet handoff. The [adapter tests](../../sdk/typescript/test/wallet-cancellation.test.mjs)
cover both services, unanswered prompts and late approvals on both hosts.
Cancellation cannot undo work an external service has already started.
Run `bash scripts/proofs/check-sdk-approval.sh` for the Lean controls and
eight Rust tests. One test requests cancellation after finality, with the
private compare-and-swap still pending. The native driver rejects cancellation
and keeps the same request and payload. The original reply commits revision
`r1` once. A duplicate reply fails and the finalized receipt stays unchanged.
A second test returns the correct request ID with a different journal digest.
The driver preserves finality and retries the same frozen record under a new
request ID. Both tests use synthetic replies and the real driver state machine.

The client waits for each progress callback or an abort event. Use a
dedicated signal or allow abort events to reach the SDK. An earlier
listener calling `stopImmediatePropagation()` prevents the SDK from
interrupting a pending wallet or progress callback. After the abort
wins, late replies and exceptions have no authority to resume the
transaction. The SDK removes its listener. Work already started by a
provider stays under provider control.

A callback failure before
broadcast cancels preparation. The client checks the cancellation
identity and durable acknowledgement before reporting cancellation.
A failed journal write permits one cancellation retry. After submission or during recovery, a
callback failure leaves the caller uncertain, even if the callback throws
a public SDK rejection or conflict error. Only the correlated native
status establishes either terminal decision.

A commit response with changed finality leaves the exposed attempt
uncertain. The caller has no evidence of rollback. The
[driver tests](../../sdk/typescript/test/transaction.test.mjs) distinguish
this outcome from rejection and conflict on both fresh and restored calls.
The model assumes atomic persistence, retained receipts, authenticated
request digests and decoded finality. In particular, a new recovery
transport has no previous pin. Equality with a previous commit receipt
requires separate evidence. The model includes a counterexample where
the first recovery accepts a different snapshot for the same target.

The [Lean recovery model](../../proofs/SDKRecovery.lean) checks these
decisions after receipt authentication. `ready_iff` states the conditions
for success. `immutable_pin` protects the first accepted snapshot.
`late_sequence` covers any number of earlier completions in arbitrary
order. `crossed_two_run` observes the error class and read permission for
two mismatched targets. The model assumes fresh tokens and one settlement
per callback. It excludes timing, provider errors and host storage. Rust
checks plan and snapshot digests when reading each cell.

The [read model](../../proofs/SDKRecoveryRead.lean) tracks which recovery
authorized a read. Starting another recovery revokes the earlier read even
if the state digest later matches. The [Node tests](../../sdk/typescript/test/recovery-read-epoch.test.mjs)
also exercise method and value getters, abort signals, queued callbacks and
nested values in generated codecs. The transport checks authorization before
each cell request. The generated client checks again after awaiting the
transport and after decoding. A revoked read returns `unavailable_capability`.
An interrupted read with an aborted signal returns `cancelled` when no newer
recovery has superseded the read.

Both hosts replay a pair of synthetic callbacks using the real finalized
receipt after a successful read. The newer callback changes the contract
address. The original reply arrives last. The caller must see
`invalid_reply`, then `uncertain`, with zero subsequent cell requests.
This check runs locally inside each worker without another submission.

### Caller outcomes after interruption

The [caller model](../../proofs/SDKTransactionSurface.lean) separates
observable API decisions from journal contents. An abort and an exception
in a wallet callback can produce the same durable cancellation and different
errors. A submission error before broadcast can return uncertainty. A late
abort can suppress a successful result after storage has committed. Recovery
then needs the saved attempt, retained receipt and a new authorized
observation. An authenticated durable conflict stops the SDK before observation.

The [TypeScript comparison](../../sdk/typescript/test/transaction-surface.mjs)
checks the result, attempt ID visibility, ordered commands and progress for
67 schedules from Lean. Some deliberately inconsistent statuses test the
client boundary. These schedules do not establish delivery or receipt
authenticity.

## Journal observer and shared results

The [observer replay](observer-policy.md) connects these checks to the
claim, conditional mint and composed call policies.

The [journal proof](../../proofs/SDKJournal.lean) covers the sequence of
refusals, conflicts, commits and returned revisions. In `history_two_run`,
two runs start with equal revisions and corresponding cached receipts.
Each pair of requests shares the attempt ID, transaction, namespace, base
revision and acceptance decision. One injective renaming relates the opaque
digests across the entire history. The private writes and their counts
may differ. Lean proves equal observations and preserves the relation on
revisions and caches after every paired history. Counterexamples show how
a different acceptance decision or a collapsed digest changes the result.

This observer excludes scheduling, timing, provider traffic, storage contents
and the cryptographic construction of the digest. The model assumes atomic
persistence and authenticated requests. The host tests exercise those
boundaries separately.

The [replay reporter](../../sdk/typescript/test/replay_evidence.py) checks
the exact development operation record before exposing any of its fields.
It accepts canonical positive 64-bit decimal heights and checks the fixture's
commit and recovery outcomes. Both scenarios must pass before the first
result prints. The public outputs are the two scenario records and the separately
checked qualification summary. Keep local build logs and subprocess
diagnostics private.
For a dropped acknowledgement each host copies the uncommitted attempt
to an isolated store and advances the private revision. Two recovery
attempts on the copy must report a durable conflict, retain one conflict
receipt and preserve the competing state. The original store must still
commit once. The browser separately checks stale journal writes. The
reporter requires both host results before emitting the public projection.

The offline tests inject extra private fields, malformed heights, changed
scope, wrong artifact digests and inconsistent commit evidence.

### Competing attempts after lost replies

The [competition proof](../../proofs/SDKCompetingAttempts.lean) starts with two
accepted attempts against one private revision. Either writer wins. Both
replies disappear. Reloading in either order returns the original commit and
conflict without another private write. Each terminal record advances one
journal revision. Recovery requires an authenticated observation and fresh
authorization. The model assumes atomic writes and retained receipts.

The [retry observer](../../proofs/SDKRetryObserver.lean) covers any finite
sequence of retries against the same two pending entries. Each probe selects
one entry and supplies its current record and candidate. The caller sees a
refusal if revalidation fails. Otherwise the caller learns whether the
selected attempt won. No probe changes the store. Other exchanges before
the sequence preserve both retained receipts.

Two runs with the same permitted outcome sequence produce the same caller
trace. The model allows different stored bytes, identities and revisions
across runs. It excludes timing, diagnostic text and the contents of the
receipts. This result assumes both original receipts remain cached and the
attempt entries still await their replies. Terminal persistence is separate.

The [Lean driver](../../scripts/proofs/SDKCompetingAttempts.lean) checks the
three additional theorem roots and their axioms during the boundary and
scalar replays. It mixes valid retries with changed writes, a stale entry
and a candidate from the other attempt. The boundary replay also checks a
[separately pinned export](../../scripts/proofs/SDKRetryEvidence.lean) of
all three retry theorems in a fresh kernel under `sdk.retry-outcome`.
The 46-root boundary report retains its original digest and four competition
roots.

The [submission race](../../proofs/SDKSubmissionRace.lean) covers fresh
clients holding the same initial revision for the same transaction. The
journal serializes the requests. The first client advances the revision
and reaches the chain only if its acknowledgement succeeds. A lost
acknowledgement leaves the new revision in place. All later clients in
this group fail before the chain request. Explicit recovery with a newly
loaded token falls outside this result.

The [five propositions](sdk-submission-race.json) cover the journal rule
and the driver trace. Two driver traces agree exactly when the initial
retry flags agree in order and the winning acknowledgement has the same
success outcome. The observer excludes identifiers, payloads, timing and
diagnostic details. The boundary replay checks the proof dependencies
in a fresh kernel and runs [98 three-client schedules](../../scripts/proofs/SDKSubmissionRace.lean).
The proof assumes valid phase transitions, available revision capacity
and exact byte identity. The host tests check selected implementations
separately.

Run `bash sdk/typescript/test/journal.sh PATH_TO_TARBALL` with Chrome set
as above. The Rust test opens the filesystem journal after two simultaneous
writes. The browser test uses two IndexedDB connections. Both replay four
cached requests in opposite orders. Before each reverse-order retry, they
keep the attempt ID fixed and change the transaction ID, journal digest
or base revision separately. Each store rejects all six mismatches. Rust
compares the persisted file bytes after every refusal. The browser checks
the pending record through the other connection, both receipts, the winning
value and the private revision. The original requests still return the
original receipts. Both stores also reject crossed terminal receipts.

The Chrome runner checks the journal verdict before printing any fields.
It requires one successful Submitted writer, three first-write retries,
17 revision refusals, two retained
receipts, six crossed-identity refusals, four competing retries, six
competing cache refusals and 12 terminal refusals. Missing or extra fields,
incorrect counts and non-integer counters fail qualification.

These synthetic tests check cached identity. A cache hit alone does not
authorize a changed write batch. The retry proof requires the caller to
revalidate the entry and writes before issuing the request.

The [native recovery test](../../runtime/src/client/competing_attempts.rs)
changes the staged value while holding the attempt, transaction, contract
and base revision fixed. The client rejects the changed journal on restore
and again at commit after a fresh observation. A test store fails on any
read, persistence or compare-and-swap. The original record stays byte-identical
and the original host completes recovery. This covers the winner and loser
before and after terminal persistence. The browser cache test does not
exercise this native preflight. The live ledger tests below separately
exercise recovery with competing private state.

## Installed package checks

The two clean installs run the same proof client and dispatch cache,
cache, lookup, cache, lookup in order. Missing native components and damaged
WASM must produce `unavailable_capability`. The generation check rejects stale
callers after a Lean input rename. A second generated schema, ConstructorPreflight,
reads initialAmount and spent through an in-memory provider. The installed
ScalarWitness check uses the same SDK helper against authenticated Rust
cell reads. Both derive the field list from the generated state codec.

The [installed-package check](../../sdk/typescript/test/installed.sh)
requires the last two progress events on both hosts to be `proving` and
`verified`. A missing native component or damaged WASM must fail before
any progress event. Chrome checks the verdict against the selected mode.
A normal run requires the five callbacks in order and a positive integer
byte count. The broken-package run requires only the expected refusal and
the pass flag. Swapping the two results fails. The standalone browser
proof also requires stale-reply rejection and pending cancellation.

The localnet tests use internal worker adapters from the installed package.
The public host export covers proof execution. The transaction harness
supplies the development providers. The Node recovery test advances the
private revision in a separate journal copy, expects a conflict and checks
the copy for private changes. Recovery continues from the untouched journal.
The browser checks a stale IndexedDB revision and an altered receipt.

### Receipt identity across restarts

The [Node process](../../sdk/node/tests/localnet-replay.mjs) and
[browser worker](../../sdk/web/tests/transaction-replay.mjs) compare
attempt ID, transaction ID, contract address, finalized height, block hash
and contract state digest within each run. After normal submission each
host compares the acknowledged receipt with recovery in a fresh process
or worker. After a lost acknowledgement the first recovery supplies the
initial receipt. Both paths check the repeated recovery against the
first one. It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build).

Each `finalizedHeads` array records the inclusion height, head on
acknowledgement and head on recovery, in order. A dropped acknowledgement
has a null middle entry. The offline check reconstructs both public rows
from the pinned operation, verified effects and recorded inclusion heights,
then checks the projection digest. The host checks require the observation
and commit to agree on both blocks within one recovery. Rust authenticates
the chain. A height comparison alone does not establish ancestry.

The manual [proof smoke workflow](../../.github/workflows/native-proofs.yml)
replays the Lean statements and runs the projection rejection tests. The full
local qualification also needs the pinned K9 bundle, funding parameters, Docker
and Chrome.

### Independent receipt audit, 18 December 2026

It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build).

Before each worker starts, the [controller](../../scripts/proofs/check-sdk-scalar-finality.py)
reads the finalized tip of its disposable node. Before teardown, the
controller checks the same starting block, canonical inclusion and head
hashes and exact extrinsic position. A [separate Rust process](../../runtime/examples/sdk_scalar_receipt_audit.rs)
decodes the transactions and checks successful events, the installed
verifier and the canonical states after each call. Each call proof must pass with
the public parameters and the ledger's standard verifier parameters. Each of the 22
single-field changes must fail. Every pair of transaction ID and extrinsic hash must
be distinct.

The auditor shares Rust receipt code with the runtime. The node supplies
finality, storage and events. These checks do not establish consensus, the
absence of intervening operations or private journal contents. An offline check
cannot establish which worker saw a given historical tip.

When the reviewer has signed the runs, run
`python3 -B sdk/typescript/test/check-scalar-runs.py REPORT_DIRECTORY`
against the [fresh SDK report](proof-profiles.md#scalarwitness-development-edition).
The check requires the SDK run and both runs of the [four native hosts](native-k7-audit.md).
All must use the same bundle and Impact plan, and no receipt may appear twice.
A run without a signature is an error. Before the signature, add `--candidate`
to compare the same files. That command always ends with an error, because an
unsigned run is no evidence.

## Native readbacks

Six native runs read every value back through the generated SDK clients.
[Constructor](sdk-constructor-readback.json), [inspection](sdk-inspect-readback.json)
and [scalar](sdk-scalar-readback.json) cover 65,536 values each.
[PairWitness](sdk-pair-witness-readback.json),
[PairCallArguments](sdk-pair-arguments-readback.json) and
[PairCaller](sdk-caller-readback.json) cover 131,072 each. There is one current
record per circuit. Each record names its commit, compiler digest and target profile.

The proof replay runs all six and compares them once with the current records.
To repeat that comparison on a finished SDK run, use the following command.
It never writes a record.

```sh
python3 -B scripts/proofs/check-named-sdk-readbacks.py "$work/scalar-profile"
```

The check needs all six new records, made by one run at the commit that is checked out.
It refuses an old record format, an old target, a wrong compiler digest, an incomplete run
and a changed value, each by that name.

When the proof replay stops, it keeps its reports, rows and new records and prints their
folder. After a reviewed change of the compiler, the SDK or a circuit, renew the records
from that folder. Commit every source change before the replay starts.

```sh
python3 -B scripts/proofs/write-sdk-readbacks.py build/experiments/sdk-scalar.XXXXXX
```

This command reads every row again. It writes all six records and their digests, or
none. Commit them, then run the replay again.

## Delayed acceptance

Each host sends a delayed Accepted revision 2 against Uncertain revision 3. The
client must reject it before attempting a journal write. Both phases allow
recovery, so the revision check matters here.

Each worker also tries twice to commit against a stale private revision
in a copy of the journal. The original must recover with one private commit
per call. Private commit counts come from worker observations. It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build).

## Pending transaction progress

On normal runs Node and Chrome hold the Prepared callback open and
abort from a timer. Both check durable cancellation before releasing
the callback. In every recovery an additional retry holds the Committed
callback open. Aborting returns `uncertain` with the same attempt ID. A
further retry returns the original receipt. Each call commits private state once.

The workers compare inclusion fields across retries and check the
order of the observed heads. The independent ledger audit covers every
deployment and call receipt. It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build).

## Revoked reads

Before importing the SDK, the runner compares the installed binding with a
fresh build of the reviewed source. Five transport traces cover read revocation
and the successful case. The Rust auditor checks the public receipts. The commit
count comes from the host journals. It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build).

## Browser journal rejection

The browser provider throws after IndexedDB saved the private write. Recovery
uses the cached receipt, and each call commits private state once. It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build).

## Lost terminal acknowledgement

Before submission each worker approves funding, refuses signing and
checks for an unchanged private store and no broadcast.

With a dropped response, each worker loses the acknowledgement after
the journal saved the Committed row. Node retries persistence on the same
client. Chrome reloads the same bytes, revision and digest from IndexedDB,
then reobserves inclusion before retrying persistence. Both must retain the
original private revision and receipt identity without another private
write or broadcast. The journal checks run inside the workers. It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build).

## Crossed terminal acknowledgements

After IndexedDB saved the terminal record, the
[browser worker](../../sdk/web/tests/transaction-replay.mjs) retries twice.
First the worker returns a stale revision, then a wrong record digest.
WASM must reject each reply on the current request. The observed receipt
stays visible and the private revision stays the same. Neither reply
acknowledges durability or allows detachment. Chrome reloads the same
record and completes recovery without a second write or broadcast.

The crossed replies run only in Chrome. It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build).

## Node terminal retry

After losing the terminal write reply, the [Node worker](../../sdk/node/tests/localnet-replay.mjs)
supplies the real addon with an isolated journal copy containing the
terminal bytes at the previous revision. The client must refuse the stale
acknowledgement and keep the receipt and both journals unchanged.

The worker then uses the original journal and pairs the new opaque
reply with the preceding request ID. The addon must refuse the mismatch
without consuming the pending request. The same reply completes with
the correct ID. No second private commit or broadcast may follow. The digest
substitution runs in Chrome and the Rust tests. Node computes its digest inside
the addon. It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build).

The live summary takes its approval, progress, stale revision and recovery
flags from the matching scenario on both hosts. The terminal acknowledgement
has no separate wire field. Its evidence comes from the dropped scenario
completing on the specific Node and Chrome workers reviewed above. A change
to either worker requires a separate review of those assertions before
the summary accepts the terminal claim. Before printing either scenario,
the harness reconstructs both public rows from the audited receipt heights
and checks the complete summary. Extra fields, missing controls and numeric
substitutes for booleans stop publication.

Node also reports the five ordered
provider calls, altered circuit rejection, contract address and parameter
digest. The harness checks these fields before starting Chrome.

## Recovery reads and cell replies

The recovery tests cover errors thrown during property checks and reads.
The SDK reports `provider_failed` without forwarding provider text.
A missing field yields `invalid_reply`. Cancellation and a newer recovery
take precedence and stop further access to the reply.

## Wallet cancellation and concurrent submission

Separate tests exercise the cancellation and submission races.
The [wallet tests](../../sdk/typescript/test/wallet-cancellation.test.mjs)
use controlled clients to interrupt approval, a pending browser provider,
and reply serialization. Both adapters reject a string, number, object,
missing decision or rejected promise before reading private wallet arguments
or requesting funding or signing. These tests exercise the approval callback
with controlled clients. The journal tests hold the first acknowledgement
in Rust and race two IndexedDB connections in Chrome. Only one fresh writer
advances to Submitted for the same record. These tests do not establish
how often an external provider processes a request.

## Recovery dispatch

Both adapters reject missing and malformed transaction IDs before the
first driver call. Only `submit` starts preparation. The
[adapter tests](../../sdk/typescript/test/recovery-dispatch.test.mjs)
exercise the source tree and installed archive. They check mismatched
transactions, a submission request during restore, and the first command
after each restored phase. The browser adapter runs under Node for these
scripted checks. The native adapter runs in a Node worker.

## Repeat recovery audit

A second run with the same build inputs checks that the results do not depend on
one ledger. The live auditor checks every new receipt before teardown. The
publication checker then reproduces both public rows from the audited heights and
checks all nine recovery controls. It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build).

## Restarting a worker with a saved contract

A restarted worker needs the authenticated contract artifacts, the original
initial state configuration and access to the trusted journal. Keep the
deployment and call checkpoints separate. Each checkpoint identifies an
attempt, transaction and contract address. Keep private recovery contexts
inside the journal's trust boundary.

1. Node passes a descriptor containing `target`, `client`, `transactionId`
   and `contractAddress` to `Target.restore`, plus the deployment attempt ID.
   Chrome uses `BrowserContractTarget.restoreDeployment` and supplies the
   journal load callback. Each path checks the saved deployment against
   the full client policy, transaction and address before returning a target.
   The restored target refuses a second deployment.
2. For the saved Call, Node uses `Target.recoverCall(attemptId, transactionId,
   clientDescriptor, recoveryContext)`. Chrome uses
   `target.recoverClient(transactionId, descriptor, context)` with the
   attempt ID in the context. The checked reload matches the signed Call,
   entrypoint and target before observation. Native recovery also checks
   the immutable record digest when the client reloads through its host.
3. The client must observe finality and confirm the durable private commit
   before releasing one state handle. Plain `Client.recover` checks the
   transaction ID but supplies no target binding. Use the recovery path of the
   restored target to continue a contract.

The initial restart replay starts a new witness with the recovered state and cancels at the
first pending private read. The journal must stay unchanged. This check
ends before the next private reply, proof preparation or submission.

## Finalizing a second call after recovery

The application uses the state returned by cancellation on a new attempt.
The generated client submits one Call without deploying again. The second
witness stages 1 and reads the stage three times. Two lookup replies
produce 18. The original private value stays 14 until the new commit.
Node saves the new checkpoint in a separate directory. Chrome waits for
the IndexedDB write and verifies the stored identity and recovery context
before broadcast. Each worker preserves the original checkpoint.

The acknowledgement loss applies to the first Call only. Both Calls share
their deployment address and each commits private state once. Node uses one
namespace for deployment and calls. Chrome keeps the deployment in a separate
namespace.

The Python verifier rechecks the canonical parent of the second inclusion
and all three receipts before teardown. The Rust auditor checks both
proofs and the predecessor and successor state bytes. The second parent
contains total 14 and the finalized second state total 18. It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build).

## Recovering a committed second call

The application opens a call-only host with the expected attempt ID and a
worker for the existing deployment. A deployment request fails before
worker I/O. The host checks the attempt before submitting and retires
when submission starts, including a rejected or conflicted outcome.

Node closes the original target and client, restores the deployment and
opens two fresh clients from the second checkpoint in the same recovery
process. Chrome closes the original journal and launches a fresh worker
with its own IndexedDB connection. Both check the same inclusion,
read total 18 and preserve the earlier journal entries. Neither may submit
again. It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build).

## Interrupting the second call before private commit

The normal schedule reopens a committed second Call. In the other
schedule the first Call loses its submission acknowledgement. After
recovering the first Call, the application submits the second Call
and aborts during its Accepted callback. The second receipt already
identifies the inclusion. Private state still holds 14. Both hosts
check the durable entry and the absence of a private exchange.

Node closes the interrupted client, restores the target and opens fresh
handles inside the first recovery process. Chrome closes the writer's
journal and starts a worker with a new IndexedDB connection. Each host
observes the original transaction, issues one private compare-and-exchange
request and reads total 18. A further reload issues no exchange request.
The logical journal entries and revisions stay unchanged. An idempotent
persist still permits rewriting the same bytes.

The workers verify the interruption and request counts during the run.
The live reviewer requires the interruption flag on the dropped schedule
and requires false on the normal schedule. The public report omits the flag,
request counts, private values and revisions, journal comparisons and restart
details. Those observations rely on the worker assertions. It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build).

## Second call across Node processes

The first recovery process restores the original deployment, recovers the
first call and submits the second. Before exit the worker saves a private
handoff with the public receipt, restore lifetime, process ID and journal
digest. The parent waits for a successful close before starting the next
process. The second process checks the writer ID and journal digest,
opens the same store and restores the deployment and saved call.

In the normal schedule both reloads use the committed receipt. In the
interrupted schedule the writer stops after durable acceptance. The
new process observes the same inclusion and issues one private exchange,
advancing the total from 14 to 18. Reloading issues none. Chrome uses a fresh
worker and IndexedDB connection. This covers an orderly process exit after an
interrupted call. Abrupt crashes and power loss remain open. It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build).

## Terminating a journal worker

Run `CHROME="/Applications/Google Chrome.app/Contents/MacOS/Google Chrome" bash sdk/typescript/test/journal.sh "$package"` with the private SDK archive.
The Chrome test opens a new IndexedDB database and uses synthetic records.
The controller terminates a dedicated worker after the private exchange
completes, then repeats with a separate attempt after terminal persistence.
The worker signals completion of the storage transaction and withholds
the operation reply.

A fresh worker loads each attempt. The accepted attempt reuses the cached
exchange receipt and persists the terminal record. The committed attempt
performs no exchange. Both finish at journal revision 5 with one private
revision and the original receipt. The controller checks the stored bytes,
private values and counters. The verdict requires `workerRecoveries` equal
to the integer 2. The browser stays open throughout.

## Terminating the Node writer

Set `NOCTIUM_CRASH_AFTER_ACCEPTANCE=1` when running the local ledger check
above. In the Linux workflow, select `terminate_node_writer`. The default
keeps the orderly restart. The option changes the dropped-acknowledgement
Node schedule only and adds no run.

After durable acceptance of the second call, the worker checks the
journal is awaiting the private exchange and saves the restart record.
The worker blocks on a private latch so a delayed output flush cannot
trigger cleanup. The process ends by SIGKILL. The parent requires the
matching writer PID, the signal and no exit code. A new process verifies
the journal digest, restores the deployment and finishes the pending
exchange. The next recovery must issue no further exchange.

The public summary includes `nodeTerminatedAfterAcceptance` only for
the requested schedule. The test covers loss of one process after a
completed journal write. The operating system and ledger keep running.

It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build).

### Scalar recovery with the map-capable archive

It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build).

### Scalar recovery with the processor replay build

It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build). The [processor matrices](sdk-operation-coverage.md#scalar-processor-comparison)
have separate checks.

### Scalar recovery with the named-result SDK

It needs [new evidence on Ledger 10](#runs-not-repeated-on-the-current-build). The operation is ScalarWitness.claim. The [named call
replay](#named-results-on-node-and-chrome) exercises PairCallArguments.

### Terminating a funded Chrome writer

There is no Ledger 10 run yet. The run deploys ScalarWitness once and submits two calls.

After losing the submission acknowledgement, the writer stored
`Uncertain` at revision 3. IndexedDB then committed the `initialRetry`
marker with the revision 2 predecessor. The [writer](../../sdk/typescript/test/interrupt-browser-writer.mjs)
reread the marker, checkpoint and pending attempt, checked identity
and digest, and found no private exchange or state for the call.
It held an exclusive Web Lock and suspended the save before returning
to the caller.

The [page](../../sdk/typescript/test/interrupt-browser.html) observed
the held lock, terminated the writer and reacquired the same lock
before starting recovery. The fresh worker opened the same IndexedDB
database. The page matched the finalized first call to the writer's
transaction ID. The Rust auditor verified all three receipts against
the live development ledger before shutdown.

Use the environment from [Run the check](#run-the-check) and a directory
prepared with `prepare-localnet.sh`. The driver compares its build with the
recorded [independent builds](#independent-builds-for-the-pair-runs) and the
source part of the review, then starts one fresh disposable ledger.

```sh
python3 -B sdk/typescript/test/replay_browser_interruption.py --live "$work"
```

The run observes worker termination and checks inclusion on
the node. Chrome and the page stay alive. Browser process death,
device power loss and a crash before the retry marker commits are
outside this schedule.

### Recovering after Chrome main process termination

There is no Ledger 10 run yet.
The [controller](../../sdk/typescript/test/browser_process_driver.py)
started headless Chrome with a disposable profile. The writer parked
after the same durable `Uncertain` record and retry marker used in the
[worker test](#terminating-a-funded-chrome-writer). The page checked the
writer's exclusive Web Lock and sent the transaction ID. The controller
sent SIGKILL to the Chrome main process, waited for the SIGKILL exit
status and launched a distinct process on the same profile and origin.

The new page acquired the lock before opening the journal. This shows
lock availability on restart. The test does not track renderer exit
times. The provider and development ledger stayed alive throughout.
Provider failure, machine power loss and interruption before the retry
marker commits are outside this test.

The [provider proxy](../../sdk/typescript/test/browser_process_server.py)
hashed each submitted transaction and matched the three IDs in order to
the receipts checked by the Rust auditor. The original browser submitted
the deployment and first call. The replacement observed finality for the
first call before submitting the follow-up. It never resubmitted the
first call. The proxy discarded request bodies and kept only the digests
needed for these comparisons.

Use the same prepared SDK and environment as the worker test. The command
starts a fresh development ledger and an isolated Chrome profile. It does not
change the release policy.

```sh
python3 -B sdk/typescript/test/replay_browser_process.py --live "$work"
```

### Chrome restart after second call acceptance

There is no Ledger 10 run yet. The driver deploys ScalarWitness and settles two calls. A test
worker reopened the journal and held the exclusive writer lock after
durable Accepted. The second private exchange had yet to run. The first
call had left revision r1 and total 14.

The driver verified SIGKILL of the isolated Chrome main process and
waited for a later finalized head. A new Chrome process opened the same
profile and origin, probed the lock and started the original recovery
worker. The worker recovered the inclusion of the second call, made
one private exchange to r2 and total 18, then reloaded without another
exchange. The provider saw three submissions before termination and
only two observations of the second transaction after restart. The recovery
worker then starts three calls that must be refused. The driver allows only
[their exact requests](../../sdk/typescript/test/refused-calls.json), and none may
ask for funding or a signature.

Use the prepared SDK directory and environment from the preceding run.

```sh
python3 -B sdk/typescript/test/replay_browser_accepted.py --live "$work"
```

The run checks the chain and audits the receipts with Rust. This test
covers Chrome main process termination on a development ledger. Renderer
termination, power loss and other operations require separate evidence.

### Funded PairWitness recovery on Node and Chrome

There is no Ledger 10 run yet.

The [replay](../../sdk/typescript/test/replay_pair_hosts.py) uses the installed
SDK archive and a separate generated PairWitness binding. Both hosts run the same
bundled TypeScript client. Each deploys a fresh contract, submits one
claim and drops its acknowledgement. The typed callback checks the
request and returns the expected pair. The public total changes from 0
to 14. Both hosts must recover the original transaction without broadcasting
the claim again.

Node reopens the native target and journal in the same worker. Its
deployment and claim share a private namespace. The claim advances r1 to
r2. A terminal reload checks the same receipt and makes zero private
exchanges. Chrome terminates the submitting worker and opens the same
IndexedDB journal in a new worker. Deployment uses a separate namespace
there, so the claim advances r0 to r1. Both drivers check the absence
of a claim write before acceptance and one exchange after acceptance.

The Python runner checks inclusion and cold state against each local
node. The [read-only Rust auditor](sdk-pair-deployment-replay.md#independent-pairwitness-receipt-and-proof-audit)
rejects a changed call extrinsic hash before it accepts the real pair,
then matches the public receipts and verifies the proof. The runner refuses a
contract address or receipt that the other host used.
Only the local drivers inspect private state. These
checks cover development finality and grant no release credit.

For a live run, follow the [bundle instructions](sdk-pair-deployment-replay.md#generate-the-bundles-offline)
and build the PairWitness receipt auditor. Use the same environment as
the named-result scalar replay, including the K9 fixture, parameters, Chrome
and local native runtime. Set `prepared` to the absolute directory from
`prepare-localnet.sh` with the current SDK coverage report. The preflight checks the
archive, binding and bundle and builds the typed client. The final command
uses port 39944 for one development ledger at a time.

```sh
bundle="$w/pair-deploy-bundles/pair-witness"
python3 -B sdk/typescript/test/replay_pair_hosts.py "$prepared" "$bundle" --preflight
python3 -B sdk/typescript/test/replay_pair_hosts.py "$prepared" "$bundle"
```

The preflight and the live run compare the generated client and the auditor with
their [independent builds](#independent-builds-for-the-pair-runs). Without a
recorded build both refuse before a ledger starts.

## Named results on Node and Chrome

There is no Ledger 10 run yet.

The PairCallArguments generated client declares one amount. The private
provider returns a pair. The proof owner exposes only the declared output
from the checked execution. Ordinary witness completion stays redacted.
The native worker reads the result buffer before starting the call client
and wipes the bytes after decoding. The browser adapter follows the same
order. A local proof alone gives no settlement guarantee.

The [replay](../../sdk/typescript/test/replay_pair_results.py) uses the
prepared compiler directory, the pair-arguments bundle and a fresh install
of the named result SDK. The install directory needs sdk.tgz, node_modules
and the four matching noctium_witness files under web. Run the package
checker first. Build the independent auditor before either live run.
Use the local replay environment with the development
provider, Chrome and the public parameters.

```sh
python3 -B sdk/typescript/test/check-replay-package.py "$installed" "$installed/sdk.tgz"
cargo +1.100.0 build --locked --offline --manifest-path runtime/Cargo.toml \
  --features localnet --example sdk_pair_result_receipt_audit
python3 -B sdk/typescript/test/replay_pair_results.py "$prepared" "$bundles/pair-arguments" "$installed"
python3 -B -m unittest tests/test_sdk_pair_results.py
```

Each host gets a fresh ledger. The replay checks the callback, the result
value, one call broadcast and one private write. The Python reader checks
canonical blocks, inclusion and finalized state against the live ledger.
The printed report excludes the result and journal. This run covers uninterrupted calls.

## Recovering a named call

There is no Ledger 10 run yet.

Run the same named replay with `--recovery` to lose the submission
acknowledgement on both hosts. Use a separate run without the flag as
the control.

The worker must verify the local return before broadcast. The generated
client must receive an uncertain error with the original attempt ID and
no return value. Node reopens the journal twice. Its terminal replay
must leave the journal unchanged. Chrome restarts the worker once. Both
must recover the original transaction and read 14 from the finalized total.
Each host may broadcast once and commit one private write. The recovery
receipt has no application return field. A finalized state read only
establishes the value of the selected cell.

Python also checks each inclusion, finalized block and state against its live
node and refuses an address or receipt that both hosts report.

## Independent named call audit

Both commands above run this audit on each host. There is no Ledger 10 run yet.

Before teardown, Python checks the canonical blocks, extrinsic inclusion
and state. A separate read-only Rust process receives only the public
receipt pair, the loopback endpoint and public parameters. It reconstructs
the transaction identity and checks finality against the development
node. The pre-call state must match deployment and only the total changes
from 0 to 14. The program verifies the proof under the deployed key
with both the public and the standard ledger verifier parameters. It rejects
a changed extrinsic hash and each of 22 individually altered statement
fields. The public proof authenticates the communication commitment.
The worker checks the clear return and the private journal independently.

The [named](../../runtime/examples/sdk_pair_result_receipt_audit.rs) and
[unit](../../runtime/examples/sdk_pair_witness_receipt_audit.rs) entry points
share the receipt implementation. Each fixes its own verifier key and
state hashes. No CLI argument selects a different contract profile.

## Chrome restart after the private write

There is no Ledger 10 run yet. The second call reached Accepted. The
[writer](../../sdk/typescript/test/park-exchanged.mjs) waited for the real
IndexedDB transaction, checked the unchanged Accepted row, the private
receipt and r2 value 18, then held the reply inside the journal adapter.
The page required the durableExchanged signal and an exclusive lock
before notifying the shared process controller.

The controller killed the Chrome main process with SIGKILL. A new
process reopened the same profile and origin. The first observation
and terminal reload both saw the same finalized height. Recovery reused one
cached receipt, created none, preserved the stored values and submitted
nothing. The native auditor checked the three public receipts. This
exercise covers browser process death with a surviving provider.
Power loss and interrupted contract upgrades need separate tests.

The command needs a disposable
ledger, a qualified SDK directory and the usual Chrome and parameter
settings.

```sh
python3 -B sdk/typescript/test/replay_browser_exchanged.py --live "$work"
```

## Independent builds for the pair runs

[sdk-pair-builds.json](../compatibility/sdk-pair-builds.json) names the digests of
the ScalarWitness SDK build, and of the generated client and the Rust auditor for
PairWitness, for the named result and for its recovery. The browser drivers compare
their build with `scalar-sdk`. The browser runs use Linux, so build on Linux. A value of `null` means that nobody has built it from the
final commit. The runners then refuse to start.

Build everything twice from the same commit, in two new checkouts, each with its
own empty Cargo target. In each checkout prepare the SDK directory and the bundles
and build both auditors:

```sh
cargo +1.100.0 build --locked --manifest-path runtime/Cargo.toml --features localnet \
  --example sdk_pair_witness_receipt_audit --example sdk_pair_result_receipt_audit
bash sdk/typescript/test/describe-replay-build.sh > "$out/scalar-sdk.json"
python3 -B sdk/typescript/test/replay_pair_hosts.py "$prepared" "$bundles/pair-witness" --build > "$out/pair-witness.json"
python3 -B sdk/typescript/test/replay_pair_results.py "$prepared" "$bundles/pair-arguments" "$prepared" --build > "$out/pair-result.json"
python3 -B sdk/typescript/test/replay_pair_results.py "$prepared" "$bundles/pair-arguments" "$prepared" --build --recovery > "$out/pair-result-recovery.json"
```

Then compare the two outputs of each run and commit the record:

```sh
for run in scalar-sdk pair-witness pair-result pair-result-recovery; do
  python3 -B sdk/typescript/test/pair_builds.py "$first/$run.json" "$second/$run.json"
done
```

The program refuses builds that differ, that share a checkout or a target, or that
are of different commits. It also refuses the report of a live run, because a run
may not supply the value that it is checked against. Two equal builds show that the
programs can be reproduced. They are not a review of the sources, which the
[review scope](../review/scope.md#client-and-auditor-of-the-pair-runs) lists.

## Reproduce the named result clients

The PairCallArguments preflight compares the native runtime, the archive and the
installed files with the [recorded builds](#independent-builds-for-the-pair-runs). The browser adapter
build runs relative to the staged package. An absolute path from a
different directory changed the source labels emitted by esbuild.
Both modes compare all seven browser assets, the archive and the installed
files with the qualified build, and the binding and the bundle with their pinned
digests. They compare the generated client and the auditor with their
[independent builds](#independent-builds-for-the-pair-runs).

Use the prepared named-result directory for both SDK arguments when
checking a single installation. A separate installation must match
the same archive and file digests.

```sh
bundle="$w/pair-deploy-bundles/pair-arguments"
python3 -B sdk/typescript/test/replay_pair_results.py "$prepared" "$bundle" "$prepared" --preflight
python3 -B sdk/typescript/test/replay_pair_results.py "$prepared" "$bundle" "$prepared" --preflight --recovery
```

These commands do not start a ledger.
