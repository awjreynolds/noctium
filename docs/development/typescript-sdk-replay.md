# Ledger 9 TypeScript SDK replay

This development check covers the ScalarWitness.claim fixture. Issues
[#95](https://github.com/awjreynolds/noctium/issues/95) and
[#98](https://github.com/awjreynolds/noctium/issues/98) still govern release
assurance and private-state evidence. The replay carries no release approval.

The [four native K9 hosts](private-claim-receipt-replay.md) exercise a
different operation. `PrivateClaim.claim` stores spent keys in a map from
Native to Bool. The TypeScript generator now exposes this field as
`state.spent.get(key)`. A missing entry returns `undefined`. Stored
`false` and `true` remain distinct. The [binding test](../../tests/typescript-bindings.sh)
checks the generated type and the unmodified native plan. PrivateClaim
has no host witness or control plan. Its native K9 transactions do not
qualify the generated client for live transactions on Node or Chrome.

## Reading a spent key

Run `bash tests/typescript-map-readback.sh` with `CHROME` set to a local
browser executable after building the CLI and installing SDK dependencies.
The test compiles PrivateClaim, checks the native execution against its
circuit and reads the root cells and map from two serialized snapshots.
Node and headless Chrome run the same bundled client against the recorded
Rust responses. Receipt metadata is synthetic. This test does not submit
a transaction or establish network finality.

A [funded map counter](typed-witnesses.md#recovering-a-map-on-two-hosts)
exercises the actual Node and WebAssembly lookup against finalized receipts.
The counter uses a typed wallet witness. PrivateClaim uses a different
circuit and has no such witness.

## Reading cells from plans with shared bindings

Node and Web pass the plan and tagged snapshot to the same native
[Cell getter](../../runtime/src/collection_ffi.rs). A version 2 Impact
plan with shared circuit bindings now passes through the runtime
environment validator for root Cell reads. The request ABI stays at
version 1. The getter checks the target profile, both digests, declared
cell type and stored encoding. A version 1 plan with shared bindings
fails. The map getter also admits a version 2 root map with Native keys, Bool
values and no parent keys. Other collection reads still require version 1
plans.

The [pair cell tests](../../runtime/tests/sdk_pair_cell.rs) exercise both
generated pair contracts at 0 and 255. They reject 256, mismatched
digests, malformed bindings, schema changes and version 2 map size.
These tests exercise the native interface directly. They give no
evidence of deployment, settlement or a browser session.

## Compare a build without a ledger

Use checkout `bfe8ddf5` for this comparison and for the named-result
PairWitness, PairCallArguments, inspection and termination preflights
and live runs. Match the original tool versions. The worker reply change
in `dac9f8f0` produces a different archive and application graph. Offline
checks for retained reports still run on the current checkout.

To reproduce the [named-result SDK build](#scalar-recovery-with-the-named-result-sdk),
set `NOCTIUM_REPLAY_FIXTURE` and `CHROME` as described below. Use the same
machine architecture and tool versions as the recorded run. Install the
SDK dependencies first. Run from the repository root.

```sh
bash sdk/typescript/test/compare-replay-build.sh --record named-crash
```

This command builds a new archive and uses the same preparation steps as
the live replay. It compares 32 inputs, including the inventory of 26
installed files, the generated binding, the application graph, the native
runtime and the receipt auditor. It also compares the operation profile,
protocol versions and tool versions. A changed tool version alone fails
this exact comparison.

The command reads the retained proof boundary report. It does not replay
the kernel proofs, start Docker or submit a transaction. Its JSON result
sets `liveLedgerRun` and `releaseApproved` to false. Use the full check below
for new receipt evidence.

## Run the check

Before importing the installed SDK, the [package checker](../../sdk/typescript/test/check-replay-package.py)
compares nine Node and browser files against the checkout, including both
proof declarations. The checker uses the [worker reply edition](sdk-scalar-edition-worker-reply.json)
pins for the binding and transaction host sources, then compiles a private
copy. The JavaScript and declarations for all four TypeScript modules must
match the installed package. Retained reports pin the native binaries
separately for each build.

### Linux qualification results

On 20 December 2026 both revisions passed the development policy and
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
versioned tools if either is missing. The job needs the historical ABI header from Git, Google Chrome,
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

From the repository root, set NOCTIUM_REPLAY_FIXTURE to the absolute K7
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
before dispatch. The original openTransactionHost and openCallHost require
the generated unit result codec. They reject a named result before dispatch.
For a declared result, pass the generated binding and schema.result to
openResultTransactionHost or openResultCallHost. The client checks codec
identity. The host snapshots and decodes the wire value before submission.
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

The [19 December transaction host replay](sdk-scalar-transaction-host-2026-12-19.json)
used four fresh Ledger 9 development networks on macOS. Node and Chrome
each ran the same generated submit sequence after deployment.

1. Answer two cache requests. Abort the first lookup with the callback
   still pending. Check the request IDs, absence of a lookup reply and
   unchanged private journals. Recover the original state handle before
   proof preparation.
2. Use the returned handle on a distinct attempt. Refuse the lookup,
   check the correlated failure and recover the state again.
3. Submit the accepted call with a new attempt ID. Recover the original
   receipt and verify a single private commit. The normal Node call entered
   block 8 and recovered at head 9. Chrome advanced from 9 to 10. With the
   submission acknowledgement withheld, Node recovered at 7 and Chrome at 8.

Each worker reported both controls in both schedules. Offline tests
separately held and released late callbacks to check native cleanup.
The [paired K7 comparison](sdk-k7-transaction-host-2026-12-19.json)
matched eight shared inputs. The archive SHA-256 was
`f39498ba316b4e5a9c15b82a3bcef7013e4836fb4903e4e33352cf0761078541`.
Two local builds with file creation masks 022 and 077 produced identical
archive bytes. The packer assigns permissions to private staging copies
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

On 20 December the installed tests used the archive from the
[interruption replay](#interrupting-the-second-call-before-private-commit).
Both successful proofs returned 4,126 public bytes. The negative cases
use local proof workers and require no ledger. They establish no signing,
submission or settlement guarantees. See the
[Lean checks](sdk-operation-coverage.md#independent-callback-replies)
for the difference between supplied replies and a pure provider.

The [512-case replay](../../sdk/typescript/test/scalar-processor-matrix.mjs)
uses Node to load the installed WebAssembly witness with the generated
TypeScript client. It checks the [Lean matrix](sdk-operation-coverage.md#scalar-processor-comparison)
digest and verifies request identities, argument values, staged writes,
callback counts and final status. The test adapter stops before proving.
The native K7 test verifies proofs separately. The live reviewer checks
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

In the [19 December refusal run](sdk-scalar-staged-refusal-2026-12-19.json),
Chrome exercised the thrown SDK error path. Its instrumented WASM witness
receives the SDK's `provider_failed` error and is abandoned before proof
preparation. The trace rejects any call to `prepareProof`. Chrome also checks
the private state revision and values stay fixed, with no attempt, CAS or
checkpoint records and no increase in journal CAS counts. The later accepted
transaction commits once. The evidence projection requires
`stagedWitnessRefused` from each host, and the publication checker requires
`stagedWitnessRefusedOnBothHosts`.

The refusal run records shared application pin
`942347e8a564d36ab0962c32e80abc84692b59ba44f66e6b8384c3f64a8e85a2`.
Historical qualification records keep their original application pin,
`9ecc8ccc4fd6be66614f1467a92c675fbc604d9db98faba1196aa760eb3cbccd`.
The historical checker validates the reviewed bytes for each run. Live
publication checks require the current application and emitted JavaScript.
The [matching K7 comparison](sdk-k7-staged-refusal-2026-12-19.json) joins
the archive, application, binding, fixture, native runtime, addon, WASM and
parameters. Four local ledgers produced eight audited receipts. Normal Node
and Chrome calls entered blocks 8 and 9, then recovered at heads 9 and 10.
With a lost acknowledgement, Node recovered at height 7 and Chrome at 9.
Each successful call committed once. The Chrome refusal probe used a separate
witness from the successful proof in this run. These receipts establish
the development scenario only.

## Retrying from the deployed state

The [retained target run](sdk-scalar-retained-target-2026-12-19.json)
changed the Chrome sequence. Chrome waited for deployment finality and a
durable commit before taking the opaque checkpoint. The first lookup
failed after the cache write. The browser delivered the correlated
`provider_failed` reply to WASM, observed `execution_rejected` twice,
and cancelled the unprepared witness. The next attempt used the returned
checkpoint. Node exercised the matching native handoff. Neither worker
recorded a private commit for the refused attempt.

The scalar witness returns 14 to the circuit. The contract writes 14 to
`total` and has no application return value. The first Chrome trial
confused those results and rejected a valid completion. The corrected
contract adapter keeps the witness result in WASM and exposes completion
alone. Both normal calls entered block 9 and recovered at head 10. After
a lost acknowledgement, Node recovered at height 7 and Chrome at 8.
The [K7 comparison](sdk-k7-retained-target-2026-12-19.json) matched the
same eight build inputs as the ledger run. The independent build check
matched all 30 fields and 24 installed files. These results cover four
local development ledgers on macOS.

The proof workers and the WASM transaction driver check ABI 1 on each
advance, including completion. For typed callbacks they compare the public
signature against the authenticated control artifact before reading private
arguments. The stateful Node contract API exposes only request ID, attempt
ID, operation, capability and schema. Its replay checks all five against the
selected provider route, then matches the protected name, namespace, key,
argument names and protocol version before dispatch. The checks depend on
the startup policy, trusted manifest and authentic runtime.

The [Chrome K7 proof replay](../../sdk/web/tests/proof-replay.mjs)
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
recreates the reviewed K7 bundle and the browser client descriptor. From an
ordinary checkout, build the compiler and bundle assembler from the repository
root. Make sure Git has commit `6cde142bf6fabe69c5f7921464ce251b24404f0e`.
The helper reads the historical public C header from this commit. A shallow
checkout needs that commit fetched separately.

Build the `zkir` executable with Rust 1.100.0 from revision
`7a51b3385bbf4bce3604df87a7c70867c9ab43c0` of
[midnightntwrk/midnight-zkir](https://github.com/midnightntwrk/midnight-zkir).
In that checkout, run
`cargo +1.100.0 build --release --locked --package midnight-zkir --features binary --bin zkir`.
Set `ZKIR_321` to the absolute path to the resulting executable.

Set `PUBLIC_PARAMS` to a directory containing these five public files.
The helper checks each SHA-256 before calling the compiler or key generator.

| Path under `PUBLIC_PARAMS` | Public object |
| --- | --- |
| `bls_midnight_2p7` | [K7 SRS](https://srs.midnight.network/midnight-srs-2p7) |
| `bls_midnight_2p13` | [K13 SRS](https://srs.midnight.network/midnight-srs-2p13) |
| `dust/10/spend.bzkir` | [Dust spend circuit](https://srs.midnight.network/dust/10/spend.bzkir) |
| `dust/10/spend.prover` | [Dust spend prover key](https://srs.midnight.network/dust/10/spend.prover) |
| `dust/10/spend.verifier` | [Dust spend verifier key](https://srs.midnight.network/dust/10/spend.verifier) |

```sh
lake build noctium
CARGO_TARGET_DIR="$PWD/runtime/target" cargo +1.100.0 build --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --bin noctium-bundle
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/sdk-inputs.XXXXXX")
python3 -B sdk/typescript/test/prepare-qualification.py \
  --compiler .lake/build/bin/noctium --bundler runtime/target/debug/noctium-bundle \
  --zkir "$ZKIR_321" --parameters "$PUBLIC_PARAMS" "$work/prepared"
export NOCTIUM_REPLAY_FIXTURE="$work/prepared/fixture"
export NOCTIUM_REPLAY_PARAMETERS="$work/prepared/parameters"
```

The helper runs offline with the supplied tools and files. It verifies the
original bundle digest and payloads, including both regenerated keys. The
bundle retains the historical provenance file to reproduce the reviewed
manifest. The preparation summary describes the input identities and sets
`releaseApproved` to false.

## Operation identity

The [offline check](../../sdk/typescript/test/operation-profile.mjs) pins the
compiler registry and the K7 bundle manifest independently. It verifies all
twelve payloads against the pinned manifest. The compile step
includes host control plans to match the original fixture. Removing only the
four TypeScript binding rows must reproduce the complete K7 metadata as JSON.
The check verifies each ABI 1 binding file against its registry digest.
For ScalarWitness.claim the fresh circuit, Impact plan, witness binding and
witness control bytes must also match the bundle. The Lean source and Ledger
9 target must match their manifest entries.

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
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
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

## Tested inputs

The tested archive used the SDK at `636f5a82`.
The local build used macOS arm64, Node 24.14.1, npm 11.11.0, TypeScript
5.9.3, esbuild 0.28.2, Chrome 159.0.8154.107, Lean 4.35.0, Rust 1.100.0
and wasm-bindgen 0.2.130. The target was midnight-ledger-9-zkir-3.2.1,
binding and runtime ABI 1, witness protocol 2. Binary hashes identify one
build. Rebuilds on other machines need fresh evidence.

| Input | SHA-256 |
| --- | --- |
| SDK inventory (canonical JSON including final newline) | `64472b8eb1e7057c31c8f7712746ce6c48f6ee9f80c0057737160e8b0414b6ac` |
| Development operation profile v2 (compact JSON without final newline) | `b388c76c9f1a5a1f21c3d32a946f4e7134422837c6ff237723b6f545bdd032fa` |
| Ledger target | `02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093` |
| Lean source | `2be72fabcb65bfe915098a68649cd6fb945ddb10f43ff80d1a16fcd503b484e8` |
| Manifest | `700921cb3508d792be61db36f46021272a938f381c5e7d4654b8ab37b471ddfc` |
| K7 SRS | `e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d` |
| Generated module | `3cb85a333b7cf82d4fd27535d506b40fb52ef795772fcc2d9aa115983b57049d` |
| Shared application | `9ecc8ccc4fd6be66614f1467a92c675fbc604d9db98faba1196aa760eb3cbccd` |
| Shared recovery | `302a4d24d6db435c04f1cd021ae3841964ab57ea8b7095770fb4e8c11b5b7cbd` |
| Installed tarball | `668dd8cb0afa868b85d8e30e583b589f08fbbf54433d5a052d15171b07b8774a` |
| Node addon | `4b0525e5159fda0231b1f39daeada19808d157ad5881ba298ea24e7395f36938` |
| Native library | `701f7e300ecff0271fa6d64d8c2567fe70c0901d2d23b09c965b01a54500edbc` |
| WASM | `baceaaf6f726caaa737dddc5975debcf3f5b1171162a156aa8d7db584c3889d8` |

The installed transaction build produced the following shared files.
Both workers loaded these files from the same directory.

| Module | SHA-256 |
| --- | --- |
| `web/app.js` | `8ba19109a960040b88cf86b1eb6833e7a2ebbeb8e3df05a03fd059f8663c216d` |
| `web/recover.js` | `08e733cc5904b39fb634fb68a6416da2c8462c1a7c66ee4783a0d534f22ba163` |
| `web/TypedWitness.ScalarWitness.claim.js` | `c30f3a1c544a104ae88ff247dd15b7ba31f8d6e68c43159e713db431a82ed429` |
| `web/chunk-FTH6OTEV.js` | `1d4f6ff8f6582188272a55eea8eaa79cfc767ae2c1702a42bda6e1c5e64603c3` |

## Local results on 17 December 2026

The two clean installs ran the same proof client and dispatched cache,
cache, lookup, cache, lookup in order. Both returned a verified 4,126-byte
public projection. Missing native components and damaged WASM produced
`unavailable_capability`. The generation check rejected stale callers
after a Lean input rename. A second generated schema, ConstructorPreflight,
read initialAmount and spent through an in-memory provider. The installed
ScalarWitness check uses the same SDK helper against authenticated Rust
cell reads. Both derive the field list from the generated state codec.

The current [installed-package check](../../sdk/typescript/test/installed.sh)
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

The version 2 replay reused the tested archive and checked the Lean inventory
before starting four fresh chains. Each height below belongs to a different
development chain. The comparison
uses a typed total of 14 and the full finalized state digest
`f9b24f4480110e62fe9333e5c3be687073922bd24b0935fbd62c0eb1b699c600`.

| Submission | Node finalized height | Chrome finalized height | Private commits per call |
| --- | ---: | ---: | ---: |
| Normal | 8 | 8 | 1 |
| Lost acknowledgement | 8 | 8 | 1 |

The [public projection](sdk-scalar-localnet-2026-12-17.json) retains the
two comparisons above. Run the [ScalarWitness proof replay](proof-profiles.md#scalarwitnessclaim-development-profile)
to rebuild the four proof roles and check both records against the SDK
inventory, source, binding, plan, target and manifest. The final step rejects
changed outcomes, crossed artifact hashes and reordered proof roles. This
offline comparison neither starts a chain nor authenticates the original
receipts. The evidence covers development runs only.

### Receipt identity across restarts

A [second set of four live runs](sdk-scalar-recovery-2026-12-17.json)
used the same tarball, application, recovery code and generated module.
The [Node process](../../sdk/node/tests/localnet-replay.mjs) and
[browser worker](../../sdk/web/tests/transaction-replay.mjs) compared
attempt ID, transaction ID, contract address, finalized height, block hash
and contract state digest within each run. After normal submission each
host compared the acknowledged receipt with recovery in a fresh process
or worker. After a lost acknowledgement the first recovery supplied the
initial receipt. Both paths checked the repeated recovery against the
first one. The test retained no individual transaction IDs in the public
projection.

| Submission | Node finalized height | Chrome finalized height | Private commits per call |
| --- | ---: | ---: | ---: |
| Normal | 9 | 9 | 1 |
| Lost acknowledgement | 8 | 8 | 1 |

Each ledger returned total 14 and the same state digest as the first set.
The offline checker pins each set separately. Fresh ledgers need positive
finalized heights and matching effects. Heights vary with block production.

### Installed package and conflict recovery, 18 December 2026

Two builds from the package sources at c6ff7d05 produced the same private
archive, SHA-256 `34fcd02d237d91d6ea028db5900cf35e1df9ccadb48e17b1957560f54763a824`.
The [development record](sdk-scalar-qualification-2026-12-18.json)
pins the installed build, native provider and runtime, shared application,
recovery module, generated binding and emitted JavaScript graph.

Four fresh Ledger 9 localnets finalized at height 8. Both hosts returned
total 14 and committed once in each scenario. On separate copies of the
lost-acknowledgement journals, both hosts rejected the conflicting private
revision twice. The [public scenario array](sdk-scalar-localnet-2026-12-17.json)
matched the earlier bytes exactly, so the record references the same
digest. The development review predates these runs and covers the
operation policy only.

The offline profile checker verifies this record against the pinned
projection, current application and recovery sources, and replayed proof
profile. Rebuilding the archive and checking live receipts require the
installed and localnet tests above. No release approval follows from
matching these digests.

### Recovery after a later finalized block, 18 December 2026

The [inclusion replay](sdk-scalar-inclusion-2026-12-18.json) used archive
`339b464209b444f38693b29ee400c61b43d714f04ebf506a3e7df5dfaf016703`.
On Node the call entered block 8. The finalized head advanced from 8 to 9
before recovery. Chrome observed inclusion at 9 and a head change from
9 to 10. The application receipt kept the inclusion height, hash and state
digest across both restarts. Both dropped-acknowledgement calls entered
block 8. Each of the four calls committed once.

Each `finalizedHeads` array records the inclusion height, head on
acknowledgement and head on recovery, in order. A dropped acknowledgement
has a null middle entry. The offline check reconstructs both public rows
from the pinned operation, verified effects and recorded inclusion heights,
then checks the projection digest. The host checks require the observation
and commit to agree on both blocks within one recovery. Rust authenticates
the chain. A height comparison alone does not establish ancestry.

The [durable acknowledgement replay](sdk-scalar-durable-2026-12-18.json)
used archive `bc3bc65b167972c5fed7922a446d9e95713fa1e121a813e998b2a79e0f3865d2`.
Both hosts observed inclusion at 8 and a later head at 9 in normal mode.
The dropped submissions finalized at 8. This run tested durable status
checks and cancellation handling in the package. The fault injection
covered the submission acknowledgement only.

The manual [proof smoke workflow](../../.github/workflows/zkir321-proof-smoke.yml)
replays the Lean statements, checks the retained host evidence and runs
the projection rejection tests. The full local qualification also needs
the pinned K7 bundle, funding parameters, Docker and Chrome.

### Lost journal and submission acknowledgements, 18 December 2026

The [retry record](sdk-scalar-retry-2026-12-18.json) covers private archive
`81a0b79f71bbb94b5a99605014682d586b4b02d480b3601ad6326fa1646954f5`.
The Node worker discarded the native response after the filesystem write.
The browser worker raised an error after IndexedDB completed its write.
Both saw the same record again under a fresh request ID. The retry retained
revision 1, the submitted record reached 2 before broadcast, and the lost
broadcast acknowledgement left a durable uncertain record at 3. Each
host broadcast once. No private commit preceded recovery.

Normal recovery observed head 8 then 9 on Node and 9 then 10 in Chrome.
Both dropped calls entered block 8. All four calls committed once.
The record adds hashes for both test workers, the browser journal and
adapter, the WASM loader, the fixture module, client descriptor and proof
parameters. The native runtime loads separately from the private archive.

This run used macOS arm64, Node 24.14.1, npm 11.11.0, TypeScript 5.9.3,
esbuild 0.28.2, Chrome 159.0.8154.110, Lean 4.35.0, Rust 1.100.0 and
wasm-bindgen 0.2.130. The target, ABI and witness protocol matched the
earlier runs. The checks cover development wallets and disposable ledgers.

The [cancellation build](sdk-scalar-cancel-2026-12-18.json) qualified archive
`111268d3fde9be662929869b0f0326f6595b7746dc8ca6deb5ab914a5041495e`.
The driver requires revision 1 for the first cancelled record. Driver tests
exercise cancellation. The four live runs exercised normal and lost
acknowledgements. Normal recovery advanced from 8 to 9 on Node and 9 to 10
in Chrome. Both dropped calls entered block 8. Each call committed once.

The [journal revision build](sdk-scalar-digest-2026-12-18.json) qualified archive
`9bcf704c644c2894d27a7843f3a1f13fe19697432a65b82d6c3af01e99861c01`.
The driver now checks the revision against the last persisted record digest.
Identical bytes retain their revision. Changed bytes require the next revision.
The 54 Lean and Rust schedules include a stale Submitted acknowledgement.
On four fresh ledgers, normal recovery advanced from 7 to 8 on Node and
8 to 9 in Chrome. The dropped calls entered blocks 7 and 8 respectively.
Each host rejected stale private state twice and committed the original
attempt once. This run used the same development tool versions as the retry run.

### Lost private commit response, 18 December 2026

The [private commit replay](sdk-scalar-commit-2026-12-18.json) used the
same `9bcf704c644c2894d27a7843f3a1f13fe19697432a65b82d6c3af01e99861c01`
archive with new test workers. Normal recovery on each host advanced from
block 8 to 9. The dropped calls entered block 7 on Node and 8 in Chrome.

In the dropped scenario each host lost the initial persist acknowledgement
and the submission response. A fresh process or worker recovered the
transaction. After the real private write, the worker discarded the store's
response. The client reported uncertainty. The durable attempt still read
Accepted and the private store already held the receipt. After reloading,
a new client in the same recovery process or worker obtained the original
receipt. The attempt reached Committed. Repeated recovery preserved the
receipt and private namespace. Each host applied one private update.

The [Lean proof](typed-witnesses.md#a-private-write-with-a-lost-reply)
specifies the atomic store and reload assumptions. The chain checks compare
the original inclusion across clients. This record covers development
workers and synthetic private state.

### Terminal journal replay, 18 December 2026

The [terminal replay](sdk-scalar-terminal-2026-12-18.json) used the same
`9bcf704c644c2894d27a7843f3a1f13fe19697432a65b82d6c3af01e99861c01`
archive on four fresh Ledger 9 networks. Normal recovery advanced from
7 to 8 on Node and 8 to 9 in Chrome. Both dropped calls entered block 8.
Each host rejected two stale retries and applied one private update.

Two build hashes changed from the private commit replay. The Node worker
now checks one journal revision step from Accepted to Committed after
the lost private reply. Another recovery must preserve every field of
every terminal attempt. The browser adapter now builds from the install
directory so esbuild omits random directory names from module comments.
Two separate installations reproduced the new adapter hash. The browser
worker and all other recorded build inputs matched the previous run.

### Wallet correlation and cancellation, 18 December 2026

The [approval replay](sdk-scalar-approval-2026-12-18.json) used private archive
`ebcf0635a38d20bfc2ceda70bdca3cbd58b5d66c486169c40aded234ec7f5225`.
On each normal ledger, a separate deployment handle rejected three
funding requests before a wallet callback. Each request disagreed with
the handle on one field, the attempt, event or address. A valid preparation
then funded and signed. Aborting at Prepared left one durable Cancelled
record at revision 1. No checkpoint, submission or private write followed.

Both normal claims retained the inclusion at height 8 when the head advanced
to 9. The calls with lost acknowledgements entered block 7 on Node and
block 8 in Chrome. Each host committed once. The signing refusal and retry
used a correctly identified call. The adapter tests cover mismatched signing
identities and cancellation during a pending decision.

### Independent receipt audit, 18 December 2026

The [public record](sdk-scalar-audit-2026-12-18.json) has SHA-256
`a7952cb72f4daeed117576c5859886a3c09381e23cb1c16f4c961f969c862e53`.
Two builds produced the same archive with digest
`7671052d5a9376a0255b7137b74858b7cc951aba148514427adae4777f5cd951`.
The controller compared 24 installed files and four browser copies with
the archive. The versions describe the replay environment, including
Chrome 159.0.8154.110. The SDK declares version 1, ABI 1 and witness
protocol 2. The fixture uses host context 1.

| Host and submission | Start | Deployment | Call inclusion | Head on recovery |
| --- | ---: | ---: | ---: | ---: |
| Node, normal | 1 | 5 | 8 | 9 |
| Chrome, normal | 1 | 7 | 10 | 11 |
| Node, dropped acknowledgement | 1 | 5 | 8 | 8 |
| Chrome, dropped acknowledgement | 2 | 6 | 9 | 9 |

Each call committed once. Each dropped run rejected two stale private
retries and recovered lost responses from the initial journal write,
submission and private commit. Both normal runs refused crossed wallet
prompts, cancelled a prepared attempt and retried after refused signing.

Before each worker started, the [controller](../../scripts/proofs/check-sdk-scalar-finality.py)
read the finalized tip of its disposable node. Before teardown, the
controller checked the same starting block, canonical inclusion and head
hashes and exact extrinsic position. A [separate Rust process](../../runtime/examples/sdk_scalar_receipt_audit.rs)
decoded the transactions and checked successful events, the installed
verifier and canonical 1,482-byte states with totals 0 and 14. Each call
proof passed with the K7 parameters and the ledger's standard verifier
parameters. Each of the 22 single-field changes failed the K7 check.
The four pairs have eight distinct transaction IDs and extrinsic hashes.

The auditor shares Rust receipt code with the runtime. The node supplies
finality, storage and events. These checks do not establish consensus, the
absence of intervening operations or private journal contents. Offline
review checks the whole record digest and its links to the
[development edition](sdk-scalar-edition-v1.json), archive and profile.
It cannot establish which worker saw a given historical tip.

Run `python3 -B sdk/typescript/test/check-k7-hosts.py REPORT_DIRECTORY`
against the [fresh SDK report](proof-profiles.md#scalarwitness-development-edition).
The check compares the circuit, parameters and two public states with six
historical hosts. The shared Chrome run supplies the circuit digest missing
from the older Chrome receipt. Swift and Android used different bundle
manifests. Their historical results give no current physical-device or
release assurance.

The full K7 audit also compares the SDK report names with the registered
build scenarios. Two runs share the recovery-dispatch build, so the
checker requires the separate recovery-repeat report. The aggregate
requires each native companion and its original recovery mode. See the
[omission tests](big-bang-11-mutations.md#k7-receipt-inventory-and-named-readback-summary).

For a current named-result replay, run
`python3 -B scripts/proofs/check-named-sdk-readbacks.py "$work/scalar-profile"`.
The checker requires all six runtime reports, compares each with the
reviewed binding and ABI expectations, then prints the measured SHA-256
and row count for each file. The existing ABI reports keep their original
hashes. Matching bytes alone do not establish when a runtime ran.

The [20 December measured summary](sdk-named-readbacks-2026-12-20/summary.json)
covers 589,824 inputs. Constructor, inspection and scalar each accounted
for 65,536 inputs. PairWitness, PairCallArguments and PairCaller each
accounted for 131,072. The new reports retain the named-result binding.
The inspection report references the constructor bytes from the same run.
The original ABI evidence stays under its earlier binding.

To check the retained reports without a ledger, run

```sh
reports=docs/development/sdk-named-readbacks-2026-12-20
python3 -B scripts/proofs/check-named-sdk-readbacks.py "$reports" | cmp - "$reports/summary.json"
```

## Delayed acceptance

The [delayed replay](sdk-scalar-delayed-2026-12-18.json) used four new
nodes and the same 24-file archive as the receipt audit. Normal Node and
Chrome calls finalized at heights 8 and 9. Their recovery reads reached
9 and 10. With the acknowledgement dropped, the calls finalized at 8
and 9 respectively. Each host rejected a delayed Accepted revision 2
against Uncertain revision 3 before attempting a journal write. Both
phases allow recovery, so the revision check matters here.

Each worker also tried twice to commit against a stale private revision
in a copy of the journal. The original recovered with one private commit
per call. The public record pins the 65 supplementary proofs used during
this run separately from the 46 boundary proofs. The Rust auditor checked
eight public receipts. Private commit counts come from worker observations.

## Pending transaction progress

The [progress replay](sdk-scalar-progress-2026-12-18.json) used a fresh
24-file package with SHA-256
`b5d821ab40a19997e4337195e25aab432959ace33625c75dab3e3687043a5a61`.
Only the transaction implementation and README changed from the delayed
replay package. A separate local build reproduced the same archive.

On normal runs Node and Chrome held the Prepared callback open and
aborted from a timer. Both checked durable cancellation before releasing
the callback. The successful calls finalized at heights 8 and 9. Recovery
observed heads 9 and 10. With the acknowledgement dropped, both calls
finalized at height 8. In all four recoveries an additional retry held
the Committed callback open. Aborting returned `uncertain` with the same
attempt ID. A further retry returned the original receipt. Each call
committed private state once.

The workers compared inclusion fields across retries and checked the
order of the observed heads. The independent ledger audit covers eight
deployment and call receipts. The public report pins the workers and
82 supplementary statements. This run predates capture of the browser
bootstrap page and Python controller digests.

The [bootstrap replay](sdk-scalar-bootstrap-2026-12-18.json) used the same
24-file archive on four fresh ledgers. The report adds digests for the
browser bootstrap page and Python controller and pins 89 supplementary
statements. Both normal calls finalized at height 9 and recovered at head
10. With the acknowledgement dropped, Node recovered at height 8 and
Chrome at height 9. Each call committed private state once.

## Revoked reads

The [read-guard replay](sdk-scalar-read-guard-2026-12-18.json) used four fresh
development ledgers. The 24-file package changed the README and compiled
binding from the bootstrap run. Before importing the SDK, the runner compared
the installed binding with a fresh build of the reviewed source. The replay
also checked both host workers and pinned 110 supplementary statements.
Five transport traces cover read revocation and the successful case.

Both normal calls entered block 8. Each receipt recorded finalized head 9.
After a dropped acknowledgement, the Node call entered block 8 and the
Chrome call entered block 9. Each call committed private state once.
The Rust auditor checked the eight public receipts. The commit count comes
from the host journals.

The offline [host checker](../../sdk/typescript/test/check-k7-hosts.py)
compares 22 TypeScript reports, including the
[process restart replay](sdk-scalar-process-2026-12-20.json), and three native
reports for the same K7 operation. The checker verifies 98 distinct
deployment addresses, 212 transaction IDs and 212 extrinsic hashes.
Each call uses its deployment address. These checks compare retained public
evidence. They do not reconstruct private journals or independently establish
consensus.

## Browser journal rejection

The [journal rejection replay](sdk-scalar-journal-rejection-2026-12-18.json)
used four fresh development ledgers and a 24-file SDK archive. The browser
provider threw after IndexedDB saved the private write. Recovery used the
cached receipt. Each host recorded one private commit per call. The Rust
auditor checked all eight public receipts.

Both normal calls entered block 8 and retained their inclusion when the
finalized head advanced to 9. After a dropped acknowledgement, the Node
call entered block 7 and the Chrome call entered block 8. The report pins
the installed package, browser adapter and both test workers separately
from the earlier read-guard run.

## Lost terminal acknowledgement

The [terminal replay](sdk-scalar-terminal-loss-2026-12-18.json) used the
same SDK archive and new Node and browser workers on four fresh ledgers.
Before submission each worker approved funding, refused signing and
checked for an unchanged private store and no broadcast.

In the dropped-response runs, each worker lost the acknowledgement after
the journal saved the Committed row. Node retried persistence on the same
client. Chrome reloaded the same bytes, revision and digest from IndexedDB,
then reobserved inclusion before retrying persistence. Both retained the
original private revision and receipt identity without another private
write or broadcast. Node recovered inclusion at height 7 and Chrome at 8.
Both normal runs observed inclusion at 8 and a later finalized head at 9.
The journal checks run inside the workers. The public report records
their digests and the eight audited public receipts.

## Crossed terminal acknowledgements

The [crossed reply replay](sdk-scalar-terminal-crossed-2026-12-18.json)
kept the previous SDK archive and Node worker. On four fresh ledgers, both
normal calls entered block 8 and reached finalized head 9. After dropped
acknowledgements, Node recovered the call at block 7 and Chrome at block 8.

After IndexedDB saved the terminal record, the
[browser worker](../../sdk/web/tests/transaction-replay.mjs) retried twice.
First the worker returned a stale revision, then a wrong record digest.
WASM rejected each reply on the current request. The observed receipt
stayed visible and the private revision stayed at r1. Neither reply
acknowledged durability or allowed detachment. Chrome reloaded the same
record and completed recovery without a second write or broadcast.

The public report pins the browser worker and records eight receipts
checked by the Rust auditor. The crossed replies ran only in Chrome.
The worker checked private state locally. This development replay grants
no release approval.

## Node terminal retry

The [Node retry replay](sdk-scalar-terminal-node-crossed-2026-12-18.json)
used the same installed package and Chrome worker as the preceding run.
All four calls entered block 8. Both normal calls reached finalized head 9.
The Rust auditor checked eight receipts on four disposable ledgers.

After losing the terminal write reply, the [Node worker](../../sdk/node/tests/localnet-replay.mjs)
supplied the real addon with an isolated journal copy containing the
terminal bytes at the previous revision. The client refused the stale
acknowledgement and kept the receipt and both journals unchanged.

The worker then used the original journal and paired the new opaque
reply with the preceding request ID. The addon refused the mismatch
without consuming the pending request. The same reply completed with
the correct ID. The private revision stayed at r2. No second private
commit or broadcast followed. The digest substitution still runs in
Chrome and the Rust tests. Node computes its digest inside the addon.
The public record pins the workers. Private journal contents stay local.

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
provider calls, altered circuit rejection, contract address and K7 parameter
digest. The harness checks these fields before starting Chrome.

## Replay with the updated runtime source

The [four-run record](sdk-scalar-unique-config-2026-12-18.json) uses the
[unique configuration edition](sdk-scalar-edition-unique-config.json).
The private archive built from revision `8b0b4cf4` has SHA-256
`f5f9e5c3cdc42764b55906515986fc1ba8960d102d0b8bc0a339ed765decc14a`.
Of the 24 installed files, only the WASM binary differs from the previous
Node retry archive. The native runtime, browser provider and receipt
auditor were built separately and have their own digests.

Node 24.14.1 and Chrome 159.0.8154.110 used the same application,
generated binding and recovery source on macOS arm64. Each host used
two disposable ledgers. Both normal calls retained their inclusion at
block 8 after the finalized head advanced to 9. Both lost-reply calls
recovered at block 8. Each call committed private state once. The
independent auditor checked all eight receipts before teardown.

The edition pins the runtime source used for this replay. The K7 witness
driver has a separate input decoder. The [bounded scalar replay](bounded-scalars-policy.md#from-raw-configuration-bytes-to-a-source-call)
checks duplicate private configuration names through the native parser.
The existing operation policy review covers development only.

## Recovery reads and cell replies

The [four fresh ledger runs](sdk-scalar-cell-reply-2026-12-18.json) used the
[cell reply edition](sdk-scalar-edition-cell-reply.json) with archive SHA-256
`dc5cb56db6d689ac828fc8439c10b58a008442abfa3b507353e4767413baf56b`.
Only `typescript/dist/binding.js` changed among the 24 installed files.
Node and Chrome retained normal inclusion at height 8 as the head advanced
to 9. Both recovered a dropped acknowledgement at height 8.

The recovery tests cover errors thrown during property checks and reads.
The SDK reports `provider_failed` without forwarding provider text.
A missing field yields `invalid_reply`. Cancellation and a newer recovery
take precedence and stop further access to the reply.

The [offline Rust, Node and Chrome comparison](sdk-k7-cell-reply-2026-12-18.json)
shares eight build inputs with this replay. Each proof has its own intent.
The profile checker rejects a comparison from the previous archive.

## Wallet cancellation and concurrent submission

The [four-ledger replay](sdk-scalar-wallet-cancel-2026-12-18.json) at
`3dacfe79` used archive SHA-256
`b8f891af8cf8a01353afc593f405b3bd9c500be2541de1eee840c471755fc162`.
Node and Chrome observed inclusion at height 8 and retained the receipt
as the head advanced to 9. With a dropped submission acknowledgement,
Node recovered at height 7 and Chrome at height 8. Each call committed
its private writes once. The [offline comparison](sdk-k7-wallet-cancel-2026-12-18.json)
binds the same eight build inputs to separate Rust, Node and Chrome proofs.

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

The [four development ledger runs](sdk-scalar-recovery-dispatch-2026-12-18.json)
used revision `ddf11a87` and archive SHA-256
`0b40c0af84a5a74e66e52fdcf410e0eccb33833c44738876b4c36d41d1acd097`.
Both Node and Chrome retained inclusion at height 8 after finality reached
height 9. Both recovered the original transaction at height 8 after a
dropped acknowledgement. The [offline K7 comparison](sdk-k7-recovery-dispatch-2026-12-18.json)
shares eight reviewed build inputs with these runs.

The [offline checker](../../sdk/typescript/test/check-scalar-profile.py)
checks the results of all four retained K7 comparisons independently of
their file hashes. Each record needs three distinct proof intents, five
callbacks per SDK host, 20 matching transcript fields and 22 public
statement fields. The checker also requires cancellation, stale reply and
crossed statement controls, plus the recorded counts for duplicate keys,
crossed headers and altered intent envelopes. The
[negative tests](../../tests/test_sdk_journal_rejection.py) change each
result and recompute the candidate hash before checking rejection.

## Repeat recovery audit

The [second recovery run](sdk-scalar-recovery-repeat-2026-12-18.json)
used the [recovery dispatch build](sdk-scalar-recovery-dispatch-2026-12-18.json)
on macOS. All 31 build inputs matched, including the archive and 24 installed
files. The two runs have separate report digests and share one offline K7
comparison. The repeat used a previously verified proof profile.

Node and Chrome each deployed and called the contract twice on separate
development ledgers. All four calls entered block 8. Normal recovery waited
for block 9. After a dropped acknowledgement both hosts recovered at block 8.
Each call committed private state once. The live auditor checked eight new
receipts before teardown. The publication checker subsequently reproduced
both public rows from the audited heights and checked all nine recovery
controls. This run gives no Linux timing or release approval.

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
   before releasing one state handle. Plain `Client.recover` supplies no
   target binding. Use the checked recovery path to continue a contract.

The initial restart replay starts a new witness with the recovered state and cancels at the
first pending private read. The journal must stay unchanged. This check
ends before the next private reply, proof preparation or submission.

The [19 December restart report](sdk-scalar-target-reuse-2026-12-19.json)
covers four fresh local Ledger 9 networks. Both normal calls entered
block 8 and recovered at head 9. After a lost submission acknowledgement,
Node recovered at 7 and Chrome at 8. Each host retained one private commit
per call. The [K7 comparison](sdk-k7-target-reuse-2026-12-19.json) matches
all eight shared build inputs. The earlier transaction host record retains
its original archive and worker digests.

## Finalizing a second call after recovery

The [second call report](sdk-scalar-followup-2026-12-19.json) uses the
same SDK archive as the earlier restart run. The application, workers and
receipt auditor changed. The [K7 comparison](sdk-k7-followup-2026-12-19.json)
matches the new report on all eight shared inputs. A separate rebuild
matched 32 build inputs and 26 installed files.

The application uses the state returned by cancellation on a new attempt.
The generated client submits one Call without deploying again. The second
witness stages 1 and reads the stage three times. Two lookup replies
produce 18. The original private value stays 14 until the new commit.
Node saves the new checkpoint in a separate directory. Chrome waits for
the IndexedDB write and verifies the stored identity and recovery context
before broadcast. Each worker preserves the original checkpoint.

| First submission | Host | First inclusion | Recovered head | Second inclusion | Private revision after each Call |
| --- | --- | ---: | ---: | ---: | --- |
| Normal | Node | 8 | 9 | 12 | r2, r3 |
| Normal | Chrome | 8 | 9 | 12 | r1, r2 |
| Lost acknowledgement | Node | 7 | 7 | 10 | r2, r3 |
| Lost acknowledgement | Chrome | 8 | 8 | 11 | r1, r2 |

Each row used a fresh local Ledger 9 network on macOS. The acknowledgement
loss applies to the first Call only. Both Calls share their deployment
address and each commits private state once. Node uses one namespace for
deployment and calls. Chrome keeps the deployment in a separate namespace.

The Python verifier rechecks the canonical parent of the second inclusion
and all three receipts before teardown. The Rust auditor checks both
proofs and the predecessor and successor state bytes. The second parent
contains total 14. The finalized second state contains total 18. The logs
retain twelve public receipts across the four networks. The report
does not establish recovery from another crash during the second Call.

## Recovering a committed second call

The [call-only host replay](sdk-scalar-call-host-2026-12-20.json) and
[K7 comparison](sdk-k7-call-host-2026-12-20.json) share eight measured
inputs. The [new edition](sdk-scalar-edition-call-host.json) changes the
transaction host source. An independent build matched 32 inputs and 26
installed files. The installed consumer passed in Node and Chrome.

The application calls `openCallHost` with the expected attempt ID and a
worker for the existing deployment. A deployment request fails before
worker I/O. The host checks the attempt before submitting and retires
when submission starts, including a rejected or conflicted outcome.

Node closed the original target and client, restored the deployment and
opened two fresh clients from the second checkpoint in the same recovery
process. Chrome closed the original journal and launched a fresh worker
with its own IndexedDB connection. Both checked the same inclusion,
read total 18 and preserved the earlier journal entries. Neither submitted
again. The four local Ledger 9 networks produced twelve audited receipts.
On both hosts the first Call entered block 8. Normal recovery observed
head 9 before the second inclusion at 12. When the first acknowledgement
was lost, recovery observed head 8 and the second Call entered block 11.

This run reopened a committed second Call. The evidence does not cover
an interruption before the second private commit.

## Interrupting the second call before private commit

The [interrupted replay](sdk-scalar-interrupted-2026-12-20.json) uses the
same 26-file archive as the call-only host replay. Both workers and the
shared application changed. The [K7 comparison](sdk-k7-interrupted-2026-12-20.json)
agrees on all eight shared inputs. A separate rebuild reproduced all 32
build inputs. Four fresh local Ledger 9 networks on macOS produced twelve
audited receipts.

| Schedule | Host | First inclusion | Recovered head | Second inclusion | Second private revision |
| --- | --- | ---: | ---: | ---: | --- |
| Normal | Node | 8 | 9 | 12 | r3 |
| Normal | Chrome | 8 | 9 | 12 | r2 |
| Lost acknowledgement and interruption | Node | 7 | 7 | 10 | r3 |
| Lost acknowledgement and interruption | Chrome | 7 | 7 | 10 | r2 |

The normal schedule reopened a committed second Call. In the other
schedule the first Call lost its submission acknowledgement. After
recovering the first Call, the application submitted the second Call
and aborted during its Accepted callback. The second receipt already
identified the inclusion. Private state still held 14. Both hosts
checked the durable entry and the absence of a private exchange.

Node closed the interrupted client, restored the target and opened fresh
handles inside the first recovery process. Chrome closed the writer's
journal and started a worker with a new IndexedDB connection. Each host
observed the original transaction, issued one private compare-and-exchange
request and read total 18. A further reload issued no exchange request.
The logical journal entries and revisions stayed unchanged. An idempotent
persist still permits rewriting the same bytes.

The workers verify the interruption and request counts during the run.
The live reviewer requires the interruption flag on the dropped schedule
and requires false on the normal schedule. The public reports retain
receipts and worker hashes. They omit the flag, request counts, private
values and revisions, journal comparisons and restart details. Those
observations rely on the worker assertions during replay.


## Second call across Node processes

The [restart replay](sdk-scalar-process-2026-12-20.json) used four new
local Ledger 9 networks. Only the Node worker changed among 32 build inputs.
The [K7 comparison](sdk-k7-process-2026-12-20.json) matched all eight shared
inputs. The Rust auditor checked twelve public receipts.

The first recovery process restored the original deployment, recovered the
first call and submitted the second. Before exit the worker saved a private
handoff with the public receipt, restore lifetime, process ID and journal
digest. The parent waited for a successful close before starting the next
process. The second process checked the writer ID and journal digest,
opened the same store and restored the deployment and saved call.

| Schedule | Host | First inclusion | Recovered head | Second inclusion |
| --- | --- | ---: | ---: | ---: |
| Normal | Node | 8 | 9 | 12 |
| Normal | Chrome | 8 | 9 | 12 |
| Lost acknowledgement and interruption | Node | 7 | 7 | 10 |
| Lost acknowledgement and interruption | Chrome | 7 | 7 | 10 |

In the normal schedule both reloads used the committed receipt. In the
interrupted schedule the writer stopped after durable acceptance. The
new process observed the same inclusion and issued one private exchange,
advancing revision r2 to r3 and total 14 to 18. Reloading issued none.
Chrome used a fresh worker and IndexedDB connection as in the preceding
run. Process and storage assertions run locally. The reports retain the
worker hashes and public receipts. This test covers an orderly process
exit after an interrupted call. Abrupt crashes and power loss remain open.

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
above. The default keeps the orderly restart. The option changes the
dropped-acknowledgement Node schedule only.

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

The [retained run](sdk-scalar-crash-2026-12-20.json) used four separate
development ledgers. A Rust observer checked twelve receipts. The
[K7 comparison](sdk-k7-crash-2026-12-20.json) used the same native runtime
and SDK archive. The build comparison matched all 32 inputs, including
26 installed files. The earlier orderly restart retains its own worker
and binary digests.

| Schedule | Host | First inclusion | Recovered head | Second inclusion |
| --- | --- | ---: | ---: | ---: |
| Normal | Node | 8 | 9 | 12 |
| Normal | Chrome | 7 | 8 | 11 |
| Dropped reply and process termination | Node | 7 | 7 | 10 |
| Dropped reply and worker restart | Chrome | 7 | 7 | 10 |

The [fresh Rust and C++ recovery audit](native-k7-crash-2026-12-20.json)
used two further ledgers. Both native clients recovered the original
transaction after a lost submission acknowledgement. The Rust observer
executable matched the SDK replay byte for byte. The C++ host loaded a
separately built runtime. Its digest differs from the Node runtime.

Verify the six deployments and sixteen receipts together from the
repository root.

```sh
python3 -B scripts/proofs/check-native-k7-audit.py \
  docs/development/native-k7-crash-2026-12-20.json --base-only \
  --sha256 9c2602df0f11f6bd0ae7203a9d774260a6cbf656aa0bbcfd5a01af8afc1c5b1e \
  --sdk docs/development/sdk-scalar-crash-2026-12-20.json \
  --sdk-sha256 a60de6ec0f707d1c0e88e4e9a9fd2b52eec3a271a3ff3cb4232116377b8455c0
```

### Scalar recovery with the map-capable archive

The [four-ledger replay](sdk-scalar-map-crash-2026-12-20.json) exercised
ScalarWitness at K7 on the same archive as the [K8 map counter](sdk-map-counter-finality.json).
Each run used separate development ledgers. The Node writer terminated
after durable acceptance on the dropped-reply schedule. The browser
restarted its worker. Both recovered without resubmitting.

| Schedule | Host | First inclusion | Recovered head | Second inclusion |
| --- | --- | ---: | ---: | ---: |
| Normal | Node | 8 | 9 | 12 |
| Normal | Chrome | 9 | 10 | 13 |
| Lost acknowledgement | Node | 7 | 7 | 10 |
| Lost acknowledgement | Chrome | 7 | 7 | 10 |

The [K7 comparison](sdk-k7-map-crash-2026-12-20.json) matched the eight
shared inputs. The prepared package matched all 32 build inputs and
26 installed files. To compare a fresh build with the map edition, run
`bash sdk/typescript/test/compare-replay-build.sh --record map-crash`.
The default now selects the named-result report. A build comparison
does not start a ledger or grant release approval.

The [native companion](native-k7-map-crash-2026-12-20.json) used two
more fresh ledgers for Rust and C++. Both recovered after a lost reply.
The receipt auditor matched the SDK run byte for byte. The C++ and Node
runtime digests differ. The joint check covered six deployments and
sixteen receipts and rejected twenty altered inputs. This evidence
covers K7 ScalarWitness, separate from the K8 map operation.

```sh
python3 -B scripts/proofs/check-native-k7-audit.py \
  docs/development/native-k7-map-crash-2026-12-20.json --base-only \
  --sha256 dad023ed1c619ac93e8fa14a2b2d41bbbe3d3e241542db4170b90b515d2b873e \
  --sdk docs/development/sdk-scalar-map-crash-2026-12-20.json \
  --sdk-sha256 ed58286e9e6ff19224e15d593cba4927516ce0b3f6ce7db500cb84f179080656
```

### Scalar recovery with the processor replay build

The [ScalarWitness ledger report](sdk-scalar-processor-crash-2026-12-20.json)
records four new development ledgers. Node terminated after durable
acceptance on the lost acknowledgement schedule. Chrome restarted its
worker. Both recovered the original call, then finalized a second call.

| Schedule | Host | First inclusion | Recovered head | Second inclusion |
| --- | --- | ---: | ---: | ---: |
| Normal | Node | 8 | 9 | 12 |
| Normal | Chrome | 8 | 9 | 12 |
| Lost acknowledgement | Node | 7 | 7 | 10 |
| Lost acknowledgement | Chrome | 7 | 7 | 10 |

The archive SHA-256 is
`c72f6c5f763c599cdad79c5c8ddc45b2db626000c7ef56deecf5de04ef9ce39c`.
This run uses the same scalar development edition as the map run.
Only `web/noctium_witness_bg.wasm` changed among the 26 installed files.
The native runtime, browser provider and receipt auditor also changed.
The selector for this historical build is `processor-crash`. The current
checkout defaults to `named-crash` and requires a different archive.

The [offline K7 comparison](sdk-k7-processor-crash-2026-12-20.json)
matched all eight shared build inputs. The [native run](native-k7-processor-crash-2026-12-20.json)
used the same auditor on two additional Rust and C++ ledgers. The
combined audit checked six deployments and 16 receipts. The receipt
report covers ScalarWitness. The [processor matrices](sdk-operation-coverage.md#scalar-processor-comparison)
have separate checks and digests.

```sh
python3 -B scripts/proofs/check-native-k7-audit.py \
  docs/development/native-k7-processor-crash-2026-12-20.json --base-only \
  --sha256 41ed00882d580fd1d4b0af68ec46def5eb51a2d76901498f5fb161a6e61fb9a2 \
  --sdk docs/development/sdk-scalar-processor-crash-2026-12-20.json \
  --sdk-sha256 a77c06f13b9dd1a3489af0614f89889cc3bebeb45d2e564f0436fa22a2d758c3
```

### Scalar recovery with the named-result SDK

The [four-ledger run](sdk-scalar-named-crash-2026-12-20.json) used the
[named-result edition](sdk-scalar-edition-named-result.json) and archive
`3574cc3dec0772e452a492d4a29fe028deedc9123f0defd931359b6f6409a2aa`.
The operation here is still ScalarWitness.claim. The [named call
replay](#named-results-on-node-and-chrome) exercises PairCallArguments.

| Scenario | Host | Deployment | First call | Second call |
| --- | --- | ---: | ---: | ---: |
| Normal | Node | 5 | 8 | 12 |
| Normal | Chrome | 5 | 8 | 12 |
| Lost acknowledgement | Node | 5 | 8 | 11 |
| Lost acknowledgement | Chrome | 4 | 7 | 10 |

Both normal runs observed head 9 after inclusion at 8. In the dropped
run, Node terminated after acceptance. The restarted client recovered
the transaction and both hosts committed once per call. The preflight
refused 23 changed inputs and three invalid readback sets. The
[measured readbacks](sdk-named-readbacks-2026-12-20/summary.json)
cover the six operation fixtures. The separate [K7 comparison](sdk-k7-named-crash-2026-12-20.json)
matched all eight shared inputs. [Rust and C++](native-k7-named-crash-2026-12-20.json)
each deployed at 5, called at 8 and recovered from a lost submission
acknowledgement. Their receipt auditor matched the SDK auditor.
The combined run contributes six deployments and 16 receipts.

```sh
python3 -B scripts/proofs/check-native-k7-audit.py \
  docs/development/native-k7-named-crash-2026-12-20.json --base-only \
  --sha256 92b0cfbebb77553942a2b5be63fc8d2be5604992972a0974e1b7290d1cc35e26 \
  --sdk docs/development/sdk-scalar-named-crash-2026-12-20.json \
  --sdk-sha256 2f82ee5adafe75a23ecba1b60d1a6134f957d7c7d42c2f5e2dae9a75da7eac19
```

The browser interruption runs below still use the processor build.
Their offline inventory counts include the new receipts. Replaying
those historical live commands requires the matching checkout.

### Terminating a funded Chrome writer

The [public report](sdk-browser-worker-interruption.json) covers one
ScalarWitness deployment at block 5, a call at 8 and a second call at 11.
The run used the [processor replay build](#scalar-recovery-with-the-processor-replay-build)
and a separate page and worker entry point. The package, generated
client and original recovery worker stayed unchanged.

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

Run the offline check from the repository root. For another funded run,
use the environment from [Run the check](#run-the-check) and a directory
prepared with `prepare-localnet.sh` matching the retained build.
The live command starts one fresh disposable ledger.

```sh
python3 -B sdk/typescript/test/replay_browser_interruption.py --check
python3 -B sdk/typescript/test/replay_browser_interruption.py --live "$work"
```

The offline check verifies the report, both driver hashes, receipt
structure and distinct identities across 123 deployments and 279 receipts.
Only the live run observes worker termination and checks inclusion on
the node. Chrome and the page stay alive. Browser process death,
device power loss and a crash before the retry marker commits are
outside this schedule.

### Recovering after Chrome main process termination

The [retained process report](sdk-browser-process-interruption.json)
covers a deployment at block 5, a first call at 8 and a follow-up at 11.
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

Use the same prepared SDK and environment as the worker test. The first
command checks the retained evidence offline, including both browser
reports and all earlier K7 runs. The second starts a fresh development
ledger and an isolated Chrome profile.

```sh
python3 -B sdk/typescript/test/replay_browser_process.py --check
python3 -B sdk/typescript/test/replay_browser_process.py --live "$work"
```

The offline inventory contains 124 distinct deployment addresses and
282 distinct receipts. The live command additionally rejects reuse of
the retained process run. Neither command changes the release policy.

### Chrome restart after second call acceptance

The [retained replay](sdk-browser-accepted-interruption.json) deployed at
block 4 and settled two ScalarWitness calls at blocks 7 and 10. A test
worker reopened the journal and held the exclusive writer lock after
durable Accepted. The second private exchange had yet to run. The first
call had left revision r1 and total 14.

The driver verified SIGKILL of the isolated Chrome main process and
waited for a later finalized head. A new Chrome process opened the same
profile and origin, probed the lock and started the original recovery
worker. At head 11 the worker recovered the inclusion at block 10, made
one private exchange to r2 and total 18, then reloaded without another
exchange. The provider saw three submissions before termination and
only two observations of the second transaction after restart.

Use the prepared SDK directory and environment from the preceding run.

```sh
python3 -B sdk/typescript/test/replay_browser_accepted.py --check
python3 -B sdk/typescript/test/replay_browser_accepted.py --live "$work"
```

The offline check verifies the pinned public report, driver sources,
history and consistent block identities across all reported heights.
The retained inventory covers 125 deployments and 285 receipts. The live
run also checks the chain and audits the receipts with Rust. This test
covers Chrome main process termination on a development ledger. Renderer
termination, power loss and other operations require separate evidence.

### Funded PairWitness recovery on Node and Chrome

The [PairWitness host report](sdk-pair-hosts.json) uses the installed
[processor replay archive](#scalar-recovery-with-the-processor-replay-build)
and a separate generated PairWitness binding. Both hosts ran the same
bundled TypeScript client. Each deployed a fresh contract, submitted one
claim and dropped its acknowledgement. The typed callback checked the
request and returned the expected pair. The public total changed from 0
to 14. Both hosts recovered the original transaction without broadcasting
the claim again.

Node reopened the native target and journal in the same worker. Its
deployment and claim share a private namespace. The claim advanced r1 to
r2. A terminal reload checked the same receipt and made zero private
exchanges. Chrome terminated the submitting worker and opened the same
IndexedDB journal in a new worker. Deployment uses a separate namespace
there, so the claim advanced r0 to r1. Both drivers checked the absence
of a claim write before acceptance and one exchange after acceptance.

The Python runner checked inclusion and cold state against each local
node. The [read-only Rust auditor](sdk-pair-deployment-replay.md#independent-pairwitness-receipt-and-proof-audit)
rejected a changed call extrinsic hash before accepting the real pair,
then matched the public receipts and verified the proof. The two host
runs and both prior native records have four distinct deployments and
eight receipts. Only the local drivers inspect private state. These
checks cover development finality and grant no release credit.

For a live run, follow the [bundle instructions](sdk-pair-deployment-replay.md#generate-the-bundles-offline)
and build the PairWitness receipt auditor. Use the same environment as
the named-result scalar replay, including the K7 fixture, parameters, Chrome
and local native runtime. Set `prepared` to the absolute directory from
`prepare-localnet.sh` with the current SDK coverage report. The first two
commands check the processor and named-result records offline. The preflight rechecks the
archive, binding and bundle and builds the typed client. The final command
uses port 39944 for one development ledger at a time.

```sh
python3 -B sdk/typescript/test/replay_pair_hosts.py --check
python3 -B sdk/typescript/test/replay_pair_hosts.py --check-named
bundle="$w/pair-deploy-bundles/pair-witness"
python3 -B sdk/typescript/test/replay_pair_hosts.py "$prepared" "$bundle" --preflight
python3 -B sdk/typescript/test/replay_pair_hosts.py "$prepared" "$bundle"
```

The [current PairWitness run](sdk-pair-hosts-named.json) used the SDK
archive beginning `3574cc3d`. Node finalized at heights 5 and 8. Chrome
finalized at 4 and 7 on a separate ledger. Both passed the native
receipt and proof audit. The binding stayed unchanged. The client and
local macOS auditor hashes changed. Live preflight requires the reviewed
client and auditor from this run. The offline review checks six distinct
deployments and twelve receipts across both editions and two native runs.

## Named results on Node and Chrome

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
provider, Chrome and the K7 parameters.

```sh
python3 -B sdk/typescript/test/check-replay-package.py "$installed" "$installed/sdk.tgz"
cargo +1.100.0 build --locked --offline --manifest-path runtime/Cargo.toml \
  --no-default-features --features localnet,zkir-321 --example sdk_pair_result_receipt_audit
python3 -B sdk/typescript/test/replay_pair_results.py "$prepared" "$bundles/pair-arguments" "$installed"
python3 -B -m unittest tests/test_sdk_pair_results.py
```

Each host gets a fresh ledger. The replay checks the callback, the result
value, one call broadcast and one private write. The Python reader checks
canonical blocks, inclusion and finalized state against the live ledger.
The [public record](sdk-pair-results.json) excludes the result and journal.
The original [map edition](sdk-scalar-edition-map.json) still identifies
the earlier recovery runs. The new edition changes only the binding and
transaction host source hashes. This run covers uninterrupted calls.

## Recovering a named call

Run the same named replay with `--recovery` to lose the submission
acknowledgement on both hosts. Use a separate run without the flag as
the control. The [combined record](sdk-pair-result-recovery.json)
uses archive `473f3e630e5d` for all four fresh ledgers.

| Scenario | Node deployment and call | Chrome deployment and call |
| --- | --- | --- |
| Uninterrupted | 5 and 8 | 5 and 8 |
| Lost acknowledgement | 4 and 7 | 5 and 8 |

The worker verified the local return before broadcast. The generated
client received an uncertain error with the original attempt ID and
no return value. Node reopened the journal twice. Its terminal replay
left the journal unchanged. Chrome restarted the worker once. Both
recovered the original transaction and read 14 from the finalized total.
Each host broadcast once and committed one private write. The recovery
receipt has no application return field. A finalized state read only
establishes the value of the selected cell.

The public record pins the generated client and driver files. The offline
test compares all eight receipts and four deployment addresses. Python
also checked each inclusion, finalized block and state against its live
node. This check does not independently reverify the call proof.
The later package rebuild changed only README.md among the 26 files.

## Independent named call audit

The [four fresh ledger runs](sdk-pair-result-audit.json) used the documented
package 3574cc3dec07. Node and Chrome each deployed at 4 and called at 7
in the uninterrupted runs. With lost acknowledgements both deployed at
5 and called at 8. These runs use the commands above, once per mode.

Before teardown, Python checks the canonical blocks, extrinsic inclusion
and state. A separate read-only Rust process receives only the public
receipt pair, the loopback endpoint and K7 parameters. It reconstructs
the transaction identity and checks finality against the development
node. The pre-call state must match deployment and only the total changes
from 0 to 14. The program verifies the proof under the deployed key
with both the K7 and standard ledger verifier parameters. It rejects
a changed extrinsic hash and each of 22 individually altered statement
fields. The public proof authenticates the communication commitment.
The worker checks the clear return and the private journal independently.

The [named](../../runtime/examples/sdk_pair_result_receipt_audit.rs) and
[unit](../../runtime/examples/sdk_pair_witness_receipt_audit.rs) entry points
share the receipt implementation. Each fixes its own verifier key and
state hashes. No CLI argument selects a different contract profile.

Run the offline check with `python3 -B sdk/typescript/test/check_pair_result_audit.py`.
It checks the reviewed build and public fields and rejects reused addresses
or receipts across all ten named-call deployments. It does not replay the
ledger or assign proof verification to the earlier six calls.

## Chrome restart after the private write

The [retained run](sdk-browser-exchanged-interruption.json) uses the
named-result SDK. The disposable ledger finalized deployment at height
5 and calls at 8 and 11. The second call reached Accepted. The
[writer](../../sdk/typescript/test/park-exchanged.mjs) waited for the real
IndexedDB transaction, checked the unchanged Accepted row, the private
receipt and r2 value 18, then held the reply inside the journal adapter.
The page required the durableExchanged signal and an exclusive lock
before notifying the shared process controller.

The controller killed the Chrome main process with SIGKILL. A new
process reopened the same profile and origin. The first observation
and terminal reload both saw finalized height 12. Recovery reused one
cached receipt, created none, preserved the stored values and submitted
nothing. The native auditor checked the three public receipts. This
exercise covers browser process death with a surviving provider.
Power loss and interrupted contract upgrades need separate tests.

Run the retained check or repeat on a disposable ledger with the current
qualified SDK directory and the usual Chrome and parameter settings.

```sh
python3 -B sdk/typescript/test/replay_browser_exchanged.py --check
python3 -B sdk/typescript/test/replay_browser_exchanged.py --live "$work"
```

The offline check counts 126 deployments and 288 receipts including
the three earlier interruption records. The initial trial used the shared
Accepted signal. Only the second run with a distinct signal enters the count.

## Reproduce the named result clients

The PairCallArguments preflight checks the qualified SDK build, including
the native runtime, archive and installed files. The browser adapter
build runs relative to the staged package. An absolute path from a
different directory changed the source labels emitted by esbuild.
Both modes now reproduce all seven reviewed browser assets. Each
comparison also checks the binding, generated client, drivers, auditor
and scenario against the [retained audit](sdk-pair-result-audit.json).

Use the prepared named-result directory for both SDK arguments when
checking a single installation. A separate installation must match
the same archive and file digests.

```sh
bundle="$w/pair-deploy-bundles/pair-arguments"
python3 -B sdk/typescript/test/replay_pair_results.py "$prepared" "$bundle" "$prepared" --preflight
python3 -B sdk/typescript/test/replay_pair_results.py "$prepared" "$bundle" "$prepared" --preflight --recovery
```

These commands do not start a ledger. The four prior audited calls
keep their original scope. Their retained reports omit the adapter hash.
