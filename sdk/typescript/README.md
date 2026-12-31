# Portable TypeScript API

This package defines the shared client boundary for [#2669](https://github.com/awjreynolds/noctium/issues/2669).
Run `npm ci --ignore-scripts` and `npm test` here with Node 24. Both strict TypeScript projects check
the same [consumer](test/consumer.ts). One loads Node declarations and the other
loads browser declarations. The consumer models a binding for
[ScalarWitness.claim](../../contracts/WitnessSource.lean). Compiler generation and
host execution have separate acceptance tests. The [replay record](../../docs/development/typescript-sdk-replay.md) lists their results and gaps.

## Try the generated TypeScript client

After [building Noctium](../../examples/README.md#build-and-test-a-project), use Node 24 in the checkout root to build the local SDK and generate bindings for [the owner example](../../docs/guide/owner.md). Start with a fresh output directory.

```sh
(cd sdk/typescript && npm ci --ignore-scripts && ./node_modules/.bin/tsc -p tsconfig.json)
.lake/build/bin/noctium compile examples/Owned/Contract.lean --bindings typescript --emit ledger --emit witness --output build/experiments/owned-client
mkdir -p build/experiments/owned-client/node_modules/@noctium
ln -s "$PWD/sdk/typescript" build/experiments/owned-client/node_modules/@noctium/sdk
cp sdk/typescript/examples/owner.mts build/experiments/owned-client/bindings/typescript/
node build/experiments/owned-client/bindings/typescript/owner.mts
```

Expect `{"code":"invalid_value"}`. Node runs [owner.mts](examples/owner.mts) beside
the generated `Mine.mint.ts`. The public codec rejects a negative amount before
the host sees a request. This step needs no Docker.

To run the same file with real proofs, follow [the client-network setup](../../docs/development/long-checks.md#the-record-of-client-network).
Use `--client --offline` for local state. For a funded disposable node, start
Docker with the [local network prerequisites](../../docs/guide/localnet.md) and run
`python3 -B scripts/proofs/replay-usual-localnet.py --client` from the checkout root.
This runs the whole suite and writes `build/experiments/client-live.json`.

The [Node host](../../scripts/proofs/usual-client.mjs) calls `runOwner` on a fresh
deployment. The example passes the secret privately and mints 521 units to
a 32-byte address. On the node, the host supplies the finalized receipt's
[serialized state](#read-a-serialized-ledger-snapshot). The recipient has
`521n`. A different key returns `undefined`, distinct from a stored `0n`.

The second mint uses a different secret. Rust checks the compiled assertion
before broadcast. The example returns `contract_refused` with the message
`not the owner`. This typed refusal comes from the suite's host. An SDK
`uncertain` result carries the attempt ID instead. Save the ID and check
the outcome before trying another mint.

## Call a pure contract function

Run `noctium compile Contract.lean --bindings typescript`. For files with
top-level `noctium_function` declarations, keep the generated
`bindings/typescript/pureCircuits.ts` alongside your app. Install
`@midnightntwrk/compact-runtime-v2@0.23.0` alongside `@noctium/sdk`.
For the [auction example](../../tests/compact/PureBindings.lean), call
the function directly.

```ts
import { pureCircuits } from "./bindings/typescript/pureCircuits.js"

const commitment = pureCircuits.bidHash(10n, new Uint8Array(32))
```

Pass arguments in declaration order. Use `bigint` for UInt and Native,
`boolean` for Bool and `Uint8Array` for fixed bytes. Calls run synchronously.
A wrong argument count, invalid value or failed assertion throws.
The compiler checks each function and its callees for effects. A witness
call or a private state read stops generation and names the function.
Ledger-local Unit functions belong to their contract and stay out of this module.
Use distinct function names across namespaces in a file.

To compare against the contract evaluator and Compact 0.38.0, build
`noctium` and `Noctium:shared`, then run from the repository root with Node 24.

```sh
npm ci --prefix sdk/typescript --ignore-scripts
sdk/typescript/node_modules/.bin/tsc -p sdk/typescript
npm ci --prefix scripts/compact-reference --ignore-scripts
node tests/compact/pure-bindings.mjs "$COMPACTC"
```

## Sign or hash a contract value

Use the codec from the generated binding and the exact serialized width from
the contract. For a Node application with a public UInt16 field named
`amount`, load the packaged Rust module once.

```ts
import { valueWire } from "@noctium/sdk"
import { openValueRuntime } from "@noctium/sdk/host"
import { schema } from "./Payment.pay.js"

const runtime = await openValueRuntime()
const amount = valueWire(runtime, schema.public.field("amount"), 4)
const frame = amount.serialize(300n)
const value = amount.deserialize(frame)
```

In a browser, serve the packaged JS and Wasm files side by side. Replace
the Node host import with `import * as runtime from "@noctium/sdk/noctium_witness.js"`
and the call to `openValueRuntime()` with `await runtime.default()`. Include
`DOM` and `ESNext.Disposable` in the TypeScript `lib` list for Wasm declarations.
The same Rust control operations run locally on both hosts. No witness,
wallet, proof or network connection enters the conversion.

Pass `frame.bytes` to your hash or signing function. For 300 the four bytes
are `00 00 2c 01`. The first two bytes select version 0.0. The remaining
bytes hold the little-endian integer. A longer declared frame adds zero
padding at the end.

Keep `frame.schema` beside the bytes. Deserialization checks the declared
length, type, integer bounds, struct IDs, names and field order against the
selected codec. Compact bytes alone carry no type identity. A Bool and a
UInt8 with value 1 share the same bytes. Authenticate the schema separately
if a sender chooses the type. Signing only the bytes leaves the schema
outside the signature.

Select a single generated argument, cell, constructor parameter, result
field or witness value. The supported types are Bool, Native, UIntRange,
fixed Bytes and nested structs with Bool and UIntRange leaves. Structs
follow declaration order. The SDK projects declared fields only. A whole
argument list, a map view and a void result have no value layout.

The Rust wire operation accepts frames from 2 through 1,024 bytes, including
the version. A wrong schema, either wrong version byte, a short frame, extra
bytes even when zero, nonzero padding or an out-of-range value raises
`SdkError("invalid_value")`. Compact 0.38 accepts nonzero padding and reduces
oversized scalars for some scalar types, including JubjubScalar. Noctium
requires canonical values. The TypeScript generator exposes Native, not
JubjubScalar or foreign scalars.

The [package test](test/value-wire.mjs) checks the Rust module against the
[Compact vectors](../../tests/compact/serialization-v0.json), the
[shared frames](../../tests/wire-frames.json) and the
[strict refusals](../../tests/strict-deserialize.json).

## Contract boundary

A host supplies an adapter for one contract entrypoint and an authenticated
target. The generated binding identifies the expected profile, contract and
entrypoint. `connect` checks their names, SDK v1, native ABI v1, typed witness
protocol v2 and requested capabilities before returning a frozen method set.
The host obtains its identity from authenticated artifacts. Name checks alone
give no proof of artifact identity.

| Capability | Methods | Completion |
| --- | --- | --- |
| read | read | Typed public ledger view |
| prove | prove | Verified public intent and result, before funding |
| transact | deploy, submit | Finalized receipt following any required private commit. In the browser the application's provider reports the finality. |
| recover | recover | Resolve the original attempt using its durable journal |

The [control ABI](../../runtime/include/noctium_control.h) handles witnesses.
The [native client](../../runtime/include/noctium_native.h) owns proof and
transaction checks. Adapters translate requests into typed callbacks and
correlate replies with the exact pending request, operation, schema, capability
and attempt. Callbacks return values only. Keep private arguments, journal
contents and witness timing inside the trusted host. Never log them as public
progress. In the browser the host selects separate network and wallet providers.
A Node host can today complete a client attempt only on the local development net,
with a library built with the `localnet` feature. See the
[Node binding](../node/README.md). Require
explicit funding and signing decisions and fresh host entropy where requested.
An approval authorizes a request. Only the runtime validates its checked reply.

Keep `Verified.intentSha256` with the inputs your application displayed.
The digest covers the tagged, unsealed proved intent, including the binding
randomness. Reproving the same inputs produces a fresh intent. The hash of
`publicIntent` covers a separate projection with a commitment in place of
the opening. Never substitute one digest for the other.

Supply the saved `intentSha256` to both wallet decisions. For deployment,
use `Verified.deploymentIntentSha256` when the proof retained a deployment.
Never derive the expected value from a pending wallet request. The adapter refuses missing or null values with
`missing_intent_sha256` and malformed or different values with
`intent_sha256_mismatch` before calling the owner. Recovery needs no approval.

The host persists journal revisions atomically. After submission, cancellation
of a wait leaves the transaction outcome uncertain. Return an `SdkError` with
code `uncertain` and the attempt ID for recovery. Resume observation instead of
resubmitting. Report conflicts separately from rejection. Before submission
cancel the operation, discard staged writes and release host resources.

Abort the signal to stop waiting for a progress callback, a checkpoint or
a browser relay reply. Before broadcast, the driver cancels the prepared
attempt and reports `cancelled` after durable acknowledgement. Failed
cancellation gives `provider_failed`. Once submission starts, or during
recovery, an interrupted wait gives `uncertain` with the attempt ID.
Calling `submit` again on the same attempt after `uncertain` returns the
same code and ID without starting another preparation. Use `recover`
with the saved transaction ID. A late callback reply never resumes the
transaction. The callback still owns any work already started.

## Respond to an attempt that has its own outcome

Both adapters throw these codes instead of `uncertain`. Every code except
`stale_state`, `outside_time_to_dismiss` and `chain_parameters_changed` carries the attempt ID. None of the call's private writes was
applied for any of them.

| Code | Meaning | Response |
| --- | --- | --- |
| `stale_state` | The contract state changed after the call was proved. The wallet was not asked. | Load the state again and prove a new call. |
| `outside_time_to_dismiss` | The work before fee collection exceeds the ledger time limit for this transaction size. | Split the call into smaller calls. |
| `chain_parameters_changed` | The chain's ledger parameters differ from the ones that the call was proved with. A difference in the fee prices alone is accepted. The wallet was not asked. | Read the parameters from the chain again and prove a new call. |
| `no_record` | The journal holds no such attempt. This says nothing about the chain. | Do not wait for this attempt. If the journal was lost, the call may have landed, so read the contract state first. |
| `rejected` | The attempt can never land, for one of two reasons. The chain adapter reported from the first submission that no node can have taken the transaction. Or its time to live passed, and the Node adapter's own complete scan of finalized blocks did not find it. The two adapters of this SDK report a refused submission as `uncertain`, so only an adapter written in Rust by the host can give the first reason. The browser never reports this code from its provider's observation. | Prove a new call if it is still needed. |
| `conflicted` | The call was accepted and took effect. The private store held another revision than the call was prepared on, so the private writes were not applied. | Never repeat the call. Keep the journal record, because it holds the staged private values. Read the contract state and reconcile the private state. |
| `included_elsewhere` | Another finalized transaction carried this attempt. The call may have failed there. | Read the contract state before deciding what to do. Never repeat the call blindly. |
| `state_superseded` | The call is finalized and took effect. Another transaction also changed the contract after the call was prepared. | Never repeat the call. Keep the journal record, because it holds the staged private values. Read the contract state and reconcile them. |
| `failed_in_part` | The call is finalized, but it failed in part. The fee was taken. `error.guaranteedPartApplied` is true when the part before the checkpoint, or token movements, also took effect. | Read the contract state and the balances. Never repeat the call blindly. |
| `reported_expired` | The browser's provider reports that the attempt expired. The browser cannot check that, and the transaction may still land. | Never send a replacement on this evidence, because both can take effect. Keep the journal and call `recover` again, or check with a node that you trust. |

Who read the chain decides how far you can rely on a code:

- On Node, Rust read the finalized blocks itself. `included_elsewhere`,
  `state_superseded` and `failed_in_part` are final there, and observing the
  attempt again cannot change them. An attempt that was `included_elsewhere` can
  never land.
- In the browser, these three codes are a report from your relay, like
  `reported_expired`. Rust checks the report against its own transaction but
  cannot check the chain. The journal keeps the attempt as submitted, and a later
  `finalized` reply is still accepted. The call may therefore land, or may already
  have taken effect in full. Never send a replacement before you have checked a
  node that you trust.
- In the browser, a `partial` reply also gives `failed_in_part`. Rust records that
  one permanently in the journal on the relay's word alone, so no later reply
  corrects it. Check a node that you trust here too.
- `conflicted` is recorded permanently in both adapters. In the browser, the
  acceptance behind it is the relay's report as well.

After `uncertain` and after every code in the table except `stale_state`,
`chain_parameters_changed`, `outside_time_to_dismiss`, `no_record` and `rejected`, a transaction host refuses further submissions. Close
it and open another once you have read the state. `recover` observes the chain
again for an outcome that the journal does not hold. The journal holds `rejected`,
`conflicted` and one kind of `failed_in_part`: a call that left the contract state
that Rust predicted at the checkpoint.

`recover` also reports `uncertain` when the journal holds an attempt that was
prepared or cancelled but never submitted. The error holds only the code and the
attempt ID. The caller does not learn that nothing was sent, and cannot tell this
case from a submitted attempt with an unknown result. Every later `recover` of it
gives `uncertain` again. Do not send a replacement on this code alone.

The reply to the driver's first `restore` step does tell them apart. Its `phase` is
`Prepared` or `Cancelled` for such an attempt. Rust writes `Submitted` to the
journal before it broadcasts, so the attempt was not sent from this journal.

Swift and Kotlin report the same outcomes through `Refusal`. C and C++ hosts
read them from the [step result](../../docs/development/native-client-abi.md).

## Who checks each host reply

Rust checks every reply in both adapters, and no JavaScript value is evidence by
itself. The adapters differ in who supplies the reply. On Node the Rust
`Localnet` reads the chain, holds the development wallet and keeps the journal.
JavaScript supplies only the approval and fresh entropy. In the browser the
application's `provider` and `journal` supply every reply, and Rust in the WASM
module decodes it. JavaScript on Node cannot supply a chain or wallet reply,
because the [client ABI](../../docs/development/native-client-abi.md) has no
call for one.

Both adapters first match the reply to the pending request. An unknown request
ID, another kind of reply or an extra field is refused.

| Reply | What Rust checks | Taken on trust, Node | Taken on trust, browser |
| --- | --- | --- | --- |
| Snapshot | Network ID, genesis, runtime versions and proof profile match the descriptor. The ledger state decodes. A call's contract state equals the state it was proved from. The ledger parameters equal the ones it was proved with, except for the fee prices. | The loopback node's blocks and finality reports. Rust replays the ledger and compares its root. | That the state is the chain's own, finalized and current. |
| Funding | The proved contract intent is unchanged. The only addition is one fee intent with no contract action. The fee is within `maxDust`. | Nothing more. | Nothing more. |
| Signing | Every intent is unchanged. The sealed transaction is well formed, pays its fee and succeeds on the snapshot. | That `approve` gives the wallet owner's decision. | The same. |
| Submit | Only the status. It is never evidence that the transaction landed or never will. | Nothing. | Nothing. A reported refusal counts as `uncertain`. |
| Observe | Transaction, intent, contract, event, network and heights match the attempt. A finalized receipt must hold the predicted contract state. | The loopback node's blocks and finality reports. Rust reads the blocks itself. | That the block exists and is final, and that the ledger gave this result. Finality is **reported by the application's provider and checked for consistency**. |
| Journal load | The record decodes, names the attempt and holds the supplied transaction ID. A record that the application removed looks like `no_record`. | The journal directory's contents. | The application's store. |
| Journal persist | The acknowledgement names this attempt, the SHA-256 of the exact record and the next revision. | That the file system kept the write. | That the store kept the write. |
| Private compare-and-swap | The receipt names this transaction, attempt and base revision. | That the journal directory applied the staged values once. | That the store applied the staged values once. |

In the browser, `transactionRequest()` gives the provider the contract state that
Rust predicts. A dishonest provider can therefore build a matching `finalized`
receipt, and Rust then commits private state for a call that did not happen. Run
the provider as your own service, or compare it with a second node. The [web README](../web/README.md#what-the-provider-is-trusted-for)
describes each statement.

## Value mapping

The generator currently accepts `Bool`, `Native`, bounded unsigned integers,
fixed bytes, and records of Bool or unsigned fields. For ledger snapshots,
the generator also accepts maps, sets and lists of supported scalars and
records, plus counters and nested maps. Unsupported types stop compilation.
The table includes planned mappings.

| Lean value | Application value |
| --- | --- |
| Unit, Bool | void result or null payload, boolean |
| UIntRange, Native, scalar | bigint with the declared exclusive bound, decimal text only at transport |
| Fixed bytes, opaque bytes | Uint8Array copied at the boundary, exact width for fixed bytes |
| Opaque string | string without normalization |
| Record, tuple | readonly named fields, readonly positional tuple |
| Vector | readonly array in source order |
| Ledger list | iterable from head to tail, including duplicates |
| Ledger map, set | read-only views in ledger iteration order for scalar and record entries |
| Maybe | Optional with presence bit and payload, including the inactive payload |
| Either | readonly record with a boolean isLeft and both left and right payloads |

Generated codecs must reject unsupported shapes, invalid lengths and out-of-range
values. Keep public and private inputs separate. Export only explicit public
results and ledger fields. A private input never becomes public by inclusion in
a TypeScript object.

## Install the private proof SDK

Build one tarball per operating system and CPU. The Node addon targets the
build machine. npm checks the platform during installation. The browser
worker uses portable WASM. Build and test the package from the repository
root with Node 24, a C++17 compiler, Lean, Rust 1.100.0 with
wasm32-unknown-unknown, wasm-bindgen 0.2.130 and WebAssembly-capable clang
and llvm-ar on PATH.

```sh
lake build noctium
npm ci --prefix sdk/typescript --ignore-scripts
node sdk/typescript/pack.mjs
npm install --ignore-scripts /absolute/path/to/build/packages/noctium-sdk-0.1.0.tgz
```

Run the install command in your application directory. The tarball contains
the SDK, declarations, a native addon, proof workers and WASM assets. Build
the Rust shared library separately with the same profile as your contract.

```sh
cargo +1.100.0 rustc --locked --manifest-path runtime/Cargo.toml --lib \
  --features localnet --crate-type cdylib
```

| Consumer | Host resolution | Required setup |
| --- | --- | --- |
| Node 24 ESM, NodeNext | node | Absolute runtime library, bundle directory and SRS paths. The packaged addon loads by default. |
| Chrome, ES2022 ESM | browser | Module workers, secure randomness, manifest and ordered payload bytes, SRS bytes. Use TypeScript Bundler resolution with customConditions set to browser. |

The replay targets Ledger 10 with ZKIR 4.0.0-rc.2 and typed witness protocol 2.
The native build script supports macOS and Linux. Qualify each target on its
own platform. The proof hosts support witness entrypoints without ledger
returns. The [transaction hosts](#use-the-transaction-host-inside-a-worker)
also accept declared returns.

Generate your entrypoint with `--bindings typescript --emit ledger --emit witness`.
Keep the generated module in the application. Supply the manifest and proof
parameter SHA-256 pins independently of the downloaded assets. Pass an empty
state object to target setup when declarations use their type defaults. A
contract with nondefault initialization exposes constructor arguments on the
generated client's deploy method. Configure TTL, proof size parameter k and
authorized host context outside the generated module. Inject private provider
callbacks per call.
The required option `chainParameters` is a function that returns the chain's
current ledger parameters as a Uint8Array. Read them from a node of the chain
that will run the call. The host calls it once for every proof, so do not keep
an earlier answer. A read that fails gives `provider_failed`. Empty, malformed or
oversized bytes give `invalid_value` before any witness callback runs.
The parameters are read before the callbacks answer. If more than the fee prices
changes on the chain in the meantime, the transaction client refuses the proved
call with `chain_parameters_changed` before funding or signing. The call then needs
a new proof, and the callbacks run again.
No Chrome run has used the parameters of a live chain yet.
Both projects use the same imports and invocation.

```ts
import { openProofHost, type ProofOptions } from "@noctium/sdk/host"
import { binding, client, type Input } from "./TypedWitness.ScalarWitness.claim.js"

export async function prove(options: Omit<ProofOptions, "binding">, input: Input) {
  const adapter = openProofHost({...options, binding})
  try {
    return await client(adapter.host, ["prove"], adapter.transport).prove(input)
  } finally {
    await adapter.close()
  }
}
```

For esbuild, bundle as browser ESM. Copy the files resolved from
`@noctium/sdk/proof-worker.mjs`, `@noctium/sdk/noctium_witness.js` and
`@noctium/sdk/noctium_witness_bg.wasm` beside the output module using their
original names. Serve over HTTPS or loopback with JavaScript and WASM MIME
types. The worker resolves both runtime files relative to its own URL.

Set NOCTIUM_REPLAY_FIXTURE to the ScalarWitness fixture directory, NOCTIUM_RUNTIME to
the absolute shared library path and CHROME to the browser executable.
Run `sdk/typescript/test/installed.sh` from the repository root to pack,
install offline in two temporary projects, verify identical source hashes,
check the tarball file list and run both proofs. Pass a local tarball path
as the first argument to test an existing build. No registry upload occurs.

## Transaction driver qualification

Run `sdk/typescript/test/qualify.sh` from the repository root after the
toolchain setup above. Set NOCTIUM_REPLAY_FIXTURE, NOCTIUM_REPLAY_PARAMETERS
and CHROME to absolute paths for the ScalarWitness fixture, Ledger 10 funding parameter
cache and Chrome executable. Use Docker with the pinned development node and
relay images already present and loopback port 39944 free. The script builds
the native runtime, addon, WASM and Rust development provider. Each run
creates four disposable ledgers, one per host and acknowledgement mode.

The worker adapters drive the Rust client through preparation, submission,
observation and commit. Funding and signing need separate positive decisions.
Rust assigns the transaction ID after both decisions. Each approval callback
receives a frozen copy of Rust's request with the contract address, event,
entrypoint, `intentSha256`, network ID, DUST limit, attempt ID, request ID, capability,
operation and profile. The adapter first compares the request with the action
the worker started. Without an expected attempt ID the worker chooses the
ID, so show the owner the contract, event and entrypoint. The Node
adapter resolves requests through opaque Rust service tokens. The browser
passes correlated replies to BrowserClient.complete for validation. Only the
trusted application journal handles private writes and recovery context.

The approval request omits call arguments and constructor arguments for a deployment.
Your application must show the user those values from a source it trusts.

The development wallet uses a public test seed. No custom JavaScript wallet
or production signing provider qualifies through this check.

If a call stops before the runtime binds the transaction, start the call again.
The wallet asks for each private value again.

After preparation, each adapter saves a recovery context before broadcasting.
The replay covers both a normal submission and a lost acknowledgement.
Another process or worker restores the original transaction. The recovery path only observes and
commits. A full finalized receipt matching the attempt, transaction, contract
and event must precede private commit. A second recovery checks idempotence.
Both hosts use the same generated client to read total from the finalized
receipt. The checked cell getter takes pins for the Impact plan and state.
The browser also exercises stale IndexedDB revisions and receipt mismatches.

## Read a serialized ledger snapshot

Pass the Compact runtime and the serialized `ContractState` to a generated
client. Select the contract and verify the source of the bytes before reading.
This local operation checks the encoding and field layouts. It gives no
evidence of the address, network or finalization.

```ts
import * as runtime from "@midnightntwrk/compact-runtime-v2"
import { client } from "./Token.debit.js"

export function balances(bytes: Uint8Array) {
  const { balances } = client.ledger(runtime, bytes)
  return { count: balances.size(), owner: balances.get(7n), entries: [...balances] }
}
```

Maps and sets expose `isEmpty()`, `size()` and `member(key)`. Map `get(key)`
returns `undefined` on a miss and `lookup(key)` throws. Iterate over a map
of scalars or records for key and value pairs. For nested collections and
counters, look up the outer key first. A counter exposes `read()`.

Lists expose `isEmpty()`, `length()` and `head()`. An empty list returns
`{ is_some: false, value: ... }` with the element type's default value.
Lengths and sizes use bigint. Each read copies byte arrays. The reader
validates all entries up front, so memory use grows with the state.

For [CallerText](../../tests/CallerText.lean), pass JavaScript strings to
the constructor and to `store`. Read `view.note`, look up a slot with
`view.notes.lookup(slot)` or iterate over `view.notes` for pairs of
`Uint8Array` and `string`. The `amounts` map uses text keys. The client
preserves the byte order mark, embedded zero bytes and distinct Unicode
spellings. A lone surrogate, a final zero byte or more than 32,764 UTF-8
bytes stops the call before proof. Invalid UTF-8 in a snapshot raises
`invalid_reply`.

For the [local commands](../../docs/guide/localnet.md), send the JSON
encoding of `schema.constructor.encode({name})` to `noctium deploy`
on descriptor 3. Send `schema.public.encode({slot, text})` as JSON to
`noctium call store` on the same descriptor. The constructor takes a
plain string. The call uses `{"kind":"opaqueString","value":"é"}`
for the text field.

The [comparison](test/collection-client.mjs) checks the usual contracts
and collection fixtures against Compact 0.38.0 with runtime 0.23.0. After
building Noctium and the SDK, run from the repository root

```sh
node sdk/typescript/test/collection-client.mjs "$COMPACTC" "$COMPACT_RUNTIME"
```

## Read a root map after recovery

A generated `Map<Native, Bool>` field exposes a point lookup. After
recovery, use `const spent = (await client.read()).spent.get(key)` with
a bigint field element. Missing keys return `undefined`. A stored
`false` is a distinct result. Starting another recovery, cancelling the
read or closing the recovery host invalidates the view.

The worker supplies `readMap(request)` beside `readCell(request)`.
Pass the encoded request and pinned plan to `receiptMapLookup`, then
decode the response. The runtime supplies the finalized state. Map
enumeration and writes are outside this interface.

## Use the transaction host inside a worker

The private package exports `@noctium/sdk/transaction-host`.
Pass `{binding, result: schema.result}` from the generated module to
`openTransactionHost`. The host decodes every call result with this codec, and
a client with another codec fails before dispatch. A contract without declared
returns has the wire result `null`. A Node host can today complete a client attempt
only on the local development net, with a library built with the `localnet` feature.
Bundle the generated client, shared application and
factories in one module graph so recovered reads share the same
authorization checks. Node and Chrome load the same application modules.

Each trusted worker owns its runtime target, credentials and journal.
The hosts check protocol versions, target address shape and the
generated binding against the worker's metadata. The runtime and adapter
must authenticate the artifacts before opening the host. Providing a
JavaScript object with matching names does not authenticate a provider.

| Factory | Methods | Resources supplied by the worker |
| --- | --- | --- |
| `openTransactionHost(generated, worker)` | `deploy`, `submit` | `openDeployment` and `openCall` return a closable attempt with its ID and transaction. A call also supplies the proved wire result. |
| `openTransactionHost(generated, worker, {attemptId})` | `submit` | `openCall` for a deployed target. The caller chooses the attempt ID. |
| `openRecoveryHost` | `recover`, `read` | `openRecovery` uses the original attempt ID to restore the durable transaction identity, observation and cell reader. |

```ts
import {
  openRecoveryHost, openTransactionHost, type CallWorker, type RecoveryWorker, type TransactionWorker
} from "@noctium/sdk/transaction-host"
import { binding, client, schema, type Input } from "./TypedWitness.ScalarWitness.claim.js"

const generated = {binding, result: schema.result}

export async function deployAndCall(worker: TransactionWorker, input: Input) {
  const opened = openTransactionHost(generated, worker)
  try {
    const app = client(opened.host, ["transact"], opened.transport)
    await app.deploy({})
    return await app.submit(input)
  } finally {
    await opened.close()
  }
}

export async function callExisting(worker: CallWorker, attemptId: string, input: Input) {
  const opened = openTransactionHost(generated, worker, {attemptId})
  try {
    return await client(opened.host, ["transact"], opened.transport).submit(input)
  } finally {
    await opened.close()
  }
}

export async function recoverAndRead(worker: RecoveryWorker) {
  const opened = openRecoveryHost({binding, state: schema.state}, worker)
  try {
    const app = client(opened.host, ["recover", "read"], opened.transport)
    await app.recover(worker.attemptId)
    return await app.read()
  } finally {
    await opened.close()
  }
}
```

Pass an attempt ID only with an authenticated deployed target. The generated
client still exposes `deploy`. The host rejects deployment before reaching
the worker. A mismatched attempt ID fails before submission and leaves
the host available for a corrected attempt. Once the host calls the
transaction's submit method, every outcome retires the host. Save the
checkpoint before broadcast and recover an uncertain attempt by ID.

A named call snapshots and validates the proved result before broadcast.
Successful submission returns `{receipt, result}`. An uncertain submission
exposes only the error and attempt identity. Recovery returns a receipt.
Read the committed state separately when needed. A state read does not
reconstruct a lost return value. Keep private result bytes out of checkpoints
and wipe the worker buffer after decoding.

The fresh host checks and freezes the receipt before returning. An uncertain
submission disables fresh operations. Close the host and recover the same
attempt from its journal. A refusal at submission is also `uncertain`. Only a
correlated observation reports `rejected`. A failure to detach after a
successful submission also returns `uncertain` with the original attempt ID.
The recovery host keeps the restored handle until another recovery or close.
Await each operation before closing the host. Busy and closed hosts reject new
work with `unavailable_capability`.

A host keeps an attempt whose `close()` throws. `host.close()` tries it again
before closing the worker. If the attempt still refuses, `host.close()` throws
and leaves the worker open, so call it again after settling the attempt. Make
the worker's `close()` methods safe to repeat. A Node worker should release
each client with [`closeNativeClient`](../node/README.md).

The replay uses a development wallet and local ledgers. Issue #95
still governs release assurance, and #2673 tracks the host evidence. The worker provides funding, signing,
observation and storage. The package supplies no production wallet.

## Read through the lower-level recovery transport

Use the generated state schema when reading a recovered call. The host
provides a RecoverySource with the expected attempt ID, transaction ID,
contract address, pinned plan digest and callbacks for recovery and authenticated cell reads.
Keep the Rust client alive until the read completes.

```ts
import { recoveryTransport, type HostInfo, type RecoverySource } from "@noctium/sdk"
import { client, schema } from "./TypedWitness.ScalarWitness.claim.js"

export async function restoredState(host: HostInfo, source: RecoverySource) {
  const transport = recoveryTransport(schema.state, source)
  const app = client(host, ["recover", "read"], transport)
  await app.recover(source.attemptId)
  return app.read()
}
```

The transport requests each cell by its Lean name. The Rust getter validates
the plan and finalized state hashes. The generated codec decodes the result.
The transport rejects reads before recovery or after a crossed receipt.

Keep one recovery transport per attempt. Each recovery clears read access
until the latest request succeeds. A successful provider reply arriving
after supersession or cancellation returns `uncertain` with the attempt ID.
A rejected provider promise preserves the provider error. Retry the same attempt without
submitting again. The first validated receipt pins the contract address,
height, block hash and state digest for subsequent recoveries. A changed
receipt returns `invalid_reply` and leaves reads disabled.

A new recovery also revokes a read already in progress. If a cell provider
starts recovery, the read stops with `unavailable_capability` before
requesting another cell or returning the state. Retry the read after the
latest recovery succeeds. Aborting the read returns `cancelled`. Both
operations track the signal supplied at entry, even if the caller later
replaces the signal on the options object.
