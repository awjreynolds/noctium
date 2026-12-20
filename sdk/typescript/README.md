# Portable TypeScript API

This package defines the shared client boundary for [#2669](https://github.com/awjreynolds/noctium/issues/2669).
Run `npm ci` and `npm test` here with Node 24. Both strict TypeScript projects check
the same [consumer](test/consumer.ts). One loads Node declarations and the other
loads browser declarations. The consumer models a binding for
[ScalarWitness.claim](../../tests/WitnessSource.lean). Compiler generation and
host execution have separate acceptance tests in the [SDK plan](../../docs/ROADMAP.md#one-typescript-client-for-nodejs-and-browsers-g5).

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
| transact | deploy, submit | Finalized receipt following any required private commit |
| recover | recover | Resolve the original attempt using its durable journal |

The [control ABI](../../runtime/include/noctium_control.h) handles witnesses.
The [native client](../../runtime/include/noctium_native.h) owns proof and
transaction checks. Adapters translate requests into typed callbacks and
correlate replies with the exact pending request, operation, schema, capability
and attempt. Callbacks return values only. Keep private arguments, journal
contents and witness timing inside the trusted host. Never log them as public
progress. Use separate host-selected network and wallet providers. Require
explicit funding and signing decisions and fresh host entropy where requested.
An approval authorizes a request. Only the runtime validates its checked reply.

The host persists journal revisions atomically. After submission, cancellation
of a wait leaves the transaction outcome uncertain. Return an `SdkError` with
code `uncertain` and the attempt ID for recovery. Resume observation instead of
resubmitting. Report conflicts separately from rejection. Before submission
cancel the operation, discard staged writes and release host resources.

The transaction driver waits for each `onProgress` callback before advancing.
Aborting the signal stops this wait even if the callback never settles.
At `Prepared`, the driver requires durable cancellation before reporting
`cancelled`. A failed cancellation reports `provider_failed`. After submission
or during recovery, an interrupted progress wait reports `uncertain` with
the attempt ID. A late callback result or exception cannot resume the
transaction. The callback still owns any work it started.

## Value mapping

| Lean value | Application value |
| --- | --- |
| Unit, Bool | void result or null payload, boolean |
| UIntRange, Native, scalar | bigint with the declared exclusive bound, decimal text only at transport |
| Fixed bytes, opaque bytes | Uint8Array copied at the boundary, exact width for fixed bytes |
| Opaque string | string without normalization |
| Record, tuple | readonly named fields, readonly positional tuple |
| Vector, list | readonly array in source order, validate declared length or limit |
| Map, set | readonly array of readonly key/value tuples, readonly array of values in ledger iteration order |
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
npm ci --prefix sdk/typescript
node sdk/typescript/pack.mjs
npm install --ignore-scripts /absolute/path/to/build/packages/noctium-sdk-0.1.0.tgz
```

Run the install command in your application directory. The tarball contains
the SDK, declarations, a native addon, proof workers and WASM assets. Build
the Rust shared library separately with the same profile as your contract.

```sh
cargo +1.100.0 rustc --locked --manifest-path runtime/Cargo.toml --lib \
  --no-default-features --features localnet,zkir-321 --crate-type cdylib
```

| Consumer | Host resolution | Required setup |
| --- | --- | --- |
| Node 24 ESM, NodeNext | node | Absolute runtime library, bundle directory and SRS paths. The packaged addon loads by default. |
| Chrome, ES2022 ESM | browser | Module workers, secure randomness, manifest and ordered payload bytes, SRS bytes. Use TypeScript Bundler resolution with customConditions set to browser. |

The replay targets Ledger 9 with ZKIR 3.2.1 and typed witness protocol 2.
The native build script supports macOS and Linux. Qualify each target on its
own platform. The proof hosts currently support witness entrypoints without
ledger returns. The wider API and mapping tables describe planned operations.

Generate your entrypoint with `--bindings typescript --emit ledger --emit witness`.
Keep the generated module in the application. Supply the manifest and proof
parameter SHA-256 pins independently of the downloaded assets. Configure
the initial state, TTL, proof size parameter k and authorized host context
outside the generated module. Inject private provider callbacks per call.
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

Set NOCTIUM_REPLAY_FIXTURE to the K7 fixture directory, NOCTIUM_RUNTIME to
the absolute shared library path and CHROME to the browser executable.
Run `sdk/typescript/test/installed.sh` from the repository root to pack,
install offline in two temporary projects, verify identical source hashes,
check the tarball file list and run both proofs. Pass a local tarball path
as the first argument to test an existing build. No registry upload occurs.

## Transaction driver qualification

Run `sdk/typescript/test/qualify.sh` from the repository root after the
toolchain setup above. Set NOCTIUM_REPLAY_FIXTURE, NOCTIUM_REPLAY_PARAMETERS
and CHROME to absolute paths for the K7 fixture, Ledger 9 funding parameter
cache and Chrome executable. Use Docker with the pinned development node and
relay images already present and loopback port 39944 free. The script builds
the native runtime, addon, WASM and Rust development provider. Each run
creates four disposable ledgers, one per host and acknowledgement mode.

The worker adapters drive the Rust client through preparation, submission,
observation and commit. Funding and signing need separate positive decisions.
Rust assigns the transaction ID after both decisions. Each pending approval
uses the attempt ID, request ID, capability, operation and profile. The Node
adapter resolves requests through opaque Rust service tokens. The browser
passes correlated replies to BrowserClient.complete for validation. Only the
trusted application journal handles private writes and recovery context.
The development wallet uses a public test seed. No custom JavaScript wallet
or production signing provider qualifies through this check.

After preparation, each adapter saves a recovery context before broadcasting.
The replay covers both a normal submission and a lost acknowledgement.
Another process or worker restores the original transaction. The recovery path only observes and
commits. A full finalized receipt matching the attempt, transaction, contract
and event must precede private commit. A second recovery checks idempotence.
Both hosts use the same generated client to read total from the finalized
receipt. The checked cell getter takes pins for the Impact plan and state.
The browser also exercises stale IndexedDB revisions and receipt mismatches.

## Read a root map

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
The original fresh hosts require a unit result (`null` on the wire).
For declared returns use `openResultTransactionHost({binding, result: schema.result}, worker)`
or `openResultCallHost({binding, result: schema.result}, worker, attemptId)`.
Use the exact codec exported by the generated binding. A mismatch fails
before dispatch. Bundle the generated client, shared application and
factories in one module graph so recovered reads share the same
authorization checks. Node and Chrome load the same application modules.

Each trusted worker owns its runtime target, credentials and journal.
The factories check protocol versions, target address shape and the
generated binding against the worker's metadata. The runtime and adapter
must authenticate the artifacts before opening the host. Providing a
JavaScript object with matching names does not authenticate a provider.

| Factory | Methods | Resources supplied by the worker |
| --- | --- | --- |
| `openTransactionHost` | `deploy`, `submit` | `openDeployment` and `openCall` return a closable attempt with its ID and transaction. A call also supplies the wire result. |
| `openCallHost` | `submit` | The worker supplies `openCall` for an existing contract. The caller supplies the expected attempt ID. |
| `openResultTransactionHost` | `deploy`, `submit` | Supply the generated result codec and a worker returning the proved wire result on each call. |
| `openResultCallHost` | `submit` | Supply the same codec, a call worker and the expected attempt ID. |
| `openRecoveryHost` | `recover`, `read` | `openRecovery` uses the original attempt ID to restore the durable transaction identity, observation and cell reader. |

```ts
import { openCallHost, openTransactionHost, openRecoveryHost } from "@noctium/sdk/transaction-host"
import { binding, client, schema, type Input } from "./TypedWitness.ScalarWitness.claim.js"

export async function deployAndCall(
  worker: Parameters<typeof openTransactionHost>[1], input: Input
) {
  const opened = openTransactionHost(binding, worker)
  try {
    const app = client(opened.host, ["transact"], opened.transport)
    await app.deploy({})
    return await app.submit(input)
  } finally {
    await opened.close()
  }
}

export async function callExisting(
  worker: Parameters<typeof openCallHost>[1], attemptId: string, input: Input
) {
  const opened = openCallHost(binding, worker, attemptId)
  try {
    return await client(opened.host, ["transact"], opened.transport).submit(input)
  } finally {
    await opened.close()
  }
}

export async function recoverAndRead(worker: Parameters<typeof openRecoveryHost>[1]) {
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

Use `openCallHost` with an authenticated deployed target. The generated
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
attempt from its journal. A failure to detach after a successful submission
also returns `uncertain` with the original attempt ID. The recovery host
keeps the restored handle until another recovery or close. Await each
operation before closing the host. Busy and closed hosts reject new work
with `unavailable_capability`.

The replay uses a development wallet and local ledgers. Issues #95 and #98
still govern release assurance. The worker provides funding, signing,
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
