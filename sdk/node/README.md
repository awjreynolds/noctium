# Node.js development binding

[What to back up before the first call](../backup.md)

This optional package drives Noctium's Rust C ABI from Node.js. The Rust compiler,
runtime and browser SDK do not depend on Node. The package is private while
host qualification is underway.

**A Node host can today complete a client attempt only on the local development
net, with a library built with the `localnet` feature.** The binding has no
function that takes a host's own snapshot, funding, signature, submission,
observation or journal reply, so a Node host cannot keep the private journal in
its own store. Without the feature, the only reply is a service failure, so a new
attempt and a recovery both end at their first request. Proofs and source
witnesses work without it. The [browser adapter](../web/README.md#what-the-provider-is-trusted-for)
takes its services from the application.

## Keep a local deployment

`@noctium/node/project` opens the session that `noctium deploy`, `noctium preview`, `noctium call` and `noctium read` use. It
needs no addon. Start the node with `noctium node start` first. For a package installed in
`node_modules`, pass the absolute root of the trusted Noctium CLI installation as `installation`.
The SDK loads `scripts/project-local-node.mjs` and reads `profiles/pins.json` from this root.
The in-tree SDK uses the checkout scripts when you omit `installation`.
Use `await project.preview("mint", { inputs })` to inspect the finalized height, field changes and token effects without approval.
Not checked: proof, fee, transaction limits and acceptance by the node.

```js
import { openProject } from "@noctium/node/project"
const project = openProject({
  installation: "/abs/noctium", project: "/abs/Token",
  client: "/abs/noctium/libexec/native_client", parameters: "/abs/parameters",
})
const { state } = await project.call("mint", {
  inputs: { recipient: "7", amount: "100", sequence: "1" },
  approve: async quote => confirmCost(quote.dust),
})
```

Only `true` from `approve` sends the transaction. `deploy` also takes `authority`, the `bundles` that
`noctium-bundle assemble` wrote, and `archive: true` for a new deployment.
Keep the transaction ID from the quote. If the child exits during approval,
the client stops waiting for your answer. After a final reply the client
closes input and allows ten seconds for exit. A view requires a successful
exit. If you lose a reply after approval, do not repeat the call. Use
`read` to observe the original transaction. A later transaction in the
view leaves the outcome of your call open.

Run bash sdk/node/build.sh with Node 24 and a C++17 compiler. The script writes
the addon to build/node-sdk/noctium_node.node. Build the Rust cdylib separately
with the intended ZKIR profile and localnet feature. Pass absolute addon and
runtime library paths to openNoctium. No ambient library path or wallet is
selected.

Witness.begin needs the chain's current ledger parameters as a Buffer, before
the SRS. Localnet.context() returns them as hex in `chainParameters`. Read them
again for each attempt. Empty, malformed or oversized bytes give native status 8.

The binding exposes Target, Witness, Client and Localnet. Inputs and outputs
are Buffers so the host keeps the exact bytes and pins. Handles use BigInt
inside the addon. close() releases them. A failed client detach leaves the
handle available for retry. A successful witness start consumes its state
token. A successful client start consumes its witness token.
The addon rejects SharedArrayBuffer-backed inputs because another thread could
change their bytes during a Rust call.

The [reply table](../typescript/README.md#who-checks-each-host-reply) lists what
Rust checks in each host reply and what is taken on trust.

If a call stops before the runtime binds the transaction, start the call again.
The wallet asks for each private value again.

Client.resolve(pending, localnet, options) rechecks the exact pending request,
obtains a checked reply from the loopback development adapter, and frees request
and reply tokens if a rejected resume leaves them live. A successful resume
consumes both tokens in Rust. Signing needs approveSigning: true plus fresh
32-byte host entropy. Funding also needs fresh 32-byte host entropy. The binding
does not select entropy, sign silently, or create checked replies from arbitrary
JavaScript objects. Save Client.recoveryContext() and the transaction ID before
submission. Client.recover(descriptor, recoveryContext, transactionId) reopens
the attempt. If the journal record holds any other transaction, the first step
returns noctium_client_Identity and Rust refuses to act on it. Protect the returned private Buffer and clear
it when no longer needed.

Native status 5 from `command` or `advance` means that nothing changed. Repeat
the call when another native call has ended. Status 5 from `resolve` leaves the
request pending too. Retry with the same bytes and approval once a slot opens.
The native client retains the completed reply and reuses the same token without
repeating a broadcast, journal write or private state change.
For this failure, `nativeAttempt` reports `provider_failed` before submission
and `uncertain` with the attempt ID once submission starts. Aborting a
checkpoint cancels the prepared attempt. After durable cancellation you
receive `cancelled`. After `uncertain`, another `submit` returns `uncertain`
with the same attempt ID. Use the saved transaction ID to recover.

The [shared refusal table](../bridge/refusals.json) lists which owner decision
each host request accepts, and which step errors need their own response. The
Node, browser, Swift and Kotlin checks read the same rows. `nativeAttempt`
throws those errors as the codes in the
[SDK README](../typescript/README.md#respond-to-an-attempt-that-has-its-own-outcome).

Rust refuses to detach a client while its journal record is unconfirmed. Close
clients with `closeNativeClient(client, localnet)` from the
[transaction adapter](transaction.mjs). It fails any pending request, reloads
the record and detaches. It never funds, signs or broadcasts. If Rust still
refuses, it throws and the client stays open. Keep that client and close it
again later.

One process can hold eight open handles at most. Targets, witnesses, clients
and state tokens all count. It can hold two Localnet adapters. The next open
fails with `Noctium native status 5`, which also reports size limits. Close
every client, including one that you recovered only to read an outcome. A client
that refuses to close keeps its place.

`nativeAttempt` and `nativeMaintenanceAttempt` compare each funding or signing
request with the options you pass. Supply `profile`, `attemptId`,
`contractAddress`, `intentSha256`, `networkId` and `maxDust`. A call also needs `event: "Call"`
and its `entrypoint`. Take `networkId` and `maxDust` from the policy in the
client descriptor. `approve` receives a frozen copy of those fields with the
request ID, operation and capability. `maxDust` is the policy's fee limit, not
a quote.

The approval request omits call arguments and constructor arguments for a deployment.
Your application must show the user those values from a source it trusts.

For a new client, save `JSON.parse(client.advance()).intentSha256` with
the inputs before preparation. After `witness.proveResult`, the completed
witness also returns the digest through `advance()`. The proof host returns
`Verified.intentSha256`. Pass the saved value to `client.resolve` with
entropy for funding or approved signing.
A missing digest gives `missing_intent_sha256`. A malformed or different
digest gives `intent_sha256_mismatch`. See the [approval rules](../typescript/README.md).

Every call is synchronous. Run proof and network calls on a Node worker thread.
The caller supplies authenticated artifact and SRS pins, a development wallet,
endpoint policy and durable journal. The generic C ABI has no checked-reply
constructor for a custom JavaScript chain or wallet adapter. This package does
not qualify a production Node host.

## Propose maintenance for an outside owner

`authorizeNativeMaintenance` replaces a verifier or locks the contract without
giving the owner key to JavaScript. Call it from a Node worker with a restored
target and the current state token.

These functions are in `transaction.mjs`, which the package does not export yet.
Import it by file path, for example
`./node_modules/@noctium/sdk/node/transaction.mjs`.

```js
const client = await authorizeNativeMaintenance({
  target, state, action: {kind: "lock"}, ttl, profile, contractAddress,
  authorize: proposal => askOwner(proposal), clientDescriptor, setup
}, signal)
const {intentSha256} = JSON.parse(client.advance())
const receipt = await nativeMaintenanceAttempt({
  client, localnet, profile, attemptId, contractAddress, networkId, maxDust, intentSha256, approve, checkpoint
}).submit()
```

`ttl` is a Unix time in seconds. `authorize` receives a frozen proposal and
returns the canonical tagged signature over `proposal.signingBytes`. Returning
`undefined` refuses. The owner should derive or check the bytes independently
before signing. `proposal.locksContract` is true for a lock.

The signature covers only the address, updates and counter. The displayed
state digests, verifier changes and TTL are for information. A signature made
before an ordinary call still applies after it. The TTL is not an expiry.
Anyone holding the signature can reuse it with a new TTL until the counter
moves. Cancelling, aborting or denying funding after signing does not revoke it.

A refused signature throws `signing_refused` and leaves the state token usable.
An accepted signature consumes the token. The checkpoint runs before
the broadcast. After a lost acknowledgement, recover with the original attempt
and transaction IDs. If the ledger refuses the prepared transaction, `submit`
throws `invalid_reply` before the checkpoint.

The [local ledger runs](../../docs/development/big-bang-13-handoff.md) cover
both changes on macOS.

## Check the keys before a deployment

The ledger enforces a contract's verifier key and never sees its circuit. Call
`target.checkKeys(descriptor, parameters)` once before you deploy a target or
insert a verifier key. Rust makes both keys of every operation again from the
bundle's circuit and compares them. The descriptor is a Buffer with
`{"abiVersion":1,"k":K,"proofParametersSha256":"..."}`, where `K` fits the largest
circuit. `parameters` is a Buffer with the public proof parameters. Without the
check, deployment and verifier insertion throw status 3. A host that only calls an
existing contract does not need it.

## Submit and recover a staged maintenance transaction

Use `Target.restore` with the checked deployment descriptor. Supply the
original contract address, deployment transaction ID and original public
bootstrap key from the trusted deployment checkpoint. The optional
`stagedVerifier` object holds `prior` (the prior bundle directory and trusted
manifest SHA-256) and `bootstrapKeyHex` (lowercase hex of the tagged Schnorr
verifying key). The target operation set contains the successor and its siblings.

This path submits a transaction that Rust already authorized, signed, funded
and persisted. Supply the trusted attempt ID and transaction ID separately
from the journal. A Node worker opens the prepared transaction with
`target.submitPreparedMaintenance(attemptId, transactionId, clientDescriptor, recoveryContext)`.
Use four Buffers and clear the context Buffer after opening. Pass the client
to the worker adapter `submitNativePreparedMaintenance` with the matching
profile, localnet, attempt ID, contract address and event `Maintain`.
Pass the transaction ID as the second argument, as a lowercase hex string.
The adapter verifies the durable Prepared record before one submit.
It returns the submitted identity, without a finality claim. Close the
submit handle. Following a lost acknowledgement, use the original IDs
for recovery. Never build a replacement transaction to retry.

For finality on the restored target, call
`recoverMaintenance(attemptId, transactionId, clientDescriptor, recoveryContext)`
with four Buffers. The transaction ID is the 64-character lowercase hex ID
of the maintenance transaction. Keep the private recovery context local.
Clear the context Buffer after opening the client. The checked client permits
reload, observation and commit. The TypeScript recovery driver exposes
only `recover`. A caller must reobserve a receipt after every reload, including
when the journal already records a private commit. After acknowledgement,
take the state token once and close every owned handle.

The [funded Node replay](../../docs/development/big-bang-12-handoff.md#node-maintenance-recovery)
covers verifier replacement and locking. Rust prepares and signs the original
updates. Node needs neither the owner signing key nor a development wallet
for recovery.

## Binding checks

The focused binding test uses a small native fixture. It checks Buffer and handle
admission, pending request binding, explicit signing entropy, private result
copying, consumed handles, and retry after a failed detach. A real
witness-to-finalized-receipt replay is an opt-in local qualification.
Run `sdk/typescript/test/qualify.sh` from the repository root with the
[SDK prerequisites](../typescript/README.md#transaction-driver-qualification).
The script stages the Node worker beside a private install, supplies the
generated application modules and starts disposable development ledgers.
Only loopback development endpoints qualify. Recovery runs in a fresh process.

## Prove a generated call on Node 24

Import `openProofHost` from `@noctium/node/proof`. Supply the generated binding,
absolute paths to the addon, Rust library, bundle and SRS, independent manifest
and SRS pins, the initial state, the authorized provider context and a
function that reads the chain's
[current ledger parameters](../typescript/README.md#install-the-private-proof-sdk). See
[ProofOptions](proof.d.mts) and the [proof replay](tests/proof-replay.mjs).
Pass the returned host and transport to the
[portable caller](../typescript/test/proof/app.ts). Always await `close()`
in a finally block.

The proof adapter supports typed witness calls without ledger returns. Each
attempt runs on a dedicated worker. The worker checks the ledger parameters and
authenticates the bundle before requesting witness values. Empty, malformed or
oversized parameters give `invalid_value` before any witness callback runs.
Native handles, staged writes and proof material stay there. Only the requested
arguments and correlation fields go to host callbacks. The result exposes the
verified public intent. No signing, funding, submission or private state commit
occurs.

The host admits two live workers. Abort rejects the caller and drops late
replies. A synchronous Rust call already running finishes before cleanup.
Closing the host waits for all workers to release their handles and exit.

From the repository root, set NOCTIUM_REPLAY_FIXTURE to the absolute root of
the proof replay fixture used by localnet-replay.mjs. Set NOCTIUM_RUNTIME to the
absolute path of the library built below, using the platform library suffix.

```sh
lake build noctium
npm ci --prefix sdk/typescript --ignore-scripts
cargo +1.100.0 rustc --locked --manifest-path runtime/Cargo.toml --lib \
  --features localnet --crate-type cdylib
sdk/node/tests/proof-replay.sh
```

The replay generates a fresh Lean client, compiles the shared caller under
strict TypeScript, checks callback ordering and main thread progress, rejects
tampering and stale replies, and exercises cancellation beyond the registry
capacity. The test runs offline with the fixture and library in place.
