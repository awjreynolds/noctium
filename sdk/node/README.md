# Node.js development binding

This optional package drives Noctium's Rust C ABI from Node.js. The Rust compiler,
runtime and browser SDK do not depend on Node. The package is private while
host qualification is underway.

Run bash sdk/node/build.sh with Node 24 and a C++17 compiler. The script writes
the addon to build/node-sdk/noctium_node.node. Build the Rust cdylib separately
with the intended ZKIR profile and localnet feature. Pass absolute addon and
runtime library paths to openNoctium. No ambient library path or wallet is
selected.

The binding exposes Target, Witness, Client and Localnet. Inputs and outputs
are Buffers so the host keeps the exact bytes and pins. Handles use BigInt
inside the addon. close() releases them. A failed client detach leaves the
handle available for retry. A successful witness start consumes its state
token. A successful client start consumes its witness token.
The addon rejects SharedArrayBuffer-backed inputs because another thread could
change their bytes during a Rust call.

Client.resolve(pending, localnet, options) rechecks the exact pending request,
obtains a checked reply from the loopback development adapter, and frees request
and reply tokens if a rejected resume leaves them live. A successful resume
consumes both tokens in Rust. Signing needs approveSigning: true plus fresh
32-byte host entropy. Funding also needs fresh 32-byte host entropy. The binding
does not select entropy, sign silently, or create checked replies from arbitrary
JavaScript objects. Use Client.recoveryContext() and Client.recover() for the
existing Rust recovery protocol. Protect the returned private Buffer and clear
it when no longer needed.

For local qualification, Client.resolveWithDroppedSubmitAcknowledgement(pending,
localnet) sends the pending transaction through the development adapter, discards
the real submission reply, and gives the client a host failure. The method rejects
every operation except chain submission. Use it only to check recovery after a
lost submission acknowledgement.

Every call is synchronous. Run proof and network calls on a Node worker thread.
The caller supplies authenticated artifact and SRS pins, a development wallet,
endpoint policy and durable journal. The generic C ABI has no checked-reply
constructor for a custom JavaScript chain or wallet adapter. This package does
not qualify a production Node host.

## Propose maintenance for an outside owner

`authorizeNativeMaintenance` replaces a verifier or locks the contract without
giving the owner key to JavaScript. Call it from a Node worker with a restored
target and the current state token.

```js
const client = await authorizeNativeMaintenance({
  target, state, action: {kind: "lock"}, ttl, profile, contractAddress,
  authorize: proposal => askOwner(proposal), clientDescriptor, setup
}, signal)
const receipt = await nativeMaintenanceAttempt({
  client, localnet, profile, attemptId, contractAddress, approve, checkpoint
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
and SRS pins, the initial state and the authorized provider context. See
[ProofOptions](proof.d.mts) and the [K7 replay](tests/proof-replay.mjs).
Pass the returned host and transport to the
[portable caller](../typescript/test/proof/app.ts). Always await `close()`
in a finally block.

The proof adapter supports typed witness calls without ledger returns. Each
attempt runs on a dedicated worker. The worker authenticates the bundle before
requesting witness values. Native handles, staged writes and proof material
stay there. Only the requested arguments and correlation fields go to host
callbacks. The result exposes the verified public intent. No signing, funding,
submission or private state commit occurs.

The host admits two live workers. Abort rejects the caller and drops late
replies. A synchronous Rust call already running finishes before cleanup.
Closing the host waits for all workers to release their handles and exit.

From the repository root, set NOCTIUM_REPLAY_FIXTURE to the absolute root of
the K7 replay fixture used by localnet-replay.mjs. Set NOCTIUM_RUNTIME to the
absolute path of the library built below, using the platform library suffix.

```sh
lake build noctium
npm ci --prefix sdk/typescript
cargo +1.100.0 rustc --locked --manifest-path runtime/Cargo.toml --lib \
  --no-default-features --features localnet,zkir-321 --crate-type cdylib
sdk/node/tests/proof-replay.sh
```

The replay generates a fresh Lean client, compiles the shared caller under
strict TypeScript, checks callback ordering and main thread progress, rejects
tampering and stale replies, and exercises cancellation beyond the registry
capacity. The test runs offline with the fixture and library in place.
