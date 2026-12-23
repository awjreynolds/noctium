# Browser proof worker

Use a browser with module workers, WebAssembly, secure random bytes and
structured cloning. Serve the application from HTTPS or loopback. The test
uses a static loopback server and a test verdict endpoint. The worker runs
the local prover in Rust WASM. No Node runtime, wallet, proof service or
transaction provider participates.

Build the WASM module with `bash sdk/web/package.sh NEW_WEB_DIRECTORY`.
Copy `proof.mjs`, `proof.d.mts` and `proof-worker.mjs` next to the generated
`noctium_witness.js` and WASM file. Map `@noctium/sdk` to the built shared
SDK. Pass the generated binding, independent manifest and SRS pins, manifest
bytes, payload bytes in manifest order, SRS bytes, initial state and
authorized provider context to `openProofHost`. See [ProofOptions](proof.d.mts).
Keep private state in the host. Supply only the invocation inputs and witness
replies needed for this proof. The host receives the declared callback
arguments and correlation fields. Staged writes stay in the worker.

Pass the host and transport to the [same caller as Node](../typescript/test/proof/app.ts).
Each invocation owns a worker. Abort terminates the worker and ignores late
provider replies. Await `close()` to stop all active workers. This adapter
supports proof-only witness entrypoints without ledger returns. Signing,
funding, submission, transaction recovery and durable commits require
separate host services.

## Propose maintenance for an outside owner

`authorizeBrowserMaintenance` in the [transaction adapter](transaction.mjs)
replaces a verifier or locks a contract without giving the owner key to the
page or its workers. Call it from a module worker with a restored target and
the current state token. The main thread is refused with
`unavailable_capability`.

```js
const client = await authorizeBrowserMaintenance({
  target, state, action: {kind: "lock"}, ttl, profile, contractAddress,
  authorize: proposal => askOwner(proposal), clientDescriptor, setup
}, signal)
const receipt = await browserMaintenanceAttempt({
  client, profile, attemptId, contractAddress, approve, checkpoint, journal, provider
}).submit()
```

`target` is a `BrowserContractTarget` and `state` comes from a finalized
client's `takeState()`. The application supplies `journal` and `provider`. Keep
the journal durable on the page's origin. The provider funds, seals, broadcasts
and observes. It never needs the owner key.

`ttl` is a Unix time in seconds. `authorize` receives a frozen proposal and
returns the canonical tagged signature over `proposal.signingBytes`. Returning
`undefined` refuses. The owner should derive or check the bytes independently
before signing. Rust in the WASM module derives the update again and accepts
only the current authority's signature. It draws its own randomness.

The signature covers only the address, updates and counter. The displayed
state digests, verifier changes and TTL are for information. A signature made
before an ordinary call still applies after it. The TTL is not an expiry.
Anyone holding the signature can reuse it with a new TTL until the counter
moves. Cancelling, aborting or denying funding after signing does not revoke it.

A refused signature throws `signing_refused` and leaves the state token usable.
An accepted signature consumes the token. The checkpoint runs before the
broadcast. After a lost acknowledgement, open
`target.recoverMaintenance(transactionId, clientDescriptor, recoveryContext)`
in a fresh worker. Pass it to `browserAttempt` with `event: "Maintain"` and call
`recover(transactionId)`. The recovered client observes and commits. It cannot
submit. The browser has no equivalent of Node's `submitPreparedMaintenance`.

To restore a contract deployed with a staged verifier, add
`stagedVerifier: {prior: {trustedManifestSha256}, bootstrapKeyHex}` to the
descriptor for `BrowserContractTarget.restoreDeployment`. Append the prior
bundle's manifest and payloads after those of the operations. The bootstrap
key is the public key fixed at deployment.

The [upgrade guide](../../docs/development/staged-verifier-upgrade.md#propose-and-submit-from-a-browser)
describes the Chrome check.

## Run the Chrome proof check

From the repository root, set CHROME to the Chrome executable and
NOCTIUM_REPLAY_FIXTURE to the same absolute K7 fixture root as the Node
replay. Use wasm-bindgen 0.2.130, the wasm32-unknown-unknown Rust target,
and WebAssembly-capable clang and llvm-ar on PATH.

```sh
lake build noctium
npm ci --prefix sdk/typescript
sdk/web/tests/proof-replay.sh
```

The check builds fresh WASM and Lean bindings. Chrome loads the strict
TypeScript caller through an import map. The check requires a verified
public intent, five callbacks in order, cancellation, tampered artifact
rejection and rejection of a reply from another attempt. The test fixture
supplies read-only callback responses. No private data persists.
