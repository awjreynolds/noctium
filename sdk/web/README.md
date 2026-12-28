# Browser proof worker

[What to back up before the first call](../backup.md)

Use a browser with module workers, WebAssembly, secure random bytes and
structured cloning. Serve the application from HTTPS or loopback. The test
uses a static loopback server and a test verdict endpoint. The worker runs
the local prover in Rust WASM. No Node runtime, wallet, proof service or
transaction provider participates.

Build the WASM module with `bash sdk/web/package.sh NEW_WEB_DIRECTORY`.
Copy `proof.mjs`, `proof.d.mts` and `proof-worker.mjs` next to the generated
`noctium_witness.js` and WASM file. Map `@noctium/sdk` to the built shared
SDK. Pass the generated binding, independent manifest and SRS pins, manifest
bytes, payload bytes in manifest order, SRS bytes, initial state,
authorized provider context and a function that reads the chain's
[current ledger parameters](../typescript/README.md#install-the-private-proof-sdk) to
`openProofHost`. See [ProofOptions](proof.d.mts).
Keep private state in the host. Supply only the invocation inputs and witness
replies needed for this proof. The host receives the declared callback
arguments and correlation fields. Staged writes stay in the worker.

Pass the host and transport to the [same caller as Node](../typescript/test/proof/app.ts).
Each invocation owns a worker. Abort terminates the worker and ignores late
provider replies. Await `close()` to stop all active workers. This adapter
supports proof-only witness entrypoints without ledger returns. Signing,
funding, submission, transaction recovery and durable commits require
separate host services.

## Choose a witness operation

Use `AuthenticatedWitness.advanceTransaction()` for every step before
`prepareProof()`, including retries. Rust returns only `abiVersion` and
`status` on completion. The proof uses the source result inside WASM.
A proved call with declared returns exposes those values separately through
`privateCallResult()`. Keep those bytes and `privateRequest()` in the trusted
host and clear the buffers after use.

Use `advance()` only to evaluate a fresh witness and read its private result.
The first step fixes the choice for the invocation. Evaluation refuses
proof preparation. Retained calls always use `advanceTransaction()`.

The [fresh transaction check](tests/fresh-transaction.mjs) runs as a module
page beside the browser replay assets, with the development ledger parameters
served as `chain.params`. Serve the directory on loopback with a POST endpoint
at `/result`. The check starts deployment up to the snapshot request, stops
the worker after a test checkpoint write and verifies the digest in a new
worker. A ledger run must still confirm submission and finality.

## Propose maintenance for an outside owner

`authorizeBrowserMaintenance` in the [transaction adapter](transaction.mjs)
replaces a verifier or locks a contract without giving the owner key to the
page or its workers. Call it from a module worker with a restored target and
the current state token. The main thread is refused with
`unavailable_capability`.

The package does not export `transaction.mjs` yet. Import it by file path, for
example `./node_modules/@noctium/sdk/web/transaction.mjs`.

```js
const client = await authorizeBrowserMaintenance({
  target, state, action: {kind: "lock"}, ttl, profile, contractAddress,
  authorize: proposal => askOwner(proposal), clientDescriptor, setup
}, signal)
const {intentSha256} = JSON.parse(new TextDecoder().decode(client.status()))
const receipt = await browserMaintenanceAttempt({
  client, profile, attemptId, contractAddress, networkId, maxDust, intentSha256, approve, checkpoint, journal, provider
}).submit()
```

`target` is a `BrowserContractTarget` and `state` comes from a finalized
client's `takeState()`. The application supplies `journal` and `provider`. Keep
the journal durable on the page's origin. The provider funds, seals, broadcasts
and observes. It never needs the owner key.

Call `target.checkKeys(parameters, k, sha256)` once before a deployment or a verifier
insertion. Rust makes the keys of every operation again from its circuit and
compares them with the bundles. Without it, both are refused. A page that only
calls an existing contract does not need it.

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
describes the Chrome check. It needs new evidence on Ledger 10.

## What the provider is trusted for

`browserAttempt` compares each funding or signing request with the options you
pass. Supply `profile`, `attemptId`, `contractAddress`, `intentSha256`, `networkId` and
`maxDust`. A call also needs `event: "Call"` and its `entrypoint`. `approve`
receives a frozen copy of those fields with the request ID, operation and
capability. `maxDust` is the policy's fee limit in atomic DUST, not a quote.

The approval request omits call arguments and constructor arguments for a deployment.
Your application must show the user those values from a source it trusts.

Save `proveTransaction`’s `intentSha256` with the inputs shown to the owner.
The WASM proof exposes `intentSha256()` and `deploymentIntentSha256()`.
For a standalone deployment or maintenance client, read `intentSha256`
from the initial `status()` JSON. Pass the matching digest as the third
argument of `client.complete` for both wallet replies.
A missing digest gives `missing_intent_sha256`. A malformed or different
digest gives `intent_sha256_mismatch`. See the [approval rules](../typescript/README.md).

Rust in the browser has no connection to a node. It believes the application's
`provider` for the statements below. The [reply table](../typescript/README.md#who-checks-each-host-reply)
compares every reply with the Node adapter.

- Finality. An `observed` reply with status `finalized` supplies the receipt
  that permits the private commit. Rust checks its transaction, contract, event
  and network against the submitted transaction. It cannot check that the
  block was finalized. The receipt's finality is reported by your provider and
  checked for consistency.
- Expiry. An `observed` reply with status `expired` says that the attempt's time
  to live passed and no finalized block holds it. Rust checks the reported range
  and time, but it cannot check that the blocks lack the attempt. The step
  therefore throws `reported_expired`, which is not final. The transaction may
  still land. Never send a replacement on this evidence. A later `finalized`
  reply is still accepted. The status `rejected` is refused.
- Other outcomes. The statuses `merged`, `superseded` and `failedInPart` end the
  step as `included_elsewhere`, `state_superseded` and `failed_in_part`. Each is
  only the relay's report. Rust compares the evidence with its own transaction.
  It cannot check that the block is final, that the ledger applied the
  transaction, or that the reported contract state is the chain's own. The journal
  keeps the attempt as submitted, and a later `finalized` reply is still accepted.
  Never send a replacement before you have checked a node that you trust.
- Partial acceptance. The status `partial` also ends the attempt as
  `failed_in_part`. Rust records that one permanently in the journal on the
  relay's word alone. No later reply corrects it, even when the report was wrong.
  Check a node that you trust before you act on it.
- Conflicts. `conflicted` means that the relay reported finality, and then your
  private store held another revision than the call was prepared on. The call took
  effect, but none of its private writes was applied. Never repeat it. Read the
  contract state and reconcile the private state.

The [reply table](../../docs/development/web-witness-sdk.md#reply-to-an-observation)
lists the exact fields. When the evidence is incomplete, reply `pending`.

A refusal from a transaction pool or relay proves nothing. Another node may
already hold the same bytes. A `submitted` reply with status `rejected` counts
as `uncertain`, and `submit` throws `uncertain` with the attempt ID. Keep the
journal and recover that attempt. Never build a replacement transaction.

Answer `journal.load.v1` with `{kind: "absent"}` when the journal was read and
holds no such attempt. `recover` then throws `no_record`. Throw for any other
journal failure, so the attempt stays `uncertain`. The
[SDK README](../typescript/README.md#respond-to-an-attempt-that-has-its-own-outcome)
lists the response to each outcome.

An exception from a witness callback or a provider reaches the application
only as a fixed error code. Log the original error inside the callback.
A witness value that cannot be serialized, or that Rust refuses, gives
`invalid_reply`.

`free()` always drops the WASM client. Call `detachable()` first. If it returns
false, send `reload` and answer its `journal.load.v1` request. The journal
record stays the only way back to an attempt that was dropped.

## Run the Chrome proof check

From the repository root, set CHROME to the Chrome executable and
NOCTIUM_REPLAY_FIXTURE to the same absolute ScalarWitness fixture root as the Node
replay. Use wasm-bindgen 0.2.130, the wasm32-unknown-unknown Rust target,
and WebAssembly-capable clang and llvm-ar on PATH.

```sh
lake build noctium
npm ci --prefix sdk/typescript --ignore-scripts
sdk/web/tests/proof-replay.sh
```

The check builds fresh WASM and Lean bindings. Chrome loads the strict
TypeScript caller through an import map. The check requires a verified
public intent, five callbacks in order, cancellation, tampered artifact
rejection and rejection of a reply from another attempt. The test fixture
supplies read-only callback responses. No private data persists.
