# WebAssembly witness SDK for TypeScript

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.
Steps that run a ZKIR 3.2 tool or checker do not accept current output.

Noctium's browser package executes Lean-generated witnesses and produces locally verified Midnight call proofs in a dedicated Web Worker. It ships an ES module, TypeScript declarations and a WebAssembly module. The application owns provider calls and private storage. [Control ABI](../../runtime/include/noctium_control.h)

## Build the browser package

Install Rust 1.100.0, the matching `wasm32-unknown-unknown` target, wasm-bindgen CLI 0.2.130, Python 3 and LLVM's WebAssembly-capable `clang` and `llvm-ar`. Set `CC_wasm32_unknown_unknown` or `AR_wasm32_unknown_unknown` if those tools use different executable names. The build uses the same locked runtime as the mobile SDKs. [Rust target](https://doc.rust-lang.org/stable/rustc/platform-support/wasm32-unknown-unknown.html) · [wasm-bindgen web deployment](https://wasm-bindgen.github.io/wasm-bindgen/reference/deployment.html)

```sh
rustup target add --toolchain 1.100.0 wasm32-unknown-unknown
bash sdk/web/package.sh build/noctium-web
```

## Run a witness

Serve the generated files together. Pass the compiler's `--emit control` output with the invocation inputs and registered host capabilities in the version-one begin envelope.

```ts
import init, { WitnessSession } from "./noctium_witness.js"

await init()
const witness = new WitnessSession(new TextEncoder().encode(JSON.stringify(beginEnvelope)))
try {
    const step = witness.advance()
    // Dispatch each pending provider request and resume until completion.
} finally {
    witness.free()
}
```

The step data and replies are UTF-8 JSON in `Uint8Array` values. Read the separate private provider arguments and staged values through `privateRequest()`. Pass the exact correlated response to `resume(reply, true)` for a typed reply. Use `false` for a v1 reply. The adapter throws the numeric Control ABI status on rejection. `cancel()` invalidates a pending request. `close()` releases the native session, and `free()` releases the WebAssembly object. Keep private bytes and decoded provider data inside your trusted application.

## Prove a ledger call

Use `AuthenticatedWitness` with the exact manifest bytes and its payloads in manifest order. Build the descriptor from independently trusted pins, including `abiVersion: 1`, `profile: "midnight-ledger-10-zkir-4.0.0-rc.2"`, `trustedManifestSha256`, `proofParametersSha256`, `k` and `ttl` in Unix seconds. Source the digests independently of a server serving the bundle or SRS. The initial state uses `{"state":{...}}`. The begin envelope contains `abiVersion`, `inputs` and `hostContext`. The selected bundle supplies the witness plan. `chainParameters` holds the current ledger parameters of the chain that will run the call, in tagged Ledger 10 encoding. Read them again for each attempt. Empty or malformed bytes give status 8. If the chain later holds other parameters, the call is refused with `noctium_client_ChainParametersChanged` before funding. A change of the fee prices alone is accepted. [Build an entrypoint bundle](portable-artifacts.md#build-and-use)

```ts
const witness = new AuthenticatedWitness(descriptor, manifest, payloads, chainParameters, srs, state, begin)
try {
    // Drive advance(), privateRequest() and resume(reply) with typed provider replies.
    // After the witness session reports completion:
    const proof = witness.prepareProof()
    try {
        const proved = await proof.proveLocally()
        try {
            const publicIntent = proved.publicIntent()
            // Return the public projection from the worker if the app needs it.
        } finally {
            proved.free()
        }
    } finally {
        proof.free()
    }
} finally {
    witness.free()
}
```

Preparing a proof consumes the completed witness session. The worker uses Web Crypto entropy, runs the native prover and verifies against the frozen statement. The public intent contains the commitment to the private binding value. Proof generation alone does not establish submission. See the [transaction limits](#submit-and-recover-a-browser-proved-call).

## Reproduce the browser test

```sh
.lake/build/bin/noctium compile tests/WitnessSource.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit control --output build/web-witness-plans
cp sdk/web/tests/{browser-localnet.ts,witness-smoke.ts,witness-smoke.html} build/noctium-web/
cp build/web-witness-plans/TypedWitness.scalarHost.control.json build/noctium-web/plan.json
tsc --strict --target ES2022 --module ES2022 --moduleResolution bundler \
  --lib ES2022,ESNext.Disposable,WebWorker build/noctium-web/witness-smoke.ts
python3 -m http.server --bind 127.0.0.1 --directory build/noctium-web 8080
```

Open `/witness-smoke.html` on the loopback server. The page reports a passing result with five callbacks and result 14.

For the proof test, compile the same source with `--emit ledger --emit witness --emit control`. Assemble the `TypedWitness.ScalarWitness.claim` entrypoint with [`prepare-qualification.py`](../../sdk/typescript/test/prepare-qualification.py). Place the bundle under `build/noctium-web/bundle/`, the public K9 proof parameters in `build/noctium-web/srs`, a copy of [`development.params`](../../runtime/tests/fixtures/ledger-parameters/development.params) in `build/noctium-web/chain.params` and the pinned descriptor in `build/noctium-web/target.json`. Open `/witness-smoke.html?proof=1`. Use the published synthetic inputs from the test.

The [WASM target test](../../runtime/web/tests/retained-target.mjs) generates and verifies the same K9 proof in Node, without a browser.

The measurements below are from Ledger 9 and ZKIR 3.2.1. TypeScript 5.9.3 checked the generated declarations. Chrome 157.0.8103.79 produced and verified the K7 proof in 380 ms in one local worker run, excluding preparation and loading. The public projection was 4,126 bytes. The test rejected a modified control payload, a mismatched binding under recomputed fixture pins, a crossed callback reply and an incomplete witness. The separate control case checked cancellation and its input limit.

The size-optimized module measured 13,212,519 bytes raw and 2,158,023 bytes gzip-compressed. The same proof-enabled development build measured 36,549,903 bytes raw and 4,014,271 bytes gzipped. [TypeScript browser test](../../sdk/web/tests/witness-smoke.ts) · [Browser and Rust recovery check](https://github.com/awjreynolds/noctium/issues/1657)

### Replay a nested Either argument

Use the same `CompositeEitherInput.echoNested` program and public test
cases as the [Compact and Rust comparison](typed-witnesses.md#either-arguments-with-a-nested-maybe).
The browser generator compiles the program to a typed host-control plan
for the existing `WitnessSession` API.

```sh
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/web-nested-either.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
lake build noctium Noctium:shared
bash sdk/web/package.sh "$scratch/web"
lake env lean -o "$scratch/CompositeEitherInput.olean" tests/CompositeEitherInput.lean
lake env env LEAN_PATH="$scratch:$PWD/.lake/build/lib/lean" lean --run \
  sdk/web/tests/NestedEitherControl.lean > "$scratch/web/nested-either-control.json"
cp tests/compact/composite-either-nested-maybe-cases.json "$scratch/web/nested-either-cases.json"
cp sdk/web/tests/{browser-localnet.ts,witness-smoke.ts,witness-smoke.html} "$scratch/web/"
tsc --strict --target ES2022 --module ES2022 --moduleResolution bundler \
  --lib ES2022,ESNext.Disposable,WebWorker "$scratch/web/witness-smoke.ts"
python3 -m http.server --bind 127.0.0.1 --directory "$scratch/web" 8080
```

Open `http://127.0.0.1:8080/witness-smoke.html?nestedEither=1`. The
worker echoes the left arm and both Maybe tags on the right. The typed
echo retains the inactive payloads 255 and 17 and the present zero. The
session constructor rejects the string tag and the UInt8 payload of 256
with Control ABI status 1 before any operation result. The page reports
three accepted cases and two rejections at session startup. This test
covers the typed host boundary in the browser.

The recorded run used Lean 4.35.0, Rust 1.100.0 with
`wasm32-unknown-unknown`, LLVM 22.1.5, wasm-bindgen CLI 0.2.130,
TypeScript 5.9.3 and headless Chrome 158.0.8127.88.


## Submit and recover a browser-proved call

This version refuses a fresh browser transaction with `AuthenticatedWitness` because the reply carries a result which must stay private. Node accepts the same operation.

For a retained contract, use `BrowserProvedCall.startCallClient(descriptor)` to
transfer the proved call and its source witness runtime into the native transaction driver.

- Use `command()` and `poll()` to advance an attempt. Read the pending request
  with `request()` and reply with `complete(requestId, reply)`.
- Keep `privateRequest()` and `recoveryContext()` in the application's trusted
  storage and provider domain. Use `transactionRequest()` for the exact public
  submit or observe binding. Funding and sealing each require approval.
- Persist journal records with their expected revisions before acknowledging.
  Save the transaction ID outside the journal before submission. After a worker
  restart, call `BrowserClient.recover(descriptor, context, transactionId)`. Any
  other transaction in the journal ends the first step with
  `noctium_client_Identity`. The driver loads the stored attempt and validates the finalized receipt
  against the original contract, transaction and predicted state bytes before
  committing the staged private writes.
- Reply `{kind: "absent"}` to `journal.load.v1` when the journal holds no such
  attempt. The step then ends with `noctium_client_NoRecord`.

### Reply to an observation

Reply to `chain.observe.v1` with `{kind: "observed", status, ...}`. Every status
except `pending` needs exactly the listed fields. A reply with a missing or extra
field is refused, and the request stays open.

| `status` | Fields | Result of the step |
| --- | --- | --- |
| `pending` | none | No final outcome is known. The step ends without an error. |
| `finalized` | `receipt` | The client accepts the attempt. |
| `partial` | `receipt`, `segments`, `entrypoint` | The client accepts the checkpoint. |
| `merged` | `transaction`, `inclusion` | `noctium_client_IncludedElsewhere` |
| `superseded` | `receipt` | `noctium_client_StateSuperseded` |
| `failedInPart` | `receipt` | `noctium_client_FailedInPart` |
| `expired` | `absence` | `noctium_client_ReportedExpired` |

- `transaction` is the hex of the other sealed transaction. `inclusion` has
  `chain`, `blockHash`, `height`, `finalizedHash` and `finalizedHeight`.
- `absence` has `chain`, `afterHeight`, `finalizedHash`, `finalizedHeight` and
  `blockTime`. `afterHeight` is the value from `transactionRequest()`. The other
  three name the last block that the relay read. It can stop at the first finalized
  block that is more than 30 seconds past the time to live. `blockTime` is in whole
  seconds. The chain's own timestamp is in milliseconds, so divide it by 1000.
- `pending` also covers a copy of the transaction that is in a block without a ledger
  outcome. Such an attempt can stay pending after its time to live.

The client checks each reply against its own transaction. A merged transaction
must hold the exact contract intent in other bytes. A superseded receipt must match
in everything except a contract state. An expiry must cover the range from the
attempt's own snapshot, and its block time must be more than 30 seconds past the
time to live. The client refuses a block time that is more than 60 seconds ahead of
the browser clock. Evidence that does not match leaves the attempt uncertain. A
`failedInPart` receipt whose contract states all equal the predicted ones also leaves
it uncertain, because those states describe a full success. A call with a checkpoint
stays uncertain after `failedInPart`, because the client cannot check the relay's
replay.

### A relay's expiry is not final

`noctium_client_ReportedExpired` means that the relay reports this attempt expired.
The transaction may still land. The client records nothing, keeps the attempt open,
and accepts a later `finalized` reply with the exact receipt. Only a client with its
own chain adapter can end an attempt as `Rejected`.

Do not send a replacement call on this report alone. If the first transaction lands
after all, both calls take effect. A payment is then made twice. Check a second node
that you trust before you replace the call.

`noctium_client_FailedInPart` has the same risk. The relay reports that the call
failed in part, and that the fee and everything before the checkpoint already took
effect. Read `guaranteedPartApplied` in the step status, the contract state and the
balances, and do not repeat the call blindly.

`noctium_client_IncludedElsewhere` and `noctium_client_StateSuperseded` are also only
the relay's report. The client records nothing for these three outcomes and accepts a
later `finalized` reply with the exact receipt. Check a node that you trust before you
replace or repeat the call.

### What the client cannot check

A `partial` reply is recorded permanently. The journal then holds phase
`PartiallyAccepted`, and no later reply can correct it. The client checks that the
receipt matches the checkpoint that it predicted. It cannot check that the chain
holds that result, so the record rests on trust in the relay.

The client trusts the relay for the rest, as it does for a finalized receipt. It
cannot check that the reported blocks exist and are final, that the ledger applied the
merged transaction, that the contract states and outcomes are the chain's own, or that
no block in the range of an `absence` holds the attempt. A dishonest relay can
therefore report any of these outcomes for a transaction that has another one.

This includes acceptance. The client commits a private write only for a receipt that
matches the predicted state exactly. But `transactionRequest()` gives the relay that
state as `expectedState`, so a dishonest relay can forge a matching `finalized`
receipt. The client then commits private state for a call that did not happen. Run the
relay as your own service, or compare it with a second node.

The localnet fixture uses IndexedDB for the journal and a separate loopback
Rust provider for the synthetic development wallet and chain. The browser
does not send journal or recovery data to the provider. The example requires
the isolated development genesis of node 3.0.0-beta.1, which is built from ledger
10.1.0.0-rc.0, and ZKIR 4.0.0-rc.2.

### Run the localnet fixture

Prepare the same proof-enabled bundle, SRS, target descriptor and TypeScript
smoke test as above. Add `client.json` to the web folder.

```json
{
  "abiVersion": 1,
  "policy": {
    "networkId": "undeployed",
    "genesis": "1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf",
    "specVersion": 3000000,
    "transactionVersion": 4,
    "profile": "midnight-ledger-10-zkir-4.0.0-rc.2",
    "maxDust": "10000000000000000000000"
  },
  "capabilities": {
    "chain": "localnet",
    "funding": "development",
    "signing": "approval",
    "journal": "browser"
  }
}
```

Start the pinned development node from the [localnet guide](../../scripts/localnet10/README.md).
Use a new chain for the smoke test. Set `NOCTIUM_LOCALNET_RPC` to its loopback
HTTP endpoint, `NOCTIUM_PARAMETERS` to the proving parameter cache and
`CHROME` to the Chrome executable.

```sh
cargo +1.100.0 build --locked --manifest-path runtime/Cargo.toml   --features localnet   --example browser_localnet_provider
python3 sdk/web/tests/run-localnet.py --web build/noctium-web   --provider runtime/target/debug/examples/browser_localnet_provider   --endpoint "$NOCTIUM_LOCALNET_RPC" --parameters "$NOCTIUM_PARAMETERS"   --chrome "$CHROME"
```

The replacement worker must load the submitted attempt, match the finalized state
byte for byte and commit the synthetic private value `cache/last = 14` once. A
declined signing request must leave the call unsubmitted and private state
unchanged. This run needs new evidence on Ledger 10.

### Recover through two browser workers

Use the same prepared `build/noctium-web/` bundle and local development node.
Refresh `target.json`'s expiry before a new run while retaining its trusted
manifest and proof parameter hashes.
The `--race` mode opens two workers with separate IndexedDB connections after
the original worker submits one authenticated K9 call. Worker A reaches a
finalized receipt before worker B starts. The page then releases both commit
commands together. Each worker checks the original sealed transaction digest,
predicted state and finalized receipt bytes. The IndexedDB journal records one
new private-state CAS receipt. The other worker reads the cached receipt or
reloads after a stale revision. The test also rejects a stale journal write and
forged receipt effects without changing private state.

```sh
python3 sdk/web/tests/run-localnet.py --web build/noctium-web \
  --provider runtime/target/debug/examples/browser_localnet_provider \
  --endpoint "$NOCTIUM_LOCALNET_RPC" --parameters "$NOCTIUM_PARAMETERS" \
  --chrome "$CHROME" --race
```

The suite `host-recovery` of the [long checks](long-checks.md#the-record-of-host-recovery) runs
it with [record-host-recovery.py](../../scripts/localnet/record-host-recovery.py). A failed race
fails the suite. [The kept run](../compatibility/host-run.json) has the counts of two workers.
