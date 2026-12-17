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
