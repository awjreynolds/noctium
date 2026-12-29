# The Rust host

This program takes the two compiled files to a proof and a transaction. It reads no contract source and does not import the compiler. No theorem covers it.

A call passes through these files:

1. [artifacts.rs](src/artifacts.rs) reads the files and compares their digests.
2. [witness_execution.rs](src/witness_execution.rs) asks the application for private values.
3. [lib.rs](src/lib.rs) prepares the ledger instructions from the plan.
4. [assembly.rs](src/assembly.rs) builds the call.
5. [proof.rs](src/proof.rs) makes the proof and verifies it.
6. [client.rs](src/client.rs) sends the transaction and recovers after a lost reply.

| Part | Content |
| --- | --- |
| `src/` | The library and the small programs in `src/bin` |
| `include/` | C headers for other hosts |
| `web/` | The build for browsers (WASM) |
| `examples/` | Programs that run against a local network |
| `tests/` | Rust tests and their saved inputs |
| `Cargo.toml`, `Cargo.lock`, `rust-toolchain.toml` | Pinned Midnight packages and Rust version |

Run one suite with `cargo test --manifest-path runtime/Cargo.toml --locked --test structured_cells`.

## C buffer lifetime

A native call borrows its input bytes and output slots until the call returns.
The host keeps inputs readable and unchanged and gives the runtime exclusive
write access to outputs for the whole call, including on a worker thread.
The buffers must support access from another thread. The worker joins before
return. No pointer survives the call.

List each borrowed pointer in `ffi_guard!`. Only byte inputs and required or
optional 64-bit output pointers cross through `FfiPointer`. All other captures
must satisfy Rust’s `Send` bound directly.
