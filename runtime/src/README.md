# The library of the Rust host

The host takes compiled files to a proof and a transaction. It does not read contract source. No theorem covers it.

- The way of a call: [the runtime README](../README.md) names its files in order.
- The plan of a call and its operations: `plan.rs` and `plan/`.
- Circuits: `circuit.rs`. [circuit.md](circuit.md) explains its checks.
- Values and their bytes: `value.rs`, `scalars.rs` and `aggregates.rs`.
- Interfaces for other languages: the files with `ffi` in the name.
- A local network for tests: `localnet.rs`, only with the Cargo feature `localnet`.
- Programs: `bin/`. The largest has [its own README](bin/noctium-replay/README.md).

## Where to start

Read [artifacts.rs](artifacts.rs), then the files of a call in their order. Run one suite with `cargo test --manifest-path runtime/Cargo.toml --locked --test structured_cells`.

## What must not change alone

- `plan.rs` reads what [OperationJson.lean](../../Noctium/Backend/OperationJson.lean) writes.
- `scalars.rs` has the limits of [ScalarPolicy.lean](../../Noctium/ScalarPolicy.lean).
- `profile.rs` names the one native target. Its versions come from `midnight-releases.json`.
- A new test suite needs a job that runs it, or a line in the list. `python3 -B scripts/check-runtime-suites.py` tells you.
