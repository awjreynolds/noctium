# Wrapped Field sum narrowed to Uint<0..11>

This page describes a historical run with Compact 0.36.1 on
[an earlier target](../guide/README.md#the-target-profile). Its commands require the
original tool and target versions. The page does not report a current-target result.

Issue [#2018](https://github.com/awjreynolds/noctium/issues/2018) adds a focused `C-LANG-CAST` parity case. Pinned Compact 0.36.1 (2026-11-11) and Runtime 0.21.0 evaluate `(left + right) as Uint<0..11>` with Field modulus `52435875175126190479447740508185965837690552500527637822603658699938581184513`. The accepted pairs `(p−1,1)` and `(p−1,11)` return typed `0` and `10`. Pairs `(p−1,12)` and `(8,3)` each reject with `CompactError` and `11 is greater than 10`. The output bound is exclusive, so `10` is the maximum.

The paired Lean fixture compiles and evaluates the same four paths. Its selected Ledger 9.1.0.1 / ZKIR 3.2.1 relation contains Field addition, a four-bit check, and `less_than` against `0x0b`. The Rust test checks typed outputs, host rejection for both out-of-range sums, and the original relation's rejection of an in-range return changed from `10` to `9`. This is synthetic selected-profile evidence. No proof, funded call, or deployment was run.


Replay in Bash from the repository root with absolute paths to the pinned Compact compiler and installed runtime package.
Put the Rustup Cargo shim on `PATH` so `cargo +1.100.0` selects the pinned Rust toolchain.
The replay inherits optional cache settings such as `CARGO_HOME`, `RUSTUP_HOME`, `CARGO_TARGET_DIR`, and `LAKE_CACHE_DIR`.
Set `CARGO_NET_OFFLINE=true` if your Cargo cache already contains the locked dependencies and you want to run offline.

```bash
set -euo pipefail
: "${COMPACTC_0361:?set absolute Compact 0.36.1 executable path}"
: "${COMPACT_RUNTIME_0210:?set absolute Compact Runtime 0.21.0 package path}"
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/2018-field-wrapped-narrow-replay.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
node tests/compact/field-wrapped-narrow.mjs "$COMPACTC_0361" "$COMPACT_RUNTIME_0210" > "$scratch/compact.json"
cmp "$scratch/compact.json" runtime/tests/fixtures/field-wrapped-narrow/compact-0.36.1.json
lake build noctium Noctium:shared
lake env lean tests/FieldWrappedNarrow.lean
lake exe noctium compile tests/FieldWrappedNarrow.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --output "$scratch/native"
cmp "$scratch/native/FieldWrappedNarrow.narrow.impact.json" \
  runtime/tests/fixtures/field-wrapped-narrow/321/FieldWrappedNarrow.narrow.impact.json
cmp "$scratch/native/FieldWrappedNarrow.narrow.zkir" \
  runtime/tests/fixtures/field-wrapped-narrow/321/FieldWrappedNarrow.narrow.zkir
cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --test field_wrapped_narrow
```

At branch base `6a8064bf2266ff1192035b1bce585409243bc390`, the pinned Compact comparator passed four cases, Lean built 124 jobs and typechecked the fixture, selected emission produced one native entrypoint relation, and the focused Rust test passed 1/1. The Rust test reported host rejection `unsigned value outside declared type` for both invalid sums and rejected the changed typed return against the original relation. The source, oracle and selected artifacts matched their retained files at the time of the historical run.
