# Pinned Jubjub scalar serialization probe

Issue [#1895](https://github.com/awjreynolds/noctium/issues/1895) retains the smallest pinned Compact wrapper for `serialize<JubjubScalar, 32>`. Compact 0.36.1 (`7fa3a117c`, 2026-11-11) exits 254 in `check-types/Linlined` at `compiler/circuit-passes/check-types-Linlined.ss` line 250, character 22. The downstream diagnostic says `cannot cast from JubjubScalar to Bytes<32>`. The compiler creates no output directory or fresh artifacts for this wrapper. The analogous `Secp256k1Scalar` wrapper compiles. Compact Runtime 0.21.0 encodes scalar 7 as `07` followed by 31 zero bytes in the control.

The selected-profile native source accepts typed JubjubScalar 7, serializes it to 32 bytes, then deserializes those same bytes. The native return is the same `07` plus 31 zero bytes and typed JubjubScalar 7. The source emitted one native entrypoint relation. The locked Rust check passed and rejected a changed public transcript output field against the original relation. Jubjub differential equivalence remains open.

| Artifact | SHA-256 |
| --- | --- |
| Lean source | `e3591d7bfae34dd054bd635e43047f1c1373f539b478c4c06e2c74518ea7436c` |
| failing Compact wrapper | `acb250c6208732a69b873aecb913a68f86bf658124e082c66cff8667c67baa21` |
| passing Compact scalar control | `ef33a2751257bfb8a98ebe1e7a30608d1201b755e18a794ea4b66adba598071b` |
| selected native Impact plan | `1488c3d9854d40ad4ed91c4349103c5a720965692fe59dc96f40c9cff77ec18e` |
| selected native ZKIR | `d9c87be393d41e218cdbd3c5de5f7ed522cdc08c06d88dbdd8dc05bce3f1e61d` |

The replay used compiler base `15098d9a5e7a78226bda872143c8189483d22d81` with Lean 4.35.0, Rust 1.100.0, Ledger 9.1.0.1, and ZKIR 3.2.1. Set `COMPACTC_0361` and `COMPACT_RUNTIME_0210` to the absolute paths to the pinned compiler executable and runtime package directory. Run from the repository root in Bash. The recipe uses the main Git checkout for shared caches by default.

```bash
set -eu
: "${COMPACTC_0361:?Set COMPACTC_0361 to the pinned Compact executable}"
: "${COMPACT_RUNTIME_0210:?Set COMPACT_RUNTIME_0210 to the pinned Compact Runtime package directory}"
NOCTIUM_SHARED_ROOT="${NOCTIUM_SHARED_ROOT:-$(
  dirname "$(git rev-parse --path-format=absolute --git-common-dir)"
)}"
export CARGO_HOME="${CARGO_HOME:-$NOCTIUM_SHARED_ROOT/build/toolchains/cargo}"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$NOCTIUM_SHARED_ROOT/runtime/target}"
export RUSTUP_HOME="${RUSTUP_HOME:-$NOCTIUM_SHARED_ROOT/build/toolchains/rustup}"
export PATH="$CARGO_HOME/bin:$PATH"
export LAKE_CACHE_DIR="${LAKE_CACHE_DIR:-$NOCTIUM_SHARED_ROOT/.lake/artifact-cache}"
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
mkdir -p "$PWD/build/experiments"
scratch=$(mktemp -d "$PWD/build/experiments/1895-jubjub-scalar-serialize.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
lake build noctium Noctium:shared
node tests/compact/jubjub-scalar-serialize-probe.mjs \
  "$COMPACTC_0361" "$COMPACT_RUNTIME_0210"
lake env lean tests/JubjubScalarSerializeProbe.lean
./.lake/build/bin/noctium compile tests/JubjubScalarSerializeProbe.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger \
  --output "$scratch/native"
NOCTIUM_JUBJUB_SCALAR_SERIALIZE_DIR="$scratch/native" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked --offline \
  --no-default-features --features zkir-321 \
  --test jubjub_scalar_serialize_probe \
  native_jubjub_scalar_typed_encode_decode_keeps_exact_wire -- --ignored --exact
python3 scripts/check-compact-capability-register.py
```

To check the source inventory, run this separate command block with the pinned Compact source.

```bash
set -eu
mkdir -p "$PWD/build/experiments"
inventory_scratch=$(mktemp -d "$PWD/build/experiments/1895-jubjub-inventory.XXXXXX")
trap 'rm -rf -- "$inventory_scratch"' EXIT
git clone --depth 1 --filter=blob:none --branch compactc-v0.36.1 \
  https://github.com/LFDT-Minokawa/compact.git \
  "$inventory_scratch/compact-source"
python3 scripts/check-compact-source-inventory.py \
  --compact-source "$inventory_scratch/compact-source"
```

Retest the failing Compact wrapper when the repository pins a newer exact compiler.
