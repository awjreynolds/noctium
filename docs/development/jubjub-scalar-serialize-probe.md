# Pinned Jubjub scalar serialization probe

Issue [#1895](https://github.com/awjreynolds/noctium/issues/1895) retains the smallest pinned Compact wrapper for `serialize<JubjubScalar, 32>`. Compact 0.36.1 (`7fa3a117c`, 2026-11-11) exits 254 in `check-types/Linlined` at `compiler/circuit-passes/check-types-Linlined.ss` line 250, character 22. The downstream diagnostic says `cannot cast from JubjubScalar to Bytes<32>`. The compiler creates no output directory or fresh artifacts for this wrapper. The analogous `Secp256k1Scalar` wrapper compiles. Compact Runtime 0.21.0 encodes scalar 7 as `07` followed by 31 zero bytes in the control.

The selected-profile native source accepts typed JubjubScalar 7, serializes it to 32 bytes, then deserializes those same bytes. The native return is the same `07` plus 31 zero bytes and typed JubjubScalar 7. The source emitted one native entrypoint relation. The locked Rust check passed, and changing one public output field made the checker reject the relation. This is a native codec result and a pinned Compact compiler exception, not a Jubjub differential match.

| Artifact | SHA-256 |
| --- | --- |
| Lean source | `e3591d7bfae34dd054bd635e43047f1c1373f539b478c4c06e2c74518ea7436c` |
| failing Compact wrapper | `acb250c6208732a69b873aecb913a68f86bf658124e082c66cff8667c67baa21` |
| passing Compact scalar control | `ef33a2751257bfb8a98ebe1e7a30608d1201b755e18a794ea4b66adba598071b` |
| selected native Impact plan | `1488c3d9854d40ad4ed91c4349103c5a720965692fe59dc96f40c9cff77ec18e` |
| selected native ZKIR | `d9c87be393d41e218cdbd3c5de5f7ed522cdc08c06d88dbdd8dc05bce3f1e61d` |

The check ran from source revision `15098d9a5e7a78226bda872143c8189483d22d81`, with Lean 4.35.0, Rust 1.100.0, Ledger 9.1.0.1, and ZKIR 3.2.1. Set `COMPACTC_0361` and `COMPACT_RUNTIME_0210` to the pinned compiler and runtime package paths. Run from the repository root:

```sh
export NOCTIUM_SHARED_ROOT=/Users/awjre/Work/nightlean
export CARGO_HOME="$NOCTIUM_SHARED_ROOT/build/toolchains/cargo"
export CARGO_TARGET_DIR="$NOCTIUM_SHARED_ROOT/runtime/target"
export PATH="$NOCTIUM_SHARED_ROOT/build/toolchains/rustup/toolchains/1.100.0-aarch64-apple-darwin/bin:$PATH"
export LAKE_CACHE_DIR="$NOCTIUM_SHARED_ROOT/.lake/artifact-cache"
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
lake build noctium Noctium:shared
node tests/compact/jubjub-scalar-serialize-probe.mjs \
  "$COMPACTC_0361" "$COMPACT_RUNTIME_0210"
lake env lean tests/JubjubScalarSerializeProbe.lean
rm -rf -- build/experiments/1895-jubjub-scalar-native
mkdir -p build/experiments/1895-jubjub-scalar-native
./.lake/build/bin/noctium compile tests/JubjubScalarSerializeProbe.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger \
  --output build/experiments/1895-jubjub-scalar-native
NOCTIUM_JUBJUB_SCALAR_SERIALIZE_DIR="$PWD/build/experiments/1895-jubjub-scalar-native" \
  cargo test --manifest-path runtime/Cargo.toml --locked --offline \
  --no-default-features --features zkir-321 \
  --test jubjub_scalar_serialize_probe -- --ignored
python3 scripts/check-compact-capability-register.py
rm -rf -- build/experiments/1895-jubjub-scalar-native
```

The source inventory check additionally needs the pinned Compact source:

```sh
rm -rf -- build/experiments/1895-compact-source
git clone --depth 1 --filter=blob:none --branch compactc-v0.36.1 \
  https://github.com/LFDT-Minokawa/compact.git \
  build/experiments/1895-compact-source
python3 scripts/check-compact-source-inventory.py \
  --compact-source build/experiments/1895-compact-source
rm -rf -- build/experiments/1895-compact-source
```

Run from this checkout's root. `NOCTIUM_SHARED_ROOT` points to the host's main checkout and its shared build caches. Retest the failing Compact wrapper when the repository pins a newer exact compiler.
