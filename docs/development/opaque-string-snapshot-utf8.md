# OpaqueString Cell snapshot UTF-8 check

This page records a run with Compact 0.36.1 on
[an earlier target](../guide/README.md#the-target-profile). Its commands need the
revision of that run. Compact 0.38.0 gives the same results.

Issue [#1900](https://github.com/awjreynolds/noctium/issues/1900) adds one scoped `C-ADT-CELL-READ` C ABI check. The source-emitted `OpaqueCells.store` operation produces the populated state, and `OpaqueCells.readText` checks the same state through the native relation. The pinned Compact 0.36.1 runner supplies the matching empty and populated text values.

The C `noctium_ledger_cell_get` result is an empty `opaqueString` for the initial tagged snapshot. After `store`, it returns `é` followed by NUL and `λ`. The stored Compress atom is exactly `c3 a9 00 ce bb`, the UTF-8 encoding of that value. The existing ASCII synthetic OpaqueString getter remains a separate ABI control.

The negative fixture replaces the second text byte with `28`, yielding `c3 28 00 ce bb`. It retains the five-byte atom, Compress alignment, canonical tagged serialization, and expected snapshot length. The request uses the new snapshot's SHA-256 digest. The getter returns `INVALID_ARGUMENT` (status 1) and zero result token. A second request supplies the empty snapshot digest for the valid populated snapshot and independently returns `INVALID_ARGUMENT` with zero token.

| Artifact | SHA-256 |
| --- | --- |
| Lean source | `d7e988b4364be01412103f612b836e1f94f479ee90768ccc4bfea5212431de6e` |
| Compact source | `e071e89f59eec972df0bc51b297ae9d21d36895cc7807c7be0e1bcfabe9f3126` |
| selected `store` Impact plan | `c2f2f7ac22b978e5ba3bc1f254c6c2dc053a21306922089b5194bc3b022d5fc6` |
| selected `store` native ZKIR | `644cb7e79c1b5f375e124923f9f5a2c1693789ac28f2076062adefa523d5a528` |
| selected `readText` Impact plan | `07022852ad58dad33645ce94f19dbb863f59aa7fac5f6d7cc6a12e5870003076` |
| selected `readText` native ZKIR | `ee7377efa39c229d07398d84341fe0d69633280fd898777027ab8bd4caee94e7` |

The check ran from source revision `15098d9a5e7a78226bda872143c8189483d22d81`, using Compact 0.36.1 (`7fa3a117c`), Runtime 0.21.0, Lean 4.35.0, Rust 1.100.0, and the selected Ledger 9.1.0.1 / ZKIR 3.2.1 profile. Set `COMPACTC_0361` and `COMPACT_RUNTIME_0210` to those pinned tools. Run from the repository root:

```sh
NOCTIUM_SHARED_ROOT="${NOCTIUM_SHARED_ROOT:-$(
  dirname "$(git rev-parse --path-format=absolute --git-common-dir)"
)}"
export CARGO_HOME="${CARGO_HOME:-$NOCTIUM_SHARED_ROOT/build/toolchains/cargo}"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$(git rev-parse --show-toplevel)/runtime/target}"
export RUSTUP_HOME="${RUSTUP_HOME:-$NOCTIUM_SHARED_ROOT/build/toolchains/rustup}"
export PATH="$CARGO_HOME/bin:$PATH"
export LAKE_CACHE_DIR="${LAKE_CACHE_DIR:-$NOCTIUM_SHARED_ROOT/.lake/artifact-cache}"
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
lake build noctium Noctium:shared
node tests/compact/opaque-cells.mjs "$COMPACTC_0361" "$COMPACT_RUNTIME_0210"
lake env lean tests/OpaqueCells.lean
rm -rf -- build/experiments/1900-opaque-string-snapshot-utf8
mkdir -p build/experiments/1900-opaque-string-snapshot-utf8
./.lake/build/bin/noctium compile tests/OpaqueCells.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger \
  --output build/experiments/1900-opaque-string-snapshot-utf8
NOCTIUM_OPAQUE_CELLS_DIR="$PWD/build/experiments/1900-opaque-string-snapshot-utf8" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked --offline \
  --no-default-features --features zkir-321 \
  --test opaque_string_snapshot_ffi -- --ignored
cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked --offline \
  --no-default-features --features zkir-321 \
  --test collection_reads pinned_cell_get_decodes_scalar_record_u128_and_opaque_values
python3 scripts/check-compact-capability-register.py
rm -rf -- build/experiments/1900-opaque-string-snapshot-utf8
```

The recipe uses the main Git checkout for shared caches by default. Set `NOCTIUM_SHARED_ROOT` for a separate checkout, or set the cache variables individually. The local result covers the native checker and C snapshot ABI. No new funded proof or ledger transaction was run.
