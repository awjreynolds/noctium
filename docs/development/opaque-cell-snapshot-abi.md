# OpaqueBytes Cell snapshot getter

This page describes a historical run with Compact 0.36.1 on
[an earlier target](../guide/README.md#the-target-profile). Its commands require the
original tool and target versions. The page does not report a current-target result.

Issue [#1873](https://github.com/awjreynolds/noctium/issues/1873) records one scoped `C-ADT-CELL-READ` case. The existing `OpaqueCells.lean` source emits `store` and `readBytes` native operations. The pinned Compact `OpaqueCells.compact` runner checks typed empty `Opaque<"Uint8Array">` and `[0,1,255]` Cell values. The new native replay uses the same values in tagged snapshots produced from checked source operations.

The C `noctium_ledger_cell_get` result for the empty snapshot is `{"abiVersion":1,"kind":"cell","value":{"kind":"opaqueBytes","values":[]}}`. After the checked `store` operation writes `[0,1,255]`, the getter returns `{"abiVersion":1,"kind":"cell","value":{"kind":"opaqueBytes","values":[0,1,255]}}`. `readBytes` returns the same typed bytes and preserves the exact tagged snapshot bytes.

The negative snapshot uses the same `[0,1,255]` FAB atom with `Bytes{length:3}` alignment instead of `Compress`. Tagged serialization succeeds, but the getter returns `INVALID_ARGUMENT` (status 1) and no result token. A changed trusted SHA-256 digest of the valid populated snapshot also returns `INVALID_ARGUMENT` and no result token. The existing synthetic OpaqueString getter control in `collection_reads.rs` passed with the same native profile.

Artifact digests from this historical run are omitted.


Reproduce with Compact 0.36.1, Runtime 0.21.0, Lean 4.35.0, Rust 1.100.0 and the selected Ledger 9.1.0.1 / ZKIR 3.2.1 profile. Set `COMPACTC_0361` and `COMPACT_RUNTIME_0210` to the pinned compiler and runtime package paths. Run from the repository root:

```sh
node tests/compact/opaque-cells.mjs "$COMPACTC_0361" "$COMPACT_RUNTIME_0210"
lake env lean tests/OpaqueCells.lean
./.lake/build/bin/noctium compile tests/OpaqueCells.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger \
  --output build/experiments/1873-opaque-cells
cd runtime
NOCTIUM_OPAQUE_CELLS_DIR=../build/experiments/1873-opaque-cells \
  cargo test --locked --offline --no-default-features --features zkir-321 \
  --test opaque_cells opaque_root_cells_round_trip_and_bind_compress_values -- --ignored
cargo test --locked --offline --no-default-features --features zkir-321 \
  --test collection_reads pinned_cell_get_decodes_scalar_record_u128_and_opaque_values
```

The local comparison checks the source-emitted relation and C snapshot ABI. It does not add a funded proof or change the compiler or runtime implementation.
