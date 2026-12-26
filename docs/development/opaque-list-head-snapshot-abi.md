# OpaqueBytes List head snapshot getter

This page records a run with Compact 0.36.1 on
[an earlier target](../guide/README.md#the-target-profile). Its commands need the
revision of that run. Compact 0.38.0 gives the same results.

Issue [#1892](https://github.com/awjreynolds/noctium/issues/1892) records one scoped `C-ADT-LIST-HEAD` case. The existing `NestedOpaqueBytesList` source emits `clear`, `push`, `inspect` and `pop` native operations. Compact 0.36.1 (`7fa3a117c`) with Runtime 0.21.0, and the selected Ledger 9.1.0.1 / ZKIR 3.2.1 native checker, produce the same owner sequence under one typed Bytes32 parent.

| Checked snapshot | Owner `0x11` C result | Sibling `0x22` C result |
| --- | --- | --- |
| after clear | `found:false, value:null` | `found:true, value:[128,0,254]` |
| after empty push | `found:true, value:[]` | `found:true, value:[128,0,254]` |
| after binary push | `found:true, value:[0,255]` | `found:true, value:[128,0,254]` |
| after first pop | `found:true, value:[]` | `found:true, value:[128,0,254]` |
| after final pop | `found:false, value:null` | `found:true, value:[128,0,254]` |

Every present C value has the exact `{"kind":"opaqueBytes","values":...}` type. Each response has `abiVersion:1` and `kind:"listHead"`. The owner, sibling and uninitialized parent keys are 32 bytes of `0x11`, `0x22` and `0x33`. The C getter rejects owner `0x33`, a 31-byte `0x11` parent, and a changed trusted snapshot digest with `INVALID_ARGUMENT` (status 1). Each rejected call yields no result token. The source replay also checks the unchanged sibling state and the typed Compact Maybe head at every step.

| Artifact | SHA-256 |
| --- | --- |
| Lean source | `1dc1e4b48196a7d465b6d1bbc483877b10301c78cf780e180665c44018de248c` |
| Compact source | `a7f3f1d9400702cc6fbc30b0d836a3bf3e85a5a8dfb9cbfca7aee42ff4929a84` |
| `clear` Impact / ZKIR | `13b6216b41f7e01fed6c6624d4a8f232bf0d2f9a26ee3dfcc11fbc410559f7c2` / `505a2f62260546e4bf5edd483e00e2a6aed560dfcfb42f16b5c70996fb0784bc` |
| `push` Impact / ZKIR | `f56160b55def4a265775cc702dc116b31cf5fa8527232955cbe773ac234ab800` / `89c47af03271ddc4163c051a11bc29c101e29d0fa5c3fd178800d02e7298ccbb` |
| `inspect` Impact / ZKIR | `8c605f1e230a73492a0590a01a7782fd1eb4a1fb91458509daab9da671011374` / `d1b5fa5d0fe44076507cc67b50cd64fc5e18f574e8d279c6fba363a08ea0ee9c` |
| `pop` Impact / ZKIR | `a793f32fdca4bffdb8665a9a47af3a681b5d0a5fdda0f98ed025e54c88f8909c` / `2fc0d6532fca1474e153360a3db94c3db4aea784b9ec1f7edf21458d1046126a` |

Reproduce with Lean 4.35.0 and Rust 1.100.0. Set `COMPACTC_0361` and `COMPACT_RUNTIME_0210` to the pinned compiler executable and runtime package directory. Run from the repository root:

```sh
lake build noctium Noctium.Compiler
lake env lean tests/NestedOpaqueBytesList.lean
./.lake/build/bin/noctium compile tests/NestedOpaqueBytesList.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger \
  --output build/experiments/1892-nested-opaque-list
node tests/compact/nested-opaque-bytes-list.mjs \
  "$COMPACTC_0361" "$COMPACT_RUNTIME_0210" \
  > build/experiments/1892-nested-opaque-list/compact.json
cd runtime
NOCTIUM_NESTED_OPAQUE_BYTES_LIST_DIR=../build/experiments/1892-nested-opaque-list \
NOCTIUM_NESTED_OPAQUE_BYTES_LIST_COMPACT=../build/experiments/1892-nested-opaque-list/compact.json \
  cargo test --locked --offline --no-default-features --features zkir-321 \
  --test opaque_lists nested_opaque_bytes_list_distinguishes_absence_from_present_empty -- --ignored
```

This case covers one typed parent path. The Cell getter in #1873 and nested record admission in #1755 stay separate.
