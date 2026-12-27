# OpaqueBytes List head snapshot getter

This page describes a historical run with Compact 0.36.1 on
[an earlier target](../guide/README.md#the-target-profile). Its commands require the
original tool and target versions. The page does not report a current-target result.

Issue [#1892](https://github.com/awjreynolds/noctium/issues/1892) records one scoped `C-ADT-LIST-HEAD` case. The existing `NestedOpaqueBytesList` source emits `clear`, `push`, `inspect` and `pop` native operations. Compact 0.36.1 with Runtime 0.21.0, and the selected Ledger 9.1.0.1 / ZKIR 3.2.1 native checker, produce the same owner sequence under one typed Bytes32 parent.

| Checked snapshot | Owner `0x11` C result | Sibling `0x22` C result |
| --- | --- | --- |
| after clear | `found:false, value:null` | `found:true, value:[128,0,254]` |
| after empty push | `found:true, value:[]` | `found:true, value:[128,0,254]` |
| after binary push | `found:true, value:[0,255]` | `found:true, value:[128,0,254]` |
| after first pop | `found:true, value:[]` | `found:true, value:[128,0,254]` |
| after final pop | `found:false, value:null` | `found:true, value:[128,0,254]` |

Every present C value has the exact `{"kind":"opaqueBytes","values":...}` type. Each response has `abiVersion:1` and `kind:"listHead"`. The owner, sibling and uninitialized parent keys are 32 bytes of `0x11`, `0x22` and `0x33`. The C getter rejects owner `0x33`, a 31-byte `0x11` parent, and a changed trusted snapshot digest with `INVALID_ARGUMENT` (status 1). Each rejected call yields no result token. The source replay also checks the unchanged sibling state and the typed Compact Maybe head at every step.

Artifact digests from this historical run are omitted.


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
