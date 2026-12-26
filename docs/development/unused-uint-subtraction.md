# Discarded Uint8 subtraction

This page records a run with Compact 0.36.1 on
[an earlier target](../guide/README.md#the-target-profile). Its commands need the
revision of that run. Compact 0.38.0 gives the same results.

The fixture has two pure entries. `discard` evaluates `left - right` and returns
the fixed Uint8 value 7. `guarded` evaluates the same discarded expression only
when the public Boolean `enabled` is true. Both inputs use Uint8 and the return
uses Uint8. No state, witness provider, proof, or ledger transaction is involved.

Lean 4.35.0 and pinned Compact 0.36.1 (`7fa3a117c`) with Runtime 0.21.0
accept 0 − 0 and 255 − 0 in `discard`. Both reject 3 − 5 despite the unused
result. With 3 − 5, the guarded entry accepts `enabled = false` and rejects
`enabled = true`. The accepted return is 7 in every case. The existing pinned
arithmetic comparator and `tests/BoundedScalars.lean` also pass.

The selected Ledger 9.1.0.1 / ZKIR 3.2.1 compile emitted two native entrypoint
relations and the guarded witness sidecar. The isolated Rust checker accepts the
same positive cases and rejects both active underflows. It identifies the two
public transcript guard bindings by comparing accepted calls with identical
operands and opposite guards. Changing either binding in the inactive 3 − 5
preimage fails native checking. Changing the fixed result in that preimage fails
too. The plan input types are `UIntRange<256>`, `UIntRange<256>`, and, for
`guarded`, `Bool`; both return `UIntRange<256>`.

The fresh generated files had these SHA-256 identities:

| Entry | Impact plan | ZKIR |
| --- | --- | --- |
| `discard` | `fdcc49c613fa4814ca2d5154db7142e688d90ad9b80e51bdc7cae8e0d3a698d6` | `7d84bef4343967ef2dcc3864d340dfb1df52c483b3e921affdb4704fc4dd5f03` |
| `guarded` | `d7347639281f8e919ac12ac1c972232bb5afb2fc17403c616b8f554a5873fdbc` | `5fbf9b94b70773e8c60b3f34cb2b98471b28b4d7e50130427294fc8549c8c123` |

The guarded witness binding and control files hash to
`5a2e3d75f57516ea1a9c95fdb61fcbe54b54bd64cd8d0493c6877e1cff01639a` and
`26e2015c0c29ad82048b783d89d84db11d46bb4f481a2926381c8b024982ebb3`.
The emitted `noctium.json` hash is
`c8440b658ff20a894832dba8be01fad68f62cc008d1396095cfd69e7e511a220`.

Reproduce from the repository root with the pinned `COMPACTC_0361` and
`COMPACT_RUNTIME_0210` paths set:

```sh
lake build Noctium.Frontend Noctium.Semantics Noctium.Cli Noctium.Compiler
lake env lean tests/BoundedScalars.lean
lake env lean tests/UnusedUintSubtraction.lean
node tests/compact/bounded-uint-arithmetic.mjs "$COMPACTC_0361" "$COMPACT_RUNTIME_0210"
node tests/compact/unused-uint-subtraction.mjs "$COMPACTC_0361" "$COMPACT_RUNTIME_0210"
lake env lean --run NoctiumMain.lean compile tests/UnusedUintSubtraction.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --output build/experiments/unused-uint-subtraction/native
NOCTIUM_UNUSED_UINT_SUB_DIR="$PWD/build/experiments/unused-uint-subtraction/native" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
  --no-default-features --features zkir-321 --test unused_uint_subtraction \
  discarded_underflow_and_guard_are_bound_by_native_relations -- --ignored --exact
```
