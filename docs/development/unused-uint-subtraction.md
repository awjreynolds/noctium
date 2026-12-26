# Discarded Uint8 subtraction

This page records a run with Compact 0.36.1 on
[an earlier target](../guide/README.md#the-target-profile). Its commands need the
revision of that run. Compact 0.38.0 gives the same results.

The fixture has two pure entries. `discard` evaluates `left - right` and returns
the fixed Uint8 value 7. `guarded` evaluates the same discarded expression only
when the public Boolean `enabled` is true. Both inputs use Uint8 and the return
uses Uint8. No state, witness provider, proof, or ledger transaction is involved.

Lean 4.35.0 and the pinned Compact compiler with Runtime 0.21.0 accept
0 − 0 and 255 − 0 in `discard`. Both reject 3 − 5 despite the unused result.
With 3 − 5, the guarded entry accepts `enabled = false` and rejects
`enabled = true`. The accepted return is 7 in every case. The existing pinned
arithmetic comparator and `tests/BoundedScalars.lean` also pass.

The selected current Ledger 10 and ZKIR 4.0.0-rc.2 compile emits two native
entrypoint relations and the guarded witness sidecar. The isolated Rust checker
accepts the same positive cases and rejects both active underflows. It identifies
the two public transcript guard bindings by comparing accepted calls with
identical operands and opposite guards. Changing either binding in the inactive
3 − 5 preimage fails native checking. Changing the fixed result in that preimage
fails too. The plan input types are `UIntRange<256>`, `UIntRange<256>`, and, for
`guarded`, `Bool`; both return `UIntRange<256>`.

Reproduce from the repository root with the pinned `COMPACTC` and
`COMPACT_RUNTIME` paths set:

```sh
lake build Noctium.Frontend Noctium.Semantics Noctium.Cli Noctium.Compiler
lake env lean tests/BoundedScalars.lean
lake env lean tests/UnusedUintSubtraction.lean
node tests/compact/bounded-uint-arithmetic.mjs "$COMPACTC" "$COMPACT_RUNTIME"
node tests/compact/unused-uint-subtraction.mjs "$COMPACTC" "$COMPACT_RUNTIME"
lake env lean --run NoctiumMain.lean compile tests/UnusedUintSubtraction.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --output build/experiments/unused-uint-subtraction/native
NOCTIUM_UNUSED_UINT_SUB_DIR="$PWD/build/experiments/unused-uint-subtraction/native" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
  --test unused_uint_subtraction \
  discarded_underflow_and_guard_are_bound_by_native_relations -- --ignored --exact
```
