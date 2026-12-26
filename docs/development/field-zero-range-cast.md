# Field to zero-only unsigned cast

This page describes a historical run with Compact 0.36.1 on
[an earlier target](../guide/README.md#the-target-profile). Its commands require the
original tool and target versions. The page does not report a current-target result.

Issue [#1878](https://github.com/awjreynolds/noctium/issues/1878) records one selected `C-LANG-CAST` case. The accepted source signature is `Field -> Uint<0..1>` in pinned Compact and `Native -> UInt 0` in Noctium. Both return typed zero for public Field input 0. Source compilation accepts the input 1 path, and runtime narrowing rejects 1. The exclusive upper bound is 1.

Pinned Compact 0.36.1 (2026-11-11) with Runtime 0.21.0 returned `0` from `narrow(0)`. `narrow(1)` raised `CompactError`: `FieldZeroRangeCast.compact line 4 char 10: cast from Field or Uint value to smaller Uint value failed: 1 is greater than 0`. The paired Compact source SHA-256 is ``.

The retained oracle is `runtime/tests/fixtures/field-zero-range-cast/compact-0.36.1.json`. The focused native test consumes selected Ledger 9.1.0.1 / ZKIR 3.2.1 artifacts under `runtime/tests/fixtures/field-zero-range-cast/321/`. The plan declares a public `Native` input and an exact `UIntRange<1>` return. Its relation applies `constrain_eq` against zero. Noctium accepts and checks zero. Input one reaches host preparation and rejects with `unsigned value outside declared type`. Replacing both transcript occurrences of the bound public input zero with one rejects the original relation with `Public transcript input mismatch for input 4`. The selected relation has the exclusive return bound 1.

Artifact digests from this historical run are omitted.


Reproduce from the repository root with `COMPACTC_0361` and `COMPACT_RUNTIME_0210` set to the pinned compiler executable and runtime package directory:

```sh
node tests/compact/field-zero-range-cast.mjs "$COMPACTC_0361" "$COMPACT_RUNTIME_0210"
lake env lean tests/FieldZeroRangeCast.lean
./.lake/build/bin/noctium compile tests/FieldZeroRangeCast.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness \
  --output build/experiments/1878-field-zero-range-cast
cd runtime
cargo test --locked --offline --no-default-features --features zkir-321 \
  --test field_zero_range_cast
```

The existing `boolean-negation.mjs` and `typed-octet-cast.mjs` Compact controls passed with the same pin. Fresh selected-profile `LazyBoolean.lean` and `TypedOctetCast.lean` artifacts passed the focused `boolean_parity` and `typed_octet_cast` native tests. They cover Boolean-to-zero-only narrowing and fixed-byte packing. This case leaves heterogeneous packing to #1874.
