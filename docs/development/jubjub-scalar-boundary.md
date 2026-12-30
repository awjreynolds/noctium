# Jubjub scalar conversion boundary

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

This page records a run with Compact 0.36.1 on
[an earlier target](../guide/README.md#the-target-profile). Its commands need the
revision of that run. Compact 0.38.0 gives the same results.

Compact 0.36.1 and runtime 0.21.0 reduce an explicit `Field as JubjubScalar`
conversion modulo the Jubjub subgroup order before generator multiplication.
The focused comparator checks raw values `7` and `q + 7`, where
`q = 6554484396890773809930967563523245729705921265872317281365359162392183254199`.
Both produce `7G` at the following coordinates.

- x: `47805549206756120863994733988949966563868680443409072344285414365387721651928`
- y: `10883866336127360287053583923937114185802477515052223349661086820822299756070`

Noctium writes this conversion as `reduceToJubjubScalar(raw)`. Compact's library
calls it `jubjubScalarFromNative`. Noctium departs from that name on purpose,
because the silent reduction gave one Schnorr signature eight accepted forms.
Write `fromBytes(JubjubScalar, toBytes32(raw))` for a conversion that refuses a
value at or above `q`. The Lean evaluator and native runtime reduce the
`Native` value modulo `q`, and the 3.2.1 relation checks the resulting scalar
and point coordinates. Typed `JubjubScalar` inputs still require a canonical
subgroup scalar. The input check in `runtime/tests/jubjub.rs` rejects `q + 7`.

The paired group fixture also compares explicit Field conversion at `0`,
`q - 1`, `q` and `q + 1`. The reduced scalar is respectively `0`, `q - 1`,
`0` and `1`. Pinned Compact 0.36.1 and fresh native Ledger 9.1.0.1 /
ZKIR 3.2.1 relations match the exact generator result and the constructor and
projection coordinates for `2G`, `-2G` and identity. The `groupParity`
entrypoint admits three private Native parameters in `pointX`, `pointY`,
`rawScalar` order and returns 15 Native values. The native constructor and
projection checks use their typed point parameter and return schemas.

The invalid-coordinate difference remains. The pinned Compact pure
`constructJubjubPoint` returns `(0, 0)` and `(0, p - 1)` unchanged, where
`p = 52435875175126190479447740508185965837690552500527637822603658699938581184513`.
The first point is off curve and the second has low order. Native preparation
rejects both under subgroup validation. Retest this boundary when the pinned
Compact runtime changes point admission or an approved Noctium admission
policy changes. Keep constructor equivalence unverified until the outcomes
agree.

CI compares fresh native artifacts with the four pinned Compact boundary
cases in [the reference fixture](../../runtime/tests/fixtures/jubjub-group-parity/compact.json).
Generate the fixture JSON with the pinned compiler and runtime.

```sh
node tests/compact/jubjub-group-parity.mjs \
  /path/to/compactc-0.36.1 /path/to/compact-runtime-0.21.0 \
  | jq -e '{compact, runtime, boundaryCases}'
```

Run the artifact build and paired checks with the same pinned toolchain.

```sh
lake build noctium
lake exe noctium compile tests/JubjubScalarBoundary.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --output build/experiments/289/jubjub-scalar-boundary
node tests/compact/jubjub-scalar-boundary.mjs \
  /path/to/compactc-0.36.1 /path/to/compact-runtime-0.21.0
NOCTIUM_JUBJUB_SCALAR_BOUNDARY_DIR="$PWD/build/experiments/289/jubjub-scalar-boundary" \
  cargo test --locked --offline --no-default-features --features zkir-321 \
  --test jubjub_scalar_boundary \
  native_explicit_field_reduction_matches_compact_generator_multiplication \
  -- --ignored --exact
```
