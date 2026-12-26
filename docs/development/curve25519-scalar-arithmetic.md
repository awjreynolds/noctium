# Curve25519Scalar binary arithmetic

This page records a run with Compact 0.36.1 on
[an earlier target](../guide/README.md#the-target-profile). Its commands need the
revision of that run. Compact 0.38.0 gives the same results.

Issue [#1862](https://github.com/awjreynolds/noctium/issues/1862) records one `C-STDLIB-CURVE25519SCALAR` case. The selected modulus is `q = 2^252 + 27742317777372353535851937790883648493 = 7237005577332262213973186563042994240857116359379907606001950938285454250989`. The Compact 0.36.1 compiler is `7fa3a117c` and its host runtime is 0.21.0. The Noctium compiler uses Lean 4.35.0 and the `midnight-ledger-9-zkir-3.2.1` target, with Ledger 9.1.0.1 and ZKIR 3.2.1. The focused native test uses Rust 1.100.0.

Both accepted signatures take three `Curve25519Scalar` values and return three `Curve25519Scalar` values. The input order is `boundary=q-1`, `one=1`, `zero=0`. The output order is `wrappedSum=0`, `wrappedDifference=q-1`, `square=1`. Each hex string below is the exact canonical 32-byte little-endian encoding.

| Value | Hex bytes |
| --- | --- |
| `q-1` | `ecd3f55c1a631258d69cf7a2def9de1400000000000000000000000000000010` |
| `1` | `0100000000000000000000000000000000000000000000000000000000000000` |
| `0` | `0000000000000000000000000000000000000000000000000000000000000000` |

Pinned Compact returned `[0, q-1, 1]` for `[q-1, 1, 0]`. The fresh Noctium native relation accepted the same typed values and returns. Changing its first bound result from `0` to `1` changed the communication commitment and failed `check` against the original relation. The focused test verifies the source and artifact digests.

| Artifact | SHA-256 |
| --- | --- |
| Lean source | `8ef61fdbfc25e17269f9bdaeec672364ae530843264add4e6a8f1795fb3f996e` |
| Compact source | `1ac38426e94b6cfd04a406118a88b9eac29859d4485cdb552e130062a07da158` |
| selected Impact plan | `96c822ab3a3c9ff53ab5202edb003d5e5884fef6819be494b6d0c062183627be` |
| selected native ZKIR | `74db0d8b08543c17b951c950a8bfee052ad0781a8f46ea8cfce2a9f60cbf54af` |

The mixed-role controls fail before artifact output. Compact reports `Curve25519ScalarArithmeticMixed.compact line 5 char 10: incompatible combination of types Curve25519Base and Curve25519Scalar for binary arithmetic operator +`. Lean reports `tests/Curve25519ScalarArithmeticMixed.lean:8:46: error: foreignAdd requires matching curve and role`. The Noctium CLI also reports `source contains no Noctium circuit declarations` after the failed declaration, and creates no output directory. The rejected Compact compile creates no output directory.

Reproduce from the repository root with `COMPACTC_0361` and `COMPACT_RUNTIME_0210` set to the pinned compiler executable and runtime package directory:

```sh
lake env lean tests/Curve25519ScalarArithmetic.lean
node tests/compact/curve25519-scalar-arithmetic.mjs "$COMPACTC_0361" "$COMPACT_RUNTIME_0210"
./.lake/build/bin/noctium compile tests/Curve25519ScalarArithmetic.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger \
  --output build/experiments/1862-native-artifacts
./.lake/build/bin/noctium compile tests/Curve25519ScalarArithmeticMixed.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger \
  --output build/experiments/1862-mixed-noctium
cd runtime
cargo test --locked --offline --no-default-features --features zkir-321 \
  --test curve25519_scalar_arithmetic
```

The retained oracle is `runtime/tests/fixtures/curve25519-scalar-arithmetic/compact-0.36.1.json`. The focused native test consumes the two selected compiler artifacts under `runtime/tests/fixtures/curve25519-scalar-arithmetic/321/`. This case covers binary scalar arithmetic and its source type boundary. It does not claim a funded proof.
