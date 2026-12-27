# Curve group operation parity

The pinned Compact 0.38.0 fixture exercises `ecAdd`, `ecMul` and
`ecMulGenerator` for Jubjub, Secp256k1, Secp256r1 and Curve25519. Compact
0.38.0 exposes `ecNeg` for Jubjub only, which the fixture also covers.

The 18 vectors per family exercise the identity, generator and double generator,
with scalars zero, one, two and order minus one. They cover addition with the
identity, doubling and cancellation. The runner compiles pure Compact circuits
and records their 72 results. The Noctium checker compares each typed return to
its Compact result. The typed host also rejects a scalar equal to the group order
for each curve.

Each family has its own proof test. It uses twice the generator as the point,
the generator as the other point and two as the scalar, so that the sum and the
two products differ. It compares them with independent points and makes a proof.
The proof has two public values: the binding input and the commitment to the
results. The test changes each of them, and the verifier refuses every change.

| Family | k | SRS SHA-256 |
| --- | ---: | --- |
| Jubjub | 11 | `9901589d7956ff58be0d85569b2f455b77b58c3758026ffb5bbe4807000b96d1` |
| Secp256k1 | 15 | `724c7c3d779148bb113c7ee9c034b2f27db16e6bdf315fde90105a9bad00b1de` |
| Secp256r1 | 16 | `09c877216d6589b370263e18af40a030a901b41a7a7c37ef58c9901db41f05c6` |
| Curve25519 | 17 | `4a9ef6c7c0619aab74eede44b13e753e3ba54508a02dd3b7106a949aabb73b74` |

The provider pins appear in [`data_provider.rs`](https://github.com/midnightntwrk/midnight-ledger/blob/e95ea686c5c586be7607af360b24f8e296cf6114/base-crypto/src/data_provider.rs#L136-L170).
The group `proofs` of `scripts/run-native-checks.py` runs all four proof tests on
ZKIR 4.0.0-rc.2. The job `native-row-checks` in `native-proofs.yml` runs this
group.

Download the parameter files, check their hashes and run the proofs:

```sh
OUT=build/experiments/curve-group/noctium
SRS=build/experiments/curve-group/srs
mkdir -p "$SRS"

lake exe noctium compile tests/CurveGroupParity.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output "$OUT"

for k in 11 15 16 17; do
  curl --fail --location "https://srs.midnight.network/bls_midnight_2p$k" \
    --output "$SRS/bls_midnight_2p$k"
done
shasum -a 256 "$SRS"/bls_midnight_2p{11,15,16,17}

NOCTIUM_CURVE_GROUP_PARITY_DIR="$PWD/$OUT" \
NOCTIUM_CURVE_GROUP_PARITY_SRS_DIR="$PWD/$SRS" \
cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --test curve_group_parity group_proof -- --ignored
```

The comparison with Compact also needs its results:

```sh
COMPACT_RESULTS=build/experiments/curve-group/compact.json
node tests/compact/curve-group-parity.mjs \
  /path/to/compactc-0.38.0 /path/to/compact-runtime-0.23.0 "$COMPACT_RESULTS"

NOCTIUM_CURVE_GROUP_PARITY_DIR="$PWD/$OUT" \
NOCTIUM_CURVE_GROUP_PARITY_COMPACT_RESULTS="$PWD/$COMPACT_RESULTS" \
cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --test curve_group_parity -- --ignored --skip group_proof
```

These checks qualify the pinned Compact overloads, the native relations and
canonical host encodings.
