# Scalar wire encoding

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.

Use `serialize(value, width)` to produce a fixed-width byte string and `deserialize(Type, bytes)` to decode one inside a circuit or ledger entrypoint. The bytes follow serialization format 0.0 of Compact 0.38.0.

```lean
let count : UIntRange 301 := deserialize(UIntRange 301, countFrame)
output countWire : Bytes 6 := disclose(serialize(count, 6))
```

A serialized value starts with two version bytes, `0` and `0`. The encoding of the value follows, then zeros up to the requested width. The least width is therefore two more than the encoding in the table: a `UInt 8` needs `Bytes 3`. `deserialize` refuses other version bytes, out-of-range values and nonzero padding. The compiler checks both lengths. Private inputs keep their disclosure requirements through both operations. [Example](../../examples/ScalarSerialization.lean) · [Format 0.0](https://github.com/LFDT-Minokawa/compact/blob/d542da7d7b9ea109ecf73f44eca43e7bdeedcc56/doc/serialization-v0.mdx)

Use `toBytes` and [`fromBytes`](scalar-from-bytes.md) for the encoding without version bytes. Event fields, commitments and hashes also use the encoding without them.

| Value type | Encoding behind the version bytes and checked decoding |
| --- | --- |
| `Bool` | One byte. Only 0 and 1 decode. |
| `UInt n`, `UIntRange n` | Little-endian. The declared inclusive maximum determines the width. A zero maximum uses zero bytes. Decoding checks the actual bound. |
| `Bytes n` | The first `n` bytes in source order. |
| `Native` | 32 little-endian bytes. The decoder compares the original prefix against the re-encoded residue to reject values at or above the field modulus. |
| `JubjubScalar` and foreign scalar or base fields | 32 little-endian bytes. The decoded integer must be smaller than the selected field modulus. |

The same checks apply to every leaf in a struct, vector, tuple, Maybe or Either, including inactive payloads. This covers the zero-only integer, fixed bytes, Maybe and record vector examples. Noctium refuses a frame with nonzero padding. Compact accepts it. Use `reduceBytes` for explicit modular reduction without a version header.

The typed operations lower through the existing scalar and byte instructions. Event emission uses the same Boolean and unsigned byte encoders. Point encoding stays outside this interface. The codec also supports [readable witness helpers and typed aggregate helpers](aggregate-serialization.md). [Standard events](standard-events.md)

## Published cases

Compact publishes 88 cases for this format. Noctium keeps [the same file](../../tests/compact/serialization-v0.json) and runs every case on the host and in the circuit. Noctium expects 52 round trips and 36 refusals. Compact rejects 19 frames and reduces 17 out-of-range values. [The shared test table](../../tests/strict-deserialize.json) names those 17 and adds three padding cases and a nested foreign scalar.

```sh
lake build noctium
mkdir -p build/experiments
.lake/build/bin/noctium compile tests/SerializationConformance.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --output build/experiments/serialization-conformance
NOCTIUM_SERIALIZATION_CONFORMANCE_DIR="$PWD/build/experiments/serialization-conformance" \
  cargo test --manifest-path runtime/Cargo.toml --locked \
  --test serialization_conformance -- --ignored
```

## Runs on Ledger 9.1.0.1 before the version bytes

The runs below used Compact 0.36.1 and frames without version bytes.

The pinned Compact 0.36.1 compiler and 0.21.0 runtime produced the reference values for Bool, bounded UInt, Bytes, Native, and a secp256k1 scalar. The Rust test checked the same five byte encodings, accepted foreign scalar reduction at the modulus, and rejected invalid Boolean, integer and Native frames. The pinned ZKIR checker rejected an altered private Native frame with the same residue and public result. Lean also rejected an undersized output, a point target, and an undisclosed private release.

Noctium compiled Jubjub scalar and zero-width cases. The selected native typed encode/decode passes for scalar 7. Compact 0.38.0 serializes a `JubjubScalar` in 34 bytes. The [Jubjub scalar page](jubjub-scalar-serialize-probe.md) gives the compared cases.

```sh
lake build noctium
.lake/build/bin/noctium compile examples/ScalarSerialization.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output build/experiments/scalar-serialization
NOCTIUM_SERIALIZATION_ARTIFACTS="$PWD/build/experiments/scalar-serialization" \
  cargo test --manifest-path runtime/Cargo.toml --locked --test scalar_serialization -- --ignored
```

## P-256 Base and Scalar at the scalar modulus

The P-256 scalar modulus `q` is
`115792089210356248762697446949407573529996955224135760342422259061068512044369`.
The Base modulus is larger. Both `q` and `q + 1` fit Base. Neither fits Scalar, so the combined entry refuses both inputs. Compact 0.38.0 reduces them to zero and one. The test checks those reference bytes separately. For valid frames below `q`, the test checks both encodings, zero padding and rejection of an altered Base output. The entry expects 34 input bytes including the version.

```sh
set -eu
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/p256-wire-roles.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
node tests/compact/p256-wire-roles.mjs "$COMPACTC" "$COMPACT_RUNTIME" > "$scratch/compact.json"
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
lake env lean --run NoctiumMain.lean compile tests/P256WireRoles.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output "$scratch/native"
NOCTIUM_P256_WIRE_ROLES_DIR="$scratch/native" \
NOCTIUM_P256_WIRE_ROLES_COMPACT="$scratch/compact.json" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
    --test p256_wire_roles \
    p256_wire_roles_refuse_at_scalar_modulus_and_bind_outputs -- --ignored --exact
sed -e 's/serialize(scalar, 35)/serialize(scalar, 33)/' \
  -e 's/Bytes 35/Bytes 33/g' \
  -e '/^private def p256WireRolesEntry/,$d' \
  tests/P256WireRoles.lean > "$scratch/ShortScalar.lean"
if lake env lean --run NoctiumMain.lean compile "$scratch/ShortScalar.lean" \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output "$scratch/rejected" > "$scratch/short.log" 2>&1; then
  exit 1
fi
rg -q 'serialize requires a byte length from 34 through 1024' "$scratch/short.log"
```
