# Secp arithmetic, points and bytes

The Secp256k1 and Secp256r1 types share typed operations. Family and role stay explicit: a Base value is not a Scalar, and a point uses its own family's Scalar for multiplication.

| Operation | Supported operands and result |
| --- | --- |
| `foreignAdd`, `foreignSub` | Matching Base, Scalar or Point values |
| `foreignNeg` | Base, Scalar or Point |
| `foreignMul`, `foreignInv` | Matching field types; inverse requires nonzero |
| `curveMul` | Point and matching Scalar to Point |
| `curveMulGenerator` | Scalar to its family's Point |
| `curveX`, `curveY` | Nonidentity Point to Base |
| `curveFromCoordinates` | Matching on-curve Base coordinates to Point |
| `foreignToBytes` | Base/Scalar to Bytes32, Point to Bytes33 |
| `fromBytes(TypeName, value)` | Canonical bytes to the chosen foreign type |
| `reduceBytes(TypeName, value)` | Bytes to Base or Scalar, modulo the field order |

```lean
import Noctium.Frontend
open scoped Noctium

noctium_circuit scaledKey where
  private key : Secp256k1Point
  private factor : Secp256k1Scalar
  let scaled : Secp256k1Point := curveMul(key, factor)
  output encoded : Bytes 33 := disclose(foreignToBytes(scaled))
end
```

Field arithmetic reduces modulo the selected field order. This is separate from bounded UInt arithmetic. Point identity remains a valid typed point, including after multiplying by scalar zero. Coordinate extraction rejects identity.

Field byte conversion uses little-endian integers. `fromBytes` accepts 1 to 1024 bytes and refuses a value at or above the field order, as canonical SDK input transport does. `reduceBytes` accepts 0 to 1024 bytes and takes them modulo the field order, including empty input to zero. [Which form to use](scalar-from-bytes.md). Points require exactly33 canonical native SEC1 bytes. Identity uses33 zeros.

## Partial operations and disclosure

Zero inversion, identity coordinate extraction, off-curve construction and malformed point decoding reject when active. Discarding the result does not remove those failures. The producer retains explicit nonzero/nonidentity or roundtrip obligations.

Structured inactive guards substitute safe typed values before partial operations. Inverse uses field one, coordinate access uses a nonidentity point, construction uses valid coordinates and point decoding uses canonical identity bytes. An eager `select` evaluates both operands and does not authorize these substitutions.

Private origins flow through arithmetic, points and conversions. Public writes and results still require explicit `disclose`. Native marker writes in the focused example disclose their guard and result independently. The separate [scalar storage package](foreign-storage.md) adds foreign cells and map values.

## Programs that ZKIR cannot make a key for

Midnight's ZKIR 4.0.0-rc.2 [stops during key generation](https://github.com/midnightntwrk/midnight-zk/issues/757) when a program inverts a coordinate of a multiplied point, or builds a point from such coordinates. An example is `foreignInv(curveX(curveMulGenerator(scalar)))`. The program is valid. `noctium compile` refuses it with a reason, before it writes a file.

During key generation ZKIR takes a multiplied point for the identity, so it takes both coordinates of a Secp point, and x of a Curve25519 point, for zero. Negation leaves y on a Secp curve and x on Curve25519 unknown, and ZKIR then accepts their use. The [compiler check](../../Noctium/Backend/KeyGeneration.lean) follows these values through the emitted instructions. It can miss a less direct form, for example after a constant zero is added to the coordinate; ZKIR itself then stops.

The [ZKIR test](../../runtime/tests/curve_key_generation.rs) fails when a ZKIR version accepts these circuits. Then remove the check, its two calls in `Noctium/Compiler.lean`, both tests and this section.

## Evidence and limits

[ForeignOperations.lean](../../tests/ForeignOperations.lean) exercises both curves and all roles, with typed results, raw64-byte field reduction, empty-input assertions and four independently guarded partial operations. The [native checker case](../../runtime/tests/foreign_operations.rs) compares field results with BigUint modular arithmetic and point results with a separate generator-multiplication route. It checks inactive state preservation, retained empty assertions and each active failure. A focused Rust Session case covers witness evaluation.

Rust reuses the pinned native cryptographic operations. Lean reference semantics uses pure field arithmetic and explicit checked oracle hooks where point computation or compressed decoding needs them. Those assumptions are separate from [whole-language preservation](https://github.com/awjreynolds/noctium/issues/21).

This operation slice covers source and native checking. [Foreign ledger keys](foreign-trees.md) have separate evidence. Record storage, proofs and deployment remain work under the [full native goal](../compatibility/GOAL.md).
