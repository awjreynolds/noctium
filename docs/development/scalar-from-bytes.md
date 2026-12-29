# Decoding bytes to numbers and points

Two source forms decode a fixed byte string. Both read numbers little-endian.

| Form | Input at or above the field order | Targets | Length |
| --- | --- | --- | --- |
| `fromBytes(T, value)` | Refused | Native, UInt, JubjubScalar, JubjubPoint, and the foreign Base, Scalar and Point types | 1 to 1024 bytes, or the exact point length |
| `reduceBytes(T, value)` | Taken modulo the field order | Native, JubjubScalar, foreign Base and Scalar | 0 to 1024 bytes |

Use `fromBytes` unless a standard prescribes the reduction. Signature schemes and hash-to-scalar constructions do:

```lean
import Noctium.Frontend
open scoped Noctium

noctium_circuit decodeChallenge where
  private digest : Bytes 64
  output challenge : Native := disclose(jubjubScalarToNative(
    reduceBytes(JubjubScalar, digest)))
end
```

Several inputs of `reduceBytes` have the same result, so do not use its input or its result as an identity, such as the marker of a spent note.

The same holds for two other forms. `degradeToNative(value)` drops the last byte of a Bytes32, so 256 inputs have the same result. `reduceToJubjubScalar(value)` takes a Native modulo the Jubjub subgroup order, so up to nine inputs have the same result.

The disclosure marks the derived scalar as a public output. The decoder carries the digest's private origin until this release.

## Checked decoding

`fromBytes` matches the cast from Bytes to Field in Compact, which fails for a value outside the field. A contract that stores used notes as bytes and finds the credit by the decoded number would otherwise pay note `7` and note `7 + p`.

Fewer than 32 bytes always fit in a field. For 32 bytes the circuit encodes the result again and compares it with the input. Longer input also needs a zero tail. A UInt target adds its bound check. Point decoding accepts canonical encodings only.

## Target field and byte order

For a byte array `b`, the decoded integer is `b[0] + 256*b[1] + 256²*b[2] + …`. `reduceBytes` takes it modulo the order of the selected field. Reducing through Native first changes the answer for some inputs. Noctium emits the native ZKIR `from_bytes` instruction for the selected target. The Rust evaluator uses the original bytes for the matching modular reduction.

Neither form verifies a signature. Signature helpers must enforce their scheme's scalar, point and message rules.

## Empty inputs and limits

`reduceBytes` decodes an empty input to typed zero after evaluating its operand. Assertions inside an empty operand still run. The compiler emits no invalid typed Bytes0 input or decoder operation. Private origins survive the conversion, including for empty values. `fromBytes` refuses an empty input, as Compact does.

Byte lengths above 1024 reject.

## Evidence

[CheckedFixedBytesDecode.lean](../../tests/CheckedFixedBytesDecode.lean) checks each field type at its order minus 1, its order, its order plus 7 and 2^256 - 1. Its `UsedNotes` contract refuses the second payment for every encoding of a note, in the evaluator and in the native constraints. [The native cases](../../runtime/tests/checked_fixed_bytes_decode.rs) also run both forms through the host session.

[ScalarFromBytes.lean](../../tests/ScalarFromBytes.lean) covers the reduction, the maximum length, target validation and disclosure. [The native case](../../runtime/tests/scalar_from_bytes.rs) checks the emitted relation, full-width reduction, empty-input assertions and committed returns. Altered byte values, changed committed output, invalid lengths and each false empty-operand assertion reject. [Issue 80](https://github.com/awjreynolds/noctium/issues/80) tracks the reduction.
