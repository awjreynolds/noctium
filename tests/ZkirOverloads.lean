import Noctium.Frontend

open scoped Noctium
open Noctium

/-! Typed ZKIR overloads that the compiler emits and that no other retained relation contains.
`runtime/tests/zkir_overloads.rs` runs the emitted relations on the pinned native tools. -/

private def anchorEnvironment : Types.CompositeEnv := {
  structures := [{id := "ZkirOverloads.Anchor", fields := [
    {name := "anchor", type := .scalar .native}]}]
}

private def anchorType : Types.CompositeType := .structure "ZkirOverloads.Anchor"

noctium_circuit overloadInputs where
  private kScalar : Secp256k1Scalar
  private rScalar : Secp256r1Scalar
  private cBase : Curve25519Base
  private cScalar : Curve25519Scalar
  private choose : Bool
  private anchor : Native
  output kScalarBytesValue : Bytes 32 := disclose(foreignToBytes(kScalar))
  output rScalarBytesValue : Bytes 32 := disclose(foreignToBytes(rScalar))
  output cBaseNegativeValue : Curve25519Base := disclose(foreignNeg(cBase))
  output cScalarInverseValue : Curve25519Scalar := disclose(foreignInv(cScalar))
  output cBaseChoiceValue : Curve25519Base := disclose(select(choose, cBase, curve25519Base(9)))
  output anchorDigestValue : Bytes 64 := disclose(
    sha512Fab(anchorEnvironment, anchorType, [anchor]))
end

noctium_circuit overloadCallInputs where
  private kScalar : Secp256k1Scalar
  private kPoint : Secp256k1Point
  private rBase : Secp256r1Base
  private rScalar : Secp256r1Scalar
  private rPoint : Secp256r1Point
  private cBase : Curve25519Base
  private cScalar : Curve25519Scalar
  private cPoint : Curve25519Point
  private jScalar : JubjubScalar
  private jPoint : JubjubPoint
  assert eq(copyValue(kScalar), secp256k1Scalar(3)), "check failed: eq(copyValue(kScalar), secp256k1Scalar(3))"
  assert eq(copyValue(kPoint), curveMulGenerator(kScalar)), "check failed: eq(copyValue(kPoint), curveMulGenerator(kScalar))"
  assert eq(copyValue(rBase), secp256r1Base(5)), "check failed: eq(copyValue(rBase), secp256r1Base(5))"
  assert eq(copyValue(rScalar), secp256r1Scalar(3)), "check failed: eq(copyValue(rScalar), secp256r1Scalar(3))"
  assert eq(copyValue(rPoint), curveMulGenerator(rScalar)), "check failed: eq(copyValue(rPoint), curveMulGenerator(rScalar))"
  assert eq(copyValue(cBase), curve25519Base(5)), "check failed: eq(copyValue(cBase), curve25519Base(5))"
  assert eq(copyValue(cScalar), curve25519Scalar(3)), "check failed: eq(copyValue(cScalar), curve25519Scalar(3))"
  assert eq(copyValue(cPoint), curveMulGenerator(cScalar)), "check failed: eq(copyValue(cPoint), curveMulGenerator(cScalar))"
  assert eq(copyValue(jPoint), jubjubMulGenerator(copyValue(jScalar))), "check failed: eq(copyValue(jPoint), jubjubMulGenerator(copyValue(jScalar)))"
end

noctium_contract ZkirOverloads where
  cell marker : UInt 8
  map bases : Native => Curve25519Base
  constructor() where
    initialize marker := 0
  end
  entry convert uses overloadInputs where
    member bases[7] as present
    when eq(present, true) read bases[7] as previous
    insert bases[7] := cBaseNegativeValue
    return kScalarBytes : Bytes 32 := kScalarBytesValue
    return rScalarBytes : Bytes 32 := rScalarBytesValue
    return cBaseNegative : Curve25519Base := cBaseNegativeValue
    return cScalarInverse : Curve25519Scalar := cScalarInverseValue
    return cBaseChoice : Curve25519Base := cBaseChoiceValue
    return anchorDigest : Bytes 64 := anchorDigestValue
    return previousBase : Curve25519Base := disclose(previous)
  end
  entry accept uses overloadCallInputs arguments
      [kScalar, kPoint, rBase, rScalar, rPoint, cBase, cScalar, cPoint] where
    write marker := 1
  end
end
