import Noctium.Frontend
import Noctium.Backend.Impact
import Noctium.Backend.Zkir

open scoped Noctium
open Noctium

noctium_circuit curve25519ScalarArithmetic where
  private boundary : Curve25519Scalar
  private one : Curve25519Scalar
  private zero : Curve25519Scalar
  output sumValue : Curve25519Scalar := disclose(foreignAdd(boundary, one))
  output differenceValue : Curve25519Scalar := disclose(foreignSub(zero, one))
  output squareValue : Curve25519Scalar := disclose(foreignMul(boundary, boundary))
end

noctium_contract Curve25519ScalarArithmetic where
  entry arithmetic uses curve25519ScalarArithmetic where
    return wrappedSum : Curve25519Scalar := sumValue
    return wrappedDifference : Curve25519Scalar := differenceValue
    return square : Curve25519Scalar := squareValue
  end
end

private def scalarArithmeticEntry : Entrypoint :=
  (Curve25519ScalarArithmetic.entrypoints.find? (·.name == "arithmetic")).getD
    {name := "missing", circuit := {name := "missing"}}

#guard (Backend.Impact.lower Curve25519ScalarArithmetic.state scalarArithmeticEntry).isOk
#guard (Backend.Zkir.lowerEntrypoint Curve25519ScalarArithmetic.state scalarArithmeticEntry).isOk
