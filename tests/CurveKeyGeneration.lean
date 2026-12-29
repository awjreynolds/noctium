import Noctium.Compiler

open scoped Noctium
open Noctium

noctium_circuit generatorInverse where
  private scalar : Secp256k1Scalar
  output result : Secp256k1Base := disclose(foreignInv(curveX(curveMulGenerator(scalar))))
end

noctium_circuit multipliedInverse where
  private point : Secp256r1Point
  private scalar : Secp256r1Scalar
  output result : Secp256r1Base := disclose(foreignInv(curveX(foreignNeg(curveMul(point, scalar)))))
end

noctium_circuit sumInverse where
  private point : Secp256k1Point
  private scalar : Secp256k1Scalar
  let sum : Secp256k1Point := foreignAdd(curveMul(point, scalar), curveMulGenerator(scalar))
  output result : Secp256k1Base := disclose(foreignInv(foreignMul(curveX(sum), curveY(sum))))
end

noctium_circuit rebuiltPoint where
  private scalar : Secp256k1Scalar
  let product : Secp256k1Point := curveMulGenerator(scalar)
  output result : Secp256k1Point := disclose(curveFromCoordinates(curveX(product), curveY(product)))
end

noctium_circuit rebuiltFromConstant where
  private scalar : Secp256k1Scalar
  output result : Secp256k1Point :=
    disclose(curveFromCoordinates(curveX(curveMulGenerator(scalar)), secp256k1Base(3)))
end

noctium_circuit scalarInput where
  private scalar : Secp256k1Scalar
end

noctium_contract CurveKeyGeneration where
  entry inverse uses scalarInput where
    return result : Secp256k1Base := disclose(foreignInv(curveX(curveMulGenerator(scalar))))
  end
end

noctium_circuit productCoordinates where
  private scalar : Secp256k1Scalar
  private expected : Secp256k1Base
  let product : Secp256k1Point := curveMulGenerator(scalar)
  assert eq(curveX(product), expected), "check failed: eq(curveX(product), expected)"
  output bytes : Bytes 33 := disclose(foreignToBytes(product))
  output scaled : Secp256k1Base := disclose(foreignMul(curveX(product), foreignInv(expected)))
end

noctium_circuit unknownAddend where
  private point : Secp256k1Point
  private scalar : Secp256k1Scalar
  private factor : Secp256k1Base
  let product : Secp256k1Point := curveMulGenerator(scalar)
  let sum : Secp256k1Point := foreignAdd(product, point)
  output rebuilt : Secp256k1Point := disclose(curveFromCoordinates(curveX(sum), curveY(sum)))
  output shifted : Secp256k1Base := disclose(foreignInv(foreignAdd(curveX(product), factor)))
  output scaled : Secp256k1Base := disclose(foreignInv(foreignMul(curveX(product), factor)))
end

noctium_circuit negatedSecp where
  private scalar : Secp256k1Scalar
  let negated : Secp256k1Point := foreignNeg(curveMulGenerator(scalar))
  output rebuilt : Secp256k1Point :=
    disclose(curveFromCoordinates(curveX(negated), curveY(negated)))
  output result : Secp256k1Base := disclose(foreignInv(curveY(negated)))
end

noctium_circuit curve25519Inverse where
  private scalar : Curve25519Scalar
  output result : Curve25519Base := disclose(foreignInv(curveX(curveMulGenerator(scalar))))
end

noctium_circuit curve25519Accepted where
  private scalar : Curve25519Scalar
  let product : Curve25519Point := curveMulGenerator(scalar)
  let rebuilt : Curve25519Point := curveFromCoordinates(curveX(product), curveY(product))
  output bytes : Bytes 32 := disclose(foreignToBytes(rebuilt))
  output y : Curve25519Base := disclose(foreignInv(curveY(product)))
  output x : Curve25519Base := disclose(foreignInv(curveX(foreignNeg(product))))
end

private def reason (relation : Except Diagnostic Lean.Json) : Option String :=
  match relation with
  | .ok relation => Backend.KeyGeneration.refusalReason? relation
  | .error diagnostic => some diagnostic.message

private def inverse (curve : String) : Option String :=
  some s!"Midnight's ZKIR 4.0.0-rc.2 cannot make a key for this circuit: it takes the inverse of a \
    coordinate of a {curve} point that comes from curveMul or curveMulGenerator. The program is \
    valid, but ZKIR key generation stops on this pattern: \
    https://github.com/midnightntwrk/midnight-zk/issues/757"

private def rebuild : Option String :=
  some "Midnight's ZKIR 4.0.0-rc.2 cannot make a key for this circuit: it builds a point from a \
    coordinate of a Secp256k1 point that comes from curveMul or curveMulGenerator. The program is \
    valid, but ZKIR key generation stops on this pattern: \
    https://github.com/midnightntwrk/midnight-zk/issues/757"

#guard reason (Backend.Zkir.lowerCircuit generatorInverse) == inverse "Secp256k1"
#guard reason (Backend.Zkir.lowerCircuit multipliedInverse) == inverse "Secp256r1"
#guard reason (Backend.Zkir.lowerCircuit curve25519Inverse) == inverse "Curve25519"
#guard reason (Backend.Zkir.lowerCircuit sumInverse) == inverse "Secp256k1"
#guard reason (Backend.Zkir.lowerCircuit rebuiltPoint) == rebuild
#guard reason (Backend.Zkir.lowerCircuit rebuiltFromConstant) == rebuild
#guard reason (Backend.Zkir.lowerCircuit productCoordinates) == none
#guard reason (Backend.Zkir.lowerCircuit unknownAddend) == none
#guard reason (Backend.Zkir.lowerCircuit negatedSecp) == none
#guard reason (Backend.Zkir.lowerCircuit curve25519Accepted) == none

private def acceptedBytes (circuit : Circuit) : Option String :=
  match Backend.Zkir.lowerCircuit circuit Compile.shippedRewrites with
  | .error _ => some "not lowered"
  | .ok relation =>
    match Compile.checkCircuit (.circuit `circuit circuit) relation.pretty.toUTF8.toList with
    | .ok () => none
    | .error refusal => some refusal.text

#guard acceptedBytes negatedSecp == none
#guard acceptedBytes generatorInverse ==
  (inverse "Secp256k1").map ("circuit file 'circuit.zkir' is not accepted: " ++ ·)

open Lean Elab Command in
private def compileRole (role : String) : CommandElabM Unit := do
  let directory := Syntax.mkStrLit ("build/experiments/curve-key-generation-" ++ role)
  let profile := Syntax.mkStrLit (toJson TargetProfile.current).compress
  let roles := Syntax.mkStrLit (toJson [role]).compress
  elabCommand (← `(#noctium_compile_target $directory $profile $directory $roles))

/--
error: tests/CurveKeyGeneration.lean:6:1: Midnight's ZKIR 4.0.0-rc.2 cannot make a key for this circuit: it takes the inverse of a coordinate of a Secp256k1 point that comes from curveMul or curveMulGenerator. The program is valid, but ZKIR key generation stops on this pattern: https://github.com/midnightntwrk/midnight-zk/issues/757
-/
#guard_msgs in
run_cmd compileRole "standalone"

/--
error: tests/CurveKeyGeneration.lean:36:1: Midnight's ZKIR 4.0.0-rc.2 cannot make a key for this circuit: it takes the inverse of a coordinate of a Secp256k1 point that comes from curveMul or curveMulGenerator. The program is valid, but ZKIR key generation stops on this pattern: https://github.com/midnightntwrk/midnight-zk/issues/757
-/
#guard_msgs in
run_cmd compileRole "ledger"
