import Noctium.Foreign
import Noctium.Frontend.Syntax

namespace Noctium.Surface
open Lean

inductive JubjubUnary
  | reduceScalar
  | scalarToNative
  | mulGenerator
  | neg
  | x
  | y

inductive JubjubBinary
  | mul
  | add
  | fromCoordinates

inductive FieldRole
  | base
  | scalar

inductive ForeignUnary
  | neg
  | inv
  | mulGenerator
  | x
  | y

inductive ForeignBinary
  | add
  | sub
  | mul
  | curveMul
  | fromCoordinates

inductive Curve (α : Type)
  | jubjubUnary (operation : JubjubUnary) (value : α)
  | jubjubBinary (operation : JubjubBinary) (left right : α)
  | hashToCurve (values : List α)
  | fieldConstant (curve : Foreign.Curve) (role : FieldRole) (value : TSyntax `num)
  | pointConstant (curve : Foreign.Curve) (x y : TSyntax `num)
  | identity (curve : Foreign.Curve)
  | unary (operation : ForeignUnary) (value : α)
  | binary (operation : ForeignBinary) (left right : α)
  | toBytes (value : α)
  | ecdsa (curve : Foreign.Curve) (digest r s key : α)
  | schnorr (messages : List α) (announcement response key : α)
  | ed25519 (message r s key : α)
  | ethereumAddress (key : α)

def readCurves (source : TSyntax `nlexpr) : Option (Curve (TSyntax `nlexpr)) :=
  match source with
  | `(nlexpr| reduceToJubjubScalar($value)) => some (.jubjubUnary .reduceScalar value)
  | `(nlexpr| jubjubScalarToNative($value)) => some (.jubjubUnary .scalarToNative value)
  | `(nlexpr| jubjubMulGenerator($value)) => some (.jubjubUnary .mulGenerator value)
  | `(nlexpr| jubjubMul($point, $scalar)) => some (.jubjubBinary .mul point scalar)
  | `(nlexpr| jubjubAdd($left, $right)) => some (.jubjubBinary .add left right)
  | `(nlexpr| jubjubNeg($point)) => some (.jubjubUnary .neg point)
  | `(nlexpr| jubjubX($point)) => some (.jubjubUnary .x point)
  | `(nlexpr| jubjubY($point)) => some (.jubjubUnary .y point)
  | `(nlexpr| jubjubFromCoordinates($x, $y)) => some (.jubjubBinary .fromCoordinates x y)
  | `(nlexpr| hashToCurve([$values,*])) => some (.hashToCurve values.getElems.toList)
  | `(nlexpr| secp256k1Base($value:num)) => some (.fieldConstant .secp256k1 .base value)
  | `(nlexpr| secp256k1Scalar($value:num)) => some (.fieldConstant .secp256k1 .scalar value)
  | `(nlexpr| secp256k1Point($x:num, $y:num)) => some (.pointConstant .secp256k1 x y)
  | `(nlexpr| secp256k1Identity()) => some (.identity .secp256k1)
  | `(nlexpr| secp256r1Base($value:num)) => some (.fieldConstant .secp256r1 .base value)
  | `(nlexpr| secp256r1Scalar($value:num)) => some (.fieldConstant .secp256r1 .scalar value)
  | `(nlexpr| secp256r1Point($x:num, $y:num)) => some (.pointConstant .secp256r1 x y)
  | `(nlexpr| secp256r1Identity()) => some (.identity .secp256r1)
  | `(nlexpr| curve25519Base($value:num)) => some (.fieldConstant .curve25519 .base value)
  | `(nlexpr| curve25519Scalar($value:num)) => some (.fieldConstant .curve25519 .scalar value)
  | `(nlexpr| curve25519Point($x:num, $y:num)) => some (.pointConstant .curve25519 x y)
  | `(nlexpr| curve25519Identity()) => some (.identity .curve25519)
  | `(nlexpr| foreignNeg($value)) => some (.unary .neg value)
  | `(nlexpr| foreignInv($value)) => some (.unary .inv value)
  | `(nlexpr| curveMulGenerator($scalar)) => some (.unary .mulGenerator scalar)
  | `(nlexpr| curveX($point)) => some (.unary .x point)
  | `(nlexpr| curveY($point)) => some (.unary .y point)
  | `(nlexpr| foreignAdd($left, $right)) => some (.binary .add left right)
  | `(nlexpr| foreignSub($left, $right)) => some (.binary .sub left right)
  | `(nlexpr| foreignMul($left, $right)) => some (.binary .mul left right)
  | `(nlexpr| curveMul($point, $scalar)) => some (.binary .curveMul point scalar)
  | `(nlexpr| curveFromCoordinates($x, $y)) => some (.binary .fromCoordinates x y)
  | `(nlexpr| foreignToBytes($value)) => some (.toBytes value)
  | `(nlexpr| secp256k1EcdsaVerify($digest, $r, $s, $key)) =>
    some (.ecdsa .secp256k1 digest r s key)
  | `(nlexpr| secp256r1EcdsaVerify($digest, $r, $s, $key)) =>
    some (.ecdsa .secp256r1 digest r s key)
  | `(nlexpr| jubjubSchnorrVerify([$messages,*], $announcement, $response, $key)) =>
    some (.schnorr messages.getElems.toList announcement response key)
  | `(nlexpr| ed25519Verify($message, $r, $s, $key)) => some (.ed25519 message r s key)
  | `(nlexpr| secp256k1EthereumAddress($key)) => some (.ethereumAddress key)
  | _ => none

end Noctium.Surface
