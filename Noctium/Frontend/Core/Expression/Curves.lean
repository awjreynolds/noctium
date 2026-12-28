import Noctium.AddressRole
import Noctium.Crypto.Signatures
import Noctium.Frontend.Core.Expression.Shared
import Noctium.Frontend.Surface.Curves

namespace Noctium.Frontend.Core.Internal
open Lean Elab Command Surface

private abbrev Source := TSyntax `nlexpr
private abbrev Checked := Ty × TSyntax `term

private def lowerJubjubUnary (lower : Lower) (operation : JubjubUnary) (value : Source) :
    CommandElabM Checked := do
  match operation with
  | .reduceScalar =>
    pure (.jubjubScalar, ← `(Noctium.Expr.jubjubScalarFromNative $(← lowerAs lower value .native)))
  | .scalarToNative =>
    pure (.native, ← `(Noctium.Expr.jubjubScalarToNative $(← lowerAs lower value .jubjubScalar)))
  | .mulGenerator =>
    pure (.jubjubPoint, ← `(Noctium.Expr.jubjubMulGenerator $(← lowerAs lower value .jubjubScalar)))
  | .neg => pure (.jubjubPoint, ← `(Noctium.Expr.jubjubNeg $(← lowerAs lower value .jubjubPoint)))
  | .x => pure (.native, ← `(Noctium.Expr.jubjubCoordinate $(← lowerAs lower value .jubjubPoint) 0))
  | .y => pure (.native, ← `(Noctium.Expr.jubjubCoordinate $(← lowerAs lower value .jubjubPoint) 1))

private def lowerJubjubBinary (lower : Lower) (operation : JubjubBinary) (left right : Source) :
    CommandElabM Checked := do
  let operands := fun (leftType rightType : Ty) =>
    return (← lowerAs lower left leftType, ← lowerAs lower right rightType)
  let term ← match operation with
    | .mul =>
      let (point, scalar) ← operands .jubjubPoint .jubjubScalar
      `(Noctium.Expr.jubjubMul $point $scalar)
    | .add =>
      let (left, right) ← operands .jubjubPoint .jubjubPoint
      `(Noctium.Expr.jubjubAdd $left $right)
    | .fromCoordinates =>
      let (x, y) ← operands .native .native
      `(Noctium.Expr.jubjubFromCoordinates $x $y)
  pure (.jubjubPoint, term)

private def lowerFieldConstant (curve : Foreign.Curve) (role : FieldRole)
    (value : TSyntax `num) : CommandElabM Checked := do
  let kind := match role with
    | .base => Foreign.Kind.base curve
    | .scalar => .scalar curve
  let modulus := match role with
    | .base => curve.baseModulus
    | .scalar => curve.scalarModulus
  unless value.getNat < modulus do
    throwErrorAt value s!"{kind.sourceName} literal is not canonical"
  let curve ← foreignCurveTerm curve
  pure (.foreign kind, ← match role with
    | .base => `(Noctium.Expr.foreignBase $curve $value)
    | .scalar => `(Noctium.Expr.foreignScalar $curve $value))

private def lowerPointConstant (site : Syntax) (curve : Foreign.Curve) (x y : Nat) :
    CommandElabM Checked := do
  if let .error message := Foreign.encodePoint curve (.affine x y) then
    throwErrorAt site message
  pure (.foreign (.point curve), ← `(Noctium.Expr.foreignPoint $(← foreignCurveTerm curve)
    (Noctium.Foreign.Point.affine $(quote x) $(quote y))))

private def unaryType (site : Syntax) (operation : ForeignUnary) (type : Ty) :
    CommandElabM (Foreign.UnaryOp × Ty) := do
  match operation with
  | .neg =>
    let .foreign kind := type | throwErrorAt site "foreignNeg requires a foreign value"
    pure (.neg kind, type)
  | .inv =>
    let .foreign kind := type | throwErrorAt site "foreignInv requires a foreign field value"
    let some field := kind.fieldKind? | throwErrorAt site "foreignInv does not accept point values"
    pure (.inv field, type)
  | .mulGenerator =>
    let .foreign (.scalar curve) := type
      | throwErrorAt site "curveMulGenerator requires a foreign curve scalar"
    pure (.mulGenerator curve, .foreign (.point curve))
  | .x =>
    let .foreign (.point curve) := type
      | throwErrorAt site "curveX requires a foreign curve point"
    pure (.x curve, .foreign (.base curve))
  | .y =>
    let .foreign (.point curve) := type
      | throwErrorAt site "curveY requires a foreign curve point"
    pure (.y curve, .foreign (.base curve))

private def binaryType (site : Syntax) (operation : ForeignBinary) :
    Checked → Checked → CommandElabM (Foreign.BinaryOp × Ty)
  | (leftType, left), (rightType, right) => do
    match operation with
    | .add =>
      let (.foreign kind, .foreign other) := (leftType, rightType)
        | throwErrorAt site "foreignAdd requires two foreign values"
      unless kind == other do throwErrorAt site "foreignAdd requires matching curve and role"
      pure (.add kind, leftType)
    | .sub =>
      let (.foreign kind, .foreign other) := (leftType, rightType)
        | throwErrorAt site "foreignSub requires two foreign values"
      unless kind == other do throwErrorAt site "foreignSub requires matching curve and role"
      pure (.sub kind, leftType)
    | .mul =>
      let (.foreign kind, .foreign other) := (leftType, rightType)
        | throwErrorAt site "foreignMul requires two foreign field values"
      unless kind == other do throwErrorAt site "foreignMul requires matching curve and field role"
      let some field := kind.fieldKind?
        | throwErrorAt site "foreignMul does not accept point values"
      pure (.mul field, leftType)
    | .curveMul =>
      let .foreign (.point curve) := leftType
        | throwErrorAt left "curveMul requires a curve point as its first argument"
      let .foreign (.scalar scalarCurve) := rightType
        | throwErrorAt right "curveMul requires a matching curve scalar"
      unless curve == scalarCurve do
        throwErrorAt site "curveMul requires matching curve families"
      pure (.ecMul curve, leftType)
    | .fromCoordinates =>
      let (.foreign (.base curve), .foreign (.base other)) := (leftType, rightType)
        | throwErrorAt site "curveFromCoordinates requires two foreign base-field values"
      unless curve == other do
        throwErrorAt site "curveFromCoordinates requires matching curve families"
      pure (.fromCoordinates curve, .foreign (.point curve))

private def lowerEcdsa (lower : Lower) (curve : Foreign.Curve) (site digest r s key : Source) :
    CommandElabM Checked := do
  let verify ← match curve with
    | .secp256k1 => `(Noctium.Crypto.secp256k1EcdsaVerify)
    | .secp256r1 => `(Noctium.Crypto.secp256r1EcdsaVerify)
    | .curve25519 => throwErrorAt site "ECDSA has no curve25519 form"
  let digest ← lowerAs lower digest (.bytes 32)
  let r ← lowerAs lower r (.foreign (.scalar curve))
  let s ← lowerAs lower s (.foreign (.scalar curve))
  let key ← lowerAs lower key (.foreign (.point curve))
  pure (.bool, ← `($verify $digest $r $s $key))

private def lowerSchnorr (lower : Lower) (env : Bindings) (site : Source)
    (messages : List Source) (signature : Source × Source × Source) : CommandElabM Checked := do
  let (announcement, response, key) := signature
  unless messages.length ≤ maxSchnorrMessageFields do
    throwErrorAt site s!"jubjubSchnorrVerify message exceeds {maxSchnorrMessageFields} Native fields"
  let terms ← messages.mapM fun value => lowerAs lower value .native
  let messageList ← nativeExprListTerm terms
  let announcement ← lowerAs lower announcement .jubjubPoint
  let response ← lowerAs lower response .jubjubScalar
  let key ← lowerAs lower key .jubjubPoint
  let verify := fun (announcement key : TSyntax `term) =>
    return (Ty.bool,
      ← `(Noctium.Crypto.jubjubSchnorrVerify $messageList $announcement $response $key))
  if messages.length + 4 ≤ Types.maxCryptoOperands then return ← verify announcement key
  bindExpression env "$schnorrR" .jubjubPoint announcement [messageList, response, key]
    fun announcement =>
      bindExpression env "$schnorrKey" .jubjubPoint key [messageList, response, announcement]
        fun key => verify announcement key

private def lowerEd25519 (lower : Lower) (site message r s key : Source) :
    CommandElabM Checked := do
  let (type, message) ← lower message
  let .bytes length := type | throwErrorAt site "ed25519Verify requires a Bytes message"
  unless length ≤ Crypto.maxEd25519MessageBytes do
    throwErrorAt site s!"ed25519Verify message exceeds {Crypto.maxEd25519MessageBytes} bytes"
  let r ← lowerAs lower r (.foreign (.point .curve25519))
  let s ← lowerAs lower s (.foreign (.scalar .curve25519))
  let key ← lowerAs lower key (.foreign (.point .curve25519))
  pure (.bool, ← `(Noctium.Crypto.ed25519Verify $message $r $s $key))

def lowerCurve (lower : Lower) (env : Bindings) (site : TSyntax `nlexpr) :
    Curve (TSyntax `nlexpr) → CommandElabM (Ty × TSyntax `term)
  | .jubjubUnary operation value => lowerJubjubUnary lower operation value
  | .jubjubBinary operation left right => lowerJubjubBinary lower operation left right
  | .hashToCurve values => do
    unless values.length ≤ Types.maxCryptoOperands do
      throwErrorAt site s!"hashToCurve input count exceeds the maximum of {Types.maxCryptoOperands}"
    let values ← nativeExprListTerm (← values.mapM fun value => lowerAs lower value .native)
    pure (.jubjubPoint, ← `(Noctium.Expr.hashToCurve $values))
  | .fieldConstant curve role value => lowerFieldConstant curve role value
  | .pointConstant curve x y => lowerPointConstant site curve x.getNat y.getNat
  | .identity curve => do
    pure (.foreign (.point curve), ← `(Noctium.Expr.foreignIdentity $(← foreignCurveTerm curve)))
  | .unary operation value => do
    let (type, value) ← lower value
    let (operation, result) ← unaryType site operation type
    pure (result, ← `(Noctium.Expr.foreignUnary $(← foreignUnaryOpTerm operation) $value))
  | .binary operation left right => do
    let left ← lower left
    let right ← lower right
    let (operation, result) ← binaryType site operation left right
    let operation ← foreignBinaryOpTerm operation
    pure (result, ← `(Noctium.Expr.foreignBinary $operation $(left.2) $(right.2)))
  | .toBytes value => do
    let (type, value) ← lower value
    let .foreign kind := type | throwErrorAt site "foreignToBytes requires a foreign curve value"
    pure (.bytes kind.byteLength, ← `(Noctium.Expr.foreignToBytes $value))
  | .ecdsa curve digest r s key => lowerEcdsa lower curve site digest r s key
  | .schnorr messages announcement response key =>
    lowerSchnorr lower env site messages (announcement, response, key)
  | .ed25519 message r s key => lowerEd25519 lower site message r s key
  | .ethereumAddress key => do
    let key ← lowerAs lower key (.foreign (.point .secp256k1))
    pure (.bytes 20, ← `(Noctium.Crypto.secp256k1EthereumAddress $key))

def curveMayFail (mayFail : TSyntax `nlexpr → _root_.Bool) :
    Curve (TSyntax `nlexpr) → _root_.Bool
  | .jubjubUnary _ value => mayFail value
  | .jubjubBinary .mul left right | .jubjubBinary .add left right => mayFail left || mayFail right
  | .fieldConstant .. | .pointConstant .. | .identity _ => Bool.false
  | .jubjubBinary .fromCoordinates _ _ | .hashToCurve _ | .unary .. | .binary .. | .toBytes _
  | .ecdsa .. | .schnorr .. | .ed25519 .. | .ethereumAddress _ => Bool.true

def curveTrace (trace : TSyntax `nlexpr → CommandElabM (LeafTrace × Option Ty)) :
    Curve (TSyntax `nlexpr) → CommandElabM (LeafTrace × Option Ty)
  | .jubjubUnary .. | .jubjubBinary .. | .hashToCurve _ | .fieldConstant .. | .pointConstant ..
  | .identity _ | .unary .. | .binary .. | .ecdsa .. | .schnorr .. | .ed25519 .. =>
    pure (.raw, none)
  | .toBytes value => do
    match ← trace value with
    | (trace, some (.foreign kind)) =>
      pure (.ofBytesOp (.foreignToBytes kind) [trace], some (.bytes kind.byteLength))
    | (.raw, _) => pure (.raw, none)
    | _ => pure (.undetermined, none)
  | .ethereumAddress _ => pure (.raw, some (.bytes 20))

end Noctium.Frontend.Core.Internal
