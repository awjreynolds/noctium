import Noctium.Authoring.Expression.Shared
import Noctium.Crypto.Signatures
import Noctium.Frontend.Surface.Curves
import Noctium.Frontend.Surface.SourceText

namespace Noctium.Authoring.Internal
open Lean Elab Command Surface
open Noctium.Helpers

private abbrev Source := TSyntax `nlexpr

private def applyCurve (site : Syntax) (operation : CurveOp) (values : List Lowered) :
    ExprM Lowered := do
  let (expected, result) := operation.signature
  unless values.length == expected.length do
    throwErrorAt site s!"{operation.operationName} argument count mismatch"
  for (value, type) in values.zip expected do
    unless value.type == .scalar type do
      throwErrorAt site s!"{operation.operationName} argument type mismatch"
  let checks := match operation with
    | .fromCoordinates => ["Jubjub point coordinate validation"]
    | .foreignUnary (.inv _) => ["foreign inverse nonzero check"]
    | .foreignUnary (.x _) | .foreignUnary (.y _) => ["foreign point coordinate validity"]
    | .foreignBinary (.fromCoordinates _) => ["foreign point membership validation"]
    | _ => []
  let value := mergeLowered (.scalar result) (.curve operation (values.map (·.term))) values
  pure {value with generatedValidity := (value.generatedValidity ++ checks).eraseDups}

private def lowerJubjub (context : LowerContext) (site : Syntax) (operation : CurveOp)
    (arguments : List Source) : ExprM Lowered := do
  let expected := operation.signature.1
  let values ← (arguments.zip expected).mapM fun (argument, type) => lowerAs context argument type
  for (value, type) in values.zip expected do
    if type == .native then rejectNominalFieldErasure site operation.operationName value
    let .scalar found := value.type
      | throwErrorAt site "curve operation argument cannot be Unit"
    unless found == type do throwErrorAt site s!"{operation.operationName} argument type mismatch"
  applyCurve site operation values

private def jubjubUnary : JubjubUnary → CurveOp
  | .reduceScalar => .scalarFromNative
  | .scalarToNative => .scalarToNative
  | .mulGenerator => .mulGenerator
  | .neg => .neg
  | .x => .x
  | .y => .y

private def jubjubBinary : JubjubBinary → CurveOp
  | .mul => .mul
  | .add => .add
  | .fromCoordinates => .fromCoordinates

private def lowerConstant (site : Syntax) (kind : Foreign.Kind)
    (encoding : Except String (List Nat)) : ExprM Lowered := do
  match encoding with
  | .ok encoding => pure {type := .scalar (.foreign kind), term := .foreignConstant kind encoding}
  | .error message => throwErrorAt site message

private def lowerUnary (context : LowerContext) (site : Syntax) (operation : ForeignUnary)
    (source : Source) : ExprM Lowered := do
  let value ← context.lower source none Bool.false
  let requireForeign := fun (name : String) => do
    let .scalar (.foreign kind) := value.type
      | throwErrorAt site s!"{name} requires a foreign value"
    pure kind
  let operation ← match operation with
    | .neg => return ← applyCurve site (.foreignUnary (.neg (← requireForeign "neg"))) [value]
    | .inv =>
      let some field := (← requireForeign "inv").fieldKind?
        | throwErrorAt site "foreignInv does not accept points"
      pure (Foreign.UnaryOp.inv field)
    | .mulGenerator =>
      let .scalar curve ← requireForeign "mulGenerator"
        | throwErrorAt site "curveMulGenerator requires a foreign scalar"
      pure (.mulGenerator curve)
    | .x =>
      let .point curve ← requireForeign "x"
        | throwErrorAt site "curveX requires a foreign point"
      pure (.x curve)
    | .y =>
      let .point curve ← requireForeign "y"
        | throwErrorAt site "curveY requires a foreign point"
      pure (.y curve)
  applyCurve site (.foreignUnary operation) [value]

private def binaryOperation (site : Syntax) (operation : ForeignBinary)
    (left right : Lowered) : ExprM Foreign.BinaryOp := do
  let requireForeign := fun (name : String) => do
    let (.scalar (.foreign left), .scalar (.foreign right)) := (left.type, right.type)
      | throwErrorAt site s!"{name} requires foreign values"
    pure (left, right)
  match operation with
  | .add =>
    let (kind, other) ← requireForeign "add"
    unless kind == other do throwErrorAt site "foreignAdd requires matching foreign types"
    pure (.add kind)
  | .sub =>
    let (kind, other) ← requireForeign "sub"
    unless kind == other do throwErrorAt site "foreignSub requires matching foreign types"
    pure (.sub kind)
  | .mul =>
    let (kind, other) ← requireForeign "mul"
    unless kind == other do throwErrorAt site "foreignMul requires matching foreign types"
    let some field := kind.fieldKind? | throwErrorAt site "foreignMul does not multiply points"
    pure (.mul field)
  | .curveMul =>
    let (.point curve, .scalar other) ← requireForeign "ecMul"
      | throwErrorAt site "curveMul requires a foreign point and matching scalar"
    unless curve == other do throwErrorAt site "curveMul requires a matching curve scalar"
    pure (.ecMul curve)
  | .fromCoordinates =>
    let (.base curve, .base other) ← requireForeign "fromCoordinates"
      | throwErrorAt site "curveFromCoordinates requires two matching foreign base values"
    unless curve == other do
      throwErrorAt site "curveFromCoordinates requires a matching curve family"
    pure (.fromCoordinates curve)

private abbrev Operand := Lowered × String

private def bound (operands : List Operand) : List Statement :=
  operands.flatMap fun (value, name) => value.before ++ [.bind name value.type value.term]

private def verified (site : Source) (note : String) (before : List Statement)
    (values : List Lowered) (formula : List Helpers.Term × Helpers.Term) : ExprM Lowered := do
  let span ← liftM (spanValue site)
  let result := mergeLowered (.scalar .bool) formula.2 values
  pure {result with
    before := before ++ formula.1.map fun check => .assert (.at span check)
    generatedValidity := s!"{note} for {sourceText site}" :: result.generatedValidity}

private def lowerEcdsa (context : LowerContext) (site : Source) (curve : Foreign.Curve)
    (signature : Source × Source × Source × Source) : ExprM Lowered := do
  let (digest, r, s, key) := signature
  let operand := fun (source : Source) (type : Ty) => do
    let value ← context.lower source none Bool.false
    unless value.type == .scalar type do
      throwErrorAt source "ECDSA requires a Bytes32 digest and matching curve scalars and key"
    pure (value, ← freshIterationRef "ecdsa-argument")
  let digest ← operand digest (.bytes 32)
  let r ← operand r (.foreign (.scalar curve))
  let s ← operand s (.foreign (.scalar curve))
  let key ← operand key (.foreign (.point curve))
  let formula ← match Crypto.readableEcdsaChecks curve digest.2 r.2 s.2 key.2 with
    | .ok formula => pure formula
    | .error message => throwErrorAt site message
  let operands := [digest, r, s, key]
  verified site "non-identity key" (bound operands) (operands.map Prod.fst) formula

private def lowerSchnorr (context : LowerContext) (site : Source) (messages : List Source)
    (signature : Source × Source × Source) : ExprM Lowered := do
  let (announcement, response, key) := signature
  unless messages.length ≤ maxSchnorrMessageFields do
    throwErrorAt site s!"jubjubSchnorrVerify message exceeds {maxSchnorrMessageFields} Native fields"
  let operand := fun (source : Source) (type : Ty) => do
    let value ← lowerAs context source type
    unless value.type == .scalar type do
      throwErrorAt source "Jubjub Schnorr signature argument type mismatch"
    pure (value, ← freshIterationRef s!"schnorr-argument-{context.callPrefix}")
  let messages ← messages.mapM fun source => operand source .native
  let announcement ← operand announcement .jubjubPoint
  let response ← operand response .jubjubScalar
  let key ← operand key .jubjubPoint
  let staged := messages.map fun (value, name) =>
    match value.term with
    | .native number => (Expr.native number, value.before)
    | .ref reference => (.ref (ty := .native) reference, value.before)
    | _ => (.ref (ty := .native) name, bound [(value, name)])
  let formula ← match Crypto.readableJubjubSchnorrChecks (staged.map Prod.fst)
      announcement.2 response.2 key.2 with
    | .ok formula => pure formula
    | .error message => throwErrorAt site message
  let operands := [announcement, response, key]
  verified site "non-identity Jubjub key" (staged.flatMap Prod.snd ++ bound operands)
    ((messages ++ operands).map Prod.fst) formula

private def lowerEd25519 (context : LowerContext) (site message : Source)
    (signature : Source × Source × Source) : ExprM Lowered := do
  let (r, s, key) := signature
  let fresh := freshIterationRef s!"ed25519-argument-{context.callPrefix}"
  let operand := fun (source : Source) (type : Ty) => do
    let value ← lowerAs context source type
    unless value.type == .scalar type do
      throwErrorAt source "Ed25519 signature argument type mismatch"
    pure (value, ← fresh)
  let value ← context.lower message none Bool.false
  let .scalar (.bytes length) := value.type
    | throwErrorAt message "ed25519Verify requires a Bytes message"
  unless length ≤ Crypto.maxEd25519MessageBytes do
    throwErrorAt site s!"ed25519Verify message exceeds {Crypto.maxEd25519MessageBytes} bytes"
  let message := (value, ← fresh)
  let r ← operand r (.foreign (.point .curve25519))
  let s ← operand s (.foreign (.scalar .curve25519))
  let key ← operand key (.foreign (.point .curve25519))
  let formula ← match Crypto.readableEd25519Checks length message.2 r.2 s.2 key.2 with
    | .ok formula => pure formula
    | .error message => throwErrorAt site message
  let operands := [message, r, s, key]
  verified site "non-identity Ed25519 key" (bound operands) (operands.map Prod.fst) formula

private def lowerEthereumAddress (context : LowerContext) (site source : Source) :
    ExprM Lowered := do
  let key ← context.lower source none Bool.false
  let kind := Foreign.Kind.point .secp256k1
  unless key.type == .scalar (.foreign kind) do
    throwErrorAt source "secp256k1EthereumAddress requires a Secp256k1Point"
  let name ← freshIterationRef "ethereum-address-key"
  let point := Helpers.Term.ref name
  let identity := Helpers.Term.foreignConstant kind (Foreign.identityEncoding .secp256k1)
  let nonIdentity := Helpers.Term.eq (.eq point identity) (.bool Bool.false)
  let encode (coordinate : Foreign.UnaryOp) : Helpers.Term :=
    .bytes (.reverseBytes 32) [.bytes (.foreignToBytes (.base .secp256k1))
      [.curve (.foreignUnary coordinate) [point]]]
  let coordinates := Helpers.Term.bytes (.concatBytes 32 32)
    [encode (.x .secp256k1), encode (.y .secp256k1)]
  let span ← liftM (spanValue site)
  pure {key with
    type := .scalar (.bytes 20)
    term := .bytes (.sliceBytes 32 12 32) [.bytes (.keccak256 64) [coordinates]]
    before := bound [(key, name)] ++ [.assert (.at span nonIdentity)]
    generatedValidity := s!"non-identity key for {sourceText site}" :: key.generatedValidity}

def lowerCurve (context : LowerContext) (site : TSyntax `nlexpr) :
    Curve (TSyntax `nlexpr) → ExprM Lowered
  | .jubjubUnary operation value => lowerJubjub context site (jubjubUnary operation) [value]
  | .jubjubBinary operation left right =>
    lowerJubjub context site (jubjubBinary operation) [left, right]
  | .hashToCurve values => do
    if values.length > Types.maxCryptoOperands then
      throwErrorAt site s!"hashToCurve input count exceeds the maximum of {Types.maxCryptoOperands}"
    lowerJubjub context site (.hashToCurve values.length) values
  | .fieldConstant curve role value => do
    let kind := match role with
      | .base => Foreign.Kind.base curve
      | .scalar => .scalar curve
    lowerConstant site kind (Foreign.encodeField kind value.getNat)
  | .pointConstant curve x y =>
    lowerConstant site (.point curve) (Foreign.encodePoint curve (.affine x.getNat y.getNat))
  | .identity curve => lowerConstant site (.point curve) (.ok (Foreign.identityEncoding curve))
  | .unary operation value => lowerUnary context site operation value
  | .binary operation left right => do
    let left ← context.lower left none Bool.false
    let right ← context.lower right none Bool.false
    applyCurve site (.foreignBinary (← binaryOperation site operation left right)) [left, right]
  | .toBytes value => do
    let value ← context.lower value none Bool.false
    let .scalar (.foreign kind) := value.type
      | throwErrorAt site "foreignToBytes requires a foreign value"
    applyBytes site (.foreignToBytes kind) [value]
  | .ecdsa curve digest r s key => lowerEcdsa context site curve (digest, r, s, key)
  | .schnorr messages announcement response key =>
    lowerSchnorr context site messages (announcement, response, key)
  | .ed25519 message r s key => lowerEd25519 context site message (r, s, key)
  | .ethereumAddress key => lowerEthereumAddress context site key

end Noctium.Authoring.Internal
