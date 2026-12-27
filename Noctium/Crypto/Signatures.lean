import Noctium.Helpers.Wire

namespace Noctium.Crypto

/-! Compact-compatible typed records used to pass signature components as one value.
The fields retain their curve-specific Lean expression types. -/

structure JubjubSchnorrSignature where
  announcement : Expr .jubjubPoint
  response : Expr .jubjubScalar
  deriving Repr

structure Secp256k1EcdsaSignature where
  r : Expr (.foreign (.scalar .secp256k1))
  s : Expr (.foreign (.scalar .secp256k1))
  deriving Repr

structure Secp256r1EcdsaSignature where
  r : Expr (.foreign (.scalar .secp256r1))
  s : Expr (.foreign (.scalar .secp256r1))
  deriving Repr

structure Ed25519Signature where
  r : Expr (.foreign (.point .curve25519))
  s : Expr (.foreign (.scalar .curve25519))
  deriving Repr

private def signatureCodec (id : Types.DeclId) (fields : List (String × Ty)) : Helpers.Wire.Codec := {
  payload := .structure id
  frameBytes := 64
  composites := {structures := [{id, fields := fields.map fun (name, ty) =>
    {name, type := .scalar ty}}]}
}

/-- An invalid signature gives false, so the caller decides what follows. Zero has no inverse and
the identity has no coordinates: a valid value takes the place of each, and the result excludes
both cases. An identity public key stays refused. -/
private def ecdsaChecks (curve : Foreign.Curve) (msgHash : Expr (.bytes 32))
    (r s : Expr (.foreign (.scalar curve)))
    (pk : Expr (.foreign (.point curve))) : List (Expr .bool) × Expr .bool := Id.run do
  let digestModOrder : Expr (.foreign (.scalar curve)) :=
    .foreignFromBytes (.scalar curve) (.reverseBytes32 msgHash)
  let zeroS := .eq s (.foreignScalar curve 0)
  let w : Expr (.foreign (.scalar curve)) :=
    .foreignUnary (.inv (.scalar curve)) (.select zeroS (.foreignScalar curve 1) s)
  let u1 : Expr (.foreign (.scalar curve)) := .foreignBinary (.mul (.scalar curve)) digestModOrder w
  let u2 : Expr (.foreign (.scalar curve)) := .foreignBinary (.mul (.scalar curve)) r w
  let generatorTerm : Expr (.foreign (.point curve)) :=
    .foreignUnary (.mulGenerator curve) u1
  let publicKeyTerm : Expr (.foreign (.point curve)) := .foreignBinary (.ecMul curve) pk u2
  let point : Expr (.foreign (.point curve)) :=
    .foreignBinary (.add (.point curve)) generatorTerm publicKeyTerm
  let identityPoint := .eq point (.foreignIdentity curve)
  let x : Expr (.foreign (.base curve)) :=
    .foreignUnary (.x curve) (.select identityPoint pk point)
  let xModN : Expr (.foreign (.scalar curve)) := .foreignFromBytes (.scalar curve) (.foreignToBytes x)
  let nonIdentity := .eq (.eq pk (.foreignIdentity curve)) (.bool false)
  let nonzeroR := .eq (.eq r (.foreignScalar curve 0)) (.bool false)
  let nonzeroS := .eq zeroS (.bool false)
  let hasCoordinates := .eq identityPoint (.bool false)
  return ([nonIdentity],
    .boolAnd (.boolAnd nonzeroR nonzeroS) (.boolAnd hasCoordinates (.eq xModN r)))

private def ecdsaVerify (curve : Foreign.Curve) (msgHash : Expr (.bytes 32))
    (r s : Expr (.foreign (.scalar curve)))
    (pk : Expr (.foreign (.point curve))) : Expr .bool :=
  let (checks, equation) := ecdsaChecks curve msgHash r s pk
  checks.foldr (fun check result => .assertE check result) equation

-- Readable circuits schedule these same checks before the equation in the witness plan.
private partial def readableSignatureTerm : Expr ty → Except String Helpers.Term
  | .ref name => pure (.ref name)
  | .native value => pure (.native value)
  | .bool value => pure (.bool value)
  | .eq left right => return .eq (← readableSignatureTerm left) (← readableSignatureTerm right)
  | .boolAnd left right =>
    return .boolAnd (← readableSignatureTerm left) (← readableSignatureTerm right)
  -- A recipe selects between a constant or public value and the operand that its condition tests.
  -- The operand keeps its private origins, so the caller must still disclose the result.
  | .select condition yes no =>
    return .select (.disclose {} (← readableSignatureTerm condition))
      (← readableSignatureTerm yes) (← readableSignatureTerm no)
  | .foreignPoint curve point =>
    return .foreignConstant (.point curve) (← Foreign.encodePoint curve point)
  | .foreignScalar curve value =>
    return .foreignConstant (.scalar curve) (← Foreign.encodeField (.scalar curve) value)
  | .foreignBase curve value =>
    return .foreignConstant (.base curve) (← Foreign.encodeField (.base curve) value)
  | .foreignUnary operation operand =>
    return .curve (.foreignUnary operation) [← readableSignatureTerm operand]
  | .foreignBinary operation left right =>
    return .curve (.foreignBinary operation)
      [← readableSignatureTerm left, ← readableSignatureTerm right]
  | .jubjubCoordinate point index => do
    let operation ← match index with
      | 0 => pure .x
      | 1 => pure .y
      | _ => throw "Jubjub coordinate index is out of range"
    return .curve operation [← readableSignatureTerm point]
  | .jubjubScalarFromNative value =>
    return .curve .scalarFromNative [← readableSignatureTerm value]
  | .jubjubMulGenerator scalar =>
    return .curve .mulGenerator [← readableSignatureTerm scalar]
  | .jubjubMul point scalar =>
    return .curve .mul [← readableSignatureTerm point, ← readableSignatureTerm scalar]
  | .jubjubAdd left right =>
    return .curve .add [← readableSignatureTerm left, ← readableSignatureTerm right]
  | .jubjubFromCoordinates x y =>
    return .curve .fromCoordinates [← readableSignatureTerm x, ← readableSignatureTerm y]
  | .transientHash (.jubjubCoordinate r 0 :: .jubjubCoordinate _ 1 ::
      .jubjubCoordinate key 0 :: .jubjubCoordinate _ 1 :: message) =>
    return .bytes .jubjubSchnorrChallenge
      ((← readableSignatureTerm r) :: (← readableSignatureTerm key) ::
        (← message.mapM readableSignatureTerm))
  | .sha512Fab _ layout values =>
    return .bytes (.fabDigest .sha512 layout (values.map Sigma.fst))
      (← values.mapM fun value => readableSignatureTerm value.2)
  | .concatBytes (leftLength := leftLength) (rightLength := rightLength) left right =>
    return .bytes (.concatBytes leftLength rightLength)
      [← readableSignatureTerm left, ← readableSignatureTerm right]
  | .sha512 (length := length) value =>
    return .bytes (.sha512 length) [← readableSignatureTerm value]
  | .reverseBytes32 bytes => return .bytes .reverseBytes32 [← readableSignatureTerm bytes]
  | .foreignFromBytes (length := length) kind bytes =>
    return .bytes (.reduceBytes (.foreign kind) length) [← readableSignatureTerm bytes]
  | .foreignToBytes (kind := kind) operand =>
    return .bytes (.foreignToBytes kind) [← readableSignatureTerm operand]
  | _ => throw "operation in the signature recipe lacks a readable witness representation"

def readableEcdsaChecks (curve : Foreign.Curve) (digest r s key : String) :
    Except String (List Helpers.Term × Helpers.Term) := do
  let (checks, equation) := ecdsaChecks curve (.ref digest) (.ref r) (.ref s) (.ref key)
  return (← checks.mapM readableSignatureTerm, ← readableSignatureTerm equation)

def secp256k1EcdsaVerify (msgHash : Expr (.bytes 32))
    (r s : Expr (.foreign (.scalar .secp256k1)))
    (pk : Expr (.foreign (.point .secp256k1))) : Expr .bool :=
  ecdsaVerify .secp256k1 msgHash r s pk

namespace Secp256k1EcdsaSignature

def codec : Helpers.Wire.Codec := signatureCodec "Noctium.Crypto.Secp256k1EcdsaSignature"
  [("r", .foreign (.scalar .secp256k1)), ("s", .foreign (.scalar .secp256k1))]

def verify (msgHash : Expr (.bytes 32)) (signature : Secp256k1EcdsaSignature)
    (pk : Expr (.foreign (.point .secp256k1))) : Expr .bool :=
  secp256k1EcdsaVerify msgHash signature.r signature.s pk

end Secp256k1EcdsaSignature

def secp256r1EcdsaVerify (msgHash : Expr (.bytes 32))
    (r s : Expr (.foreign (.scalar .secp256r1)))
    (pk : Expr (.foreign (.point .secp256r1))) : Expr .bool :=
  ecdsaVerify .secp256r1 msgHash r s pk

namespace Secp256r1EcdsaSignature

def codec : Helpers.Wire.Codec := signatureCodec "Noctium.Crypto.Secp256r1EcdsaSignature"
  [("r", .foreign (.scalar .secp256r1)), ("s", .foreign (.scalar .secp256r1))]

def verify (msgHash : Expr (.bytes 32)) (signature : Secp256r1EcdsaSignature)
    (pk : Expr (.foreign (.point .secp256r1))) : Expr .bool :=
  secp256r1EcdsaVerify msgHash signature.r signature.s pk

end Secp256r1EcdsaSignature

private def jubjubSchnorrChecks (msg : List (Expr .native))
    (announcement : Expr .jubjubPoint) (response : Expr .jubjubScalar)
    (pk : Expr .jubjubPoint) : List (Expr .bool) × Expr .bool := Id.run do
  let challenge := Expr.jubjubScalarFromNative (Expr.jubjubSchnorrChallenge announcement pk msg)
  let lhs := Expr.jubjubMulGenerator response
  let rhs := Expr.jubjubAdd announcement (Expr.jubjubMul pk challenge)
  let identity := Expr.jubjubFromCoordinates (.native 0) (.native 1)
  let nonIdentity := Expr.eq (.eq pk identity) (.bool false)
  return ([nonIdentity], .eq lhs rhs)

def jubjubSchnorrVerify (msg : List (Expr .native))
    (announcement : Expr .jubjubPoint) (response : Expr .jubjubScalar)
    (pk : Expr .jubjubPoint) : Expr .bool := Id.run do
  let (checks, equation) := jubjubSchnorrChecks msg announcement response pk
  return checks.foldr (fun check result => .assertE check result) equation

def readableJubjubSchnorrChecks (messages : List (Expr .native))
    (announcement response key : String) : Except String (List Helpers.Term × Helpers.Term) := do
  let (checks, equation) := jubjubSchnorrChecks
    messages (.ref announcement) (.ref response) (.ref key)
  return (← checks.mapM readableSignatureTerm, ← readableSignatureTerm equation)

namespace JubjubSchnorrSignature

def codec : Helpers.Wire.Codec := signatureCodec "Noctium.Crypto.JubjubSchnorrSignature"
  [("announcement", .jubjubPoint), ("response", .jubjubScalar)]

def verify (msg : List (Expr .native)) (signature : JubjubSchnorrSignature)
    (pk : Expr .jubjubPoint) : Expr .bool :=
  jubjubSchnorrVerify msg signature.announcement signature.response pk

end JubjubSchnorrSignature

/-- The target accepts each compressed point and the message as separate
fixed-byte atoms in a single SHA-512 preimage. -/
def maxEd25519MessageBytes : Nat := min maxBytesLength maxByteOperationLength

private def ed25519Checks {length : Nat} (msg : Expr (.bytes length))
    (r : Expr (.foreign (.point .curve25519)))
    (s : Expr (.foreign (.scalar .curve25519)))
    (pk : Expr (.foreign (.point .curve25519))) : List (Expr .bool) × Expr .bool := Id.run do
  let encodedR : Expr (.bytes 32) := .foreignToBytes r
  let encodedPk : Expr (.bytes 32) := .foreignToBytes pk
  let challengeBytes : Expr (.bytes 64) :=
    if 64 + length ≤ maxByteOperationLength then
      .sha512 (.concatBytes (.concatBytes encodedR encodedPk) msg)
    else
      -- FAB fixed-byte atoms concatenate in order without length tags or padding.
      .sha512Fab {} (.tuple [.bytes 32, .bytes 32, .bytes length])
        [⟨_, encodedR⟩, ⟨_, encodedPk⟩, ⟨_, msg⟩]
  let challengeModOrder : Expr (.foreign (.scalar .curve25519)) :=
    .foreignFromBytes (.scalar .curve25519) challengeBytes
  let lhs : Expr (.foreign (.point .curve25519)) :=
    .foreignUnary (.mulGenerator .curve25519) s
  let publicKeyTerm : Expr (.foreign (.point .curve25519)) :=
    .foreignBinary (.ecMul .curve25519) pk challengeModOrder
  let rhs : Expr (.foreign (.point .curve25519)) :=
    .foreignBinary (.add (.point .curve25519)) r publicKeyTerm
  let x : Expr (.foreign (.base .curve25519)) := .foreignUnary (.x .curve25519) pk
  let nonIdentity := .eq (.eq x (.foreignBase .curve25519 0)) (.bool false)
  return ([nonIdentity], .eq lhs rhs)

def ed25519Verify {length : Nat} (msg : Expr (.bytes length))
    (r : Expr (.foreign (.point .curve25519)))
    (s : Expr (.foreign (.scalar .curve25519)))
    (pk : Expr (.foreign (.point .curve25519))) : Expr .bool := Id.run do
  let (checks, equation) := ed25519Checks msg r s pk
  return checks.foldr (fun check result => .assertE check result) equation

def readableEd25519Checks (messageLength : Nat) (message r s key : String) :
    Except String (List Helpers.Term × Helpers.Term) := do
  let (checks, equation) := ed25519Checks (.ref message : Expr (.bytes messageLength))
    (.ref r) (.ref s) (.ref key)
  return (← checks.mapM readableSignatureTerm, ← readableSignatureTerm equation)

namespace Ed25519Signature

def codec : Helpers.Wire.Codec := signatureCodec "Noctium.Crypto.Ed25519Signature"
  [("r", .foreign (.point .curve25519)), ("s", .foreign (.scalar .curve25519))]

def verify {length : Nat} (msg : Expr (.bytes length)) (signature : Ed25519Signature)
    (pk : Expr (.foreign (.point .curve25519))) : Expr .bool :=
  ed25519Verify msg signature.r signature.s pk

end Ed25519Signature

def secp256k1EthereumAddress (pk : Expr (.foreign (.point .secp256k1))) : Expr (.bytes 20) :=
  let x : Expr (.foreign (.base .secp256k1)) := .foreignUnary (.x .secp256k1) pk
  let y : Expr (.foreign (.base .secp256k1)) := .foreignUnary (.y .secp256k1) pk
  let coordinates := Expr.concatBytes (Expr.reverseBytes (.foreignToBytes x))
    (Expr.reverseBytes (.foreignToBytes y))
  let address := Expr.sliceBytes (.keccak256 coordinates) 12 32
  let nonIdentity := Expr.eq (Expr.eq pk (.foreignIdentity .secp256k1)) (.bool false)
  Expr.assertE nonIdentity address

end Noctium.Crypto
