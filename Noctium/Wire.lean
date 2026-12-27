import Noctium.ExpressionNames

namespace Noctium.Wire

structure ScalarCodec (type : Ty) where
  width : Nat
  encode : Expr type → Expr (.bytes width)
  decode : {length : Nat} → Expr (.bytes length) → Expr type

/-- A prime field that a 32-byte string can overflow: `reduce` takes the value of the bytes modulo
the field order, and `encode` gives its one canonical encoding. -/
private structure FieldBytes (type : Ty) where
  reduce : {length : Nat} → Expr (.bytes length) → Expr type
  encode : Expr type → Expr (.bytes 32)

private def reduceNativeField {length : Nat} (value : Expr (.bytes length)) : Expr type :=
  if exact : length = 32 then .fromBytes32 (exact ▸ value) else .fromBytes value

private def nativeBytes : FieldBytes .native := ⟨reduceNativeField, .toBytes32⟩

private def fieldBytes : (type : Ty) → Option (FieldBytes type)
  | .native => some nativeBytes
  | .jubjubScalar => some ⟨reduceNativeField, .toBytes32⟩
  | .foreign (.base curve) => some ⟨.foreignFromBytes (.base curve), .foreignToBytes⟩
  | .foreign (.scalar curve) => some ⟨.foreignFromBytes (.scalar curve), .foreignToBytes⟩
  | _ => none

/-- Decode 32 bytes and refuse every encoding but the canonical one. `reduce` alone would give one
value for several inputs, so both chunks of the round trip are compared. -/
private def FieldBytes.decodeFrame (field : FieldBytes type) (frame : Expr (.bytes 32)) :
    Expr type :=
  let input : Expr (.bytes 32) := .ref "$deserializeBytes"
  let result : Expr type := .ref "$deserializeResult"
  let encoded : Expr (.bytes 32) := .ref "$deserializeEncoded"
  .letE "$deserializeBytes" frame
    (.letE "$deserializeResult" (field.reduce input)
      (.letE "$deserializeEncoded" (field.encode result)
        (.assertE (.eq (.bytesField encoded 0) (.bytesField input 0))
          (.assertE (.eq (.bytesField encoded 1) (.bytesField input 1)) result))))

/-- Check that every byte from the given offset is zero. Each chunk is at most
31 bytes, so its field projection cannot wrap modulo the field. -/
private def assertZeroTail {length : Nat} (value : Expr (.bytes length))
    (offset : Nat) (body : Expr type) : Expr type :=
  if _beforeEnd : offset < length then
    let chunkLength := min 31 (length - offset)
    have positive : 0 < chunkLength := by simp [chunkLength]; omega
    if _singleton : chunkLength = 1 then
      .assertE (.eq (.bytesAt value offset) (.uint 255 0))
        (assertZeroTail value (offset + chunkLength) body)
    else
      .assertE
        (.eq
          (.bytesField (.sliceBytes value offset (offset + chunkLength)) 0)
          (.native 0))
        (assertZeroTail value (offset + chunkLength) body)
  else body
termination_by length - offset
decreasing_by
  all_goals simp_wf
  all_goals
    have chunkLe : min 31 (length - offset) ≤ length - offset := Nat.min_le_right _ _
    have nextLe : offset + min 31 (length - offset) ≤ length := by omega
    omega

private def curveEncodingMatches (value : Expr ty) (fields : List (Expr .native)) : Expr .bool :=
  let comparisons := (value.nativeCallFields.zip fields).map fun (encoded, input) =>
    Expr.eq encoded input
  match comparisons with
  | [] => .bool false
  | first :: rest => rest.foldl Expr.boolAnd first

private def decodeForeignField (kind : Foreign.FieldKind)
    (literal : Nat → Expr (.foreign kind.kind))
    (low high : Expr .native) : Expr (.foreign kind.kind) :=
  let lowBytes := Expr.toBytes32 low
  let highBytes := Expr.toBytes32 high
  let shifted :=
    if kind.kind.lowRadix == Foreign.lowRadix then
      .foreignFromBytes kind.kind
        (.concatBytes (.sliceBytes lowBytes 0 24) (.sliceBytes highBytes 0 8))
    else
      let lo := Expr.foreignFromBytes kind.kind lowBytes
      let hi := Expr.foreignFromBytes kind.kind highBytes
      let scaled := Expr.foreignBinary (.mul kind) hi (literal kind.kind.lowRadix)
      Expr.foreignBinary (.add kind.kind) lo scaled
  .foreignBinary (.add kind.kind) shifted (literal 1)

/-- A binder name that no field uses, because the fields go under the binder. A field may itself
contain a decoded value. -/
private def decodingName (stem : String) (fields : List (Expr .native)) : String :=
  if fields.all fun | .ref name => name != stem | _ => false then stem
  else
    let used := fields.flatMap Backend.Impact.expressionNames
    let names := stem :: (List.range used.length).map fun index => s!"{stem}{index}"
    (names.find? (!used.contains ·)).getD stem

private def decodeForeignPoint (curve : Foreign.Curve) (fields : List (Expr .native))
    (x y : Expr (.foreign (.base curve))) (identity : Option (Expr .native)) :
    Expr (.foreign (.point curve)) :=
  match identity with
  | none => .foreignBinary (.fromCoordinates curve) x y
  | some flag =>
    let isIdentity := Expr.eq flag (.native 1)
    let name := decodingName "$curveGenerator" fields
    let generator : Expr (.foreign (.point curve)) := .ref name
    let point := Expr.foreignBinary (.fromCoordinates curve)
      (.select isIdentity (.foreignUnary (.x curve) generator) x)
      (.select isIdentity (.foreignUnary (.y curve) generator) y)
    .letE name (.foreignUnary (.mulGenerator curve) (.foreignScalar curve 1))
      (.select isIdentity (.foreignPoint curve .identity) point)

private def decodeCurveValue : (type : Ty) → List (Expr .native) → Except String (Expr type)
  | .jubjubScalar, [value] => pure (.jubjubScalarFromNative value)
  | .jubjubPoint, [x, y] => pure (.jubjubFromCoordinates x y)
  | .foreign (.base curve), [low, high] =>
    pure (decodeForeignField (.base curve) (.foreignBase curve) low high)
  | .foreign (.scalar curve), [low, high] =>
    pure (decodeForeignField (.scalar curve) (.foreignScalar curve) low high)
  | .foreign (.point curve), fields => do
    let (xLow, xHigh, yLow, yHigh, identity) ← match curve, fields with
      | .curve25519, [xl, xh, yl, yh] => pure (xl, xh, yl, yh, none)
      | .secp256k1, [xl, xh, yl, yh, flag]
      | .secp256r1, [xl, xh, yl, yh, flag] => pure (xl, xh, yl, yh, some flag)
      | _, _ => throw "wrong number of native fields for a foreign point"
    let x := decodeForeignField (.base curve) (.foreignBase curve) xLow xHigh
    let y := decodeForeignField (.base curve) (.foreignBase curve) yLow yHigh
    pure (decodeForeignPoint curve fields x y identity)
  | type, _ => throw s!"invalid native field shape for curve type {repr type}"

/-- Check the exact canonical Native-field encoding, decoding the curve value once. -/
def curveFieldsCanonical (type : Ty) (fields : List (Expr .native)) : Except String (Expr .bool) := do
  let value ← decodeCurveValue type fields
  let name := decodingName "$curveDecoded" fields
  let result : Expr type := .ref name
  pure (.letE name value (curveEncodingMatches result fields))

/-- Recover a logical curve value and check its exact canonical Native-field encoding. -/
def decodeCurveFields (type : Ty) (fields : List (Expr .native)) : Except String (Expr type) := do
  let value ← decodeCurveValue type fields
  let name := decodingName "$curveDecoded" fields
  let result : Expr type := .ref name
  pure (.letE name value (.assertE (curveEncodingMatches result fields) result))

private def leading (width : Nat) (value : Expr (.bytes length)) : Expr (.bytes width) :=
  if equal : length = width then equal ▸ value
  else .sliceBytes value 0 width

def scalarCodec : (type : Ty) → Option (ScalarCodec type)
  | .native => some ⟨32, Expr.toBytes32, fun value => nativeBytes.decodeFrame (leading 32 value)⟩
  | .bool => some ⟨1,
      fun value => .select value (.bytesLiteral 1 [1]) (.bytesLiteral 1 [0]),
      fun value => .eq (.cast (.uint 1) (.bytesAt value 0)) (.uint 1 1)⟩
  | .uint maximum =>
    let width := if maximum == 0 then 0 else maximum.log2 / 8 + 1
    some ⟨width,
      fun value => .sliceBytes (.toBytes32 (.cast .native value)) 0 width,
      fun value => .cast (.uint maximum) (.fromBytes (target := .native) (leading width value))⟩
  | .bytes length => some ⟨length, id, leading length⟩
  | .jubjubScalar => some ⟨32, Expr.toBytes32, fun value => .fromBytes32 (leading 32 value)⟩
  | .jubjubPoint => some ⟨32, Expr.toBytes32, fun value => .fromBytes32 (leading 32 value)⟩
  | .foreign kind =>
    some ⟨kind.byteLength, Expr.foreignToBytes,
      fun value => .foreignFromBytes kind (leading kind.byteLength value)⟩
  | _ => none

/-- Decode little-endian bytes and refuse a value at or above the field order. Fewer than 32 bytes
always fit. Longer input must be a canonical 32-byte value followed by zero bytes. -/
private def FieldBytes.decode (field : FieldBytes type) {length : Nat}
    (value : Expr (.bytes length)) : Expr type :=
  if length < 32 then field.reduce value
  else if length = 32 then field.decodeFrame (leading 32 value)
  else
    let input : Expr (.bytes length) := .ref "$checkedFromBytesInput"
    .letE "$checkedFromBytesInput" value
      (assertZeroTail input 32 (field.decodeFrame (leading 32 input)))

private def canonicalDecoderOf : (type : Ty) → (length : Nat) →
    Except String (Expr (.bytes length) → Expr type)
  | .uint maximum, _ => do
    ScalarPolicy.validate (.uint maximum)
    pure fun value => .cast (.uint maximum) (nativeBytes.decode value)
  | .jubjubPoint, 32 => pure fun value => .fromBytes32 value
  | .jubjubPoint, _ => throw "fromBytes requires 32 bytes for JubjubPoint"
  | .foreign (.point curve), length => do
    let kind := Foreign.Kind.point curve
    unless length == kind.byteLength do
      throw s!"fromBytes requires {kind.byteLength} bytes for {kind.sourceName}"
    pure fun value => .foreignFromBytes kind value
  | type, _ => do
    let some field := fieldBytes type
      | throw "fromBytes requires Native, UInt, JubjubScalar, JubjubPoint or a foreign curve type"
    pure fun value => field.decode value

/-- The decoder behind `fromBytes`. Each value has one encoding of a length and any other input is
refused, so equal values come from equal bytes. -/
def canonicalDecoder (type : Ty) (length : Nat) :
    Except String (Expr (.bytes length) → Expr type) :=
  if 0 < length && length ≤ maxByteOperationLength then canonicalDecoderOf type length
  else throw s!"fromBytes requires a byte length from 1 through {maxByteOperationLength}"

/-- The decoder behind `reduceBytes`, for a standard that takes a digest modulo a field order.
Several inputs give one value, so neither the bytes nor the value identifies the other. -/
def reducingDecoder (type : Ty) (length : Nat) :
    Except String (Expr (.bytes length) → Expr type) := do
  unless length ≤ maxByteOperationLength do
    throw s!"reduceBytes requires at most {maxByteOperationLength} bytes"
  let some field := fieldBytes type
    | throw "reduceBytes requires Native, JubjubScalar or a foreign base or scalar field"
  pure field.reduce

/-- Apply a decoder whose type and length the frontend has checked. -/
def decodeWith (decoder : Except String (Expr (.bytes length) → Expr type))
    (accepted : decoder.toOption.isSome) (value : Expr (.bytes length)) : Expr type :=
  decoder.toOption.get accepted value

def scalarWidth (type : Ty) : Option Nat := (scalarCodec type).map (·.width)

/-- Choose the scalar type used by `toBytes`. Narrow outputs use a checked
UInt cast so their little-endian encoding rejects values that do not fit.
Widths of 32 bytes or more keep the source type and serialize with zero
padding, matching the canonical scalar codec. -/
def numericBytesTarget (source : Ty) (length : Nat) : Except String Ty := do
  unless 0 < length && length ≤ maxByteOperationLength do
    throw s!"toBytes requires a byte width from 1 through {maxByteOperationLength}"
  match source with
  | .native =>
    if length ≤ 31 then pure (.uint (2 ^ (length * 8) - 1)) else pure .native
  | .uint maximum => do
    ScalarPolicy.validate (.uint maximum)
    if length ≤ 31 then
      let byteMaximum := 2 ^ (length * 8) - 1
      if maximum ≤ byteMaximum then pure source else pure (.uint byteMaximum)
    else pure source
  | _ => throw "toBytes requires Native or UInt"

/-- The raw encoding of a value, followed by zero bytes up to `length`. -/
def ScalarCodec.encodeFrame (codec : ScalarCodec type) (value : Expr type)
    (length : Nat) (fits : codec.width ≤ length) : Expr (.bytes length) :=
  if equal : codec.width = length then
    equal ▸ codec.encode value
  else
    have sum : codec.width + (length - codec.width) = length := by omega
    sum ▸ Expr.concatBytes (codec.encode value)
      (.bytesLiteral (length - codec.width) (List.replicate (length - codec.width) 0))

/-- The version in front of every serialized value: format 0.0 of Compact 0.38.0. -/
def serializedVersion : List Nat := [0, 0]

/-- The number of version bytes. The least serialized length is this plus the raw width. -/
def versionWidth : Nat := 2

/-- The version bytes, the raw encoding, then zero bytes up to `length`. -/
def ScalarCodec.serialize (codec : ScalarCodec type) (value : Expr type)
    (length : Nat) (fits : versionWidth + codec.width ≤ length) : Expr (.bytes length) :=
  have room : codec.width ≤ length - versionWidth := by omega
  have sum : versionWidth + (length - versionWidth) = length := by omega
  sum ▸ Expr.concatBytes (.bytesLiteral versionWidth serializedVersion)
    (codec.encodeFrame value (length - versionWidth) room)

/-- Require the declared version, a canonical value and zero padding. -/
def ScalarCodec.deserialize (codec : ScalarCodec type) {length : Nat}
    (value : Expr (.bytes length)) : Expr type :=
  let input : Expr (.bytes length) := .ref "$serializedBytes"
  let stop := versionWidth + codec.width
  let payload := Expr.sliceBytes input versionWidth stop
  let decoded := match fieldBytes type with
    | some field => field.decode payload
    | none => codec.decode payload
  .letE "$serializedBytes" value
    (.assertE (.eq (ty := .native) (.fromBytes (.sliceBytes input 0 versionWidth))
        (.fromBytes (.bytesLiteral versionWidth serializedVersion)))
      (assertZeroTail input stop decoded))

private def shieldedNonceDomainTag (change : Bool) : String :=
  if change then "midnight:kernel:nonce_evolve/2" else "midnight:kernel:nonce_evolve"

private def shieldedNonceDomain (change : Bool) : Expr .native :=
  let domain := shieldedNonceDomainTag change
  .fromBytes (.bytesLiteral domain.utf8ByteSize (domain.toUTF8.data.toList.map UInt8.toNat))

/-- Keep a transient digest's low 31 bytes and zero the high byte for persistent hashing. -/
def upgradeFromNative (value : Expr .native) : Expr (.bytes 32) :=
  .concatBytes (.sliceBytes (.toBytes32 value) 0 31) (.bytesLiteral 1 [0])

private def degradeShieldedNonce (value : Expr (.bytes 32)) : Expr .native :=
  .bytesField value 1

private def evolveShieldedNonce (change : Bool) (nonce : Expr (.bytes 32)) :
    Expr (.bytes 32) :=
  upgradeFromNative
    (.transientHash [shieldedNonceDomain change, degradeShieldedNonce nonce])

/-- Derive the recipient nonce for a shielded send. -/
def shieldedOutputNonce (nonce : Expr (.bytes 32)) : Expr (.bytes 32) :=
  evolveShieldedNonce false nonce

/-- Derive a shielded nonce for an indexed output under the shared nonce domain. -/
def shieldedIndexedNonce (index : Expr (.uint (2 ^ 128 - 1)))
    (nonce : Expr (.bytes 32)) : Expr (.bytes 32) :=
  upgradeFromNative (.transientHash [
    shieldedNonceDomain false,
    .cast .native index,
    degradeShieldedNonce nonce])

/-- Derive the contract-owned change nonce for a partial shielded send. -/
def shieldedChangeNonce (nonce : Expr (.bytes 32)) : Expr (.bytes 32) :=
  evolveShieldedNonce true nonce

/-- The amount of a merged coin. A sum above UInt128 fails. -/
def shieldedMergedAmount (first second : Expr (.uint (2 ^ 128 - 1))) :
    Expr (.uint (2 ^ 128 - 1)) :=
  .cast (.uint (2 ^ 128 - 1)) (.uadd first second)

private def shieldedDigestWithTag (domainBytes : String) (recipientTag : Expr (.bytes 1))
    (nonce color : Expr (.bytes 32)) (amount : Expr (.uint (2 ^ 128 - 1)))
    (address : Expr (.bytes 32)) : Expr (.bytes 32) :=
  let domain : Expr (.bytes 21) := .bytesLiteral 21 (domainBytes.toList.map Char.toNat)
  .persistentHashFab {} (.tuple [
    .bytes 21, .bytes 32, .bytes 32, .scalar (.uint (2 ^ 128 - 1)), .bytes 1, .bytes 32]) [
      ⟨_, domain⟩, ⟨_, nonce⟩, ⟨_, color⟩, ⟨_, amount⟩, ⟨_, recipientTag⟩, ⟨_, address⟩]

def shieldedCoinDigest (domainBytes : String) (tag : Nat) (nonce color : Expr (.bytes 32))
    (amount : Expr (.uint (2 ^ 128 - 1))) (address : Expr (.bytes 32)) : Expr (.bytes 32) :=
  shieldedDigestWithTag domainBytes (.bytesLiteral 1 [tag]) nonce color amount address

def selectedRecipientTag (isContract : Expr .bool) : Expr (.bytes 1) :=
  .sliceBytes (.toBytes32 (.select isContract (.native 0) (.native 1))) 0 1

def recipientTag : Expr .bool → Expr (.bytes 1)
  | .bool isContract => .bytesLiteral 1 [if isContract then 0 else 1]
  | isContract => selectedRecipientTag isContract

def shieldedCoinDigestForRecipient (domainBytes : String)
    (nonce color : Expr (.bytes 32)) (amount : Expr (.uint (2 ^ 128 - 1)))
    (isContract : Expr .bool) (recipient : Expr (.bytes 32)) : Expr (.bytes 32) :=
  shieldedDigestWithTag domainBytes (recipientTag isContract) nonce color amount recipient

/-- Bind the exact ledger claim to the staged coin and its address tag. -/
def shieldedActionDigest (action : ShieldedAction) (nonce color : Expr (.bytes 32))
    (amount : Expr (.uint (2 ^ 128 - 1))) (address : Expr (.bytes 32)) : Expr (.bytes 32) :=
  match action with
  | .receive => shieldedCoinDigest "midnight:zswap-cc[v1]" 0 nonce color amount address
  | .input => shieldedCoinDigest "midnight:zswap-cn[v1]" 0 nonce color amount address
  | .output tag => shieldedCoinDigestForRecipient "midnight:zswap-cc[v1]" nonce color amount tag address

theorem ownPaymentDigest_eq_receiptDigest (nonce color : Expr (.bytes 32))
    (amount : Expr (.uint (2 ^ 128 - 1))) (self : Expr (.bytes 32)) :
    shieldedActionDigest (.output (.bool true)) nonce color amount self =
      shieldedActionDigest .receive nonce color amount self := rfl

end Noctium.Wire
