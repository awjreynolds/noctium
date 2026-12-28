import Noctium.Authoring.Expression.Shared
import Noctium.Frontend.Surface.Bytes
import Noctium.Frontend.Surface.SourceText

namespace Noctium.Authoring.Internal
open Lean Elab Command Surface
open Noctium.Helpers

private def bytesOf (context : LowerContext) (site : Syntax) (message : String)
    (source : TSyntax `nlexpr) : ExprM (Nat × Lowered) := do
  let value ← context.lower source none Bool.false
  let .scalar (.bytes length) := value.type | throwErrorAt site message
  pure (length, value)

private def checkedAs (note : String) (value : Lowered) : Lowered :=
  {value with generatedValidity := note :: value.generatedValidity |>.eraseDups}

private def lowerLiteral (site : Syntax) (length : Nat) (text : TSyntax `str) :
    ExprM Lowered := do
  if length > Types.defaultLimits.maxBytesLength then
    throwErrorAt site
      s!"byte string length exceeds the maximum of {Types.defaultLimits.maxBytesLength}"
  let bytes := text.getString.toUTF8.data.toList.map UInt8.toNat
  if bytes.length > length then
    throwErrorAt site s!"byte string literal exceeds its declared length {length}"
  if length > maxByteLiteralLength then
    throwErrorAt site "byte literal exceeds the materialization budget"
  applyBytes site (.bytesLiteral length (bytes ++ List.replicate (length - bytes.length) 0)) []

private def lowerByte (context : LowerContext) (site : Syntax) (source : TSyntax `nlexpr)
    (index : Nat) : ExprM Lowered := do
  let (length, value) ← bytesOf context site "byteAt requires a fixed byte-string value" source
  unless length ≤ Types.defaultLimits.maxBytesLength do
    throwErrorAt site
      s!"byte string length exceeds the maximum of {Types.defaultLimits.maxBytesLength}"
  unless index < length do throwErrorAt site "byteAt index is outside the byte string"
  pure (mergeLowered (.scalar (.uint 255)) (.bytesAt value.term index) [value])

private def lowerConcat (context : LowerContext) (site : Syntax)
    (left right : TSyntax `nlexpr) : ExprM Lowered := do
  let left ← context.lower left none Bool.false
  let right ← context.lower right none Bool.false
  let (.scalar (.bytes leftLength), .scalar (.bytes rightLength)) := (left.type, right.type)
    | throwErrorAt site "concatBytes requires fixed byte-string values"
  applyBytes site (.concatBytes leftLength rightLength) [left, right]

private def lowerConversion (context : LowerContext) (site : Syntax)
    (conversion : ByteConversion) (source : TSyntax `nlexpr) : ExprM Lowered := do
  match conversion with
  | .toNative => lowerBytesOperation context site .degradeToNative [source]
  | .fromNative =>
    let value ← context.lower source none Bool.false
    rejectNominalFieldErasure site "upgradeFromNative" value
    unless value.type == .scalar .native do
      throwErrorAt site "upgradeFromNative requires Native"
    let bytes := Helpers.Term.bytes (.toBytes32 .native) [value.term]
    let low := Helpers.Term.bytes (.sliceBytes 32 0 31) [bytes]
    let high := Helpers.Term.bytes (.bytesLiteral 1 [0]) []
    pure (mergeLowered (.scalar (.bytes 32)) (.bytes (.concatBytes 31 1) [low, high]) [value])
  | .fromScalar =>
    let value ← context.lower source none Bool.false
    if value.type == .scalar .native then rejectNominalFieldErasure site "toBytes32" value
    let .scalar type := value.type | throwErrorAt site "toBytes32 does not accept Unit"
    applyBytes site (.toBytes32 type) [value]

private def lowerSerialize (context : LowerContext) (site : Syntax) (source : TSyntax `nlexpr)
    (length : Nat) : ExprM Lowered := do
  let value ← context.lower source none Bool.false
  let (type, term) ← match value.type with
    | .scalar type =>
      let nominal := value.nominalField.isSome || value.nominalUInt.isSome
      pure (type, if nominal then .cast type value.term else value.term)
    | .composite payload@(.enumeration _) => do
      let members ← checkedFieldlessEnumMembers site payload
      let type := Ty.uint (members.length - 1)
      pure (type, .cast type (.project value.term .enumTag))
    | _ => throwErrorAt site "serialize requires a scalar, fixed bytes, or fieldless enum"
  applyBytes site (.serialize type length) [{value with term}]

private def lowerEncode (context : LowerContext) (site source : TSyntax `nlexpr)
    (length : Nat) : ExprM Lowered := do
  let value ← context.lower source none Bool.false
  if value.type == .scalar .native then rejectNominalFieldErasure source "toBytes" value
  let .scalar type := value.type | throwErrorAt site "toBytes requires Native or UInt"
  let target ← match Noctium.Wire.numericBytesTarget type length with
    | .ok target => pure target
    | .error message => throwErrorAt site message
  if target == type then return ← applyBytes site (.encode target length) [value]
  let result ← applyBytes site (.encode target length) [{value with term := .cast target value.term}]
  pure (checkedAs s!"checked byte fit {sourceText site}" result)

private def lowerDeserialize (context : LowerContext) (site : TSyntax `nlexpr)
    (target : TSyntax `nltype) (source : TSyntax `nlexpr) : ExprM Lowered := do
  let {type, nominalUInt, nominalField, ..} ← readSourceScalarType target
  let (length, value) ← bytesOf context site "deserialize requires fixed bytes" source
  let result ← applyBytes site (.deserialize type length) [value]
  let nominal := nominalField.isSome || nominalUInt.isSome
  if nominal then modify fun state => {state with requiresOutputViews := Bool.true}
  let nominalField := nominalField.map (·.name)
  let term := match nominalField, nominalUInt with
    | some nominal, _ => Helpers.Term.castNominalField nominal result.term
    | none, some nominal => .castNominalUInt nominal result.term
    | none, none => result.term
  pure {result with
    term, nominalField, nominalUInt
    generatedValidity := s!"checked wire decode {sourceText site}" :: result.generatedValidity}

private def lowerDecode (context : LowerContext) (site : TSyntax `nlexpr) (decoder : Decoder)
    (target : TSyntax `nltype) (source : TSyntax `nlexpr) : ExprM Lowered := do
  let decoded := fun (operation : Ty → Nat → BytesOp) => do
    let type ← readTy target
    let (length, value) ← bytesOf context site "byte decoding requires a Bytes expression" source
    applyBytes site (operation type length) [value]
  match decoder with
  | .wire => lowerDeserialize context site target source
  | .canonical => return checkedAs s!"checked byte decode {sourceText site}" (← decoded .fromBytes)
  | .reducing => decoded .reduceBytes

def lowerBytes (context : LowerContext) (site : TSyntax `nlexpr) :
    ByteForm (TSyntax `nlexpr) → ExprM Lowered
  | .digestLiteral text => do
    let bytes := text.getString.toUTF8.data.toList.map UInt8.toNat
    if bytes.length > 32 then throwErrorAt site "Bytes32 string literal exceeds 32 UTF-8 bytes"
    let padding := List.replicate (32 - bytes.length) 0
    pure {type := .scalar (.bytes 32), term := .bytes32Literal (bytes ++ padding)}
  | .literal length text => lowerLiteral site length.getNat text
  | .byte value index => lowerByte context site value index.getNat
  | .reverse .digest value => lowerBytesOperation context site .reverseBytes32 [value]
  | .reverse .string value => do
    let (length, value) ← bytesOf context site "reverseBytes requires a fixed byte-string value" value
    applyBytes site (.reverseBytes length) [value]
  | .slice value start stop => do
    let (length, value) ← bytesOf context site "sliceBytes requires a fixed byte-string value" value
    applyBytes site (.sliceBytes length start.getNat stop.getNat) [value]
  | .concat left right => lowerConcat context site left right
  | .convert conversion value => lowerConversion context site conversion value
  | .encode value length => lowerEncode context site value length.getNat
  | .serialize value length => lowerSerialize context site value length.getNat
  | .decode decoder target value => lowerDecode context site decoder target value

end Noctium.Authoring.Internal
