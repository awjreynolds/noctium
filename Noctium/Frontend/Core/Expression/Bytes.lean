import Noctium.AddressRole
import Noctium.Frontend.Core.Expression.Shared
import Noctium.Frontend.Surface.Bytes
import Noctium.Wire

namespace Noctium.Frontend.Core.Internal
open Lean Elab Command Surface

def wireCodecTerm (type : Ty) : CommandElabM (TSyntax `term) := do
  `((Noctium.Wire.scalarCodec $(← tyTerm type)).get (by decide))

def scalarSerializeTerm (site : Syntax) (type : Ty) (value : TSyntax `term)
    (length : Nat) : CommandElabM (TSyntax `term) := do
  let some rawWidth := Wire.scalarWidth type
    | throwErrorAt site "serialize requires a scalar or fixed bytes"
  let width := Wire.versionWidth + rawWidth
  unless width ≤ length && length ≤ maxByteOperationLength do
    throwErrorAt site
      s!"serialize requires a byte length from {width} through {maxByteOperationLength}"
  `(Noctium.Wire.ScalarCodec.serialize $(← wireCodecTerm type) $value $(quote length) (by decide))

def scalarDeserializeTerm (site : Syntax) (type source : Ty)
    (value : TSyntax `term) : CommandElabM (TSyntax `term) := do
  let some rawWidth := Wire.scalarWidth type
    | throwErrorAt site "deserialize requires a scalar or fixed bytes"
  let width := Wire.versionWidth + rawWidth
  let .bytes length := source
    | throwErrorAt site "deserialize requires a Bytes expression"
  unless width ≤ length do
    throwErrorAt site s!"deserialize requires at least {width} bytes"
  `(Noctium.Wire.ScalarCodec.deserialize $(← wireCodecTerm type) $value)

private def bytesOf (walk : Walk) (scope : NameScope) (site : Syntax) (message : String)
    (value : Tree) : CommandElabM (Nat × Checked) := do
  let value ← walk scope value
  let .bytes length := value.type | throwErrorAt site message
  pure (length, value)

private def bytes (length : Nat) (term : TSyntax `term) (trace : LeafTrace) : Checked :=
  .named (.bytes length, none) term trace

private def lowerLiteral (site : Syntax) (length : Nat) (text : TSyntax `str) :
    CommandElabM (Ty × TSyntax `term) := do
  if length > Noctium.maxBytesLength then
    throwErrorAt site s!"byte string length exceeds the maximum of {Noctium.maxBytesLength}"
  let bytes := text.getString.toUTF8.data.toList.map UInt8.toNat
  if bytes.length > length then
    throwErrorAt text s!"byte string literal exceeds its declared length {length}"
  if length > maxByteLiteralLength then
    throwErrorAt site "byte literal exceeds the materialization budget"
  let values ← natListTerm (bytes ++ List.replicate (length - bytes.length) 0)
  pure (.bytes length, ← `(Noctium.Expr.bytesLiteral $(quote length) $values))

private def lowerByte (walk : Walk) (scope : NameScope) (site : Syntax) (value : Tree)
    (index : TSyntax `num) : CommandElabM Checked := do
  let (length, value) ← bytesOf walk scope site "byteAt requires a Bytes expression" value
  unless length ≤ Noctium.maxBytesLength do
    throwErrorAt site s!"byte string length exceeds the maximum of {Noctium.maxBytesLength}"
  let place := index.getNat
  unless place < length do
    throwErrorAt index s!"byte index must be less than the byte string length {length}"
  pure (.named (.uint 255, none) (← `(Noctium.Expr.bytesAt $(value.term) $(quote place)))
    (value.trace.slice place (place + 1)))

private def lowerSlice (walk : Walk) (scope : NameScope) (site : Syntax) (value : Tree)
    (start stop : Nat) : CommandElabM Checked := do
  let (length, value) ← bytesOf walk scope site "sliceBytes requires a Bytes expression" value
  unless start ≤ stop && stop ≤ length do
    throwErrorAt site s!"byte slice bounds must satisfy 0 ≤ start ≤ end ≤ {length}"
  pure (bytes (stop - start)
    (← `(Noctium.Expr.sliceBytes $(value.term) $(quote start) $(quote stop)))
    (value.trace.slice start stop))

private def lowerConcat (walk : Walk) (scope : NameScope) (site : Syntax) (left right : Tree) :
    CommandElabM Checked := do
  let left ← walk scope left
  let right ← walk scope right
  let (.bytes leftLength, .bytes rightLength) := (left.type, right.type)
    | throwErrorAt site "concatBytes requires two Bytes expressions"
  let length := leftLength + rightLength
  if length > Noctium.maxByteSequenceOperationLength then
    throwErrorAt site s!"concatenated byte string length exceeds the maximum of {
      Noctium.maxByteSequenceOperationLength}"
  pure (bytes length (← `(Noctium.Expr.concatBytes $(left.term) $(right.term)))
    (left.trace.append leftLength rightLength right.trace))

private def lowerConversion (walk : Walk) (scope : NameScope) (site : Syntax)
    (conversion : ByteConversion) (source : Tree) : CommandElabM Checked := do
  match conversion with
  | .fromScalar => do
    let value ← walk scope source
    unless value.type == .native || value.type == .jubjubScalar || value.type == .jubjubPoint do
      throwErrorAt site "toBytes32 accepts only Native, JubjubScalar or JubjubPoint"
    pure (bytes 32 (← `(Noctium.Expr.toBytes32 $(value.term)))
      (value.moved (.toBytes32 value.type)))
  | .fromNative => do
    let value ← walkAs walk scope source .native
    pure (bytes 32 (← `(Noctium.Wire.upgradeFromNative $(value.term)))
      (((value.moved (.toBytes32 .native)).slice 0 31).append 31 1 .raw))
  | .toNative => do
    let value ← walk scope source
    unless value.type == .bytes 32 do
      throwErrorAt site "degradeToNative requires a Bytes32 expression"
    pure (.named (.native, none) (← `(Noctium.Expr.bytesField $(value.term) 1))
      (value.moved .degradeToNative))

private def lowerEncode (walk : Walk) (scope : NameScope) (site : Syntax) (value : Tree)
    (length : Nat) : CommandElabM Checked := do
  let value ← walk scope value
  let target ← match Wire.numericBytesTarget value.type length with
    | .ok target => pure target
    | .error message => throwErrorAt site message
  let term ← if target == value.type then pure value.term
    else `(Noctium.Expr.cast $(← tyTerm target) $(value.term))
  pure (bytes length (← `(Noctium.Wire.ScalarCodec.encodeFrame $(← wireCodecTerm target) $term
    $(quote length) (by decide))) (value.moved (.encode value.type length)))

private def lowerDecode (walk : Walk) (scope : NameScope) (site : Syntax) (canonical : _root_.Bool)
    (target : TSyntax `nltype) (value : Tree) : CommandElabM Checked := do
  let target ← readTy target
  let (length, value) ←
    bytesOf walk scope site "byte decoding requires a Bytes expression" value
  let check := if canonical then Wire.canonicalDecoder target length
    else Wire.reducingDecoder target length
  if let .error message := check then throwErrorAt site message
  let decoder ← if canonical then `(Noctium.Wire.canonicalDecoder) else `(Noctium.Wire.reducingDecoder)
  let operation := if canonical then Helpers.BytesOp.fromBytes target length
    else .reduceBytes target length
  pure (.named (target, none) (← `(Noctium.Wire.decodeWith
    ($decoder $(← tyTerm target) $(quote length)) (by decide) $(value.term))) (value.moved operation))

private def lowerWire (walk : Walk) (scope : NameScope) (targetSource : TSyntax `nltype)
    (value : Tree) : CommandElabM Checked := do
  let target ← scope.readType targetSource
  let value ← walk scope value
  let term ← scalarDeserializeTerm targetSource target.1 value.type value.term
  let trace := match value.type with
    | .bytes length => value.moved (.deserialize target.1 length)
    | _ => .undetermined
  pure (.named target term trace)

def lowerBytes (walk : Walk) (scope : NameScope) (site : Tree) :
    ByteForm Tree → CommandElabM Checked
  | .digestLiteral text => plain do
    let values := text.getString.toUTF8.data.toList.map UInt8.toNat
    if values.length > 32 then throwErrorAt site "Bytes32 string literal exceeds 32 UTF-8 bytes"
    let values ← natListTerm (values ++ List.replicate (32 - values.length) 0)
    pure (raw (.bytes 32, ← `(Noctium.Expr.bytes32Literal $values)))
  | .literal length text => plain do raw <$> lowerLiteral site length.getNat text
  | .byte value index => plain (lowerByte walk scope site value index)
  | .reverse .digest source => plain do
    let value ← walkAs walk scope source (.bytes 32)
    pure (bytes 32 (← `(Noctium.Expr.reverseBytes32 $(value.term))) value.trace.reverse)
  | .reverse .string value => plain do
    let (length, value) ← bytesOf walk scope site "reverseBytes requires a Bytes expression" value
    pure (bytes length (← `(Noctium.Expr.reverseBytes $(value.term))) value.trace.reverse)
  | .slice value start stop => plain (lowerSlice walk scope site value start.getNat stop.getNat)
  | .concat left right => plain (lowerConcat walk scope site left right)
  | .convert conversion value => plain (lowerConversion walk scope site conversion value)
  | .encode value length => plain (lowerEncode walk scope site value length.getNat)
  | .serialize value lengthSite => do
    let value ← walk scope value
    let length := lengthSite.getNat
    pure (bytes length (← scalarSerializeTerm lengthSite value.type value.term length)
      (value.moved (.serialize value.type length)))
  | .decode .wire target value => lowerWire walk scope target value
  | .decode .canonical target value => plain (lowerDecode walk scope site Bool.true target value)
  | .decode .reducing target value => plain (lowerDecode walk scope site Bool.false target value)
where
  plain (rule : CommandElabM Checked) := withoutNominals walk scope site fun _ => rule

def bytesMayFail (mayFail : Tree → _root_.Bool) :
    ByteForm Tree → _root_.Bool
  | .digestLiteral _ | .literal .. => Bool.false
  | .slice .. | .decode .wire .. | .decode .canonical .. => Bool.true
  | .byte value _ | .reverse _ value | .convert _ value | .serialize value _
  | .decode .reducing _ value => mayFail value
  | .encode value length => length.getNat < 32 || mayFail value
  | .concat left right => mayFail left || mayFail right

end Noctium.Frontend.Core.Internal
