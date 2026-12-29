import Noctium.AddressRole
import Noctium.Frontend.Core.Expression.BytesWire
import Noctium.Frontend.Surface.Bytes
import Noctium.Wire

namespace Noctium.Frontend.Core.Internal
open Lean Elab Command Surface

private def bytesOf (visit : Visit) (site : Syntax) (message : String)
    (value : Tree) : CommandElabM (Nat × Checked) := do
  let value ← visit value
  let .bytes length := value.type | throwErrorAt site message
  pure (length, value)

private def bytes (length : Nat) (term : TSyntax `term) (trace : MeasuredTrace) : Checked :=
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

private def lowerByte (visit : Visit) (site : Syntax) (value : Tree)
    (index : TSyntax `num) : CommandElabM Checked := do
  let (length, value) ← bytesOf visit site "byteAt requires a Bytes expression" value
  unless length ≤ Noctium.maxBytesLength do
    throwErrorAt site s!"byte string length exceeds the maximum of {Noctium.maxBytesLength}"
  let place := index.getNat
  unless place < length do
    throwErrorAt index s!"byte index must be less than the byte string length {length}"
  pure (.named (.uint 255, none) (← `(Noctium.Expr.bytesAt $(value.term) $(quote place)))
    {leaf := value.trace.leaf.slice place (place + 1)})

private def lowerSlice (visit : Visit) (site : Syntax) (value : Tree)
    (start stop : Nat) : CommandElabM Checked := do
  let (length, value) ← bytesOf visit site "sliceBytes requires a Bytes expression" value
  unless start ≤ stop && stop ≤ length do
    throwErrorAt site s!"byte slice bounds must satisfy 0 ≤ start ≤ end ≤ {length}"
  pure (bytes (stop - start)
    (← `(Noctium.Expr.sliceBytes $(value.term) $(quote start) $(quote stop)))
    {leaf := value.trace.leaf.slice start stop})

private def lowerConcat (visit : Visit) (site : Syntax) (left right : Tree) :
    CommandElabM Checked := do
  let left ← visit left
  let right ← visit right
  let (.bytes leftLength, .bytes rightLength) := (left.type, right.type)
    | throwErrorAt site "concatBytes requires two Bytes expressions"
  let length := leftLength + rightLength
  if length > Noctium.maxByteSequenceOperationLength then
    throwErrorAt site s!"concatenated byte string length exceeds the maximum of {
      Noctium.maxByteSequenceOperationLength}"
  pure (bytes length (← `(Noctium.Expr.concatBytes $(left.term) $(right.term)))
    (left.trace.append leftLength rightLength right.trace))

private def lowerConversion (visit : Visit) (site : Syntax)
    (conversion : ByteConversion) (source : Tree) : CommandElabM Checked := do
  match conversion with
  | .fromScalar => do
    let value ← visit source
    unless value.type == .native || value.type == .jubjubScalar || value.type == .jubjubPoint do
      throwErrorAt site "toBytes32 accepts only Native, JubjubScalar or JubjubPoint"
    pure (bytes 32 (← `(Noctium.Expr.toBytes32 $(value.term)))
      {leaf := value.moved (.toBytes32 value.type)})
  | .fromNative => do
    let value ← visitAs visit source .native
    pure (bytes 32 (← `(Noctium.Wire.upgradeFromNative $(value.term)))
      {leaf := ((value.moved (.toBytes32 .native)).slice 0 31).append 31 1 .raw})
  | .toNative => do
    let value ← visit source
    unless value.type == .bytes 32 do
      throwErrorAt site "degradeToNative requires a Bytes32 expression"
    pure (.named (.native, none) (← `(Noctium.Expr.bytesField $(value.term) 1))
      {leaf := value.moved .degradeToNative})

private def lowerEncode (visit : Visit) (site : Syntax) (value : Tree)
    (length : Nat) : CommandElabM Checked := do
  let value ← visit value
  let target ← match Wire.numericBytesTarget value.type length with
    | .ok target => pure target
    | .error message => throwErrorAt site message
  let term ← if target == value.type then pure value.term
    else `(Noctium.Expr.cast $(← tyTerm target) $(value.term))
  pure (bytes length (← `(Noctium.Wire.ScalarCodec.encodeFrame $(← wireCodecTerm target) $term
    $(quote length) (by decide))) {leaf := value.moved (.encode value.type length)})

private def lowerDecode (visit : Visit) (site : Syntax) (canonical : _root_.Bool)
    (target : TSyntax `nltype) (value : Tree) : CommandElabM Checked := do
  let target ← readTy target
  let (length, value) ←
    bytesOf visit site "byte decoding requires a Bytes expression" value
  let check := if canonical then Wire.canonicalDecoder target length
    else Wire.reducingDecoder target length
  if let .error message := check then throwErrorAt site message
  let decoder ← if canonical then `(Noctium.Wire.canonicalDecoder) else `(Noctium.Wire.reducingDecoder)
  let operation := if canonical then Helpers.BytesOp.fromBytes target length
    else .reduceBytes target length
  pure (.named (target, none) (← `(Noctium.Wire.decodeWith
    ($decoder $(← tyTerm target) $(quote length)) (by decide) $(value.term)))
    {leaf := value.moved operation})

def lowerBytes (walk : Walk) (scope : NameScope) (site : Tree) :
    ByteForm Tree → CommandElabM (Reading Checked)
  | .digestLiteral text => plain fun _ _ => do
    let values := text.getString.toUTF8.data.toList.map UInt8.toNat
    if values.length > 32 then throwErrorAt site "Bytes32 string literal exceeds 32 UTF-8 bytes"
    let values ← natListTerm (values ++ List.replicate (32 - values.length) 0)
    pure (raw (.bytes 32, ← `(Noctium.Expr.bytes32Literal $values)))
  | .literal length text => plain fun _ _ => raw <$> lowerLiteral site length.getNat text
  | .byte value index => plain fun visit _ => lowerByte visit site value index
  | .reverse .digest source => plain fun visit _ => do
    let value ← visitAs visit source (.bytes 32)
    pure (bytes 32 (← `(Noctium.Expr.reverseBytes32 $(value.term))) value.trace.reverse)
  | .reverse .string value => plain fun visit _ => do
    let (length, value) ← bytesOf visit site "reverseBytes requires a Bytes expression" value
    pure (bytes length (← `(Noctium.Expr.reverseBytes $(value.term))) value.trace.reverse)
  | .slice value start stop => plain fun visit _ =>
    lowerSlice visit site value start.getNat stop.getNat
  | .concat left right => plain fun visit _ => lowerConcat visit site left right
  | .convert conversion value => plain fun visit _ => lowerConversion visit site conversion value
  | .encode value length => plain fun visit _ => lowerEncode visit site value length.getNat
  | .serialize value length => lowerSerialize walk scope value length
  | .decode .wire target value => lowerWire walk scope target value
  | .decode .canonical target value => plain fun visit _ =>
    lowerDecode visit site Bool.true target value
  | .decode .reducing target value => plain fun visit _ =>
    lowerDecode visit site Bool.false target value
where
  plain := withoutNominals walk scope site

def bytesMayFail (mayFail : Tree → _root_.Bool) :
    ByteForm Tree → _root_.Bool
  | .digestLiteral _ | .literal .. => Bool.false
  | .slice .. | .decode .wire .. | .decode .canonical .. => Bool.true
  | .byte value _ | .reverse _ value | .convert _ value | .serialize value _
  | .decode .reducing _ value => mayFail value
  | .encode value length => length.getNat < 32 || mayFail value
  | .concat left right => mayFail left || mayFail right

end Noctium.Frontend.Core.Internal
