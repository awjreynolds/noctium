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

private def bytesOf (lower : Lower) (site : Syntax) (message : String)
    (value : TSyntax `nlexpr) : CommandElabM (Nat × TSyntax `term) := do
  let (type, value) ← lower value
  let .bytes length := type | throwErrorAt site message
  pure (length, value)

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

private def lowerByte (lower : Lower) (site : Syntax) (value : TSyntax `nlexpr)
    (index : TSyntax `num) : CommandElabM (Ty × TSyntax `term) := do
  let (length, value) ← bytesOf lower site "byteAt requires a Bytes expression" value
  unless length ≤ Noctium.maxBytesLength do
    throwErrorAt site s!"byte string length exceeds the maximum of {Noctium.maxBytesLength}"
  unless index.getNat < length do
    throwErrorAt index s!"byte index must be less than the byte string length {length}"
  pure (.uint 255, ← `(Noctium.Expr.bytesAt $value $(quote index.getNat)))

private def lowerSlice (lower : Lower) (site : Syntax) (value : TSyntax `nlexpr)
    (start stop : Nat) : CommandElabM (Ty × TSyntax `term) := do
  let (length, value) ← bytesOf lower site "sliceBytes requires a Bytes expression" value
  unless start ≤ stop && stop ≤ length do
    throwErrorAt site s!"byte slice bounds must satisfy 0 ≤ start ≤ end ≤ {length}"
  pure (.bytes (stop - start),
    ← `(Noctium.Expr.sliceBytes $value $(quote start) $(quote stop)))

private def lowerConcat (lower : Lower) (site : Syntax) (left right : TSyntax `nlexpr) :
    CommandElabM (Ty × TSyntax `term) := do
  let (leftType, left) ← lower left
  let (rightType, right) ← lower right
  let (.bytes leftLength, .bytes rightLength) := (leftType, rightType)
    | throwErrorAt site "concatBytes requires two Bytes expressions"
  let length := leftLength + rightLength
  if length > Noctium.maxByteSequenceOperationLength then
    throwErrorAt site s!"concatenated byte string length exceeds the maximum of {
      Noctium.maxByteSequenceOperationLength}"
  pure (.bytes length, ← `(Noctium.Expr.concatBytes $left $right))

private def lowerConversion (lower : Lower) (site : Syntax) (conversion : ByteConversion)
    (value : TSyntax `nlexpr) : CommandElabM (Ty × TSyntax `term) := do
  match conversion with
  | .fromScalar =>
    let (source, value) ← lower value
    unless source == .native || source == .jubjubScalar || source == .jubjubPoint do
      throwErrorAt site "toBytes32 accepts only Native, JubjubScalar or JubjubPoint"
    pure (.bytes 32, ← `(Noctium.Expr.toBytes32 $value))
  | .fromNative =>
    let value ← lowerAs lower value .native
    pure (.bytes 32, ← `(Noctium.Wire.upgradeFromNative $value))
  | .toNative =>
    let (type, value) ← lower value
    unless type == .bytes 32 do
      throwErrorAt site "degradeToNative requires a Bytes32 expression"
    pure (.native, ← `(Noctium.Expr.bytesField $value 1))

private def lowerEncode (lower : Lower) (site : Syntax) (value : TSyntax `nlexpr)
    (length : Nat) : CommandElabM (Ty × TSyntax `term) := do
  let (source, value) ← lower value
  let target ← match Wire.numericBytesTarget source length with
    | .ok target => pure target
    | .error message => throwErrorAt site message
  let value ← if target == source then pure value
    else `(Noctium.Expr.cast $(← tyTerm target) $value)
  pure (.bytes length, ← `(Noctium.Wire.ScalarCodec.encodeFrame $(← wireCodecTerm target) $value
    $(quote length) (by decide)))

private def lowerDecode (lower : Lower) (site : Syntax) (decoder : Decoder)
    (targetSource : TSyntax `nltype) (value : TSyntax `nlexpr) :
    CommandElabM (Ty × TSyntax `term) := do
  let target ← readTy targetSource
  let bytes := bytesOf lower site "byte decoding requires a Bytes expression" value
  match decoder with
  | .wire =>
    let (source, value) ← lower value
    pure (target, ← scalarDeserializeTerm targetSource target source value)
  | .canonical =>
    let (length, value) ← bytes
    if let .error message := Wire.canonicalDecoder target length then throwErrorAt site message
    pure (target, ← `(Noctium.Wire.decodeWith
      (Noctium.Wire.canonicalDecoder $(← tyTerm target) $(quote length)) (by decide) $value))
  | .reducing =>
    let (length, value) ← bytes
    if let .error message := Wire.reducingDecoder target length then throwErrorAt site message
    pure (target, ← `(Noctium.Wire.decodeWith
      (Noctium.Wire.reducingDecoder $(← tyTerm target) $(quote length)) (by decide) $value))

def lowerBytes (lower : Lower) (site : TSyntax `nlexpr) :
    ByteForm (TSyntax `nlexpr) → CommandElabM (Ty × TSyntax `term)
  | .digestLiteral text => do
    let bytes := text.getString.toUTF8.data.toList.map UInt8.toNat
    if bytes.length > 32 then throwErrorAt site "Bytes32 string literal exceeds 32 UTF-8 bytes"
    let values ← natListTerm (bytes ++ List.replicate (32 - bytes.length) 0)
    pure (.bytes 32, ← `(Noctium.Expr.bytes32Literal $values))
  | .literal length text => lowerLiteral site length.getNat text
  | .byte value index => lowerByte lower site value index
  | .reverse .digest value => do
    pure (.bytes 32, ← `(Noctium.Expr.reverseBytes32 $(← lowerAs lower value (.bytes 32))))
  | .reverse .string value => do
    let (length, value) ← bytesOf lower site "reverseBytes requires a Bytes expression" value
    pure (.bytes length, ← `(Noctium.Expr.reverseBytes $value))
  | .slice value start stop => lowerSlice lower site value start.getNat stop.getNat
  | .concat left right => lowerConcat lower site left right
  | .convert conversion value => lowerConversion lower site conversion value
  | .encode value length => lowerEncode lower site value length.getNat
  | .serialize value length => do
    let (type, value) ← lower value
    pure (.bytes length.getNat, ← scalarSerializeTerm length type value length.getNat)
  | .decode decoder target value => lowerDecode lower site decoder target value

def bytesMayFail (mayFail : TSyntax `nlexpr → _root_.Bool) :
    ByteForm (TSyntax `nlexpr) → _root_.Bool
  | .digestLiteral _ | .literal .. => Bool.false
  | .slice .. | .decode .wire .. | .decode .canonical .. => Bool.true
  | .byte value _ | .reverse _ value | .convert _ value | .serialize value _
  | .decode .reducing _ value => mayFail value
  | .encode value length => length.getNat < 32 || mayFail value
  | .concat left right => mayFail left || mayFail right

private abbrev Traced := LeafTrace × Option Ty

private def moved (value : Traced) (operation : Ty → Helpers.BytesOp) (result : Ty) : Traced :=
  let trace := match value with
    | (.raw, _) => .raw
    | (trace, some type) => .ofBytesOp (operation type) [trace]
    | (_, none) => .undetermined
  (trace, some result)

private def concatTrace : Traced → Traced → Traced
  | (left, some (.bytes leftLength)), (right, some (.bytes rightLength)) =>
    (left.append leftLength rightLength right, some (.bytes (leftLength + rightLength)))
  | (.raw, _), (.raw, _) => (.raw, none)
  | _, _ => (.undetermined, none)

private def decodeTrace (decoder : Decoder) (target : Ty) : Traced → Traced
  | (.raw, _) => (.raw, some target)
  | (trace, some (.bytes length)) =>
    let operation := match decoder with
      | .wire => Helpers.BytesOp.deserialize target length
      | .canonical => .fromBytes target length
      | .reducing => .reduceBytes target length
    (.ofBytesOp operation [trace], some target)
  | _ => (.undetermined, some target)

def bytesTrace (trace : TSyntax `nlexpr → CommandElabM (LeafTrace × Option Ty)) :
    ByteForm (TSyntax `nlexpr) → CommandElabM (LeafTrace × Option Ty)
  | .digestLiteral _ => pure (.raw, some (.bytes 32))
  | .literal length _ => pure (.raw, some (.bytes length.getNat))
  | .byte value index => do
    let index := index.getNat
    pure ((← trace value).1.slice index (index + 1), some (.uint 255))
  | .reverse _ value => do
    let (value, type) ← trace value
    pure (value.reverse, type)
  | .slice value start stop => do
    let (start, stop) := (start.getNat, stop.getNat)
    pure ((← trace value).1.slice start stop, some (.bytes (stop - start)))
  | .concat left right => return concatTrace (← trace left) (← trace right)
  | .convert .fromScalar value => return moved (← trace value) .toBytes32 (.bytes 32)
  | .convert .fromNative value => do
    let (encoded, _) := moved (← trace value) .toBytes32 (.bytes 32)
    pure ((encoded.slice 0 31).append 31 1 .raw, some (.bytes 32))
  | .convert .toNative value => return moved (← trace value) (fun _ => .degradeToNative) .native
  | .encode value length =>
    return moved (← trace value) (.encode · length.getNat) (.bytes length.getNat)
  | .serialize value length =>
    return moved (← trace value) (.serialize · length.getNat) (.bytes length.getNat)
  | .decode decoder target value => do
    let target := (← readCircuitSourceType target Bool.true Bool.true).type
    return decodeTrace decoder target (← trace value)

end Noctium.Frontend.Core.Internal
