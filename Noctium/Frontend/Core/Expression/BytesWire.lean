import Noctium.Frontend.Core.Expression.Shared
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

def lowerWire (walk : Walk) (scope : NameScope) (targetSource : TSyntax `nltype)
    (value : Tree) : CommandElabM (Reading Checked) := do
  let targets ← scope.read fun mode _ => readTypeIn targetSource mode
  let value ← walk scope value
  scope.read fun mode _ => do
    let target ← targets.at mode
    let value ← value.at mode
    let term ← scalarDeserializeTerm targetSource target.1 value.type value.term
    let trace := match value.type with
      | .bytes length => value.moved (.deserialize target.1 length)
      | _ => .undetermined
    pure (.named target term {leaf := trace})

def lowerSerialize (walk : Walk) (scope : NameScope) (value : Tree)
    (lengthSite : TSyntax `num) : CommandElabM (Reading Checked) := do
  let value ← walk scope value
  let length := lengthSite.getNat
  scope.read fun mode _ => do
    let value ← value.at mode
    pure (.named (.bytes length, none) (← scalarSerializeTerm lengthSite value.type value.term length)
      {leaf := value.moved (.serialize value.type length)})

end Noctium.Frontend.Core.Internal
