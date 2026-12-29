import Noctium.Frontend.Core.Expression.Shared

namespace Noctium.Frontend.Core.Internal
open Lean Elab Command Surface

private abbrev Source := Surface.Tree

private def takesNumeralIn (type : Ty) : NominalMode → _root_.Bool
  | .field => type == .native
  | .ignored | .uint => takesNumeral type

private def castValue (site : Source) (target : Ty × Option NominalType) (value : Checked)
    (mode : NominalMode) : CommandElabM Checked := do
  let type := target.1
  if let .field := mode then
    unless value.type == .native && type == .native do
      throwErrorAt site "nominal Field casts require Native representation"
  if type.isOpaqueBytes || value.type.isOpaqueBytes then
    throwErrorAt site "OpaqueBytes do not support scalar casts"
  if type.isOpaqueString || value.type.isOpaqueString then
    throwErrorAt site "OpaqueString does not support scalar casts"
  if type.isJubjub || value.type.isJubjub || type.isForeign || value.type.isForeign then
    throwErrorAt site "curve values require explicit typed conversions"
  if type.isBytes || value.type.isBytes then
    throwErrorAt site "byte strings do not support scalar casts"
  pure (.named target (← `(Noctium.Expr.cast $(← tyTerm type) $(value.term)))
    {leaf := if type == .bool then .raw else value.trace.leaf})

def lowerCast (walk : Walk) (scope : NameScope) (site : Source) (target : TSyntax `nltype)
    (value : Source) : CommandElabM (Reading Checked) := do
  let targets ← scope.read fun mode _ => readTypeIn target mode
  if let some number := value.numeral? then
    if takesNumeralIn targets.top.1 scope.mode then
      return ← scope.read fun mode _ => do
        let target ← targets.at mode
        pure (.named target (← numeralTerm number target.1) {leaf := .raw})
  let value ← walk scope value
  scope.read fun mode _ => do castValue site (← targets.at mode) (← value.at mode) mode

end Noctium.Frontend.Core.Internal
