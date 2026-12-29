import Noctium.Frontend.Core.Expression.Shared

namespace Noctium.Frontend.Core.Internal
open Lean Elab Command Surface

private abbrev Source := Surface.Tree
private abbrev Operand := Ty × TSyntax `term

private def rawArithmetic (site : Source) (operation : ScalarPolicy.Binary)
    (left right : Source) (leftOperand rightOperand : Operand) : CommandElabM Operand := do
  let (leftType, left) ← if rightOperand.1 == .native then besideType left leftOperand .native
    else pure leftOperand
  let (rightType, right) ← if leftOperand.1 == .native then besideType right rightOperand .native
    else pure rightOperand
  let result ← match ScalarPolicy.infer operation leftType.scalarKind rightType.scalarKind with
    | .ok result => pure result
    | .error message => throwErrorAt site message
  match result with
  | .native =>
    let left ← coerceExpression site leftType .native left
    let right ← coerceExpression site rightType .native right
    let term ← match operation with
      | .add => `(Noctium.Expr.add $left $right)
      | .sub => `(Noctium.Expr.sub $left $right)
      | .mul => `(Noctium.Expr.mul $left $right)
    pure (.native, term)
  | .uint maximum =>
    let term ← match operation with
      | .add => `(Noctium.Expr.uadd $left $right)
      | .sub => `(Noctium.Expr.usub $left $right)
      | .mul => `(Noctium.Expr.umul $left $right)
    pure (.uint maximum, term)
  | .opaqueBytes => throwErrorAt site "OpaqueBytes do not support scalar arithmetic"
  | .bool => throwErrorAt site "invalid arithmetic result type"
  | .bytes _ => throwErrorAt site "Bytes32 does not support arithmetic"
  | .jubjubScalar | .jubjubPoint =>
    throwErrorAt site "Jubjub values do not support scalar arithmetic"
  | .foreign _ => throwErrorAt site "foreign values require a qualified curve operation"

private def nominalArithmetic (site : Source) (operation : ScalarPolicy.Binary)
    (nominal : NominalType) (left right : Checked) : CommandElabM Checked := do
  match nominal with
  | .field _ => do
    let (type, term) ← rawArithmetic site operation site site (left.type, left.term)
      (right.type, right.term)
    unless type == .native do throwErrorAt site "nominal Field arithmetic requires Native operands"
    pure (.named (type, nominal) term .raw)
  | .uint {maximum, ..} => do
    unless left.type == .uint maximum && right.type == .uint maximum do
      throwErrorAt site "nominal UInt arithmetic operands do not match their declared bound"
    let (_, term) ← rawArithmetic site operation site site (left.type, left.term)
      (right.type, right.term)
    let term ← `(Noctium.Expr.cast $(← tyTerm (.uint maximum)) $term)
    pure (.named (.uint maximum, nominal) term .raw)

def lowerArithmetic (walk : Walk) (scope : NameScope) (site : Source)
    (operation : ScalarPolicy.Binary) (leftSource rightSource : Source) :
    CommandElabM Checked := do
  let left ← walk scope leftSource
  let right ← walk scope rightSource
  requireNumeric site left
  requireNumeric site right
  requireSameNominal site left right
    fun kind => s!"{kind} arithmetic requires matching nominal operands"
  if let some nominal := left.nominal then
    return ← nominalArithmetic site operation nominal left right
  match scope.mode with
  | .ignored =>
    raw <$> rawArithmetic site operation leftSource rightSource (left.type, left.term)
      (right.type, right.term)
  | .uint => walk {scope with mode := .ignored} site
  | .field => walk {scope with mode := .uint} site

def lowerCast (walk : Walk) (scope : NameScope) (site : Source) (target : TSyntax `nltype)
    (value : Source) : CommandElabM Checked := do
  let target ← scope.readType target
  let type := target.1
  let ofField := match scope.mode with
    | .field => Bool.true
    | .ignored | .uint => Bool.false
  if let some number := value.numeral? then
    if takesNumeral type && (!ofField || type == .native) then
      return .named target (← numeralTerm number type) .raw
  let value ← walk scope value
  if ofField then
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
    (if type == .bool then .raw else value.trace))

end Noctium.Frontend.Core.Internal
