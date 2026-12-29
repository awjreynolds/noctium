import Noctium.Frontend.Core.Expression.NumberArithmetic
import Noctium.Frontend.Core.Expression.NumberCast
import Noctium.Frontend.Core.Expression.NumberChoice
import Noctium.Frontend.Core.Expression.NumberJoin
import Noctium.Frontend.Surface.Number
import Noctium.GuardedExpression

namespace Noctium.Frontend.Core.Internal
open Lean Elab Command Surface

private abbrev Source := Surface.Tree
private abbrev Operand := Ty × TSyntax `term

private def lowerShortCircuit (lower : Lower) (env : Bindings) (site : Source)
    (operation : ShortCircuit) (left right : Source) : CommandElabM Operand := do
  let left ← lowerAs lower left .bool
  let (rightType, right) ← lower right
  let name := match operation with
    | .andThen => "andThen"
    | .orElse => "orElse"
  unless rightType == .bool do throwErrorAt site s!"{name} requires a Bool right operand"
  bindExpression env "$lazyBool" .bool left [right] fun leftRef => do
    match operation with
    | .andThen =>
      let safeRight ← `(Noctium.GuardedExpression.totalize $leftRef $right)
      return (.bool, ← `(Noctium.Expr.select $leftRef $safeRight (Noctium.Expr.bool Bool.false)))
    | .orElse =>
      let inactive ← `(Noctium.Expr.eq $leftRef (Noctium.Expr.bool Bool.false))
      let safeRight ← `(Noctium.GuardedExpression.totalize $inactive $right)
      return (.bool, ← `(Noctium.Expr.select $leftRef (Noctium.Expr.bool Bool.true) $safeRight))

def lowerNumber (walk : Walk) (scope : NameScope) (site : Source) :
    Number Source → CommandElabM (Reading Checked)
  | .cast target value => lowerCast walk scope site target value
  | .arithmetic operation left right => lowerArithmetic walk scope site operation left right
  | .equal left right => lowerEqual walk scope site left right
  | .select condition yes no => lowerSelect walk scope site condition yes no
  | .order comparison left right =>
    withoutFields scope site fun scope => lowerOrder walk scope site comparison left right
  | .literal value => plain fun _ _ => do
    let type := Ty.uint value.getNat
    pure (raw (type, ← numeralTerm value type))
  | .boolean value => plain fun _ _ => do
    pure (raw (.bool, ← if value then `(Noctium.Expr.bool Bool.true)
      else `(Noctium.Expr.bool Bool.false)))
  | .uint value => plain fun _ _ => do
    if let .error message := ScalarPolicy.validate (.uint value.getNat) then
      throwErrorAt site message
    pure (raw (.uint value.getNat, ← `(Noctium.Expr.uint $value $value)))
  | .inverse source => plain fun visit _ => do
    let {type, term, ..} ← match ← numeralAs? source .native with
      | some numeral => pure (raw (.native, numeral))
      | none => visit source
    unless type == .native || type == .jubjubScalar do
      throwErrorAt site "inv accepts only Native and JubjubScalar values"
    pure (raw (type, ← `(Noctium.Expr.inv $term)))
  | .gate gate left right => plain fun _ lower => do
    let left ← lowerAs lower left .bool
    let right ← lowerAs lower right .bool
    pure (raw (.bool, ← match gate with
      | .conjunction => `(Noctium.Expr.boolAnd $left $right)
      | .disjunction => `(Noctium.Expr.boolOr $left $right)
      | .difference => `(Noctium.Expr.boolXor $left $right)))
  | .negation value => plain fun _ lower => do
    let value ← lowerAs lower value .bool
    pure (raw (.bool, ← `(Noctium.Expr.boolXor $value (Noctium.Expr.bool Bool.true))))
  | .shortCircuit operation left right => plain fun _ lower =>
    raw <$> lowerShortCircuit lower scope.bindings site operation left right
  | .conditional .call condition yes no => plain fun visit _ =>
    lowerConditional visit scope.bindings site condition yes no
  | .conditional .words _ _ _ | .foreignOperator .. =>
    throwErrorAt site "unsupported Noctium expression"
where
  plain := withoutNominals walk scope site

def numberMayFail (mayFail : Tree → _root_.Bool) :
    Number Tree → _root_.Bool
  | .literal _ | .boolean _ | .uint _ => Bool.false
  | .cast .. | .inverse _ | .arithmetic .sub _ _ => Bool.true
  | .arithmetic .add left right | .arithmetic .mul left right | .order _ left right
  | .equal left right | .gate _ left right | .shortCircuit _ left right =>
    mayFail left || mayFail right
  | .negation value => mayFail value
  | .conditional .words _ _ _ | .foreignOperator .. => Bool.false
  | .select condition yes no | .conditional .call condition yes no =>
    mayFail condition || mayFail yes || mayFail no

end Noctium.Frontend.Core.Internal
