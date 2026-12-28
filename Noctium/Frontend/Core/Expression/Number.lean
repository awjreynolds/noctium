import Noctium.AddressRole
import Noctium.Crypto.Signatures
import Noctium.Frontend.Core.Expression.Shared
import Noctium.Frontend.Surface.Number
import Noctium.GuardedExpression

namespace Noctium.Frontend.Core.Internal
open Lean Elab Command Surface

private abbrev Source := TSyntax `nlexpr
private abbrev Lower := Source → CommandElabM (Ty × TSyntax `term)

private def lowerAs (lower : Lower) (source : Source) (type : Ty) : CommandElabM (TSyntax `term) := do
  if let some numeral ← numeralAs? source type then return numeral
  let (found, value) ← lower source
  coerceExpression source found type value

private def lowerArithmetic (lower : Lower) (site : Source) (operation : ScalarPolicy.Binary)
    (left right : Source) : CommandElabM (Ty × TSyntax `term) := do
  let leftOperand ← lower left
  let rightOperand ← lower right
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

private def lowerCast (lower : Lower) (site : Source) (target : TSyntax `nltype) (value : Source) :
    CommandElabM (Ty × TSyntax `term) := do
  let target ← readTy target
  if let some numeral ← numeralAs? value target then return (target, numeral)
  let (source, value) ← lower value
  if target.isOpaqueBytes || source.isOpaqueBytes then
    throwErrorAt site "OpaqueBytes do not support scalar casts"
  if target.isOpaqueString || source.isOpaqueString then
    throwErrorAt site "OpaqueString does not support scalar casts"
  if target.isJubjub || source.isJubjub || target.isForeign || source.isForeign then
    throwErrorAt site "curve values require explicit typed conversions"
  if target.isBytes || source.isBytes then
    throwErrorAt site "byte strings do not support scalar casts"
  pure (target, ← `(Noctium.Expr.cast $(← tyTerm target) $value))

def orderExpression (comparison : TSyntax `nlorder) (leftType rightType : Ty)
    (left right : TSyntax `term) : CommandElabM (TSyntax `term) := do
  let (.uint _, .uint _) := (leftType, rightType)
    | throwErrorAt comparison "order comparison requires UInt operands"
  let (reverse, negate) := orderFlags comparison
  let test ← if reverse then `(Noctium.Expr.ult $right $left) else `(Noctium.Expr.ult $left $right)
  if negate then `(Noctium.Expr.eq $test (Noctium.Expr.bool Bool.false)) else pure test

private def bytesEqual (env : Bindings) (site : Source) (length : Nat) (rightType : Ty)
    (left right : TSyntax `term) : CommandElabM (Ty × TSyntax `term) := do
  unless rightType == .bytes length do
    throwErrorAt site "byte equality requires two same-length Bytes expressions"
  if length == 0 then
    return ← bindExpression env "$byteEq0" (.bytes length) left [right] fun _ =>
      bindExpression env "$byteEq1" rightType right [] fun _ =>
        return (.bool, ← `(Noctium.Expr.bool Bool.true))
  unless bytesChunkCount length ≤ nativeOperandLimit do
    throwErrorAt site "byte equality exceeds the native operand budget"
  let mut equal ← `(Noctium.Expr.bool Bool.true)
  for chunk in List.range (bytesChunkCount length) do
    let leftField ← `(Noctium.Expr.bytesField $left $(quote chunk))
    let rightField ← `(Noctium.Expr.bytesField $right $(quote chunk))
    let chunkEqual ← `(Noctium.Expr.eq $leftField $rightField)
    equal ← `(Noctium.Expr.select $chunkEqual $equal (Noctium.Expr.bool Bool.false))
  pure (.bool, equal)

private def lowerEqual (lower : Lower) (env : Bindings) (site left right : Source) :
    CommandElabM (Ty × TSyntax `term) := do
  let (leftType, leftTerm) ← lower left
  let (rightType, rightTerm) ← lower right
  if leftType == .bytes 32 || rightType == .bytes 32 then
    unless leftType == .bytes 32 && rightType == .bytes 32 do
      let mismatch := if leftType == .bytes 32 then right else left
      throwErrorAt mismatch s!"eq compares {diagnosticType leftType} with {diagnosticType rightType}.\nhelp: Compare two Bytes32 values, for example a hash and a stored hash."
    let high ← `(Noctium.Expr.eq (Noctium.Expr.bytesField $leftTerm 0)
      (Noctium.Expr.bytesField $rightTerm 0))
    let low ← `(Noctium.Expr.eq (Noctium.Expr.bytesField $leftTerm 1)
      (Noctium.Expr.bytesField $rightTerm 1))
    return (.bool, ← `(Noctium.Expr.select $high $low (Noctium.Expr.bool Bool.false)))
  if let .bytes length := leftType then
    return ← bytesEqual env site length rightType leftTerm rightTerm
  if rightType.isBytes then
    throwErrorAt site "byte equality requires two same-length Bytes expressions"
  let (_, leftTerm, rightTerm) ← joinOperands site left right (leftType, leftTerm)
    (rightType, rightTerm)
  pure (.bool, ← `(Noctium.Expr.eq $leftTerm $rightTerm))

private def lowerShortCircuit (lower : Lower) (env : Bindings) (site : Source)
    (operation : ShortCircuit) (left right : Source) : CommandElabM (Ty × TSyntax `term) := do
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

private def lowerConditional (lower : Lower) (env : Bindings) (site condition yes no : Source) :
    CommandElabM (Ty × TSyntax `term) := do
  let condition ← lowerAs lower condition .bool
  let (type, yes, no) ← joinOperands site yes no (← lower yes) (← lower no)
  bindExpression env "$lazyBool" .bool condition [yes, no] fun conditionRef => do
    let inactive ← `(Noctium.Expr.eq $conditionRef (Noctium.Expr.bool Bool.false))
    let safeYes ← `(Noctium.GuardedExpression.totalize $conditionRef $yes)
    let safeNo ← `(Noctium.GuardedExpression.totalize $inactive $no)
    return (type, ← `(Noctium.Expr.select $conditionRef $safeYes $safeNo))

def lowerNumber (lower : TSyntax `nlexpr → CommandElabM (Ty × TSyntax `term)) (env : Bindings)
    (site : TSyntax `nlexpr) : Number (TSyntax `nlexpr) → CommandElabM (Ty × TSyntax `term)
  | .literal value => do
    let type := Ty.uint value.getNat
    pure (type, ← numeralTerm value type)
  | .boolean value => do
    pure (.bool, ← if value then `(Noctium.Expr.bool Bool.true) else `(Noctium.Expr.bool Bool.false))
  | .uint value =>
    match ScalarPolicy.validate (.uint value.getNat) with
    | .error message => throwErrorAt site message
    | .ok _ => return (.uint value.getNat, ← `(Noctium.Expr.uint $value $value))
  | .arithmetic operation left right => lowerArithmetic lower site operation left right
  | .inverse value => do
    let (type, value) ← match ← numeralAs? value .native with
      | some numeral => pure (.native, numeral)
      | none => lower value
    unless type == .native || type == .jubjubScalar do
      throwErrorAt site "inv accepts only Native and JubjubScalar values"
    pure (type, ← `(Noctium.Expr.inv $value))
  | .cast target value => lowerCast lower site target value
  | .order comparison left right => do
    let (leftType, left) ← lower left
    let (rightType, right) ← lower right
    pure (.bool, ← orderExpression comparison leftType rightType left right)
  | .equal left right => lowerEqual lower env site left right
  | .gate gate left right => do
    let left ← lowerAs lower left .bool
    let right ← lowerAs lower right .bool
    pure (.bool, ← match gate with
      | .conjunction => `(Noctium.Expr.boolAnd $left $right)
      | .disjunction => `(Noctium.Expr.boolOr $left $right)
      | .difference => `(Noctium.Expr.boolXor $left $right))
  | .negation value => do
    let value ← lowerAs lower value .bool
    pure (.bool, ← `(Noctium.Expr.boolXor $value (Noctium.Expr.bool Bool.true)))
  | .shortCircuit operation left right => lowerShortCircuit lower env site operation left right
  | .select condition yes no => do
    let condition ← lowerAs lower condition .bool
    let (type, yes, no) ← joinOperands site yes no (← lower yes) (← lower no)
    pure (type, ← `(Noctium.Expr.select $condition $yes $no))
  | .conditional .call condition yes no => lowerConditional lower env site condition yes no
  | .conditional .words _ _ _ => throwErrorAt site "unsupported Noctium expression"

def numberMayFail (mayFail : TSyntax `nlexpr → _root_.Bool) :
    Number (TSyntax `nlexpr) → _root_.Bool
  | .literal _ | .boolean _ | .uint _ => Bool.false
  | .cast .. | .inverse _ | .arithmetic .sub _ _ => Bool.true
  | .arithmetic .add left right | .arithmetic .mul left right | .order _ left right
  | .equal left right | .gate _ left right | .shortCircuit _ left right =>
    mayFail left || mayFail right
  | .negation value => mayFail value
  | .conditional .words _ _ _ => Bool.false
  | .select condition yes no | .conditional .call condition yes no =>
    mayFail condition || mayFail yes || mayFail no

def numberTrace (trace : TSyntax `nlexpr → CommandElabM (LeafTrace × Option Ty)) :
    Number (TSyntax `nlexpr) → CommandElabM (LeafTrace × Option Ty)
  | .literal _ | .boolean _ | .uint _ | .arithmetic .. | .inverse _ | .order .. | .equal ..
  | .gate .. | .negation _ | .shortCircuit .. => pure (.raw, none)
  | .cast target value => do
    let target := (← readCircuitSourceType target Bool.true Bool.true).type
    let (trace, _) ← trace value
    pure (if target == .bool then .raw else trace, some target)
  | .select _ yes no | .conditional .call _ yes no => do
    let (yes, yesType) ← trace yes
    let (no, noType) ← trace no
    pure (yes.join no, yesType <|> noType)
  | .conditional .words _ _ _ => pure (.undetermined, none)

end Noctium.Frontend.Core.Internal
