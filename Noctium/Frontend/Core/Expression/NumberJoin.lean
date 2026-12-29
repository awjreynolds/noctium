import Noctium.Crypto.Signatures
import Noctium.Frontend.Core.Expression.Shared

namespace Noctium.Frontend.Core.Internal
open Lean Elab Command Surface

private abbrev Source := Surface.Tree
private abbrev Operand := Ty × TSyntax `term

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

private def rawEqual (env : Bindings) (site left right : Source)
    (leftOperand rightOperand : Operand) : CommandElabM Operand := do
  let (leftType, leftTerm) := leftOperand
  let (rightType, rightTerm) := rightOperand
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

def lowerEqual (walk : Walk) (scope : NameScope) (site leftSource rightSource : Source) :
    CommandElabM (Reading Checked) := do
  let left ← walk scope leftSource
  let right ← walk scope rightSource
  scope.read fun mode simpler => do
    if let .uint := mode then
      unless scope.mentionsUInt site do return ← simpler
    let left ← left.at mode
    let right ← right.at mode
    requireSameNominal site left right
      fun kind => s!"{kind} equality requires matching nominal operands"
    if left.nominal.isSome then
      unless left.type == right.type do
        throwErrorAt site "nominal equality operands do not match their declared bound"
      return raw (.bool, ← `(Noctium.Expr.eq $(left.term) $(right.term)))
    match mode with
    | .field => simpler
    | .uint =>
      let (_, left, right) ← joinOperands site leftSource rightSource (left.type, left.term)
        (right.type, right.term)
      return raw (.bool, ← `(Noctium.Expr.eq $left $right))
    | .ignored =>
      raw <$> rawEqual scope.bindings site leftSource rightSource (left.type, left.term)
        (right.type, right.term)

def lowerOrder (walk : Walk) (scope : NameScope) (site : Source)
    (comparison : TSyntax `nlorder) (left right : Source) : CommandElabM (Reading Checked) := do
  let left ← walk scope left
  let right ← walk scope right
  scope.read fun mode _ => do
    let left ← left.at mode
    let right ← right.at mode
    requireNumeric site left
    requireNumeric site right
    requireSameNominal site left right
      fun kind => s!"order comparison requires matching {kind} operands"
    pure (raw (.bool, ← orderExpression comparison left.type right.type left.term right.term))

end Noctium.Frontend.Core.Internal
