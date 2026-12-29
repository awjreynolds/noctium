import Noctium.Frontend.Core.Expression.Shared
import Noctium.GuardedExpression

namespace Noctium.Frontend.Core.Internal
open Lean Elab Command Surface

private abbrev Source := Surface.Tree

def lowerSelect (walk : Walk) (scope : NameScope) (site condition yesSource noSource : Source) :
    CommandElabM (Reading Checked) := do
  let test ← walk scope condition
  let test ← scope.read fun mode _ => do
    let test ← test.at mode
    coerceExpression condition test.type .bool test.term
  let yes ← walk scope yesSource
  let no ← walk scope noSource
  scope.read fun mode simpler => do
    let yes ← yes.at mode
    let no ← no.at mode
    requireSameNominal site yes no
      fun kind => s!"select branches require the same {kind} type"
    if let (.field, none) := (mode, yes.nominal) then
      return {← simpler with nominal := none}
    let (type, yesTerm, noTerm) ← joinOperands site yesSource noSource (yes.type, yes.term)
      (no.type, no.term)
    pure (.named (type, yes.nominal)
      (← `(Noctium.Expr.select $(← test.at mode) $yesTerm $noTerm)) (yes.trace.join no.trace))

def lowerConditional (visit : Visit) (env : Bindings)
    (site condition yesSource noSource : Source) : CommandElabM Checked := do
  let test ← visitAs visit condition .bool
  let yesValue ← visit yesSource
  let noValue ← visit noSource
  let (type, yes, no) ← joinOperands site yesSource noSource (yesValue.type, yesValue.term)
    (noValue.type, noValue.term)
  let (type, term) ← bindExpression env "$lazyBool" .bool test.term [yes, no] fun test => do
    let inactive ← `(Noctium.Expr.eq $test (Noctium.Expr.bool Bool.false))
    let safeYes ← `(Noctium.GuardedExpression.totalize $test $yes)
    let safeNo ← `(Noctium.GuardedExpression.totalize $inactive $no)
    return (type, ← `(Noctium.Expr.select $test $safeYes $safeNo))
  pure (.named (type, none) term (yesValue.trace.join noValue.trace))

end Noctium.Frontend.Core.Internal
