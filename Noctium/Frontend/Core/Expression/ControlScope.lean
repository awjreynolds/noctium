import Noctium.Frontend.Core.Expression.Shared

namespace Noctium.Frontend.Core.Internal
open Lean Elab Command Surface

private abbrev Source := Surface.Tree

def lowerBinding (walk : Walk) (scope : NameScope) (name : String)
    (source body : Source) : CommandElabM (Reading Checked) := do
  let value ← walk scope source
  let bodyIn := fun (mode : NominalMode) => do
    let value ← value.at mode
    let (binder, reference) ← freshBinder scope.bindings name value.type []
    let body ← walk ({scope with mode}.bind name value reference) body
    pure (value, binder, body)
  let bound := fun (value : Checked) (binder : TSyntax `term) (body : Checked) => do
    pure {body with term := ← `(Noctium.Expr.letE $binder $(value.term) $(body.term))}
  let (topValue, binder, topBody) ← bodyIn scope.mode
  let bindsAlike := fun (mode : NominalMode) (value : Checked) =>
    value.type == topValue.type && match mode with
      | .ignored | .field => Bool.true
      | .uint => scope.nominal? .uint name == value.nominal
  scope.read fun mode _ => do
    let value ← value.at mode
    if mode == scope.mode || bindsAlike mode value then
      bound value binder (← topBody.at mode)
    else
      let (value, binder, body) ← bodyIn mode
      bound value binder body.top

def lowerAssertion (walk : Walk) (scope : NameScope) (condition body : Source) :
    CommandElabM (Reading Checked) := do
  let test ← walk scope condition
  let test ← scope.read fun mode _ => do
    let test ← test.at mode
    coerceExpression condition test.type .bool test.term
  let body ← walk scope body
  scope.read fun mode _ => do
    let body ← body.at mode
    pure {body with term := ← `(Noctium.Expr.assertE $(← test.at mode) $(body.term))}

def lowerName (scope : NameScope) (name : Ident) : CommandElabM (Reading Checked) := do
  let key := name.getId.toString
  let some (_, type, term) := scope.bindings.find? (·.1 == key)
    | if let .str (.str .anonymous root) _ := name.getId then
        unless scope.bindings.any fun binding => binding.1.startsWith (root ++ ".") do
          throwErrorAt name s!"unknown Noctium value '{name.getId}'. Use the projection inside the branch where '{root}' is bound"
      throwErrorAt name
        s!"unknown Noctium value '{name.getId}'{spellingHint key (scope.bindings.map Prod.fst)}"
  let trace := (scope.traces.lookup key).getD {leaf := .raw}
  scope.read fun mode _ => pure (.named (type, scope.nominal? mode key) term trace)

end Noctium.Frontend.Core.Internal
