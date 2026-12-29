import Noctium.Frontend.Core.Expression.ControlCommitment

namespace Noctium.Frontend.Core.Internal
open Lean Elab Command Surface

private abbrev Source := Surface.Tree

def lowerControl (walk : Walk) (scope : NameScope) (site : Source) :
    Control Source → CommandElabM Checked
  | .name name => do
    let key := name.getId.toString
    let some (_, type, term) := scope.bindings.find? (·.1 == key)
      | throwErrorAt name
          s!"unknown Noctium value '{name.getId}'{spellingHint key (scope.bindings.map Prod.fst)}"
    pure (.named (type, scope.nominal? key) term ((scope.traces.lookup key).getD .raw))
  | .binding name source body => do
    let value ← walk scope source
    let name := name.getId.toString
    let (body, term) ← bindExpression scope.bindings name value.type value.term [] fun reference => do
      let body ← walk (scope.bind name value reference) body
      pure (body, body.term)
    pure {body with term}
  | .assertThen condition _ body => withoutFields walk scope site do
    let condition ← walkAs walk scope condition .bool
    let body ← walk scope body
    pure {body with term := ← `(Noctium.Expr.assertE $(condition.term) $(body.term))}
  | .disclose value => do
    let value ← walk scope value
    pure {value with term := ← `(Noctium.Expr.disclose $(← spanTerm site) $(value.term))}
  | .copyValue value => do
    let value ← walk scope value
    pure {value with term := ← `(Noctium.Expr.copyValue $(value.term))}
  | .commitment form => withoutNominals walk scope site fun lower =>
    raw <$> lowerCommitment scope.bindings lower form site
  | .call function _ =>
    let name := function.getId.toString
    let hint := if name.toLower.contains "hash" then
        "\nhelp: For a hash of Bytes32 use persistentHash32(...)."
      else ""
    throwErrorAt function s!"Unknown function '{name}'.{hint}"
  | .block .. | .map .. | .fold .. | .assertUnit .. | .assumeFreshOpening _ | .tupleAt ..
  | .witness .. | .publicAddress .. => throwErrorAt site "unsupported Noctium expression"

def controlMayFail (mayFail : Source → _root_.Bool) : Control Source → _root_.Bool
  | .assertThen .. => Bool.true
  | .binding _ value body => mayFail value || mayFail body
  | .disclose value | .copyValue value => mayFail value
  | .commitment {callee := .contract _, opening, inputs, outputs, ..}
  | .commitment {callee := .interface _ _, opening, inputs, outputs, ..} =>
    let anyMayFail : CallValue Source → _root_.Bool
      | .single value => mayFail value
      | .fields _ _ values => values.any mayFail
    mayFail opening || inputs.any anyMayFail || outputs.any anyMayFail
  | .commitment {callee := .reference, ..} | .name _ | .block .. | .map .. | .fold ..
  | .assertUnit .. | .assumeFreshOpening _ | .tupleAt .. | .call .. | .witness ..
  | .publicAddress .. => Bool.false

end Noctium.Frontend.Core.Internal
