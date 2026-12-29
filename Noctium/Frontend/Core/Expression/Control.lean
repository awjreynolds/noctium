import Noctium.Frontend.Core.Expression.ControlCommitment
import Noctium.Frontend.Core.Expression.ControlScope

namespace Noctium.Frontend.Core.Internal
open Lean Elab Command Surface

private abbrev Source := Surface.Tree

private def wrapped (scope : NameScope) (value : Reading Checked)
    (wrap : TSyntax `term → CommandElabM (TSyntax `term)) : CommandElabM (Reading Checked) :=
  scope.read fun mode _ => do
    let value ← value.at mode
    pure {value with term := ← wrap value.term}

def lowerControl (walk : Walk) (scope : NameScope) (site : Source) :
    Control Source → CommandElabM (Reading Checked)
  | .name name => lowerName scope name
  | .binding name source body => lowerBinding walk scope name.getId.toString source body
  | .assertThen condition _ body => withoutFields scope site fun scope =>
    lowerAssertion walk scope condition body
  | .disclose value => do
    wrapped scope (← walk scope value) fun term => do
      `(Noctium.Expr.disclose $(← spanTerm site) $term)
  | .copyValue value => do
    wrapped scope (← walk scope value) fun term => `(Noctium.Expr.copyValue $term)
  | .commitment form => withoutNominals walk scope site fun _ lower =>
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
