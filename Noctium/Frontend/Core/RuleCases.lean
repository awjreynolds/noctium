import Noctium.Frontend.Core.Expression.Number
import Noctium.Frontend.Surface.Tree

namespace Noctium.Frontend.Core.Internal.RuleCases
open Lean Elab Command Surface

private def namedMode : Name → CommandElabM NominalMode
  | `ignored => pure .ignored
  | `uint => pure .uint
  | `field => pure .field
  | name => throwError "unknown mode {name}"

private def once (parent : Tree) (seen : IO.Ref (List (Option String.Pos.Raw))) : Walk :=
  fun scope source => do
    let place := source.source.raw.getPos?
    if source.source.raw.getRange? == parent.source.raw.getRange? then
      throwErrorAt source "the rule walks its own form"
    if (← seen.get).contains place then throwErrorAt source "the rule walks an operand again"
    seen.modify (place :: ·)
    let type := match source.form with
      | .control (.name name) => if name.getId == `flag then Ty.bool else .uint 255
      | _ => .uint 255
    let term ← `(operand)
    scope.read fun _ _ => pure (.named (type, none) term {leaf := .raw})

elab "walks_once " mode:ident value:nlexpr : command => do
  let site := readTree value
  let seen ← IO.mkRef []
  let walk := once site seen
  let scope := {
    bindings := [], nominalUInts := [("score", some {name := "Small", maximum := 255})]
    mode := ← namedMode mode.getId}
  let operands ← match site.form with
    | .number (.arithmetic operation left right) => do
      discard <| lowerArithmetic walk scope site operation left right
      pure 2
    | .number (.equal left right) => do
      discard <| lowerEqual walk scope site left right
      pure 2
    | .number (.select condition yes no) => do
      discard <| lowerSelect walk scope site condition yes no
      pure 3
    | _ => throwErrorAt value "no rule with a simpler reading"
  unless (← seen.get).length == operands do throwErrorAt value "an operand has no walk"

#guard_msgs in walks_once ignored add(small, count)
#guard_msgs in walks_once uint add(cast(UInt 8, score), small)
#guard_msgs in walks_once field add(cast(UInt 8, score), small)
#guard_msgs in walks_once uint cast(UInt 8, score) == small
#guard_msgs in walks_once field cast(UInt 8, score) == small
#guard_msgs in walks_once ignored select(flag, small, count)
#guard_msgs in walks_once uint select(flag, cast(UInt 8, score), small)
#guard_msgs in walks_once field select(flag, cast(UInt 8, score), small)

end Noctium.Frontend.Core.Internal.RuleCases
