import Noctium.Frontend.Syntax

namespace Noctium.Surface
open Lean

private structure Piece where
  text : String
  opens : _root_.Bool := Bool.false
  closes : _root_.Bool := Bool.false

private def atomPiece (text : String) : Piece := {
  text
  opens := text.endsWith "(" || ["[", "{", ".."].contains text
  closes := ["(", ")", "]", "}", ","].contains text
}

private def shown (source : Syntax) (parts : List (List Piece)) : List (List Piece) :=
  match source with
  | `(nlexpr| ($_:nlexpr)) => [part 1]
  | `(nlexpr| ite($_, $_, $_)) =>
    [[atomPiece "if"], part 1, [atomPiece "then"], part 3, [atomPiece "else"], part 5]
  | `(nlexpr| assert($_, $_:str, $_)) => [part 0, part 1, part 2, part 5, part 6]
  | `(nlexpr| assert($_, $message:str)) =>
    [part 0, part 1, part 2, [{text := message.getString}], part 4]
  | `(noctium_callback_step| assert $_:nlexpr, $_:str) => [part 0, part 1]
  | _ => if source.isOfKind choiceKind then [part 0] else parts
where
  part (index : Nat) : List Piece := parts.getD index []

private def precedence (source : Syntax) : Nat :=
  match source with
  | `(nlexpr| $_ - $_) => 65
  | `(nlexpr| $_ == $_) | `(nlexpr| $_ != $_) | `(nlexpr| $_ $_:nlorder $_) => 50
  | `(nlexpr| if $_ then $_ else $_) | `(nlexpr| ite($_, $_, $_))
  | `(nlexpr| let $_:ident := $_ in $_) => 1
  | _ => 100

private def pieces (source : Syntax) (required : Nat := 0) : List Piece :=
  if let some number := source.isNatLit? then [{text := toString number}]
  else if let some text := source.isStrLit? then [{text := (toJson text).compress}]
  else match source with
    | .missing => []
    | .atom _ text => [atomPiece text]
    | .ident _ _ name _ => [{text := name.toString}]
    | .node info kind children =>
      let node := Syntax.node info kind children
      let level := precedence node
      let parts := children.attach.mapIdx fun index ⟨child, _⟩ =>
        let bound := if kind == ``groupedExpression then required
          else if level == 65 then (if index == 0 then 65 else 66)
          else if level == 50 then 51 else 0
        pieces child bound
      let result := (shown node parts.toList).flatten
      if level < required then
        {text := "(", opens := Bool.true} :: result ++ [atomPiece ")"]
      else result
termination_by sizeOf source
decreasing_by
  rename_i inside
  have := Array.sizeOf_lt_of_mem inside
  simp +arith
  omega

def sourceText (source : Syntax) : String := Id.run do
  let mut text := ""
  let mut joined := Bool.true
  for piece in pieces source do
    text := text ++ (if joined || piece.closes then "" else " ") ++ piece.text
    joined := piece.opens
  return text

private def collectReportTexts (extract : Syntax → Option String) (stx : Syntax) :
    List String := Id.run do
  let mut texts := #[]
  for node in stx.topDown do
    if let some text := extract node then
      texts := texts.push text
  return texts.toList

def disclosedValues (stx : TSyntax `nlexpr) : List String :=
  collectReportTexts (fun
    | `(nlexpr| disclose($value)) => some (sourceText value)
    | _ => none) stx.raw

def inlineAssertions (stx : TSyntax `nlexpr) : List String :=
  collectReportTexts (fun
    | `(nlexpr| assert($condition, $_:str, $_))
    | `(nlexpr| assert($condition, $_:str))
    | `(noctium_callback_step| assert $condition:nlexpr, $_:str) => some (sourceText condition)
    | _ => none) stx.raw

end Noctium.Surface
