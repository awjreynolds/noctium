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

private partial def pieces (source : Syntax) : List Piece :=
  match source with
  | `(nlexpr| ite($condition, $yes, $no)) =>
    atomPiece "if" :: pieces condition ++ atomPiece "then" :: pieces yes ++
      atomPiece "else" :: pieces no
  | `(nlexpr| assert($condition, $_:str, $body)) =>
    atomPiece "assert(" :: pieces condition ++ atomPiece "," :: pieces body ++ [atomPiece ")"]
  | `(nlexpr| assert($condition, $message:str)) =>
    atomPiece "assert(" :: pieces condition ++
      [atomPiece ",", {text := message.getString}, atomPiece ")"]
  | `(noctium_callback_step| assert $condition:nlexpr, $_:str) =>
    atomPiece "assert" :: pieces condition
  | _ => match source with
    | .missing => []
    | .atom _ text => [atomPiece text]
    | .ident _ _ name _ => [{text := name.toString}]
    | .node _ kind children =>
      if let some number := source.isNatLit? then [{text := toString number}]
      else if let some text := source.isStrLit? then [{text := (toJson text).compress}]
      else if kind == choiceKind then (children[0]?.map pieces).getD []
      else children.toList.flatMap pieces

def sourceText (source : Syntax) : String := Id.run do
  let mut text := ""
  let mut joined := Bool.true
  for piece in pieces source do
    text := text ++ (if joined || piece.closes then "" else " ") ++ piece.text
    joined := piece.opens
  return text

end Noctium.Surface
