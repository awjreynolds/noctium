import Lean
import Noctium.AsciiNames

namespace Noctium
open Lean Elab Command

def checkAsciiNames (stx : Syntax) : CommandElabM Unit := do
  for node in stx.topDown do
    if let .ident _ _ name _ := node then
      if let some name := nonAsciiName? [name.eraseMacroScopes.toString (escape := false)] then
        throwErrorAt node nonAsciiMessage name
  if let some name := nonAsciiName? [(← getCurrNamespace).toString (escape := false)] then
    throwErrorAt stx nonAsciiMessage name

end Noctium
