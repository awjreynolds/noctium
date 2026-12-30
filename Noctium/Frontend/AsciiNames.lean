import Lean
import Noctium.AsciiNames
import Noctium.IR

namespace Noctium
open Lean Elab Command

private def refuseNonAscii (site : Syntax) (found : Option String) : CommandElabM Unit := do
  if let some name := found then throwErrorAt site nonAsciiMessage name

private def nameArguments (stx : Syntax) : Array Syntax :=
  let named := stx.getArgs.toList.dropWhile fun item => !(item.isToken "entry" || item.isToken "with")
  (named.filter (·.isStrLit?.isSome)).toArray

def checkAsciiNames (stx : Syntax) : CommandElabM Unit := do
  for node in stx.topDown do
    if let .ident _ _ name _ := node then
      refuseNonAscii node (nonAsciiName? [name.eraseMacroScopes.toString (escape := false)])
    for argument in nameArguments node do
      refuseNonAscii argument (nonAsciiName? argument.isStrLit?.toList)
  refuseNonAscii stx (nonAsciiName? [(← getCurrNamespace).toString (escape := false)])

def checkAsciiCircuit (circuit : Circuit) (documents : List Json := []) : CommandElabM Unit := do
  let names := circuit.inputs.map (·.name) ++ circuit.outputs.map (·.name)
  refuseNonAscii (← getRef) (nonAsciiWritten? names documents)

def checkRefusalName (message : TSyntax `str) : CommandElabM Unit := do
  if ["missingKey", "emptyList", "counterUnderflow"].contains message.getString then
    throwErrorAt message "reserved refusal name '{message.getString}', choose another assertion message"

end Noctium
