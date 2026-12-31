import Lean.Elab.Command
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
    if node.isIdent || node.isNatLit?.isSome || node.isToken ")" || node.isToken "]" ||
        node.isToken "true" || node.isToken "false" then
      if let some (.original _ _ trailing _) := node.getTailInfo? then
        if trailing.toString.startsWith "--" then
          throwErrorAt node "'--' starts a comment. Write 'a - b' or put a space before the comment."
    if let .ident _ _ name _ := node then
      refuseNonAscii node (nonAsciiName? [name.eraseMacroScopes.toString (escape := false)])
    for argument in nameArguments node do
      refuseNonAscii argument (nonAsciiName? argument.isStrLit?.toList)
  refuseNonAscii stx (nonAsciiName? [(← getCurrNamespace).toString (escape := false)])

def checkAsciiCircuit (circuit : Circuit) (documents : List Json := []) : CommandElabM Unit := do
  let names := circuit.inputs.map (·.name) ++ circuit.outputs.map (·.name)
  refuseNonAscii (← getRef) (nonAsciiWritten? names documents)

end Noctium
