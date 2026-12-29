import Noctium.Frontend.Core.Expression.Shared

namespace Noctium.Frontend.Core.Internal
open Lean Elab Command

private def listPartLength : Nat := 256

def longListTerm (contract : TSyntax `ident) (element : Name) (items : Array (TSyntax `term)) :
    CommandElabM (TSyntax `term) := do
  if items.size ≤ listPartLength then return ← `([$items,*])
  let mut parts : Array (TSyntax `term) := #[]
  for start in [0:items.size:listPartLength] do
    let part := contract.getId ++ Name.mkSimple s!"_{element.getString!}{start / listPartLength}"
    let terms := items.extract start (start + listPartLength)
    elabCommand (← `(def $(mkIdent part) : List $(mkCIdent element) := [$terms,*]))
    parts := parts.push (mkCIdent ((← getCurrNamespace) ++ part))
  `(List.flatten [$parts,*])

def stateDeclTerm (name : TSyntax `ident) (kind : TSyntax `term) (isSealed : _root_.Bool) (source : Syntax) :
    CommandElabM (TSyntax `term) := do
  let sealedTerm ← if isSealed then `(Bool.true) else `(Bool.false)
  `(({name := $(stringTerm name.getId.toString), kind := $kind, «sealed» := $sealedTerm
      span := $(← spanTerm source)} : Noctium.StateDecl))

def stateListTerm (contract : TSyntax `ident) (fields : Array (TSyntax `term)) :
    CommandElabM (TSyntax `term) := do
  if fields.size > maxStateFields then
    throwErrorAt contract s!"a contract has {fields.size} ledger fields; the limit is {maxStateFields}"
  longListTerm contract ``StateDecl fields

end Noctium.Frontend.Core.Internal
