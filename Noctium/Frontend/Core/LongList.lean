import Noctium.Evaluation
import Noctium.Frontend.Core.Expression.Shared

namespace Noctium.Frontend.Core.Internal
open Lean Elab Command

def pathKeyListTerm : List (TSyntax `term) → CommandElabM (TSyntax `term)
  | [] => `(([] : List Noctium.PathKey))
  | value :: rest => do
    let tail ← pathKeyListTerm rest
    `($value :: $tail)

def stringListTerm : List (TSyntax `term) → CommandElabM (TSyntax `term)
  | [] => `(([] : List String))
  | value :: rest => do
    let tail ← stringListTerm rest
    `($value :: $tail)

def offeredCoinInputs (name : String) : List (String × Ty) := [
  (s!"{name}_nonce", .bytes 32), (s!"{name}_color", .bytes 32), (s!"{name}_value", .uint (2 ^ 128 - 1))]

structure CircuitChecks where
  checks : List Helpers.SourceCheck

def elaborateSourceChecks (name : Name)
    (constraints : Array (TSyntax `term × TSyntax `term × TSyntax `term)) : CommandElabM CircuitChecks := do
    let locatedChecks ← constraints.mapM fun (predicate, site, authored) =>
      `(Noctium.Helpers.SourceCheck.mk $site $predicate $authored)
    let checksName := name ++ `sourceChecks
    let checks := mkIdent checksName
    elabCommand (← `(def $checks : Noctium.Frontend.Core.Internal.CircuitChecks := { checks := [$locatedChecks,*] }))
    unsafe Evaluation.evalComplete CircuitChecks ``CircuitChecks ((← getCurrNamespace) ++ checksName)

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
