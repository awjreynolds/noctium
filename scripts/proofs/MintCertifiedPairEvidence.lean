import proofs.ConfidentialTokenMintDeploymentBoundary
import Lean

open Lean OpenZeppelinPort

set_option pp.fullNames true
set_option pp.proofs true
set_option pp.funBinderTypes true
set_option pp.universes true
set_option pp.maxSteps 1000000

run_cmd do
  let evidence : List (String × Name) := [
    ("mint.certified-source-pair", ``ConfidentialTokenMintCertifiedPair.source_calls),
    ("mint.certified-source-pair", ``ConfidentialTokenMintCertifiedPair.committed_credit),
    ("mint.reviewed-deployment-credit", ``ConfidentialTokenMintDeploymentBoundary.reviewed_credit)]
  let mut rows := #[]
  for (channel, root) in evidence do
    let .thmInfo info ← getConstInfo root | throwError "expected a theorem {root}"
    let axioms ← collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"
    let proposition ← Elab.Command.liftTermElabM do
      return (← Meta.ppExpr info.type).pretty
    rows := rows.push (Json.mkObj [
      ("channel", toJson channel), ("declaration", toJson root.toString),
      ("proposition", toJson proposition), ("axioms", toJson (axioms.map Name.toString))])
  IO.println (Json.mkObj [("schemaVersion", toJson (1 : Nat)), ("evidence", Json.arr rows)]).compress
