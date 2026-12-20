import proofs.SDKScalarStagedRefusal

open Lean Noctium.SDKScalarStagedRefusal

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut evidence := #[]
  for root in [``lookup_failure, ``lookup_failure_before_handoff] do
    let .thmInfo info ← getConstInfo root | throwError "expected a theorem {root}"
    let axioms ← collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"
    let proposition ← Elab.Command.liftTermElabM do
      return (← Meta.ppExpr info.type).pretty
    evidence := evidence.push (Json.mkObj [("declaration", toJson root.toString),
      ("proposition", toJson proposition), ("axioms", toJson (axioms.map Name.toString))])
  IO.println (Json.mkObj [("schemaVersion", toJson (1 : Nat)), ("evidence", Json.arr evidence)]).compress
