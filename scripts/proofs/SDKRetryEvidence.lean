import proofs.SDKRetryObserver
import Lean

open Lean Noctium.SDKRetryObserver

set_option pp.fullNames true
set_option pp.proofs true
set_option pp.funBinderTypes true
set_option pp.universes true
set_option pp.maxSteps 1000000

run_cmd do
  let mut rows := #[]
  for root in [``exact_trace, ``after_writes, ``two_run] do
    let .thmInfo info ← getConstInfo root | throwError "expected retry theorem {root}"
    let axioms ← collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"
    let proposition ← Elab.Command.liftTermElabM do
      return (← Meta.ppExpr info.type).pretty
    rows := rows.push (Json.mkObj [("channel", toJson "sdk.retry-outcome"),
      ("declaration", toJson root.toString), ("proposition", toJson proposition),
      ("axioms", toJson (axioms.map Name.toString))])
  IO.println (Json.mkObj [("schemaVersion", toJson (1 : Nat)), ("evidence", Json.arr rows)]).compress
