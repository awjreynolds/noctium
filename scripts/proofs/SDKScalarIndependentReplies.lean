import proofs.SDKScalarIndependentReplies

namespace SDKScalarIndependentRepliesEvidence

open Lean Noctium Noctium.SDKScalarIndependentReplies
open Noctium.SDKScalarControl
open Noctium.SDKScalarVerification (Request)
open Noctium.SDKScalarFinality (frozen expectedBatch)

/-- Each of five byte replies independently takes a correct or incorrect
value. A pending read has priority over a later assertion failure. -/
private def controls : Except String Unit := do
  unless SDKScalarRegistration.checked do throw "registration failed"
  let .ok c := Witness.compile TypedWitness.scalarProgram "scalar" "TypedWitness.scalarRelation" ""
    | throw "missing compiled program"
  let .ok linked := SDKScalarRegistration.bindClaim c | throw "missing bound claim"
  let plan := linked.plan
  let mut counts := (0, 0, 0)
  for staged in [1, 0] do
    for first in [1, 0] do
      for a in [14, 0] do
        for second in [1, 0] do
          for b in [14, 0] do
            let r : Request := ⟨14, 7, staged, first, a, second, b⟩
            let trace := providerTrace r.seed
            let outcome := SDKScalarControl.run plan r
            let batch := frozen plan r
            if staged != 1 || first != 1 || second != 1 then
              let n := if staged != 1 then 1 else if first != 1 then 2 else 4
              let site := if n == 1 then "read-after-stage" else "read-cache"
              unless outcome == some (.waiting (trace.take n) [("cache/last", 1)] site) &&
                  batch.isNone do throw "changed pending callback or froze a pending write"
              counts := (counts.1 + 1, counts.2)
            else if a != 14 || b != 14 then
              unless outcome == some (.failed trace) && batch.isNone do
                throw "invalid lookup produced a batch"
              counts := (counts.1, counts.2.1 + 1, counts.2.2)
            else
              unless outcome == some (.completed trace [("cache/last", 14)] 14) &&
                  batch == some (expectedBatch r) do throw "lost valid claim"
              counts := (counts.1, counts.2.1, counts.2.2 + 1)
  unless counts == (28, 3, 1) do throw "incomplete independent callback matrix"

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  IO.ofExcept controls
  let mut evidence := #[]
  for root in [``disjoint, ``failed_iff, ``registered] do
    let .thmInfo info ← getConstInfo root | throwError "expected theorem {root}"
    let axioms ← collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    let proposition ← Elab.Command.liftTermElabM do
      return (← Meta.ppExpr info.type).pretty
    evidence := evidence.push (Json.mkObj [("declaration", toJson root.toString),
      ("proposition", toJson proposition), ("axioms", toJson (axioms.map Name.toString))])
  IO.println (Json.mkObj [("schemaVersion", toJson (1 : Nat)), ("evidence", Json.arr evidence)]).compress

end SDKScalarIndependentRepliesEvidence
