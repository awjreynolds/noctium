import proofs.SDKScalarTape
import proofs.SDKScalarAssertionRecording

namespace SDKScalarTapeEvidence

open Lean Noctium Noctium.Witness.Semantics Noctium.SDKScalarRecording
open Noctium.SDKScalarRefusal Noctium.SDKScalarTape Noctium.SDKScalarABI

private def controls : Except String Unit := do
  unless SDKScalarRegistration.checked && SDKScalarReplay.checked do throw "compiler checks failed"
  let .ok compiled := Witness.compile TypedWitness.scalarProgram "scalar" "TypedWitness.scalarRelation" ""
    | throw "claim did not compile"
  let .ok linked := SDKScalarRegistration.bindClaim compiled | throw "claim did not bind"
  unless SDKScalarControl.checked linked.plan do throw "claim control rejected"
  for (x, seed) in ([(0,255), (14,7), (255,0)] : List (Fin 256 × Fin 256)) do
    let other : Fin 256 := x + 1
    for (cache, lookup) in [(1, x), (1, other), (0, x), (255, other)] do
      let p : Provider := fun req => if req.name == "cache" then .value (value cache)
        else .value (value lookup)
      let inv ← record p x seed
      let r := answers x seed cache lookup
      let projected := observed p x seed >>= decode
      unless SDKScalarControl.successful linked.plan r == (cache == 1 && lookup == x) do
        throw "wrong control outcome"
      if cache != 1 then
        unless inv.observation.tape.isEmpty && projected.isNone do throw "accepted an incomplete tape"
      else
        unless projected.map encode == some (encode r) do throw "missing callback frame"
        let [a,b,c,d,e] := inv.observation.tape | throw "expected five events"
        for wrong in [[{a with privateKey := none},b,c,d,e], [a,{b with operation := "other"},c,d,e],
            [a,b,{c with arguments := [value (seed + 1)]},d,e], [a,b,c,{d with site := a.site},e],
            [a,b,c,d,{e with capability := "private"}], [a,b,c,d,{e with reply := .failure "lost"}],
            [a,b,c,d], [a,b,c,d,e,e], [a,c,b,d,e]] do
          if (frame x seed wrong >>= decode).isSome then throw "accepted altered callback routing"
        if (frame x seed [a,b,c,d,{e with reply := .value (value (lookup + 1))}] >>= decode).map encode == some (encode r) then
          throw "ignored the last lookup reply"

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  IO.ofExcept controls
  let mut evidence := #[]
  for root in [``tape_frame, ``observed_frame, ``decoded_iff, ``host_iff, ``registered, ``SDKScalarAssertionRecording.cache_before_handoff] do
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

end SDKScalarTapeEvidence
