import proofs.SDKScalarSuccessfulReplay

namespace SDKScalarSuccessfulReplayEvidence

open Noctium Noctium.Witness.Semantics Noctium.SDKScalarRecording
open Lean Noctium.SDKScalarHostInputs
open Noctium.SDKScalarABI (decode decimal encode)

private def field (name : String) (v : FieldValue) : ObjectInput :=
  some fun key => if key = name then some v else some .other

private def valid (x seed : Fin 256) : Invocation :=
  let cache : Reply := ⟨"read-cache", "cache", "private_state.read.v1", "private",
    some "cache/last", some (fun _ => some .other), .bigint 1⟩
  let lookup : Reply := ⟨"fetch-value", "lookup", "noctium.lookup.v1", "lookup",
    none, field "seed" (.text (decimal seed)), .bigint x.val⟩
  ⟨field "expected" (.bigint x.val), field "seed" (.bigint seed.val),
    some (fun k => if k = "cache" ∨ k = "lookup" then some .callback else none),
    [{cache with site := "read-after-stage"}, cache, lookup, cache, lookup]⟩

private def controls : Except String Unit := do
  unless SDKScalarReplay.checked && SDKScalarRegistration.checked do throw "compiler checks failed"
  let .ok c := Witness.compile TypedWitness.scalarProgram "scalar" "TypedWitness.scalarRelation" ""
    | throw "claim did not compile"
  let .ok linked := SDKScalarRegistration.bindClaim c | throw "claim did not bind"
  for (x, seed) in ([(0,255), (14,7), (255,0)] : List (Fin 256 × Fin 256)) do
    let inv ← SDKScalarRefusal.record (oracle x) x seed
    let report ← replayInvocation {} 4096 ctx inv (inputs x seed)
    let replay := SDKScalarTape.frame x seed report.execution.tape
    unless report.matchesRecordedSource && report.execution.cursor == 5 &&
        replay == SDKScalarTape.frame x seed inv.observation.tape &&
        replay == some (encode (request x seed)) do throw "record and replay diverged"
    let h := valid x seed
    let [a,b,c,d,e] := h.replies | throw "expected five replies"
    let bad : FieldValue := .bigint (x + 1).val
    for replies in [h.replies, [a,b,{c with result := bad},d,e],
        [a,b,c,d,{e with result := bad}], [a,b,c,{d with result := .bigint 0},e]] do
      let host := project {h with replies}
      let some r := host >>= decode | throw "well-formed replies failed decoding"
      let batch := SDKScalarFinality.frozen linked.plan r
      unless (host == replay) == (batch == some (SDKScalarFinality.expectedBatch r)) do
        throw "host and replay disagree on success"

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  IO.ofExcept controls
  let mut evidence := #[]
  for root in [``SDKScalarSuccessfulReplay.frozen_replay_iff] do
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

end SDKScalarSuccessfulReplayEvidence
