import proofs.SDKScalarHostInputs

namespace SDKScalarHostInputsEvidence

open Lean Noctium.SDKScalarHostInputs
open Noctium.SDKScalarABI (decode decimal encode)
open Noctium.SDKScalarVerification (Request)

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
  for (x, seed) in ([(0, 255), (14, 7), (255, 0)] : List (Fin 256 × Fin 256)) do
    let raw := valid x seed
    unless project raw = some (encode (Request.mk x seed 1 1 x 1 x)) do
      throw "unexpected named field projection"
  let raw := valid 14 7
  let [a, b, c, d, e] := raw.replies | throw "wrong test fixture"
  for bad in [
      {raw with publicFields := none},
      {raw with publicFields := field "seed" (.bigint 14)},
      {raw with publicFields := field "expected" (.text "14")},
      {raw with privateFields := field "seed" (.bigint (-1))},
      {raw with privateFields := field "seed" (.bigint 256)},
      {raw with witnesses := field "lookup" .callback},
      {raw with witnesses := field "cache" .callback},
      {raw with replies := [a, b, c, d]},
      {raw with replies := [a, b, c, d, e, e]},
      {raw with replies := [a, c, b, d, e]},
      {raw with replies := [a, {b with arguments := none}, c, d, e]},
      {raw with replies := [a, b, {c with arguments := field "seed" (.text "07")}, d, e]},
      {raw with replies := [a, b, {c with arguments := field "seed" (.text "8")}, d, e]},
      {raw with replies := [a, b, c, d, {e with result := .text "14"}]},
      {raw with replies := [a, b, c, d, {e with result := .bigint 256}]},
      {raw with replies := [a, b, c, {d with privateKey := none}, e]},
      {raw with replies := [a, b, {c with capability := "private"}, d, e]}] do
    if (project bad >>= decode).isSome then throw "accepted a crossed host input"
  let wrong := {raw with replies := [a, b, c, d, {e with result := .bigint 13}]}
  let some request := project wrong >>= decode | throw "wrong byte failed structural decoding"
  unless request.secondLookup = 13 ∧ request.expected = 14 do throw "lost lookup disagreement"

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  IO.ofExcept controls
  let mut evidence := #[]
  for root in [``encode_iff, ``bigint_refused_iff, ``seed_iff, ``reply_iff, ``ordered_iff, ``project_iff,
      ``decode_iff, ``native_iff] do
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

end SDKScalarHostInputsEvidence
