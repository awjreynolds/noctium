import proofs.SDKScalarGeneral
import proofs.SDKScalarBody

namespace SDKScalarGeneralEvidence

open Lean Noctium Noctium.SDKScalarGeneral
open Noctium.SDKScalarBody (reviewed program Operand)
open Noctium.SDKScalarVerification (Request ledger)

/-- Vary both predicates and the value written to the public cell.
All programs preserve the scalar argument and five-reply interface. -/
private def variant (a b : Operand) (constant : _root_.Bool) : Helpers.Program :=
  let (name, publicName, seed, body) := reviewed.claim
  let base := program {reviewed with claim := (name, publicName, seed,
    body.take 5 ++ [.check "first" a, .check "second" b,
      .stage "private" "cache/last" (.ref "second"), .result "expected"])}
  if !constant then base else
    {base with declarations := base.declarations.map fun d =>
      if d.name == "claim" then {d with body := d.body.dropLast ++ [.return (some (.uint 255 1))]} else d}

private def compile (p : Helpers.Program) : Except String Witness.Compiled :=
  (Witness.compile p "scalar" "Family.relation").mapError (·.message)

private def compare (p : Helpers.Program)
    (r : Request) (want : Option (Fin 256)) : Except String Unit := do
  let source := SDKScalarElaboration.run p r
  let target := invoke SDKScalarRecording.ctx p "Family.relation" r 19
  unless source.map Prod.fst == want do throw "wrong source decision"
  match want, target with
  | some n, some (.ok (out, after)) =>
    unless out == [("result", .uint 255 n.val)] && after == ledger n do
      throw "wrong result or ledger"
  | none, some (.error "helper assertion failed") => pure ()
  | _, _ => throw "compiler and source disagree"

private def controls : Except String Unit := do
  let ctx := SDKScalarRecording.ctx
  let (fn, arg, body) := reviewed.fetch
  let crossed := program {reviewed with fetch := (fn, arg,
    body.dropLast ++ [.reply "fetch-value" "lookup" "previous"])}
  let original ← compile (program reviewed)
  if checked ctx crossed original then throw "accepted a changed lookup argument"
  let (name, pubName, seed, claim) := reviewed.claim
  let invalid := program {reviewed with claim := (name, pubName, seed, claim.dropLast ++ [.result "absent"])}
  if validates ctx invalid "Family.relation" then throw "accepted a missing return binding"
  if (compile invalid).isOk then throw "expected the compiler to reject the missing binding"
  let args : List (Operand × Fin 256) := [(.ref "expected", 14), (.ref "seed", 7), (.one, 1)]
  for (b, second) in args do
    for (a, first) in args ++ [(.ref "second", second)] do
      for constant in [Bool.false, Bool.true] do
        let p := variant a b constant
        let compiled ← compile p
        unless validates ctx p "Family.relation" do throw "failed to validate a family member"
        let good : Request := ⟨14, 7, 1, 1, first, 1, second⟩
        compare p good (some (if constant then 1 else 14))
        for bad in [{good with firstLookup := 0}, {good with secondLookup := 0},
            {good with staged := 0}, {good with firstRead := 0}, {good with secondRead := 0}] do
          compare p bad none
        let crossed ← compile (variant a b (!constant))
        let other ← compile (variant (if first == 1 then .ref "expected" else .one) b constant)
        let c := compiled.circuit
        for wrong in [crossed, other, {compiled with calls := compiled.calls.reverse},
            {compiled with circuit := {c with constraints := [.bool Bool.false]}},
            {compiled with circuit := {c with inputs := c.inputs.reverse}}] do
          if checked ctx p wrong then throw "accepted a crossed compiler result"

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  IO.ofExcept controls
  let mut evidence := #[]
  for root in [``normalize_sound, ``checked_execution, ``preservation, ``success_iff, ``refusal_iff] do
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

end SDKScalarGeneralEvidence
