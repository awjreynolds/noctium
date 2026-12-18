import proofs.SDKConstructorInspectReconstruction

namespace Noctium.SDKConstructorInspectReconstructionChecks

open Lean Verification NativeRelation SDKConstructorInspectReconstruction
open SDKConstructorInspectImpact (context environment matchesPlan successor embed)
open SDKConstructorInspectVerification (subject ledger inputs result)

run_cmd do
  let env ← getEnv
  for root in [``operand_bound, ``run_iff, ``circuit_iff, ``accepted_raw_iff, ``decode_iff,
      ``checkInputs_iff, ``reconstruct] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing ConstructorPreflight.inspect reconstruction theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def sample (x : Scalar) : Proposal :=
  ⟨x, zero, Bool.true, x, Bool.false, ⟨[one, x, zero], []⟩,
    SDKConstructorInspectRelation.groups x, [x], successor x⟩

private def invalid : List Proposal :=
  let x := scalar 7
  let s := sample x
  let wide := scalar 65536
  let bad := scalar 2
  let publicTape := fun pub => {s with raw := ⟨pub, []⟩}
  [sample wide, sample (scalar (Field.modulus - 1)), {s with prior := wide}, {s with prior := one},
   {s with spent := one}, {s with spent := bad}, {s with allow := Bool.false},
   {s with supplied := one}, {s with supplied := wide}, {s with readSpent := Bool.true},
   publicTape [], publicTape [one, x], publicTape [one, x, zero, zero], publicTape [zero, x, zero],
   publicTape [bad, x, zero], publicTape [one, wide, zero], publicTape [one, one, zero],
   publicTape [one, x, one], publicTape [one, x, bad], publicTape [one, zero, x],
   {s with raw := ⟨s.raw.publicValues, [zero]⟩}, {s with returns := []},
   {s with returns := [zero]}, {s with returns := [x, zero]},
   {s with view := s.view.take 10}, {s with view := s.view ++ [[zero]]},
   {s with view := s.view.set 4 s.view[7]!}, {s with view := s.view.set 9 s.view[8]!},
   {s with after := successor one}, {s with after := cells x zero},
   {s with after := {s.after with reads := []}}]

private def verify (plan : Json) : Except String Unit := do
  let evaluate := fun allow x spent =>
    ImpactPlanAgreement.evaluatePlan 3 context (environment allow x spent) plan
  for n in ([0, 1, 7, 255, 256, 65535] : List (Fin 65536)) do
    let x := embed n
    let s := sample x
    unless decodeAmount s == some n do throw "failed to recover amount"
    let some ops := evaluate Bool.true x Bool.false | throw "valid plan evaluation failed"
    unless NativeState.groups ops == s.view &&
        decide (NativeState.run ops (cells x zero) = some s.after) do
      throw "mismatched read transcript or successor"
    if (NativeState.run ops (cells x one)).isSome ||
        (NativeState.run ops (cells x (scalar 2))).isSome ||
        (NativeState.run ops (cells (scalar (n.val + 1)) zero)).isSome then
      throw "accepted inconsistent entering cells"
    let (out, state) ← subject.entry.run context (inputs Bool.true) (ledger n Bool.false)
    unless out == result n && state == ledger n Bool.true do
      throw "source return or successor mismatch"
  for x in [scalar 65536, scalar (Field.modulus - 1)] do
    if (evaluate Bool.true x Bool.false).isSome then throw "wide Impact operand accepted"
  for s in invalid do
    if (decodeAmount s).isSome then throw "accepted altered inspect proposal"


  -- Run the bare operations without the circuit. Matching both reads alone
  -- does not authorize a denied call or a second inspection.
  for (allow, stale) in [(Bool.false, Bool.false), (Bool.true, Bool.true)] do
    let x := scalar 7
    let some ops := evaluate allow x stale | throw "denied plan evaluation failed"
    let some after := NativeState.run ops (cells x (bit stale)) | throw "inconsistent denial fixture"
    let denied : Proposal := ⟨x, bit stale, allow, x, stale, ⟨[bit allow, x, bit stale], []⟩,
      NativeState.groups ops, [x], after⟩
    if (decodeAmount denied).isSome then throw "authorized a denied or spent inspection"
    let .error reason := subject.entry.run context (inputs allow) (ledger 7 stale)
      | throw "source authorized a denied or spent inspection"
    let expected := if allow then "state transition guard failed" else "circuit constraint failed"
    unless reason == expected do throw "wrong refusal reason"

def replay (dir : System.FilePath) : IO Unit := do
  let load := fun (suffix : String) => do
    let path := dir / ("ConstructorPreflight.inspect." ++ suffix)
    IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let plan ← load "impact.json"
  let call ← load "zkir"
  unless matchesPlan plan && SDKConstructorInspectRelation.checked call do
    throw (IO.userError "unexpected ConstructorPreflight.inspect circuit or Impact plan")
  IO.ofExcept (verify plan)
  IO.println s!"ConstructorPreflight.inspect reconstruction checked 7 theorems, 6 allowed cases, {invalid.length} altered proposals and 2 coherent refusals."

end Noctium.SDKConstructorInspectReconstructionChecks

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected constructor fixture directory")
  Noctium.SDKConstructorInspectReconstructionChecks.replay dir
