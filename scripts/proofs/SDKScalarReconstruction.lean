import proofs.SDKScalarReconstruction

open Lean Noctium Noctium.Verification Noctium.Verification.NativeRelation
open Noctium.SDKScalarReconstruction

run_cmd do
  let env ← getEnv
  for root in [``SDKScalarImpact.operand_bounds, ``SDKScalarImpact.accepted_iff,
      ``SDKScalarImpact.wide_operand_refused, ``request_unique, ``reconstruct, ``checkInputs_iff] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing ScalarWitness reconstruction theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def verify (plan call : Json) : Except String Unit := do
  unless SDKScalarRelation.checked call &&
      SDKScalarImpact.matchesPlan plan do
    throw "unexpected ScalarWitness circuit or Impact plan"
  let evaluates := fun a b =>
    (ImpactPlanAgreement.evaluatePlan 2 SDKScalarImpact.context
      (SDKScalarImpact.environment a b) plan).isSome
  let high := scalar 255
  let invalid := scalar 256
  if evaluates invalid high || evaluates high invalid then
    throw "Impact accepted a non-byte operand"
  for (x, seed) in [(zero, high), (scalar 14, scalar 7), (high, zero)] do
    unless evaluates x x && checkInputs x x x [seed, one, one, x, one, x] do
      throw "valid ScalarWitness reconstruction rejected"
  let tape := [zero, one, one, high, one, high]
  for changed in [[], tape.drop 1, tape ++ [zero], [invalid, one, one, high, one, high],
      [zero, one, high, one, one, high], [zero, one, one, high, one, zero]] do
    if checkInputs high high high changed then
      throw "accepted wrong private field count, range, order or lookup"
  if checkInputs high zero high tape || checkInputs high high zero tape ||
      checkInputs invalid invalid invalid [zero, one, one, invalid, one, invalid] then
    throw "accepted crossed operands or a non-byte public input"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  let loadArtifact := fun (suffix : String) => do
    let path := System.FilePath.mk dir / ("TypedWitness.ScalarWitness.claim." ++ suffix)
    IO.ofExcept (Json.parse (← IO.FS.readFile path))
  IO.ofExcept (verify (← loadArtifact "impact.json") (← loadArtifact "zkir"))
  IO.println "ScalarWitness reconstruction checked 6 theorems, 3 valid tapes and 11 refusals."
