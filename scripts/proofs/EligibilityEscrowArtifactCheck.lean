import proofs.EligibilityEscrowArtifactProgress
import proofs.EligibilityEscrowArtifactPrivacy

open Lean Noctium.EligibilityEscrowArtifact Noctium.EligibilityEscrowArtifactPrivacy

run_cmd do
  for root in [``artifacts_refine_source, ``checkedCircuit_decodes,
      ``source_executes_artifacts, ``admitted_executes_artifacts, ``private_lane,
      ``observation_exact, ``successful_only, ``exposing_credential_rejected] do
    for name in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "unapproved axiom {name} in {root}"

def main (arguments : List String) : IO Unit := do
  let [planPath, callPath] := arguments
    | throw (IO.userError "expected an Impact plan and a ZKIR circuit")
  let plan := (← IO.FS.readBinFile planPath).data.toList
  let call := (← IO.FS.readBinFile callPath).data.toList
  unless Impact.matchesPlan plan do
    throw (IO.userError "Impact plan differs from the verified release")
  let document ← IO.ofExcept (Json.parse (← IO.FS.readFile planPath))
  for changed in [document.setObjVal! "constructor" .null, document.setObjVal! "unknown" .null] do
    if Impact.matchesPlan changed.compress.toUTF8.toList then
      throw (IO.userError "accepted a changed escrow plan")
  unless checkCircuit call do
    throw (IO.userError "ZKIR program differs from the verified release")
  IO.println "Verified escrow release: 22 Impact groups and the complete ZKIR instruction sequence"
