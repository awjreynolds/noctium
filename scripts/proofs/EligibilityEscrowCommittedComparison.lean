import proofs.EligibilityEscrowCommittedComparison

open Lean Noctium Noctium.Verification Noctium.EligibilityEscrowCommittedComparison

run_cmd do
  for root in [``standalone_eq_iff, ``owner_ledgers_eq_iff, ``committed_observations_eq_iff,
      ``changed_opening_separates_child_commitments, ``changed_opening_separates_committed_reports] do
    let axioms ← Lean.collectAxioms root
    for name in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "unapproved axiom {name} in {root}"
    logInfo m!"{root} verified with axioms {axioms}"

private def artifactBytes (directory : System.FilePath) (name : String) : IO ArtifactBytes.Bytes :=
  return (← IO.FS.readBinFile (directory / name)).data.toList

def main (arguments : List String) : IO Unit := do
  let [directory] := arguments | throw (IO.userError "expected artifact directory")
  let registryPlan ← artifactBytes directory "EligibilityRegistry.authorize.impact.json"
  let registryCall ← artifactBytes directory "EligibilityRegistry.authorize.zkir"
  let vaultPlan ← artifactBytes directory "EscrowVault.release.impact.json"
  let vaultCall ← artifactBytes directory "EscrowVault.release.zkir"
  if registryChecked : EligibilityRegistryOperation.checked registryPlan registryCall = Bool.true then
    if vaultChecked : EscrowVaultIdentity.check EscrowVaultSchedule.referencePlan vaultPlan vaultCall = Bool.true then
      let artifacts : EligibilityEscrowPair.Artifacts :=
        ⟨registryPlan, registryCall, vaultPlan, vaultCall, registryChecked, vaultChecked⟩
      have _ := changed_opening_separates_child_commitments artifacts
      have _ := changed_opening_separates_committed_reports artifacts
      IO.println "Fresh registry and vault certificates accepted for the two committed report controls"
    else
      throw (IO.userError "vault artifact check failed")
  else
    throw (IO.userError "registry artifact check failed")
