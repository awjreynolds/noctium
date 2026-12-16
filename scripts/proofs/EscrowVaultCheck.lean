import proofs.EligibilityEscrowPair

open Lean Noctium Noctium.Verification EscrowVaultRelation
open EligibilityRegistryIdentity (decode fileBytes)

run_cmd do
  for root in [``checked_sound, ``sound, ``satisfies_iff, ``dimensions, ``EscrowVaultSelector.exact_selector,
      ``EscrowVaultGroups.flatten_injective, ``EscrowVaultGroups.groups_injective,
      ``EscrowVaultGroups.dimensions, ``EscrowVaultGuards.exists_iff,
      ``EscrowVaultIdentity.certified, ``EscrowVaultSchedule.activity,
      ``EscrowVaultPayout.groups_eq, ``EscrowVaultOperation.preservation,
      ``EscrowVaultOperation.replay_rejected, ``EscrowVaultAddress.encoding,
      ``EscrowVaultAddress.unique, ``EscrowVaultAddress.claim_preserved,
      ``EscrowVaultAddress.changed_registry_rejected, ``EligibilityEscrowPair.native_successors,
      ``EligibilityEscrowPair.verified_iff, ``EligibilityEscrowPair.atomic_pair,
      ``EligibilityEscrowPair.funded_iff] do
    for name in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "unapproved axiom {name} in {root}"

private def controls (call : ArtifactBytes.Bytes) : Except String Unit := do
  let obj ← (ArtifactBytes.tree call).getObj?
  let rows ← (ArtifactBytes.tree call).getObjValAs? (Array Json) "instructions"
  let reject := fun (changed : Array Json) => do
    let bytes := fileBytes (Json.obj (obj.insert "instructions" (.arr changed))).pretty
    let decoded ← decode bytes
    if decoded == ⟨[], program⟩ || checked bytes then throw "changed vault accepted"
  for i in [13, 15] do
    unless (← rows[i]!.getObjValAs? String "op") == "assert" do throw "missing vault assertion"
    reject (rows.eraseIdx! i)
  -- Redirect the claim, change the selector limb, reorder the commitment
  -- inputs, drop the credit and change the payee, one field at a time.
  for (i, j, wire) in [(84, 6, "%input_funded"), (84, 9, "%v61"),
      (83, 0, "%input_tag"), (99, 4, "0x00"), (102, 4, "%input_funded")] do
    let row ← rows[i]!.getObj?
    let inputs ← rows[i]!.getObjValAs? (Array Json) "inputs"
    let changed := if i == 83 then inputs.reverse else inputs.set! j (toJson wire)
    reject (rows.set! i (.obj (row.insert "inputs" (.arr changed))))

private def planControls (plan call : ArtifactBytes.Bytes) : Except String Unit := do
  let raw := ArtifactBytes.tree plan
  let obj ← raw.getObj?
  let ops ← raw.getObjValAs? (Array Json) "operations"
  let reject := fun (changed : Array Json) => do
    let j := Json.obj (obj.insert "operations" (.arr changed))
    if EscrowVaultIdentity.matchesPlan EscrowVaultSchedule.referencePlan j ||
        EscrowVaultIdentity.check EscrowVaultSchedule.referencePlan (fileBytes j.compress) call then
      throw "changed vault plan accepted"
  let claim ← ops[3]!.getObj?
  let target := json% {"tag":"reference","name":"other"}
  reject (ops.set! 3 (.obj (claim.insert "address" target)))
  reject (ops.set! 3 (.obj (claim.insert "entryPointHash" (json% {"tag":"bytes32Literal",
    "values":$(toJson (EligibilityEscrowCompositionProof.selector.reverse))}))))
  let digest ← ops[3]!.getObjVal? "commitment"
  let bindings ← digest.getObjValAs? (Array Json) "bindings"
  let args := bindings.map fun b => (b.getArr?.toOption.getD #[])[1]!
  let swapped := bindings.zipWith (fun b v => Json.arr #[(b.getArr?.toOption.getD #[])[0]!, v]) args.reverse
  let altered := Json.obj ((← digest.getObj?).insert "bindings" (.arr swapped))
  reject (ops.set! 3 (.obj (claim.insert "commitment" altered)))
  reject (ops.eraseIdx! 3)
  reject (ops.set! 14 ops[11]!)
  reject (ops.set! 17 ops[14]!)
  reject (ops.eraseIdx! 18)

def main (args : List String) : IO Unit := do
  let [path, planPath] := args | throw (IO.userError "expected vault circuit and plan")
  let call := (← IO.FS.readBinFile path).data.toList
  let plan := (← IO.FS.readBinFile planPath).data.toList
  unless EscrowVaultIdentity.check EscrowVaultSchedule.referencePlan plan call do
    throw (IO.userError "vault circuit or plan rejected")
  IO.ofExcept (controls call)
  IO.ofExcept (planControls plan call)
  IO.println "EscrowVault.release: 105 instructions, 19 operations, 27 groups, 14 mutations rejected"
