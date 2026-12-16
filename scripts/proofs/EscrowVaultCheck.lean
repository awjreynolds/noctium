import proofs.EscrowVaultCompleteness

open Lean Noctium Noctium.Verification EscrowVaultRelation
open EligibilityRegistryIdentity (decode fileBytes)

run_cmd do
  for root in [``checked_sound, ``sound, ``satisfies_iff, ``dimensions, ``EscrowVaultSelector.exact_selector,
      ``EscrowVaultGroups.flatten_injective, ``EscrowVaultGroups.groups_injective,
      ``EscrowVaultGroups.dimensions, ``EscrowVaultGuards.exists_iff] do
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

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected vault circuit")
  let call := (← IO.FS.readBinFile path).data.toList
  unless checked call do throw (IO.userError "vault circuit rejected")
  IO.ofExcept (controls call)
  IO.println "EscrowVault.release: 105 instructions, 27 groups, 7 mutations rejected"
