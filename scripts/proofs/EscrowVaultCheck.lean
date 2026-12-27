import proofs.EligibilityEscrowObserver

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
      ``EligibilityEscrowPair.funded_iff, ``EligibilityEscrowPair.qualifies_iff,
      ``EligibilityEscrowPair.spent_suffix, ``EligibilityEscrowPair.first_qualified,
      ``EligibilityEscrowPair.final_ledgers, ``EligibilityEscrowPair.final_ledgers_eq_iff,
      ``EligibilityEscrowPair.ledgerTrace_eq_iff, ``EligibilityEscrowPair.reordered_attempts,
      ``EligibilityEscrowPreview.preview_entries, ``EligibilityEscrowPreview.statement_eq,
      ``EligibilityEscrowHeaders.linked_statements,
      ``EligibilityEscrowObserver.dimensions, ``EligibilityEscrowObserver.reconstruct,
      ``EligibilityEscrowObserver.fields_eq_iff, ``EligibilityEscrowObserver.restore_history,
      ``EligibilityEscrowObserver.history_eq_iff] do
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
  NativeRelationJson.refuseLayouts
    (fun changed => EscrowVaultIdentity.check EscrowVaultSchedule.referencePlan (fileBytes changed.compress) call) raw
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

open EligibilityEscrowPair EligibilityEscrowAuthenticated NativeRelation

/-- Test the search and the source runner separately. A later valid
opening would pay the same amount, so check the winning request too. -/
private def checkHistory : IO Unit := do
  let addr : EscrowVaultAddress.Address :=
    ⟨List.range 32, by simp, by intro b hb; simp at hb; omega⟩
  let s : State := ⟨addr, scalar 7, scalar 33, Bool.false, scalar 42, .cell (NativeState.field zero)⟩
  let h : NativeRelation.Hash := fun words => scalar ((words.map Fin.val).sum)
  let q : Request := ⟨scalar 11, scalar 7, scalar 33, scalar 9⟩
  let child := linkedChild s q h
  let retry := {q with opening := scalar 12}
  let rejected : List Submission :=
    [({q with credential := scalar 8}, child), (q, {child with beneficiary := 8}),
     (q, {child with commitment := 0}), (q, {child with target := addr.bytes.reverse})]
  let requests := rejected ++ [(q, child), (retry, linkedChild s retry h), (q, child)]
  let ctx := EligibilityEscrowCompositionProof.testContext
  unless (rejected.find? (qualifies h s)).isNone do throw (IO.userError "bad request qualified")
  let (nonePaid, initial) := executeAll ctx rejected s.before
  unless nonePaid.isEmpty && initial == s.before do throw (IO.userError "failed prefix committed")
  let some selected := requests.find? (qualifies h s) | throw (IO.userError "no match")
  let ([winner], final) := executeAll ctx requests s.before | throw (IO.userError "wrong commit count")
  unless selected == (q, child) && winner == selected && final == s.after q do
    throw (IO.userError "wrong escrow winner or state")
  let publish := fun item : Submission =>
    EligibilityEscrowObserver.expand s ⟨scalar 1, scalar 2, scalar 3,
      h [item.1.opening, item.1.beneficiary, item.1.tag]⟩
  let view := fun items => EligibilityEscrowObserver.observe ctx s items publish
  let summary := EligibilityEscrowObserver.summary
  let paid := view requests
  let alternate := view [(retry, linkedChild s retry h)]
  unless (summary (view rejected)).isNone && paid == view [(q, child)] &&
      (summary paid).isSome && alternate.2 == paid.2 &&
      decide (summary alternate ≠ summary paid) do
    throw (IO.userError "committed escrow observation mismatch")

def main (args : List String) : IO Unit := do
  let [path, planPath] := args | throw (IO.userError "expected vault circuit and plan")
  let call := (← IO.FS.readBinFile path).data.toList
  let plan := (← IO.FS.readBinFile planPath).data.toList
  unless EscrowVaultIdentity.check EscrowVaultSchedule.referencePlan plan call do
    throw (IO.userError "vault circuit or plan rejected")
  let expected := EscrowVaultPayout.operations (scalar 33) (scalar 7) (scalar 42)
  unless decide (EscrowVaultOperation.evaluate plan (scalar 33) (scalar 7) (scalar 42) =
      some expected) do throw (IO.userError "wrong evaluated vault payout")
  IO.ofExcept (controls call)
  IO.ofExcept (planControls plan call)
  checkHistory
  IO.println "EscrowVault.release: 105 instructions, 19 operations, 27 groups, 18 mutations rejected"
