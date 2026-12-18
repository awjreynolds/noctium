import proofs.EligibilityEscrowAtomicBeneficiary
import proofs.EligibilityEscrowAtomicPairNegative
import proofs.EligibilityEscrowAtomicDecoded
import proofs.EligibilityEscrowAtomicDecodedRefusal
import proofs.EligibilityEscrowAtomicPairExamples
import proofs.EligibilityEscrowLinkedAdequacy
import proofs.EligibilityEscrowLinkedRefusal
import proofs.EligibilityEscrowLinkedFunctional
import proofs.EligibilityEscrowLinkedPrivacy
import proofs.EligibilityEscrowCommittedComparison

open Lean Noctium Noctium.Verification Noctium.EligibilityEscrowCommittedComparison

run_cmd do
  for root in [``standalone_eq_iff, ``owner_ledgers_eq_iff, ``committed_observations_eq_iff,
      ``changed_opening_separates_child_commitments, ``changed_opening_separates_committed_reports,
      ``EligibilityEscrowAtomicBeneficiary.mismatched_beneficiary_refuses,
      ``EligibilityEscrowAtomicBeneficiary.changed_child_beneficiary_control,
      ``EligibilityEscrowAtomicPair.source_success_iff,
      ``EligibilityEscrowAtomicPair.commit_fresh_iff,
      ``EligibilityEscrowAtomicPair.intent_spent,
      ``EligibilityEscrowAtomicPair.rollback,
      ``EligibilityEscrowAtomicPair.settle_fresh,
      ``EligibilityEscrowAtomicPairExamples.funded_transition,
      ``EligibilityEscrowAtomicPairExamples.crossed_target,
      ``EligibilityEscrowAtomicPairExamples.fresh_replay_refused,
      ``EligibilityEscrowAtomicPairNegative.late_registry_failure,
      ``EligibilityEscrowAtomicPairNegative.spent_intent_refused,
      ``EligibilityEscrowAtomicDecoded.commit_iff_decoded,
      ``EligibilityEscrowAtomicDecoded.committed_decoded_successors,
      ``EligibilityEscrowAtomicDecodedRefusal.commit_none_iff_no_decoded,
      ``EligibilityEscrowAtomicDecodedRefusal.settle_unchanged_iff_no_decoded,
      ``EligibilityEscrowAtomicDecodedRefusal.redirected_child_rolls_back,
      ``EligibilityEscrowLinkedFunctional.functional,
      ``EligibilityEscrowLinkedFunctional.progress,
      ``EligibilityEscrowLinkedFunctional.preservation,
      ``EligibilityEscrowLinkedFunctional.refusal,
      ``EligibilityEscrowLinkedFunctional.replay_refused,
      ``EligibilityEscrowLinkedFunctional.funded_witness,
      ``EligibilityEscrowLinkedFunctional.changed_child_control,
      ``EligibilityEscrowLinkedFunctional.standalone_progress_impossible,
      ``EligibilityEscrowLinkedPrivacy.successful_observation,
      ``EligibilityEscrowLinkedPrivacy.successful_two_run_iff,
      ``EligibilityEscrowLinkedPrivacy.refused,
      ``EligibilityEscrowLinkedPrivacy.distinct_witnesses_same_observation,
      ``EligibilityEscrowLinkedAdequacy.reviewed_guard_satisfies_both,
      ``EligibilityEscrowLinkedAdequacy.impossible_guard_progress_is_vacuous,
      ``EligibilityEscrowLinkedAdequacy.impossible_guard_invalidates_nonvacuity,
      ``EligibilityEscrowLinkedAdequacy.impossible_guard_excludes_funded_witness,
      ``EligibilityEscrowLinkedAdequacy.omitted_child_target_preserves_nonvacuity,
      ``EligibilityEscrowLinkedAdequacy.redirected_child_refutes_targetless_progress,
      ``EligibilityEscrowLinkedAdequacy.omitted_child_target_invalidates_progress,
      ``EligibilityEscrowLinkedAdequacy.guard_mutations_fail_distinct_obligations] do
    let axioms ← Lean.collectAxioms root
    for name in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "unapproved axiom {name} in {root}"
    logInfo m!"{root} verified with axioms {axioms}"

private def artifactBytes (directory : System.FilePath) (name : String) : IO ArtifactBytes.Bytes :=
  return (← IO.FS.readBinFile (directory / name)).data.toList

open NativeRelation NativeState
open EligibilityEscrowPair (Artifacts Request State)
open EligibilityEscrowHeaders (Call linked)
open EligibilityEscrowObserver (Fields Headers extract)

private def fixtureHash : Hash := fun values => scalar ((values.map Fin.val).sum)

private def fixtureContext : EvalContext :=
  { modulus := Field.modulus
    poseidon2 := fun domain left right => .ok (scalar (domain + left + right)).val
    transientHash := fun values => .ok (scalar values.sum).val }

private def fieldOperands (env : EvalEnv) (values : Array Json) : Except String (List Scalar) :=
  values.toList.mapM fun raw => do
    let some (.native value) := ImpactExpressionEvaluation.evaluate 2 fixtureContext env raw
      | throw "claim hash operand is not a canonical field"
    return scalar value

private def claimOperands (plan : ArtifactBytes.Bytes) (q : Request) : Except String (List Scalar) := do
  let raw ← ArtifactBytes.parse plan
  let ops ← raw.getObjValAs? (List Json) "operations"
  let [claim] := ops.filter (fun row =>
    (row.getObjValAs? String "op").toOption == some "claimcontractcall")
    | throw "expected one emitted vault claim"
  let .bind bindings body ← ImpactExpressionNode.decode (← claim.getObjVal? "commitment")
    | throw "expected emitted claim bindings"
  unless (← body.getObjValAs? String "tag") == "transientHash" do
    throw "expected emitted claim transient hash"
  let env := [("opening", .native q.opening.val), ("beneficiary", .native q.beneficiary.val),
    ("tag", .native q.tag.val)]
  let some bound := ImpactExpressionEvaluation.evaluateBindings
    (ImpactExpressionEvaluation.evaluate 2 fixtureContext) env bindings
    | throw "emitted claim bindings failed"
  fieldOperands bound (← body.getObjValAs? (Array Json) "values")

private def checkHashOperands (circuit : Program) (assignment : Assignment)
    (expected : List Scalar) : Except String Unit := do
  let hashes : List (List Operand × String) := circuit.instructions.filterMap fun
    | .hash operands destination => some (operands, destination)
    | _ => none
  let [(operands, destination)] := hashes | throw "expected one decoded circuit hash"
  let values := operands.map (·.read assignment)
  unless values == expected && assignment destination == fixtureHash values do
    throw "decoded circuit hash operands or destination disagree"

private def registryAssignment (q : Request) : Assignment
  | "%input_credential" => q.credential
  | "%input_beneficiary" | "%input_registeredBeneficiary" => q.beneficiary
  | "%input_tag" | "%input_registeredTag" | "%v0" => q.tag
  | "%input_spent" => zero
  | _ => one

private def checkedRegistryGroups (plan : ArtifactBytes.Bytes)
    (call : NativeRelationJson.ScalarCall) (q : Request) : Except String (List (List Scalar)) := do
  let assignment := registryAssignment q
  unless call.arguments == ["%input_beneficiary", "%input_tag"] do
    throw "decoded registry call argument order changed"
  checkHashOperands call.body assignment [scalar 17, q.credential, q.beneficiary]
  let raw ← ArtifactBytes.parse plan
  let context := EligibilityRegistryImpact.context
  let env := EligibilityRegistryImpact.environment q.beneficiary q.tag Bool.false
  let some ops := ImpactPlanAgreement.evaluatePlan 2 context env raw
    | throw "emitted registry plan evaluation failed"
  let groups := call.body.groups assignment
  unless groups == NativeState.groups ops &&
      (call.body.skips assignment).all Option.isNone &&
      NativeState.run ops (EligibilityRegistryImpact.initial q.beneficiary q.tag Bool.false) ==
        some (EligibilityRegistryImpact.successor q.beneficiary q.tag Bool.false) do
    throw "decoded registry groups or spent state changed"
  return groups

private def checkedVaultGroups (plan : ArtifactBytes.Bytes)
    (circuit : Program) (s : State) (q : Request) : Except String (Scalar × List (List Scalar)) := do
  let values ← claimOperands plan q
  unless values == [q.opening, q.beneficiary, q.tag] do
    throw "emitted vault claim operand order changed"
  let commitment := fixtureHash values
  let hi := EscrowVaultAddress.high s.address
  let lo := EscrowVaultAddress.low s.address
  let assignment := EscrowVaultRelation.assignment fixtureHash q.opening q.beneficiary q.tag
    hi lo s.locked zero
  checkHashOperands circuit assignment values
  let some ops := EscrowVaultOperation.evaluate plan s.locked zero q.beneficiary
    | throw "emitted vault payout evaluation failed"
  let groups := circuit.groups assignment
  unless groups == EscrowVaultExecution.prefixGroups hi lo EscrowVaultSelector.low commitment ++
        NativeState.groups ops &&
      (circuit.skips assignment).all Option.isNone &&
      NativeState.run ops (EscrowVaultPayout.initial s.frame s.locked zero zero) ==
        some (EscrowVaultPayout.successor s.frame s.locked zero q.beneficiary) do
    throw "decoded vault groups, linked claim or payout state changed"
  return (commitment, groups)

private def previewCall (address : UInt8) (entryName : String) (groups : List (List Scalar)) : Call :=
  ⟨⟨0, 0⟩, ⟨ByteArray.mk (Array.replicate 32 address), entryName.toUTF8,
    some ⟨0, 0, 0, ByteArray.empty⟩, none, ByteArray.mk (Array.replicate 32 0)⟩,
    ⟨some ⟨groups, 0⟩, none⟩⟩

/-- Feed the groups from the two decoded ZKIR programs into the linked
statement model. The Impact suffixes are independently evaluated against
the same modeled state. The oracle and preview metadata are synthetic. -/
private def replayOpening (artifacts : Artifacts) (registry : NativeRelationJson.ScalarCall)
    (vault : Program) (s : State) (opening : Nat) : Except String Fields := do
  let q : Request := ⟨scalar opening, scalar 7, scalar 33, scalar 9⟩
  let registryGroups ← checkedRegistryGroups artifacts.registryPlan registry q
  let (claimCommitment, vaultGroups) ← checkedVaultGroups artifacts.vaultPlan vault s q
  let vaultAddress : EscrowVaultAddress.Address := ⟨List.replicate 32 1, by simp, by simp⟩
  let some fields := linked fixtureContext q s vaultAddress one
    (previewCall 1 "release" vaultGroups) (previewCall 0 "authorize" registryGroups)
    | throw "linked preview failed for decoded operands"
  let some headers := extract fields | throw "missing linked statement fields"
  unless headers.registryDigest == claimCommitment && fields.1.length == 87 && fields.2.length == 40 do
    throw "decoded claim commitment did not reach the registry header"
  return fields

private def replayDecoded (artifacts : Artifacts) : Except String Unit := do
  let registry ← EligibilityRegistryIdentity.decode artifacts.registryCall
  let vault ← EligibilityRegistryIdentity.decode artifacts.vaultCall
  unless vault.arguments.isEmpty do throw "decoded vault gained call arguments"
  let address : EscrowVaultAddress.Address := ⟨List.replicate 32 0, by simp, by simp⟩
  let s : State := ⟨address, scalar 7, scalar 33, Bool.false, scalar 42, .cell (field zero)⟩
  let left ← replayOpening artifacts registry vault.body s 11
  let right ← replayOpening artifacts registry vault.body s 12
  let some leftHeaders := extract left | throw "missing first header"
  let some rightHeaders := extract right | throw "missing second header"
  unless leftHeaders.registryDigest == scalar 51 && rightHeaders.registryDigest == scalar 52 &&
      {leftHeaders with registryDigest := rightHeaders.registryDigest} == rightHeaders &&
      left.2.drop 2 == right.2.drop 2 && left.1 != right.1 do
    throw "changed opening did not isolate the linked registry digest and vault claim"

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
      have _ := EligibilityEscrowLinkedFunctional.functional artifacts
      have _ := EligibilityEscrowLinkedFunctional.funded_witness artifacts
      have _ := EligibilityEscrowLinkedFunctional.changed_child_control artifacts
      have _ := EligibilityEscrowLinkedAdequacy.guard_mutations_fail_distinct_obligations artifacts
      IO.ofExcept (replayDecoded artifacts)
      IO.println "Decoded escrow operands: openings 11 and 12 change the linked digest from 51 to 52 with the same payout"
    else
      throw (IO.userError "vault artifact check failed")
  else
    throw (IO.userError "registry artifact check failed")
