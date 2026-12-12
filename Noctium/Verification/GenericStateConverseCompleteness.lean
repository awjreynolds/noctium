import Noctium.Verification.GenericStateAcceptedSoundness
import Noctium.Verification.GenericStateConverseNativeTrace
import Noctium.Verification.ScalarCellSoundnessRequirements
import Noctium.Verification.ScalarLedgerWitnessBody
import Noctium.Verification.ScalarLedgerWitnessProjection

namespace Noctium.Verification.GenericStateConverseCompleteness

open Lean Backend NativeRelation NativeRelationJson NativeState ScalarNormalization
open ScalarWitnessConstruction ScalarAllocationOutputFrame
open ScalarGuardedPlanAdmission (ScalarEffect)
open ScalarLedgerWitnessPreflight (defaultEntrypointRows)
open ScalarCellWitnessReadSeed (seedReadValues)

private theorem accepted_member {α β : Type} (evaluate : α → Except String β)
    (items : List α) (results : List β) (accepted : items.mapM evaluate = .ok results) :
    ∀ item ∈ items, ∃ value, evaluate item = .ok value := by
  induction items generalizing results with
  | nil => simp
  | cons first rest ih =>
    rw [List.mapM_cons] at accepted
    change (evaluate first >>= fun value => rest.mapM evaluate >>= fun tail =>
      pure (value :: tail)) = .ok results at accepted
    cases firstResult : evaluate first with
    | error message => simp [firstResult, Bind.bind, Except.bind] at accepted
    | ok value =>
      cases remaining : rest.mapM evaluate with
      | error message => simp [firstResult, remaining, Bind.bind, Except.bind] at accepted
      | ok tail =>
        intro item present
        rcases List.mem_cons.mp present with rfl | inside
        · exact ⟨value, firstResult⟩
        · exact ih tail remaining item inside

private theorem plain_scalar_read_no_defaults (descriptor : Impact.Read)
    (plain : PlainScalarLedgerRead descriptor) (scalarType : ScalarType descriptor.ty) :
    descriptor.inactiveDefaultConstraints = [] := by
  rcases descriptor with ⟨name, ty, components, schema, guard, rootCellRead⟩
  rcases plain with ⟨componentsEmpty, unguarded⟩
  change components = [] at componentsEmpty
  change guard = none at unguarded
  subst components
  subst guard
  cases scalarType <;> rfl

/-- Successful source execution constructs a witness for the entire emitted
always-active scalar ledger body. The source read tape fixes the seed. Both
the ordered relation groups and modeled VM run use the same compiled plan,
and the final vector is the encoding of the exact source successor. -/
theorem accepted_entrypoint_run_complete (state : List StateDecl)
    (sourceEntry : Entrypoint) (json : Json) (call : ScalarCall)
    (ctx : EvalContext) (hash : Hash) (implementation : HashAgreement ctx hash)
    (values result : EvalEnv) (inputs : NativeRelation.Assignment)
    (initial next : LedgerState) (slots : List Slot)
    (admittedInputs : CanonicalInputs sourceEntry.circuit values inputs)
    (admittedState : GenericStateEncoding.AdmittedState state initial slots)
    (circuitScope : ScalarCircuitAdmission sourceEntry.circuit)
    (effects : ∀ effect ∈ sourceEntry.effects, ScalarEffect state effect)
    (alwaysActive : sourceEntry.effectGuards.all Option.isNone = _root_.Bool.true)
    (noReturns : sourceEntry.returns = [])
    (plan : Impact.Plan) (planAccepted : Impact.lower state (Passes.pruneEntrypoint sourceEntry) = .ok plan)
    (lowered : Zkir.lowerEntrypoint state sourceEntry = .ok json)
    (decoded : decodeScalarCall json = .ok call)
    (profile : ScalarValidationOpcodeProfile.checkedScalarOpcodeProfile
      (defaultEntrypointRows sourceEntry plan).toList.zipIdx call.body.instructions = _root_.Bool.true)
    (source : sourceEntry.run ctx values initial = .ok (result, next)) :
    ∃ expected outputs finalEnv records assignment operations finalSlots finalReads streams,
      Native.expectedEntrypoint state (Passes.pruneEntrypoint sourceEntry) = .ok expected ∧
      Native.validate expected json = .ok () ∧
      ScalarSourceReadTape.sourceReadInputs ctx sourceEntry.effectGuards sourceEntry.effects.zipIdx
        (Impact.publicInputReadCount sourceEntry.circuit.inputs)
        (outputs ++ values,
          {initial with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []}) = .ok (records, (finalEnv, next)) ∧
      InputFrame (seedReadValues inputs records) assignment ∧
      CanonicalInputs sourceEntry.circuit values assignment ∧
      call.arguments.map assignment = expected.rawInputs.map (fun input =>
        seedReadValues inputs records input.identifier) ∧
      CircuitSatisfies hash call.body streams assignment (NativeState.groups operations) ∧
      NativeState.run operations (GenericStateEncoding.initial slots) =
        some ⟨[.vector finalSlots], finalReads⟩ ∧
      GenericStateCheckedSchedule.CheckedPlan ctx (Passes.pruneEntrypoint sourceEntry)
        plan values assignment slots ⟨[.vector finalSlots], finalReads⟩ ∧
      GenericStateEncoding.encodeState state next = some finalSlots := by
  let ep := Passes.pruneEntrypoint sourceEntry
  let reads := plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)
  obtain ⟨outputs, finalEnv, _, records, readValues, finalSlots, finalReads,
    circuit, _, _, tape, metadata, canonical, preserved, readDecoded, checked, encoded,
    guardTruth⟩ := GenericStateConverseNativeTrace.source_call_native_trace state sourceEntry plan
      ctx values result inputs initial next slots admittedInputs admittedState planAccepted
      effects implementation.modulus source
  let seed := seedReadValues inputs records
  have admittedSeed : CanonicalInputs ep.circuit values seed := by
    refine ⟨admittedInputs.unique, admittedInputs.declared, admittedInputs.complete, ?_⟩
    intro input inside value found typed
    exact (preserved input inside).trans (admittedInputs.binding input inside value found typed)
  have prunedCircuit : ep.circuit.run ctx values = .ok outputs := by
    simpa only [ep, Passes.pruneEntrypoint, Passes.pruneCircuit_run] using circuit
  have scope := ScalarGuardedActivityAdmission.lower_guarded_scalar_read_scope state ep plan
    planAccepted effects
  have compatible := ScalarCellPublicFields.canonical_inputs_scalar_compatible
    ep.circuit values seed admittedSeed
  have admittedReads := (ScalarGuardedReadAdmission.lower_read_admission
    state ep plan planAccepted effects).1
  obtain ⟨planNames, fresh⟩ := GenericStateNativeReadNames.lower_native_read_names
    state ep plan planAccepted compatible effects
  have distinctNames : (reads.map (·.name)).Nodup := by
    change ((plan.reads.drop _).map (·.name)).Nodup
    rw [List.map_drop]
    exact planNames.sublist (List.drop_sublist _ _)
  obtain ⟨_, seeded⟩ := ScalarCellWitnessReadSeed.seed_source_cell_read_assignment inputs ep plan
    records metadata canonical distinctNames (fun descriptor inside input => fresh descriptor inside
      (List.mem_append_left _ input))
  have plainReads : ∀ descriptor ∈ reads, PlainScalarLedgerRead descriptor := by
    intro descriptor inside
    refine ⟨(admittedReads descriptor inside).1, ?_⟩
    cases selected : descriptor.guard with
    | none => rfl
    | some condition =>
      have present := GuardedReadDescriptorTrace.lower_post_public_read_guard_mem
        state ep plan planAccepted scope descriptor inside condition selected
      have impossible := List.all_eq_true.mp alwaysActive (some condition) present
      simp at impossible
  have scalarInputs : ∀ input ∈ ep.circuit.inputs, Nonempty (ScalarType input.ty) := by
    intro input inside
    obtain ⟨_, _, typed⟩ := admittedSeed.complete input inside
    exact ⟨scalarTypeOfCanonicalInput typed⟩
  have bindingType : ∀ descriptor ∈ reads, ∀ name ty, (name, ty) ∈ descriptor.bindings →
      Nonempty (ScalarType ty) := by
    intro descriptor inside name ty binding
    obtain ⟨_, support, _, _⟩ := seeded descriptor inside
    rw [PlainScalarLedgerRead.bindings descriptor (plainReads descriptor inside) support] at binding
    cases List.mem_singleton.mp binding
    exact ⟨support⟩
  have schema (expected : Native.Expected)
      (accepted : Native.expectedEntrypoint state ep = .ok expected) :
      ∀ requirement ∈ expected.rawInputs ++ expected.inputs, requirement.ty.isForeign = _root_.Bool.false :=
    ScalarLedgerScalarSchema.accepted_nonforeign_input_schema state ep plan expected
      planAccepted accepted scalarInputs bindingType
  obtain ⟨expected, expectedAccepted, producerAccepted, rowsParsed, rowsDecoded, header,
    descriptors, identifiers, capacity, _⟩ :=
    ScalarLedgerWitnessPreflight.lowerEntrypoint_witness_preflight state sourceEntry plan lowered
      decoded planAccepted profile schema
  obtain ⟨inputIds, readIds⟩ := ScalarLedgerSourceIdentifiers.accepted_source_identifiers
    state ep plan expected planAccepted expectedAccepted identifiers
  have validInputs : ∀ input ∈ ep.circuit.inputs, validIdentifier ("%input_" ++ input.name) = _root_.Bool.true := by
    intro input inside
    obtain ⟨supported⟩ := scalarInputs input inside
    exact inputIds input inside supported
  have validReads : ∀ descriptor ∈ reads, validIdentifier ("%input_" ++ descriptor.name) = _root_.Bool.true := by
    intro descriptor inside
    obtain ⟨_, support, _, _⟩ := seeded descriptor inside
    exact readIds descriptor inside (plainReads descriptor inside).1 (plainReads descriptor inside).2 support
  obtain ⟨expectedPlan, outputFrame, _, _, _, _, _, _, _, _, _, samePlan, normalized, _⟩ :=
    GenericStateCircuitParts.expectedEntrypoint_parts state ep expected expectedAccepted
  have planEqual := Except.ok.inj (samePlan.symm.trans planAccepted)
  subst expectedPlan
  have aliases := ScalarEntrypointSeedFrame.normalized_read_lookup ep plan outputFrame values seed
    admittedSeed normalized
    (fun descriptor inside => PlainScalarLedgerRead.bindings descriptor (plainReads descriptor inside)
      (Option.isSome_iff_exists.mp (admittedReads descriptor inside).2.1).choose)
    (fun descriptor inside => by
      simpa only [GenericStateEffectValidation.initialEffectTypeEnv, List.map_append,
        List.map_map, Function.comp_def] using fresh descriptor inside)
  obtain ⟨readValues', reading, readFacts⟩ := decode_seeded_scalar_reads reads seed seeded
  have sameReading : readValues' = readValues := Except.ok.inj (reading.symm.trans readDecoded)
  subst readValues'
  have readAliases : ∀ pair ∈ readValues,
      outputFrame.1.lookup pair.1 = some (.input ("%input_" ++ pair.1)) ∧
      pair.1 ∉ ep.circuit.outputs.map Output.name ∧ validIdentifier ("%input_" ++ pair.1) = _root_.Bool.true ∧
      ∃ (ty : Ty) (value : ty.Denote), pair.2 = Value.pack ty value ∧
        Canonical ty value ∧ sourceScalar? ty value = some (seed ("%input_" ++ pair.1)) := by
    intro pair inside
    obtain ⟨descriptor, present, value, rfl, typed, field⟩ := readFacts pair inside
    exact ⟨aliases descriptor present,
      fun returnValue => fresh descriptor present (List.mem_append_right _ returnValue),
      validReads descriptor present, descriptor.ty, value, rfl, typed, field⟩
  let complete := (outputs ++ values) ++ readValues
  have noActivity := GuardedPlanActivity.lower_operationGuards_all_none
    state ep plan planAccepted scope alwaysActive
  have storedActivity : plan.activityGuards.all Option.isNone = _root_.Bool.true := by
    unfold GuardedPlanActivity.operationGuards at noActivity
    split at noActivity
    · rename_i empty
      simp [List.isEmpty_iff.mp empty]
    · rw [noActivity]
      simp
  obtain ⟨operations, computed, vm⟩ :=
    GuardedScalarCandidateState.run_of_checked_candidates ctx ep plan values seed slots outputs
      readValues ⟨[.vector finalSlots], finalReads⟩ prunedCircuit readDecoded checked
  rw [GuardedPlanExecution.evalPlan_eq_scalar_of_unguarded ctx complete plan noActivity] at computed
  obtain ⟨evaluatedFields, _⟩ :=
    GenericStateAdmissionBridge.lower_evaluated_plan_groups state ep plan ctx complete operations
      planAccepted implementation.modulus computed
  have fieldEval : ∀ operation ∈ plan.operations, ∀ group ∈ operation.fieldGroups,
      ∀ field ∈ group, ∃ value, field.eval ctx complete = .ok value := by
    intro operation inside group groupMember field fieldMember
    obtain ⟨evaluated, same⟩ := accepted_member _ _ _ evaluatedFields operation inside
    have present : field ∈ operation.fields := by
      rw [← Op.fieldGroups_flatten_eq_fields]
      exact List.mem_flatten.mpr ⟨group, groupMember, fieldMember⟩
    unfold GenericStateOps.evalFields at same
    obtain ⟨value, result⟩ := accepted_member _ _ _ same field present
    change (scalar <$> field.eval ctx complete) = .ok value at result
    cases evaluatedField : field.eval ctx complete with
    | error message =>
      rw [evaluatedField] at result
      change (Except.error message : Except String Scalar) = .ok value at result
      cases result
    | ok evaluated => exact ⟨evaluated, rfl⟩
  have guardScope : ∀ condition, some condition ∈ ep.effectGuards →
      ScalarExpression condition := by
    intro condition inside
    have impossible := List.all_eq_true.mp alwaysActive (some condition) inside
    simp at impossible
  have opAdmission := ScalarGuardedPlanAdmission.lower_admitted_ops state ep plan planAccepted
    compatible effects guardScope
  have planAdmission : ScalarEntrypointPlanAdmission ep plan := by
    refine ⟨?_, ?_, GuardedPlanAssertions.lower_plan_guards_scalar state ep plan planAccepted
      effects guardScope, ?_, ?_, ?_⟩
    · intro descriptor inside scalarRead scalarMember guard selected
      have plain := plainReads descriptor inside
      have singleton : descriptor.scalarReads = [descriptor] := by simp [Impact.Read.scalarReads, plain.1]
      rw [singleton] at scalarMember
      have same := List.mem_singleton.mp scalarMember
      subst scalarRead
      rw [plain.2] at selected
      cases selected
    · intro descriptor inside condition selected
      obtain ⟨_, supported, _, _⟩ := seeded descriptor inside
      rw [plain_scalar_read_no_defaults descriptor (plainReads descriptor inside) supported] at selected
      cases selected
    · intro item present group groupMember field inside
      have opcode := opAdmission item.1 (List.fst_mem_of_mem_zipIdx present)
      apply opcode.2 field
      rw [← Op.fieldGroups_flatten_eq_fields]
      exact List.mem_flatten.mpr ⟨group, groupMember, inside⟩
    · intro index guard selected
      have someGuard := List.all_eq_true.mp storedActivity (some guard) (List.mem_of_getElem? selected)
      simp at someGuard
    · exact fun returnValue present => False.elim (List.not_mem_nil (noReturns ▸ present))
  have epReturns : ep.returns = [] := noReturns
  obtain ⟨assignment, frame, meaning⟩ := completes_scalar_ledger_body ctx hash implementation state ep
    plan values outputs readValues seed outputFrame planAccepted admittedSeed
    (circuitScope.pruneCircuit sourceEntry.circuit) planAdmission prunedCircuit normalized validInputs
    readAliases plainReads seeded validReads (guardTruth alwaysActive) storedActivity fieldEval
    (by rw [epReturns]; simp) ⟨[], by rw [epReturns]; rfl⟩ capacity
  have preservesRequirements := ScalarLedgerSourceIdentifiers.accepted_scalar_requirements_input_frame
    state ep plan expected planAccepted expectedAccepted scalarInputs seed assignment frame
  obtain ⟨satisfies, arguments⟩ := ScalarLedgerWitnessProjection.call_satisfies_seeded_inputs
    sourceEntry plan hash seed assignment expected call rowsDecoded header descriptors preservesRequirements meaning
  have decodedWitness :=
    (GenericStateInputValues.decodeReads_agree_on reads seed assignment
      (fun descriptor _ => frame descriptor.name)).trans readDecoded
  have witnessInputs : CanonicalInputs sourceEntry.circuit values assignment := by
    refine ⟨admittedInputs.unique, admittedInputs.declared, admittedInputs.complete, ?_⟩
    intro input inside value found typed
    exact (frame input.name).trans (admittedSeed.binding input inside value found typed)
  have checkedWitness : GenericStateCheckedSchedule.CheckedPlan ctx ep plan values assignment
      slots ⟨[.vector finalSlots], finalReads⟩ := by
    have guarded : GuardedPlanExecution.evalPlan ctx complete plan = .ok operations :=
      (GuardedPlanExecution.evalPlan_eq_scalar_of_unguarded ctx complete plan noActivity).trans computed
    have decodedReadValues : GenericStateInputValues.decodeReads
        (plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)) assignment = .ok readValues :=
      decodedWitness
    simpa [GenericStateCheckedSchedule.CheckedPlan, GuardedScalarCandidateState.runCheckedCandidates,
      prunedCircuit, decodedReadValues, guarded, complete, Except.toOption, -List.append_assoc] using vm
  have evalOutputs := (circuit_run_steps ctx sourceEntry.circuit values outputs circuit).2
  have evaluated : (do
      let result ← sourceEntry.circuit.outputs.mapM (evalOutput ctx values)
      let candidates ← GenericStateInputValues.decodeReads reads assignment
      GenericStateOps.evalPlan ctx ((result ++ values) ++ candidates) plan) = .ok operations := by
    simpa only [evalOutputs, decodedWitness, Bind.bind, Except.bind] using computed
  have schemaAndGuards (shape : Native.Expected)
      (accepted : Native.expectedEntrypoint state ep = .ok shape) :
      (∀ required ∈ shape.rawInputs ++ shape.inputs, required.ty.isForeign = _root_.Bool.false) ∧
      (∀ required ∈ shape.inputs, required.activityGuard = none) := by
    refine ⟨schema shape accepted, ?_⟩
    rw [GenericStateCircuitParts.expectedEntrypoint_inputs_of_unguarded_reads
      state ep shape plan accepted planAccepted (fun descriptor inside => (plainReads descriptor inside).2)]
    apply ScalarCellSoundnessRequirements.scalarSourceRequirements_unguarded ep plan scalarInputs
    intro descriptor inside
    obtain ⟨_, support, _, _⟩ := seeded descriptor inside
    exact ⟨plainReads descriptor inside, ⟨support⟩⟩
  obtain ⟨_, _, _, _, _, _, _, _, exactGroups, _⟩ :=
    GenericStateAcceptedSoundness.accepted_entrypoint_run_sound state sourceEntry json call ctx hash
      implementation values assignment _ _ witnessInputs circuitScope effects alwaysActive
      (by rw [noReturns]; simp) lowered decoded _ rowsParsed profile satisfies initial slots admittedState
      plan planAccepted schemaAndGuards operations _ evaluated vm
  rw [exactGroups] at satisfies
  exact ⟨expected, outputs, finalEnv, records, assignment, operations, finalSlots, finalReads, _,
    expectedAccepted, producerAccepted, tape, frame, witnessInputs, arguments, satisfies, vm,
    checkedWitness, encoded⟩

end Noctium.Verification.GenericStateConverseCompleteness
