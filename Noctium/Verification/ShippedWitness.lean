import Noctium.Verification.GenericStateConverseCompleteness
import Noctium.Verification.GuardedReadDefaultSemantics
import Noctium.Verification.ShippedReturns

/-! Witness construction for the relation built with rewrites off, for
always-active entrypoints with or without returns. -/

namespace Noctium.Verification.ShippedWitness

open Lean Backend NativeRelation NativeRelationJson NativeState ScalarNormalization
open ScalarWitnessConstruction ScalarAllocationOutputFrame
open GenericStateCheckedReadTrace
open ScalarGuardedPlanAdmission (ScalarEffect)
open ScalarLedgerWitnessPreflight (defaultEntrypointRows)
open ScalarCellWitnessReadSeed (seedReadValues)

/-- Source evaluation of a circuit does not read paged bindings. -/
theorem circuit_run_bindings (ctx : EvalContext) (circuit : Circuit) (values : EvalEnv)
    (bindings : List PagedOpaqueBinding) (bindingsV2 : List PagedOpaqueV2Binding) :
    circuit.run {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} values =
      circuit.run ctx values := by
  have constraints : ∀ conditions,
      runConstraints {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2}
        values conditions = runConstraints ctx values conditions := by
    intro conditions
    induction conditions with
    | nil => rfl
    | cons condition rest ih => simp [runConstraints, Expr.eval_pagedBindingMaps, ih]
  unfold Circuit.run
  simp only [constraints, Expr.eval_pagedBindingMaps]
  rfl

theorem evalOutputs_bindings (ctx : EvalContext) (outputs : List Output)
    (values : EvalEnv) (bindings : List PagedOpaqueBinding)
    (bindingsV2 : List PagedOpaqueV2Binding) :
    outputs.mapM (evalOutput
      {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} values) =
      outputs.mapM (evalOutput ctx values) := by
  congr 1
  funext outputItem
  simp [evalOutput, Expr.eval_pagedBindingMaps]

private theorem mapM_member {α β : Type} {evaluate : α → Except String β}
    {items : List α} {results : List β} (accepted : items.mapM evaluate = .ok results) :
    ∀ item ∈ items, ∃ value, evaluate item = .ok value := by
  induction items generalizing results with
  | nil => simp
  | cons first rest ih =>
    rw [List.mapM_cons] at accepted
    cases head : evaluate first with
    | error message => simp [head, Bind.bind, Except.bind] at accepted
    | ok value =>
      cases tail : rest.mapM evaluate with
      | error message => simp [head, tail, Bind.bind, Except.bind] at accepted
      | ok later =>
        intro item inside
        rcases List.mem_cons.mp inside with rfl | inside
        · exact ⟨value, head⟩
        · exact ih tail item inside

/-- Every operand of an evaluated plan evaluates. -/
theorem fields_evaluate {ctx : EvalContext} {environment : EvalEnv}
    {operations : List Impact.Op} {fields : List (List Scalar)}
    (evaluated : operations.mapM (fun operation =>
      GenericStateOps.evalFields ctx environment operation.fields) = .ok fields) :
    ∀ operation ∈ operations, ∀ group ∈ operation.fieldGroups, ∀ field ∈ group,
      ∃ value, field.eval ctx environment = .ok value := by
  intro operation inside group groupMember field fieldMember
  obtain ⟨values, same⟩ := mapM_member evaluated operation inside
  have present : field ∈ operation.fields := by
    rw [← Op.fieldGroups_flatten_eq_fields]
    exact List.mem_flatten.mpr ⟨group, groupMember, fieldMember⟩
  obtain ⟨value, result⟩ := mapM_member same field present
  change (scalar <$> field.eval ctx environment) = .ok value at result
  cases found : field.eval ctx environment with
  | error message => rw [found] at result; cases result
  | ok evaluated => exact ⟨evaluated, rfl⟩

/-- The compiled plan of an admitted entrypoint stays in the scalar fragment,
including the guards it puts on reads and operations. -/
theorem plan_admission (state : List StateDecl) (ep : Entrypoint) (plan : Impact.Plan)
    (planAccepted : Impact.lower state ep = .ok plan)
    (effects : ∀ effect ∈ ep.effects, ScalarEffect state effect)
    (compatible : ∀ input ∈ ep.circuit.inputs, Impact.publicInputScalarCompatible input)
    (guardScope : ∀ condition, some condition ∈ ep.effectGuards → ScalarExpression condition)
    (noPagedWrites : MapWriteItemsDisjoint ep.pagedBindings ep.effects.zipIdx)
    (returnScope : ∀ item ∈ ep.returns, ∃ _ : ScalarType item.ty, ScalarExpression item.value) :
    ScalarEntrypointPlanAdmission ep plan := by
  have scope := ScalarGuardedActivityAdmission.lower_guarded_scalar_read_scope state ep plan
    planAccepted effects
  have admittedReads := (ScalarGuardedReadAdmission.lower_read_admission
    state ep plan planAccepted effects).1
  have readGuard := GuardedReadDescriptorTrace.lower_post_public_read_guard_mem
    state ep plan planAccepted scope (by
      intro inputPlan accepted
      rw [Impact.publicInputPlan_pagedBindings ep.circuit.inputs _ inputPlan accepted]
      simpa [MapWriteItemsDisjoint, List.zipIdx_map_fst] using noPagedWrites)
  refine ⟨?_, ?_, GuardedPlanAssertions.lower_plan_guards_scalar state ep plan planAccepted
    effects guardScope noPagedWrites, ?_, ?_, returnScope⟩
  · intro descriptor inside scalarRead listed guard selected
    rw [show descriptor.scalarReads = [descriptor] by
      simp [Impact.Read.scalarReads, (admittedReads descriptor inside).1]] at listed
    cases List.mem_singleton.mp listed
    exact guardScope guard (readGuard descriptor inside guard selected)
  · intro descriptor inside condition listed
    obtain ⟨plain, supported, _⟩ := admittedReads descriptor inside
    obtain ⟨scalarType, _⟩ := Option.isSome_iff_exists.mp supported
    cases selected : descriptor.guard with
    | none =>
      obtain ⟨name, ty, components, schema, guard, rootCellRead⟩ := descriptor
      cases plain
      cases selected
      cases scalarType <;> cases listed
    | some guard =>
      rw [GuardedReadDefaultSemantics.inactiveDefaultConstraints_plain_scalar descriptor guard
        scalarType plain selected] at listed
      cases List.mem_singleton.mp listed
      exact GuardedReadDefaultSemantics.inactiveReadDefaultConstraint_scalarExpression _ guard
        scalarType (guardScope guard (readGuard descriptor inside guard selected))
  · intro item present group groupMember field inside
    apply (ScalarGuardedPlanAdmission.lower_admitted_ops state ep plan planAccepted compatible
      effects guardScope item.1 (List.fst_mem_of_mem_zipIdx present)).2 field
    rw [← Op.fieldGroups_flatten_eq_fields]
    exact List.mem_flatten.mpr ⟨group, groupMember, inside⟩
  · intro index guard selected
    exact guardScope guard (ScalarGuardedActivityAdmission.lower_activity_guard_mem state ep plan
      planAccepted effects guard (List.mem_of_getElem? selected))

/-- With every group active, the payloads that the relation publishes are the
interpreted source groups. -/
theorem active_payloads (hash : Hash) (assignment : NativeRelation.Assignment)
    (expected : Native.Expected)
    (active : expected.groupGuards = List.replicate expected.groups.length (.constant 1)) :
    ∀ (count ordinal : Nat) (published native : List (List Scalar)),
      ordinal + count = expected.groups.length →
      (expected.groups.drop ordinal).map (List.map (interpret hash assignment)) =
        native.map (List.map some) →
      RangeDedupAcceptedArray.expectedImpactPayloadsFrom hash assignment expected ordinal count =
        some published →
      published = native := by
  intro count
  induction count with
  | zero =>
    intro ordinal published native range meaning observed
    have done : ordinal = expected.groups.length := by omega
    simp only [RangeDedupAcceptedArray.expectedImpactPayloadsFrom, Option.some.injEq] at observed
    simp only [done, List.drop_length, List.map_nil] at meaning
    rw [← observed, List.map_eq_nil_iff.mp meaning.symm]
  | succ count ih =>
    intro ordinal published native range meaning observed
    have inside : ordinal < expected.groups.length := by omega
    rw [List.drop_eq_getElem_cons inside] at meaning
    cases native with
    | nil => exact absurd (by simpa using meaning) (Nat.not_le.mpr inside)
    | cons first later =>
      simp only [List.map_cons, List.cons.injEq] at meaning
      have selected : ScalarValidationOutputMeaning.sourceImpactGuard expected
          {groupCount := ordinal} = some (.constant 1) := by
        simp [ScalarValidationOutputMeaning.sourceImpactGuard, active, inside]
      have payload : expected.groups[ordinal].mapM (interpret hash assignment) = some first := by
        have mapped := congrArg (List.mapM id) meaning.1
        simp only [List.mapM_map, Function.comp_def, id_eq] at mapped
        exact mapped.trans (by simpa using List.mapM_pure (m := Option) (l := first) (f := id))
      simp only [RangeDedupAcceptedArray.expectedImpactPayloadsFrom,
        RangeDedupAcceptedArray.expectedImpactObservationAt, selected,
        List.getElem?_eq_getElem inside, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff] at observed
      obtain ⟨observation, seen, rest, tail, shape⟩ := observed
      simp [GuardedImpactObservation.sourceObservation, payload, interpret,
        GuardedImpactObservation.observeImpact] at seen
      cases Option.some.inj shape
      rw [ih (ordinal + 1) rest later (by omega) meaning.2 tail, ← seen]

/-- The candidate environment starts from the source one, and every read name
is new to it. -/
theorem base_types (ep : Entrypoint) (plan : Impact.Plan) {state : List StateDecl}
    (ctx : EvalContext) (values outputs readValues : EvalEnv) (inputs : NativeRelation.Assignment)
    (records : List (Impact.Read × Scalar))
    (admittedInputs : CanonicalInputs ep.circuit values inputs)
    (planAccepted : Impact.lower state ep = .ok plan)
    (circuit : ep.circuit.run ctx values = .ok outputs)
    (metadata : (plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)).map readMetadata =
      (records.map Prod.fst).map readMetadata)
    (canonical : ∀ record ∈ records, ScalarCellSourceReads.CanonicalReadRecord record)
    (distinct : ((plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)).map
      (·.name)).Nodup)
    (fresh : ∀ descriptor ∈ plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs),
      descriptor.name ∉ ep.circuit.inputs.map (·.name) ++ ep.circuit.outputs.map (·.name))
    (decoded : GenericStateInputValues.decodeReads
      (plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs))
      (seedReadValues inputs records) = .ok readValues) :
    GenericStatePrefixEnvironment.AgreesOnTypes
      (GenericStateEffectValidation.initialEffectTypeEnv ep) (outputs ++ values)
        ((outputs ++ values) ++ readValues) ∧
    ∀ descriptor ∈ plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs),
      (outputs ++ values).lookup descriptor.name = none := by
  have valid := GenericStateEffectValidation.lower_circuit_validated_source state ep plan
    planAccepted
  rw [GenericStateCaps.circuit_validate_source_crypto] at valid
  refine ⟨(ScalarCellEffectEvaluation.call_candidate_scope ctx ep values outputs readValues inputs
    _ records admittedInputs valid circuit metadata canonical distinct
    (by simpa only [GenericStateEffectValidation.initialEffectTypeEnv, List.map_append,
      List.map_map, Function.comp_def] using fresh) decoded).1, ?_⟩
  intro descriptor inside
  have names := evalOutputs_names ctx values ep.circuit.outputs outputs
    (circuit_run_steps ctx ep.circuit values outputs circuit).2
  apply List.lookup_eq_none_iff.mpr
  intro pair present
  have unused := fresh descriptor inside
  apply bne_iff_ne.mpr
  intro same
  apply unused
  rcases List.mem_append.mp present with carried | input
  · rw [same]
    exact List.mem_append_right _ (names ▸ List.mem_map_of_mem carried)
  · obtain ⟨item, listed, named⟩ := admittedInputs.declared pair.1 pair.2 input
    rw [same, ← named]
    exact List.mem_append_left _ (List.mem_map_of_mem listed)

/-- Every successful source run has a satisfying assignment for the relation
built with rewrites off. Returns are evaluated by that relation as well, so
they need the scalar scope that `returnScope` states. `activeGroups` says the
expected schedule publishes every group unconditionally. It depends only on
the entrypoint. -/
theorem baseline_run_complete (state : List StateDecl)
    (sourceEntry : Entrypoint) (json : Json) (call : ScalarCall)
    (ctx : EvalContext) (hash : Hash) (implementation : HashAgreement ctx hash)
    (values result : EvalEnv) (inputs : NativeRelation.Assignment)
    (initial next : LedgerState) (slots : List Slot)
    (admittedInputs : CanonicalInputs sourceEntry.circuit values inputs)
    (admittedState : GenericStateEncoding.AdmittedState state initial slots)
    (circuitScope : ScalarCircuitAdmission sourceEntry.circuit)
    (effects : ∀ effect ∈ sourceEntry.effects, ScalarEffect state effect)
    (alwaysActive : sourceEntry.effectGuards.all Option.isNone = _root_.Bool.true)
    (returnScope : ∀ item ∈ sourceEntry.returns,
      ∃ _ : ScalarType item.ty, ScalarExpression item.value)
    (plan : Impact.Plan)
    (planAccepted : Impact.lower state (Passes.pruneEntrypoint sourceEntry) = .ok plan)
    (lowered : Zkir.lowerEntrypoint state sourceEntry = .ok json)
    (decoded : decodeScalarCall json = .ok call)
    (profile : ScalarValidationOpcodeProfile.checkedScalarOpcodeProfile
      (defaultEntrypointRows sourceEntry plan).toList.zipIdx call.body.instructions =
        _root_.Bool.true)
    (activeGroups : ∀ expected,
      Native.expectedEntrypoint state (Passes.pruneEntrypoint sourceEntry) = .ok expected →
      expected.groupGuards = List.replicate expected.groups.length (.constant 1))
    (source : sourceEntry.run ctx values initial = .ok (result, next)) :
    let ep := Passes.pruneEntrypoint sourceEntry
    let effectCtx := {ctx with
      pagedBindings := ep.pagedBindings, pagedBindingsV2 := ep.pagedBindingsV2}
    ∃ expected outputs finalEnv records assignment operations finalSlots finalReads streams,
      Native.expectedEntrypoint state ep = .ok expected ∧
      Native.validate expected json = .ok () ∧
      ScalarSourceReadTape.sourceReadInputsWithPagedMarkers effectCtx
        ep.effectGuards ep.pagedBindings ep.effects.zipIdx
        (Impact.publicInputReadCount sourceEntry.circuit.inputs)
        (outputs ++ values, {initial with
          unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []}) =
          .ok (records, (finalEnv, next)) ∧
      InputFrame (seedReadValues inputs records) assignment ∧
      CanonicalInputs sourceEntry.circuit values assignment ∧
      call.arguments.map assignment = expected.rawInputs.map (fun input =>
        seedReadValues inputs records input.identifier) ∧
      CircuitSatisfies hash call.body streams assignment (NativeState.groups operations) ∧
      GenericStateCheckedSchedule.CheckedPlan effectCtx ep plan values assignment slots
        ⟨[.vector finalSlots], finalReads⟩ ∧
      (do
        let outputs ← sourceEntry.circuit.outputs.mapM (evalOutput ctx values)
        let reads ← GenericStateInputValues.decodeReads
          (plan.reads.drop (Impact.publicInputReadCount sourceEntry.circuit.inputs)) assignment
        GenericStateOps.evalPlan ctx ((outputs ++ values) ++ reads) plan) = .ok operations ∧
      NativeState.run operations (GenericStateEncoding.initial slots) =
        some ⟨[.vector finalSlots], finalReads⟩ ∧
      GenericStateEncoding.encodeState state next = some finalSlots := by
  let ep := Passes.pruneEntrypoint sourceEntry
  let reads := plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)
  have noEpBindings := GenericStateAcceptedSoundness.lower_no_paged_bindings
    state ep plan planAccepted
  have noEpMapWrites : MapWriteItemsDisjoint ep.pagedBindings ep.effects.zipIdx := by
    rw [noEpBindings]
    change MapWriteTargetsDisjoint [] (ep.effects.zipIdx.map Prod.fst)
    rw [List.zipIdx_map_fst]
    intro effect present
    cases effect <;> simp [MapWriteTargetDisjoint,
      GuardedEffectPrefix.ReadTraceNoPagedMapWrite]
  have noInputMapWrites : ∀ inputPlan,
      Impact.publicInputPlan ep.circuit.inputs {pagedBindings := ep.pagedBindings} = .ok inputPlan →
      MapWriteTargetsDisjoint inputPlan.pagedBindings ep.effects := by
    intro inputPlan inputAccepted
    have inputBindings := Impact.publicInputPlan_pagedBindings ep.circuit.inputs
      {pagedBindings := ep.pagedBindings} inputPlan inputAccepted
    rw [inputBindings]
    simpa [MapWriteItemsDisjoint, List.zipIdx_map_fst] using noEpMapWrites
  obtain ⟨outputs, finalEnv, returned, records, readValues, finalSlots, finalReads,
    circuit, returns, _, tape, metadata, canonical, preserved, readDecoded, checked, encoded,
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
  let effectCtx := {ctx with
    pagedBindings := ep.pagedBindings, pagedBindingsV2 := ep.pagedBindingsV2}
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
        state ep plan planAccepted scope noInputMapWrites descriptor inside condition selected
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
      ∀ requirement ∈ expected.rawInputs ++ expected.inputs,
        requirement.ty.isForeign = _root_.Bool.false :=
    ScalarLedgerScalarSchema.accepted_nonforeign_input_schema state ep plan expected
      planAccepted accepted scalarInputs bindingType
  obtain ⟨expected, expectedAccepted, producerAccepted, rowsParsed, rowsDecoded, header,
    descriptors, identifiers, capacity, _⟩ :=
    ScalarLedgerWitnessPreflight.lowerEntrypoint_witness_preflight state sourceEntry plan lowered
      decoded planAccepted profile schema
  obtain ⟨inputIds, readIds⟩ := ScalarLedgerSourceIdentifiers.accepted_source_identifiers
    state ep plan expected planAccepted expectedAccepted identifiers
  have validInputs : ∀ input ∈ ep.circuit.inputs,
      validIdentifier ("%input_" ++ input.name) = _root_.Bool.true := by
    intro input inside
    obtain ⟨supported⟩ := scalarInputs input inside
    exact inputIds input inside supported
  have validReads : ∀ descriptor ∈ reads,
      validIdentifier ("%input_" ++ descriptor.name) = _root_.Bool.true := by
    intro descriptor inside
    obtain ⟨_, support, _, _⟩ := seeded descriptor inside
    exact readIds descriptor inside (plainReads descriptor inside).1
      (plainReads descriptor inside).2 support
  obtain ⟨expectedPlan, outputFrame, _, _, _, _, _, _, _, _, _, samePlan, normalized, _⟩ :=
    GenericStateCircuitParts.expectedEntrypoint_parts state ep expected expectedAccepted
  have planEqual := Except.ok.inj (samePlan.symm.trans planAccepted)
  subst expectedPlan
  have aliases := ScalarEntrypointSeedFrame.normalized_read_lookup ep plan outputFrame values seed
    admittedSeed normalized
    (fun descriptor inside => PlainScalarLedgerRead.bindings descriptor
      (plainReads descriptor inside)
      (Option.isSome_iff_exists.mp (admittedReads descriptor inside).2.1).choose)
    (fun descriptor inside => by
      simpa only [GenericStateEffectValidation.initialEffectTypeEnv, List.map_append,
        List.map_map, Function.comp_def] using fresh descriptor inside)
  obtain ⟨readValues', reading, readFacts⟩ := decode_seeded_scalar_reads reads seed seeded
  have sameReading : readValues' = readValues := Except.ok.inj (reading.symm.trans readDecoded)
  subst readValues'
  have readAliases : ∀ pair ∈ readValues,
      outputFrame.1.lookup pair.1 = some (.input ("%input_" ++ pair.1)) ∧
      pair.1 ∉ ep.circuit.outputs.map Output.name ∧
      validIdentifier ("%input_" ++ pair.1) = _root_.Bool.true ∧
      ∃ (ty : Ty) (value : ty.Denote), pair.2 = Value.pack ty value ∧
        Canonical ty value ∧ sourceScalar? ty value = some (seed ("%input_" ++ pair.1)) := by
    intro pair inside
    obtain ⟨descriptor, present, value, rfl, typed, field⟩ := readFacts pair inside
    exact ⟨aliases descriptor present,
      fun returnValue => fresh descriptor present (List.mem_append_right _ returnValue),
      validReads descriptor present, descriptor.ty, value, rfl, typed, field⟩
  let complete := (outputs ++ values) ++ readValues
  have implementationE : HashAgreement effectCtx hash :=
    ⟨implementation.modulus, implementation.calls⟩
  have noActivity := GuardedPlanActivity.lower_operationGuards_all_none
    state ep plan planAccepted scope alwaysActive
  have storedActivity : plan.activityGuards.all Option.isNone = _root_.Bool.true := by
    unfold GuardedPlanActivity.operationGuards at noActivity
    split at noActivity
    · rename_i empty
      simp [List.isEmpty_iff.mp empty]
    · rw [noActivity]
      simp
  have guardScope : ∀ condition, some condition ∈ ep.effectGuards →
      ScalarExpression condition := by
    intro condition inside
    simpa using List.all_eq_true.mp alwaysActive (some condition) inside
  have opAdmission := ScalarGuardedPlanAdmission.lower_admitted_ops state ep plan planAccepted
    compatible effects guardScope
  have circuitE : ep.circuit.run effectCtx values = .ok outputs := by
    simpa only [effectCtx, circuit_run_bindings] using prunedCircuit
  obtain ⟨operations, evaluatedE, vm⟩ :=
    GuardedScalarCandidateState.run_of_checked_candidates effectCtx ep plan values seed slots
      outputs readValues ⟨[.vector finalSlots], finalReads⟩ circuitE readDecoded checked
  have planE : GenericStateOps.evalPlan effectCtx complete plan = .ok operations := by
    rw [← GuardedPlanExecution.evalPlan_eq_scalar_of_unguarded effectCtx complete plan noActivity]
    exact evaluatedE
  obtain ⟨evaluatedFields, _⟩ :=
    GenericStateAdmissionBridge.lower_evaluated_plan_groups state ep plan effectCtx complete
      operations planAccepted implementationE.modulus planE
  have planAdmission := plan_admission state ep plan planAccepted effects compatible guardScope
    noEpMapWrites returnScope
  have baseTypes := base_types ep plan ctx values outputs readValues inputs records
    ⟨admittedInputs.unique, admittedInputs.declared, admittedInputs.complete,
      admittedInputs.binding⟩ planAccepted prunedCircuit metadata canonical distinctNames fresh
    readDecoded
  obtain ⟨sourceOutputs, sourceEnv, returned, sourceCircuit, ran, returns, _⟩ :=
    ScalarLedgerWitnessSource.entrypoint_run_steps ctx sourceEntry values result initial next source
  cases Except.ok.inj (sourceCircuit.symm.trans circuit)
  rw [admittedState.unshielded_frame] at ran
  obtain ⟨returnsValid, returnsEvaluated⟩ :=
    ShippedReturns.returns_in_plan state ep plan ctx (outputs ++ values) readValues sourceEnv
      returned seed initial next slots operations _ planAccepted effects
      (fun item inside => let ⟨_, admitted⟩ := returnScope item inside; admitted)
      implementation.modulus compatible
      admittedState baseTypes.1 baseTypes.2 seeded readDecoded
      (by
        intro item _ condition selected
        rw [Entrypoint.effectGuardAt,
          GuardedEffectEvaluation.all_none_guard_at ep.effectGuards alwaysActive] at selected
        cases selected)
      (guardTruth alwaysActive) evaluatedE vm ran returns
  obtain ⟨assignment, frame, meaning⟩ := completes_scalar_ledger_body effectCtx hash
    implementationE state ep plan values outputs readValues seed outputFrame planAccepted
    admittedSeed (circuitScope.pruneCircuit sourceEntry.circuit) planAdmission circuitE normalized
    validInputs readAliases plainReads seeded validReads (guardTruth alwaysActive) storedActivity
    (fields_evaluate evaluatedFields) returnsValid ⟨returned, returnsEvaluated⟩ capacity
  have preservesRequirements :=
    ScalarLedgerSourceIdentifiers.accepted_scalar_requirements_input_frame
    state ep plan expected planAccepted expectedAccepted scalarInputs seed assignment frame
  obtain ⟨satisfies, arguments⟩ := ScalarLedgerWitnessProjection.call_satisfies_seeded_inputs
    sourceEntry plan hash seed assignment expected call rowsDecoded header descriptors
    preservesRequirements meaning
  have decodedWitness : GenericStateInputValues.decodeReads reads assignment = .ok readValues :=
    (GenericStateInputValues.decodeReads_agree_on reads seed assignment
      (fun descriptor _ => frame descriptor.name)).trans readDecoded
  have witnessInputs : CanonicalInputs sourceEntry.circuit values assignment := by
    refine ⟨admittedInputs.unique, admittedInputs.declared, admittedInputs.complete, ?_⟩
    intro input inside value found typed
    exact (frame input.name).trans (admittedSeed.binding input inside value found typed)
  have evaluatedCall : (do
      let outputs ← sourceEntry.circuit.outputs.mapM (evalOutput ctx values)
      let candidates ← GenericStateInputValues.decodeReads reads assignment
      GenericStateOps.evalPlan ctx ((outputs ++ values) ++ candidates) plan) = .ok operations := by
    rw [(circuit_run_steps ctx sourceEntry.circuit values outputs circuit).2]
    change (GenericStateInputValues.decodeReads reads assignment >>= _) = _
    rw [decodedWitness]
    exact (GenericStateAcceptedSoundness.evalPlan_pagedBindings ctx ep.pagedBindings
      ep.pagedBindingsV2 complete plan opAdmission).symm.trans planE
  have schemaAndGuards (shape : Native.Expected)
      (accepted : Native.expectedEntrypoint state ep = .ok shape) :
      (∀ required ∈ shape.rawInputs ++ shape.inputs, required.ty.isForeign = _root_.Bool.false) ∧
      (∀ required ∈ shape.inputs, required.activityGuard = none) := by
    refine ⟨schema shape accepted, ?_⟩
    rw [GenericStateCircuitParts.expectedEntrypoint_inputs_of_unguarded_reads state ep shape plan
      accepted planAccepted (fun descriptor inside => (plainReads descriptor inside).2)]
    apply ScalarCellSoundnessRequirements.scalarSourceRequirements_unguarded ep plan scalarInputs
    intro descriptor inside
    obtain ⟨_, support, _, _⟩ := seeded descriptor inside
    exact ⟨plainReads descriptor inside, ⟨support⟩⟩
  obtain ⟨_, _, _, _, _, _, _, _, ⟨_, soundAccepted, published, exactGroups, _⟩⟩ :=
    GenericStateAcceptedSoundness.accepted_entrypoint_run_sound state sourceEntry json call ctx hash
      implementation values assignment _ _ witnessInputs circuitScope effects alwaysActive
      returnScope lowered decoded _ rowsParsed profile satisfies initial slots admittedState
      plan planAccepted schemaAndGuards operations _ evaluatedCall vm
  cases Except.ok.inj (soundAccepted.symm.trans expectedAccepted)
  have same : call.body.groups assignment = NativeState.groups operations :=
    active_payloads hash assignment expected (activeGroups expected expectedAccepted) _ 0 _ _
      (Nat.zero_add _) (by simpa using exactGroups) published
  refine ⟨expected, outputs, finalEnv, records, assignment, operations, finalSlots, finalReads, _,
    expectedAccepted, producerAccepted, tape, frame, witnessInputs, arguments, same ▸ satisfies,
    ?_, evaluatedCall, vm, encoded⟩
  change GuardedScalarCandidateState.runCheckedCandidates effectCtx ep plan values assignment
    slots = _
  change GuardedScalarCandidateState.runCheckedCandidates effectCtx ep plan values seed
    slots = _ at checked
  unfold GuardedScalarCandidateState.runCheckedCandidates at checked ⊢
  rw [show GenericStateInputValues.decodeReads (plan.reads.drop
    (Impact.publicInputReadCount ep.circuit.inputs)) assignment = _ from
      decodedWitness.trans readDecoded.symm]
  exact checked

end Noctium.Verification.ShippedWitness
