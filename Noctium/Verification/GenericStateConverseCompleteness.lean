import Noctium.Verification.GenericStateAcceptedSoundness
import Noctium.Verification.GenericStateConverseNativeTrace
import Noctium.Verification.ScalarCellSoundnessRequirements
import Noctium.Verification.ScalarLedgerWitnessBody
import Noctium.Verification.ScalarLedgerWitnessProjection

namespace Noctium.Verification.GenericStateConverseCompleteness

open Lean Backend NativeRelation NativeRelationJson NativeState ScalarNormalization
open ScalarWitnessConstruction ScalarAllocationOutputFrame
open GenericStateCheckedReadTrace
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

private theorem runConstraints_entrypointBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding)
    (bindingsV2 : List PagedOpaqueV2Binding) (env : EvalEnv) (conditions : List (Expr .bool)) :
    runConstraints {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env conditions =
      runConstraints ctx env conditions := by
  induction conditions with
  | nil => rfl
  | cons condition rest ih =>
    have head := Expr.eval_pagedBindingMaps ctx env bindings bindingsV2 condition
    simp [runConstraints, head, ih]

private theorem evalOutputs_entrypointBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding)
    (bindingsV2 : List PagedOpaqueV2Binding) (env : EvalEnv) (outputs : List Output) :
    outputs.mapM (evalOutput {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env) =
      outputs.mapM (evalOutput ctx env) := by
  induction outputs with
  | nil => rfl
  | cons outputItem rest ih =>
    have head : evalOutput {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env outputItem =
        evalOutput ctx env outputItem := by
      simp [evalOutput, Expr.eval_pagedBindingMaps]
    simp [List.mapM_cons, head, ih]

private theorem circuit_run_entrypointBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding)
    (bindingsV2 : List PagedOpaqueV2Binding) (circuit : Circuit) (env result : EvalEnv)
    (inputs : NativeRelation.Assignment) (modulus : ctx.modulus = Field.modulus)
    (admittedInputs : CanonicalInputs circuit env inputs)
    (success : circuit.run ctx env = .ok result) :
    circuit.run {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env = .ok result := by
  let effectCtx := {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2}
  have validation : circuit.validate (evaluationCapabilities ctx) = .ok () := by
    cases validationResult : circuit.validate (evaluationCapabilities ctx) with
    | error diagnostic => simp [Circuit.run, validationResult, Bind.bind, Except.bind] at success
    | ok validationValue => cases validationValue; rfl
  have targetValidation : circuit.validate (evaluationCapabilities effectCtx) = .ok () := by
    simpa [effectCtx, evaluationCapabilities] using validation
  obtain ⟨sourceConstraints, sourceOutputs⟩ :=
    ScalarNormalization.circuit_run_steps ctx circuit env result success
  have constraints : runConstraints effectCtx env circuit.constraints =
      runConstraints ctx env circuit.constraints := by
    simpa [effectCtx] using runConstraints_entrypointBindings ctx bindings bindingsV2 env circuit.constraints
  have outputs : circuit.outputs.mapM (evalOutput effectCtx env) =
      circuit.outputs.mapM (evalOutput ctx env) := by
    simpa [effectCtx] using evalOutputs_entrypointBindings ctx bindings bindingsV2 env circuit.outputs
  have targetModulus : effectCtx.modulus = Field.modulus := by
    simpa [effectCtx] using modulus
  exact ScalarNormalization.circuit_run_preflight effectCtx targetModulus circuit env result
    inputs admittedInputs targetValidation (by rw [constraints]; exact sourceConstraints)
    (by rw [outputs]; exact sourceOutputs)

private theorem except_bind_ok {α β ε} {first : Except ε α} {next : α → Except ε β}
    {result : β} : (first >>= next) = .ok result ↔
      ∃ intermediate, first = .ok intermediate ∧ next intermediate = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

private theorem list_mapM_map_eq {α β γ ε} (items : List α)
    (step : α → Except ε β) (mapped : List β) (measure : β → γ) (source : α → γ)
    (accepted : items.mapM step = .ok mapped)
    (stepMeasure : ∀ item value, step item = .ok value → measure value = source item) :
    mapped.map measure = items.map source := by
  induction items generalizing mapped with
  | nil => simp only [List.mapM_nil] at accepted; cases accepted; rfl
  | cons item rest ih =>
    simp only [List.mapM_cons, except_bind_ok] at accepted
    rcases accepted with ⟨head, headAccepted, tail, tailAccepted, shape⟩
    cases shape
    simp only [List.map_cons, stepMeasure item head headAccepted]
    rw [ih tail tailAccepted]

private theorem list_mapM_length {α β ε} (items : List α)
    (step : α → Except ε β) (mapped : List β)
    (accepted : items.mapM step = .ok mapped) : mapped.length = items.length := by
  have mappedOnes := list_mapM_map_eq items step mapped (fun _ => 1) (fun _ => 1)
    accepted (by intro item value _; rfl)
  have lengths := congrArg List.length mappedOnes
  simpa using lengths

private theorem collectOperation_groupCount (span : SourceSpan)
    (aliases : Backend.Native.AliasEnvironment) (operation : Impact.Op)
    (result : List (List Backend.Native.Term) × List (Backend.Native.Term × Nat) × List Backend.Native.Term)
    (accepted : Backend.Native.collectOperation span aliases operation = .ok result) :
    result.1.length = operation.fieldGroups.length := by
  unfold Backend.Native.collectOperation at accepted
  rcases except_bind_ok.mp accepted with ⟨pieces, piecesAccepted, resultAccepted⟩
  have piecesCount := list_mapM_length _ _ pieces piecesAccepted
  have groupsShape := congrArg Prod.fst (Except.ok.inj resultAccepted)
  calc
    result.1.length = (pieces.map Prod.fst).length := by rw [← groupsShape]
    _ = pieces.length := by simp
    _ = operation.fieldGroups.length := piecesCount

private theorem collectOperations_groupCount (span : SourceSpan)
    (aliases : Backend.Native.AliasEnvironment) (operations : List Impact.Op)
    (initialBounds : List (Backend.Native.Term × Nat))
    (result : List (List Backend.Native.Term) × List (Backend.Native.Term × Nat) × List Backend.Native.Term)
    (accepted : Backend.Native.collectOperations span aliases operations initialBounds = .ok result) :
    result.1.length = (operations.map fun operation => operation.fieldGroups.length).sum := by
  unfold Backend.Native.collectOperations at accepted
  rcases except_bind_ok.mp accepted with ⟨pieces, piecesAccepted, resultAccepted⟩
  have pieceCounts := list_mapM_map_eq operations
    (Backend.Native.collectOperation span aliases) pieces
    (fun piece => piece.1.length) (fun operation => operation.fieldGroups.length)
    piecesAccepted (fun operation piece stepAccepted =>
      collectOperation_groupCount span aliases operation piece stepAccepted)
  have groupsShape := congrArg Prod.fst (Except.ok.inj resultAccepted)
  rw [← groupsShape, List.length_flatMap, pieceCounts]

private theorem singletonFieldGroupCount (operations : List Impact.Op)
    (single : ∀ operation ∈ operations, operation.fieldGroups = [operation.fields]) :
    (operations.map fun operation => operation.fieldGroups.length).sum = operations.length := by
  induction operations with
  | nil => rfl
  | cons operation rest ih =>
    have operationSingle := single operation (by simp)
    have restSingle : ∀ later ∈ rest, later.fieldGroups = [later.fields] := by
      intro later present
      exact single later (List.mem_cons_of_mem _ present)
    have restCount := ih restSingle
    simpa [operationSingle, restCount] using (Nat.add_comm 1 rest.length)

private theorem activityGuardSources_all_none (plan : Impact.Plan)
    (allNone : plan.activityGuards.all Option.isNone = _root_.Bool.true) :
    ∀ source ∈ GenericStateCircuitParts.activityGuardSources plan, source = none := by
  unfold GenericStateCircuitParts.activityGuardSources
  split
  · intro source present
    obtain ⟨operation, _inside, replicated⟩ := List.mem_flatMap.mp present
    exact (List.mem_replicate.mp replicated).2
  · intro source present
    obtain ⟨pair, inside, replicated⟩ := List.mem_flatMap.mp present
    have selected : source = pair.2 := (List.mem_replicate.mp replicated).2
    have guardMember : pair.2 ∈ plan.activityGuards := (List.of_mem_zip inside).2
    have guardNone : Option.isNone pair.2 = _root_.Bool.true :=
      (List.all_eq_true.mp allNone) pair.2 guardMember
    cases guard : pair.2 with
    | none => simpa [guard] using selected
    | some value => simp [guard] at guardNone

private theorem activitySources_normalize_none (sourceEntry : Entrypoint)
    (aliases : Backend.Native.AliasEnvironment) (sources : List (Option (Expr .bool)))
    (allNone : ∀ source ∈ sources, source = none) :
    sources.mapM (GenericStateCircuitParts.normalizeActivityGuard sourceEntry aliases) =
      .ok (sources.map fun _ => ({term := Backend.Native.Term.constant 1} : Backend.Native.Normalized)) := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    have sourceNone := allNone source (by simp)
    subst source
    have restNone : ∀ item ∈ rest, item = none := by
      intro item present
      exact allNone item (List.mem_cons_of_mem _ present)
    simp only [List.mapM_cons, GenericStateCircuitParts.normalizeActivityGuard, ih restNone]
    rfl

/-- With no source activity guards, normalization emits a constant-one guard
for every Impact group in the accepted entrypoint schedule. -/
private theorem expected_all_active_group_guards (state : List StateDecl)
    (sourceEntry : Entrypoint) (expected : Native.Expected) (plan : Impact.Plan)
    (lowered : Impact.lower state sourceEntry = .ok plan)
    (expectedAccepted : Native.expectedEntrypoint state sourceEntry = .ok expected)
    (allNone : plan.activityGuards.all Option.isNone = _root_.Bool.true)
    (admittedOps : ScalarOperationSyntax.AdmittedOps plan.operations) :
    expected.groupGuards = List.replicate expected.groups.length (.constant 1) := by
  have planValid := Impact.lower_validated state sourceEntry plan lowered
  obtain ⟨guardShape, _⟩ := plan.validate_activity_success sourceEntry planValid
  have single : ∀ operation ∈ plan.operations, operation.fieldGroups = [operation.fields] := by
    intro operation inside
    have supported := (admittedOps operation inside).1
    cases operation <;> simp_all [GenericStateOps.ScalarOperation, Impact.Op.fieldGroups]
  obtain ⟨_, _, _, widths⟩ := ImpactTranscriptSchedule.scalar_source_shapes plan guardShape single
  have sourceLength : (GenericStateCircuitParts.activityGuardSources plan).length =
      plan.operations.length := by
    calc
      _ = (plan.operations.flatMap fun operation => operation.fieldGroups.map List.length).length :=
        ImpactTranscriptSchedule.sourceGroupGuards_length plan guardShape single
      _ = plan.operations.length := by simp [widths]
  obtain ⟨partsPlan, outputFrame, aliases, inputState, conditions, guards,
    constraintCollection, guardCollection, operationFrame, returns, activities,
    partsLowered, _, _, _, _, _, _, _, operationsAccepted, _, activityAccepted,
    _, groupsShape, _, _, _, expectedGuardsShape, _, _⟩ :=
    GenericStateCircuitParts.expectedEntrypoint_parts state sourceEntry expected expectedAccepted
  have samePlan : partsPlan = plan := Except.ok.inj (partsLowered.symm.trans lowered)
  subst partsPlan
  have operationGroupCount := collectOperations_groupCount sourceEntry.span aliases plan.operations
    outputFrame.2.1 operationFrame operationsAccepted
  have fieldGroupCount := singletonFieldGroupCount plan.operations single
  have groupsLength : expected.groups.length = plan.operations.length := by
    calc
      expected.groups.length = operationFrame.1.length := congrArg List.length groupsShape
      _ = (plan.operations.map fun operation => operation.fieldGroups.length).sum :=
        operationGroupCount
      _ = plan.operations.length := fieldGroupCount
  let sources := GenericStateCircuitParts.activityGuardSources plan
  have sourcesNone := activityGuardSources_all_none plan allNone
  have normalizedNone := activitySources_normalize_none sourceEntry aliases sources sourcesNone
  have activityShape : activities = sources.map
      (fun _ => ({term := Backend.Native.Term.constant 1} : Backend.Native.Normalized)) :=
    Except.ok.inj (activityAccepted.symm.trans normalizedNone)
  have mappedTerms :
      List.map (fun normalized : Backend.Native.Normalized => normalized.term)
        (sources.map fun _ => ({term := Backend.Native.Term.constant 1} : Backend.Native.Normalized)) =
          List.replicate sources.length (Backend.Native.Term.constant 1) := by
    induction sources with
    | nil => rfl
    | cons source rest ih =>
      simp only [List.map_cons]
      exact congrArg (List.cons (Backend.Native.Term.constant 1)) ih
  rw [expectedGuardsShape, activityShape, mappedTerms, sourceLength, groupsLength]

private theorem mapM_of_map_some {α β : Type} (f : α → Option β)
    {items : List α} {values : List β}
    (matched : items.map f = values.map some) : items.mapM f = some values := by
  induction items generalizing values with
  | nil => cases values <;> simp_all
  | cons head tail ih =>
    cases values with
    | nil => simp at matched
    | cons value rest =>
      simp only [List.map_cons, List.cons.injEq] at matched
      simp [List.mapM_cons, matched.1, ih matched.2]

/-- Under the emitted constant-one schedule, interpreted source groups are the
payloads observed by the native validator. -/
private theorem expectedImpactPayloadsFrom_constantOne
    (hash : Hash) (inputs : NativeRelation.Assignment) (expected : Native.Expected)
    (guardShape : expected.groupGuards = List.replicate expected.groups.length (.constant 1)) :
    ∀ {ordinal count payloads}, ordinal + count = expected.groups.length →
      (expected.groups.drop ordinal).map
        (fun group => group.map (interpret hash inputs)) = payloads.map (List.map some) →
      RangeDedupAcceptedArray.expectedImpactPayloadsFrom hash inputs expected ordinal count =
        some payloads := by
  intro ordinal count
  induction count generalizing ordinal with
  | zero =>
    intro payloads range meaning
    have ordinalEq : ordinal = expected.groups.length := by omega
    have emptySuffix : expected.groups.drop ordinal = [] := by
      rw [ordinalEq]
      exact List.drop_length
    cases payloads with
    | nil => simp [RangeDedupAcceptedArray.expectedImpactPayloadsFrom]
    | cons payload rest => simp [emptySuffix] at meaning
  | succ count ih =>
    intro payloads range meaning
    have ordinalLt : ordinal < expected.groups.length := by omega
    cases suffix : expected.groups.drop ordinal with
    | nil =>
      have suffixLength : (expected.groups.drop ordinal).length = 0 := by simp [suffix]
      simp [List.length_drop] at suffixLength
      omega
    | cons group rest =>
      have groupSelected : expected.groups[ordinal]? = some group := by
        have headSelected : (expected.groups.drop ordinal)[0]? = some group := by simp [suffix]
        simpa only [List.getElem?_drop, Nat.add_zero] using headSelected
      have groupsNonempty : expected.groups.length ≠ 0 := by omega
      have guardsNonempty : expected.groupGuards.isEmpty = _root_.Bool.false := by
        simp [guardShape, groupsNonempty]
      have guardAt : expected.groupGuards[ordinal]? = some (.constant 1) := by
        simp [guardShape, ordinalLt]
      have guardSelected : ScalarValidationOutputMeaning.sourceImpactGuard expected
          {groupCount := ordinal} = some (.constant 1) := by
        simp [ScalarValidationOutputMeaning.sourceImpactGuard, guardsNonempty, guardAt]
      have meaningSplit :
          group.map (interpret hash inputs) ::
            rest.map (fun item => item.map (interpret hash inputs)) =
          payloads.map (List.map some) := by
        simpa [suffix] using meaning
      cases payloads with
      | nil => simp at meaningSplit
      | cons payload payloadTail =>
        simp only [List.map_cons, List.cons.injEq] at meaningSplit
        obtain ⟨headMeaning, tailMeaning⟩ := meaningSplit
        have payloadValues := mapM_of_map_some (interpret hash inputs) headMeaning
        have sourceHead : RangeDedupAcceptedArray.expectedImpactObservationAt
            hash inputs expected ordinal = some ⟨_root_.Bool.true, payload⟩ := by
          unfold RangeDedupAcceptedArray.expectedImpactObservationAt
          rw [guardSelected, groupSelected]
          simp [GuardedImpactObservation.sourceObservation, payloadValues,
            ScalarNormalization.interpret, GuardedImpactObservation.observeImpact]
        have suffixTail : expected.groups.drop (ordinal + 1) = rest := by
          have tailEq := congrArg List.tail suffix
          simpa [List.tail_drop] using tailEq
        have restResult := ih (ordinal := ordinal + 1) (payloads := payloadTail)
          (by omega) (by simpa [suffixTail] using tailMeaning)
        simp [RangeDedupAcceptedArray.expectedImpactPayloadsFrom, sourceHead, restResult]

private theorem expectedImpactPayloads_constantOne
    (hash : Hash) (inputs : NativeRelation.Assignment) (expected : Native.Expected)
    (payloads : List (List Scalar))
    (guardShape : expected.groupGuards = List.replicate expected.groups.length (.constant 1))
    (meaning : expected.groups.map (fun group => group.map (interpret hash inputs)) =
      payloads.map (List.map some)) :
    RangeDedupAcceptedArray.expectedImpactPayloads hash inputs expected = some payloads := by
  unfold RangeDedupAcceptedArray.expectedImpactPayloads
  apply expectedImpactPayloadsFrom_constantOne hash inputs expected guardShape
  · simp
  · simpa using meaning

/-- Successful source execution constructs a witness for the entire emitted
always-active scalar ledger body. The source read tape fixes the seed. Both
the ordered relation groups and modeled VM run use the same compiled plan,
and the final vector is the encoding of the exact source successor. `Entrypoint.run`
installs the pruned entrypoint's paged bindings before recording effects, so
the tape and checked-plan conclusions use that installed context. The source
execution premise remains in the caller's context. -/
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
      let ep := Passes.pruneEntrypoint sourceEntry
      let effectCtx := {ctx with pagedBindings := ep.pagedBindings, pagedBindingsV2 := ep.pagedBindingsV2}
      ScalarSourceReadTape.sourceReadInputsWithPagedMarkers effectCtx
        ep.effectGuards ep.pagedBindings ep.effects.zipIdx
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
      GenericStateCheckedSchedule.CheckedPlan effectCtx ep
        plan values assignment slots ⟨[.vector finalSlots], finalReads⟩ ∧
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
  let effectCtx := {ctx with pagedBindings := ep.pagedBindings, pagedBindingsV2 := ep.pagedBindingsV2}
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
  have guardScope : ∀ condition, some condition ∈ ep.effectGuards →
      ScalarExpression condition := by
    intro condition inside
    have impossible := List.all_eq_true.mp alwaysActive (some condition) inside
    simp at impossible
  have opAdmission := ScalarGuardedPlanAdmission.lower_admitted_ops state ep plan planAccepted
    compatible effects guardScope
  have scalarPlanContext := GenericStateAcceptedSoundness.evalPlan_pagedBindings
    ctx ep.pagedBindings ep.pagedBindingsV2 complete plan opAdmission
  have guardedPlanContext : GuardedPlanExecution.evalPlan effectCtx complete plan =
      GuardedPlanExecution.evalPlan ctx complete plan := by
    calc
      GuardedPlanExecution.evalPlan effectCtx complete plan =
          GenericStateOps.evalPlan effectCtx complete plan :=
        GuardedPlanExecution.evalPlan_eq_scalar_of_unguarded effectCtx complete plan noActivity
      _ = GenericStateOps.evalPlan ctx complete plan := scalarPlanContext
      _ = GuardedPlanExecution.evalPlan ctx complete plan :=
        (GuardedPlanExecution.evalPlan_eq_scalar_of_unguarded ctx complete plan noActivity).symm
  have sourceCircuitEffectCtx : sourceEntry.circuit.run effectCtx values = .ok outputs :=
    circuit_run_entrypointBindings ctx ep.pagedBindings ep.pagedBindingsV2 sourceEntry.circuit values outputs inputs
      implementation.modulus admittedInputs circuit
  have prunedCircuitEffectCtx : ep.circuit.run effectCtx values = .ok outputs := by
    simpa only [ep, Passes.pruneEntrypoint, Passes.pruneCircuit_run] using sourceCircuitEffectCtx
  obtain ⟨operations, evaluatedEffectCtx, vm⟩ :=
    GuardedScalarCandidateState.run_of_checked_candidates effectCtx ep plan values seed slots outputs
      readValues ⟨[.vector finalSlots], finalReads⟩ prunedCircuitEffectCtx readDecoded checked
  have planEvaluation : GenericStateOps.evalPlan ctx complete plan = .ok operations := by
    have guarded : GuardedPlanExecution.evalPlan ctx complete plan = .ok operations := by
      rw [← guardedPlanContext]
      exact evaluatedEffectCtx
    rw [← GuardedPlanExecution.evalPlan_eq_scalar_of_unguarded ctx complete plan noActivity]
    exact guarded
  obtain ⟨evaluatedFields, _⟩ :=
    GenericStateAdmissionBridge.lower_evaluated_plan_groups state ep plan ctx complete operations
      planAccepted implementation.modulus planEvaluation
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
  have planAdmission : ScalarEntrypointPlanAdmission ep plan := by
    refine ⟨?_, ?_, GuardedPlanAssertions.lower_plan_guards_scalar state ep plan planAccepted
      effects guardScope noEpMapWrites,
      ?_, ?_, ?_⟩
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
  have guardTruthCtx : ∀ assertion ∈ plan.guards,
      assertion.eval ctx complete = .ok _root_.Bool.true := by
    intro assertion present
    have accepted := guardTruth alwaysActive assertion present
    have evalSame := Expr.eval_pagedBindingMaps ctx complete ep.pagedBindings ep.pagedBindingsV2 assertion
    simpa [effectCtx, complete] using evalSame.symm.trans accepted
  obtain ⟨assignment, frame, meaning⟩ := completes_scalar_ledger_body ctx hash implementation state ep
    plan values outputs readValues seed outputFrame planAccepted admittedSeed
    (circuitScope.pruneCircuit sourceEntry.circuit) planAdmission prunedCircuit normalized validInputs
    readAliases plainReads seeded validReads guardTruthCtx storedActivity fieldEval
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
  have decodedReadValues : GenericStateInputValues.decodeReads
      (plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)) assignment = .ok readValues :=
    decodedWitness
  have evalOutputs := (circuit_run_steps ctx sourceEntry.circuit values outputs circuit).2
  have evaluatedCall : (do
      let result ← sourceEntry.circuit.outputs.mapM (evalOutput ctx values)
      let candidates ← GenericStateInputValues.decodeReads reads assignment
      GenericStateOps.evalPlan ctx ((result ++ values) ++ candidates) plan) = .ok operations := by
    simpa only [evalOutputs, decodedWitness, Bind.bind, Except.bind] using planEvaluation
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
  obtain ⟨_, _, _, _, _, _, _, _, ⟨soundExpected, soundExpectedAccepted, soundPayloads,
    exactGroups, _⟩⟩ :=
    GenericStateAcceptedSoundness.accepted_entrypoint_run_sound state sourceEntry json call ctx hash
      implementation values assignment _ _ witnessInputs circuitScope effects alwaysActive
      (by rw [noReturns]; simp) lowered decoded _ rowsParsed profile satisfies initial slots admittedState
      plan planAccepted schemaAndGuards operations _ evaluatedCall vm
  have sameExpected := Except.ok.inj (soundExpectedAccepted.symm.trans expectedAccepted)
  subst soundExpected
  have groupGuardShape := expected_all_active_group_guards state ep expected plan planAccepted
    expectedAccepted storedActivity opAdmission
  have expectedPayloads := expectedImpactPayloads_constantOne hash assignment expected
    (NativeState.groups operations) groupGuardShape exactGroups
  have publicGroupsSame : call.body.groups assignment = NativeState.groups operations :=
    Option.some.inj (soundPayloads.symm.trans expectedPayloads)
  have checkedAssignment : GenericStateCheckedSchedule.CheckedPlan effectCtx ep plan values
      assignment slots ⟨[.vector finalSlots], finalReads⟩ := by
    change GuardedScalarCandidateState.runCheckedCandidates effectCtx ep plan values
      assignment slots = some ⟨[.vector finalSlots], finalReads⟩
    change GuardedScalarCandidateState.runCheckedCandidates effectCtx ep plan values
      (seedReadValues inputs records) slots = some ⟨[.vector finalSlots], finalReads⟩ at checked
    have readDecodedPlan : GenericStateInputValues.decodeReads
        (plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs))
        (seedReadValues inputs records) = .ok readValues := by
      simpa [reads, ep, Passes.pruneEntrypoint, Passes.pruneCircuit] using readDecoded
    simp only [GuardedScalarCandidateState.runCheckedCandidates,
      prunedCircuitEffectCtx, readDecodedPlan, decodedReadValues, Except.toOption] at checked ⊢
    exact checked
  let streams : InputStreams := ⟨ScalarValidatedProgram.inputValues expected .public seed,
    ScalarValidatedProgram.inputValues expected .private seed⟩
  have expectedSatisfies : CircuitSatisfies hash call.body streams assignment
      (call.body.groups assignment) := by
    simpa [streams] using satisfies
  have satisfiesNative : CircuitSatisfies hash call.body streams assignment
      (NativeState.groups operations) := by
    rcases expectedSatisfies with ⟨instructions, publicInputs, privateInputs, groups⟩
    exact ⟨instructions, publicInputs, privateInputs, groups.trans publicGroupsSame⟩
  exact ⟨expected, outputs, finalEnv, records, assignment, operations, finalSlots, finalReads, _,
    expectedAccepted, producerAccepted, tape, frame, witnessInputs, arguments, satisfiesNative, vm,
    checkedAssignment, encoded⟩

end Noctium.Verification.GenericStateConverseCompleteness
