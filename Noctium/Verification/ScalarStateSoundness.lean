import Noctium.Verification.ScalarSourceFrame
import Noctium.Verification.GenericStateEffectFold
import Noctium.Verification.ScalarEffectReadFacts
import Noctium.Verification.ScalarReadNames
import Noctium.Verification.ScalarImpactOperationMeaning
import Noctium.Verification.ScalarReturnSoundness

namespace Noctium.Verification.ScalarStateSoundness
open Backend NativeRelation ScalarNormalization
open GenericStateEffectValidation
  (ScalarStateEffects initialEffectTypeEnv ValidatedEffects scalarReadDestinations)
open GenericStateEffectStep (ScalarOperands)
open GenericStateInputValues (decodeReads scalarType?)
open GenericStateCheckedReadTrace
  (MapWriteItemsDisjoint MapWriteTargetsDisjoint MapWriteTargetDisjoint readMetadata readChunks)

private def entryEffectContext (ctx : EvalContext) (entry : Entrypoint) : EvalContext :=
  {({ctx with pagedBindings := entry.pagedBindings}) with
    pagedBindingsV2 := entry.pagedBindingsV2}

private theorem bind_ok {α β : Type} {first : Except ε α}
    {next : α → Except ε β} {result : β} :
    (first >>= next) = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

/-- A successfully lowered Impact plan passed source disclosure checking. -/
theorem lower_disclosure (state : List StateDecl) (entry : Entrypoint)
    (plan : Impact.Plan) (accepted : Impact.lower state entry = .ok plan) :
    Disclosure.entrypoint entry = .ok () := by
  obtain ⟨_, _, lowered, _, _⟩ :=
    GenericStateAdmissionPrefix.lower_input_prefix state entry plan accepted
  unfold Impact.lowerWithEffectBoundaries at lowered
  simp only [bind_ok] at lowered
  obtain ⟨_, _, checked, disclosure, _⟩ := lowered
  cases checked
  exact disclosure

private theorem public_inputs_scalar (entry : Entrypoint) (values : EvalEnv)
    (witness : Assignment) (inputs : CanonicalInputs entry.circuit values witness) :
    ∀ input ∈ entry.circuit.inputs, Impact.publicInputScalarCompatible input := by
  intro input member
  obtain ⟨value, _, canonical⟩ := inputs.complete input member
  obtain ⟨supported⟩ := GenericStateWriteEvaluation.scalarType_of_canonical canonical
  cases input with
  | mk name ty visibility span =>
    cases supported <;> simp [Impact.publicInputScalarCompatible]

private theorem encoding_clear_unshielded (state : List StateDecl) (initial : LedgerState) :
    GenericStateEncoding.encodeState state
      {initial with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []} =
      GenericStateEncoding.encodeState state initial := by
  unfold GenericStateEncoding.encodeState
  congr 1

private theorem readChunksWithPagedMarkers_eq_readChunks
    (bindings : List PagedOpaqueBinding) (effects : List Effect) (ordinal : Nat)
    (scope : ScalarStateEffects effects)
    (noPagedMapWrites : MapWriteTargetsDisjoint bindings effects) :
    ScalarSourceReadTape.readChunksWithPagedMarkers bindings effects ordinal =
      readChunks effects ordinal := by
  induction scope generalizing ordinal with
  | nil => rfl
  | @cons effect rest headScope tailScope ih =>
    have noPagedHead : MapWriteTargetDisjoint bindings effect :=
      noPagedMapWrites effect (by simp)
    have noPagedTail : MapWriteTargetsDisjoint bindings rest := by
      intro later member
      exact noPagedMapWrites later (by simp [member])
    have tailChunks : ∀ offset, MapWriteTargetsDisjoint bindings rest →
        GenericStateGuardTape.readChunksWithPagedMarkers bindings rest offset =
          readChunks rest offset := by
      intro offset tailNoPaged
      exact ih offset tailNoPaged
    cases headScope with
    | readCell name destination ty =>
      have tailEq := tailChunks (ordinal + 1) noPagedTail
      simp [ScalarSourceReadTape.readChunksWithPagedMarkers,
        GenericStateGuardTape.readChunksWithPagedMarkers,
        GenericStateGuardTape.effectReadChunkWithPagedMarkers,
        GenericStateGuardTape.boundPagedMarkerReadChunk,
        GenericStateCheckedReadTrace.readChunks,
        GenericStateCheckedReadTrace.readMetadata,
        GenericStateCheckedReadTrace.effectReadChunk, tailEq]
    | readMap name destination keyTy valueTy key =>
      have tailEq := tailChunks (ordinal + 1) noPagedTail
      simp [ScalarSourceReadTape.readChunksWithPagedMarkers,
        GenericStateGuardTape.readChunksWithPagedMarkers,
        GenericStateGuardTape.effectReadChunkWithPagedMarkers,
        GenericStateGuardTape.boundPagedMarkerReadChunk,
        GenericStateCheckedReadTrace.readChunks,
        GenericStateCheckedReadTrace.readMetadata,
        GenericStateCheckedReadTrace.effectReadChunk, tailEq]
    | requireAbsent name keyTy key =>
      have tailEq := tailChunks (ordinal + 1) noPagedTail
      simp [ScalarSourceReadTape.readChunksWithPagedMarkers,
        GenericStateGuardTape.readChunksWithPagedMarkers,
        GenericStateGuardTape.effectReadChunkWithPagedMarkers,
        GenericStateGuardTape.boundPagedMarkerReadChunk,
        GenericStateCheckedReadTrace.readChunks,
        GenericStateCheckedReadTrace.readMetadata,
        GenericStateCheckedReadTrace.effectReadChunk, tailEq]
    | require condition =>
      have tailEq := tailChunks ordinal noPagedTail
      simp [ScalarSourceReadTape.readChunksWithPagedMarkers,
        GenericStateGuardTape.readChunksWithPagedMarkers,
        GenericStateGuardTape.effectReadChunkWithPagedMarkers,
        GenericStateGuardTape.boundPagedMarkerReadChunk,
        GenericStateCheckedReadTrace.readChunks,
        GenericStateCheckedReadTrace.effectReadChunk, tailEq]
    | writeCell name ty value =>
      have tailEq := tailChunks ordinal noPagedTail
      simp [ScalarSourceReadTape.readChunksWithPagedMarkers,
        GenericStateGuardTape.readChunksWithPagedMarkers,
        GenericStateGuardTape.effectReadChunkWithPagedMarkers,
        GenericStateGuardTape.boundPagedMarkerReadChunk,
        GenericStateCheckedReadTrace.readChunks,
        GenericStateCheckedReadTrace.effectReadChunk, tailEq]
    | writeMap name keyTy valueTy key value =>
      have tailEq := tailChunks ordinal noPagedTail
      have noPagedFind : bindings.find? (fun binding => binding.pages == name) = none := by
        simpa [MapWriteTargetDisjoint, GuardedEffectPrefix.ReadTraceNoPagedMapWrite] using
          noPagedHead
      simp [ScalarSourceReadTape.readChunksWithPagedMarkers,
        GenericStateGuardTape.readChunksWithPagedMarkers,
        GenericStateGuardTape.effectReadChunkWithPagedMarkers,
        GenericStateGuardTape.boundPagedMarkerReadChunk,
        noPagedFind,
        GenericStateCheckedReadTrace.readChunks,
        GenericStateCheckedReadTrace.effectReadChunk, tailEq]

private theorem scalar_source_names_clear (state : List StateDecl) (entry : Entrypoint)
    (plan : Impact.Plan) (accepted : Impact.lower state entry = .ok plan) :
    ∀ name ∈ entry.circuit.inputs.map (·.name) ++ entry.circuit.outputs.map (·.name) ++
      scalarReadDestinations entry.effects,
      name.startsWith "_noctium_" = false := by
  obtain ⟨boundaries, _, lowered, _, _⟩ :=
    GenericStateAdmissionPrefix.lower_input_prefix state entry plan accepted
  have clear := Impact.lowerWithEffectBoundaries_sourceNamesChecked
    state entry plan boundaries lowered
  intro name member
  have sourceMember : name ∈ Impact.sourceNames entry := by
    unfold Impact.sourceNames
    simp only [List.append_assoc, List.mem_append] at member ⊢
    rcases member with input | output | read
    · exact Or.inl input
    · exact Or.inr (Or.inl output)
    · refine Or.inr (Or.inr ?_)
      obtain ⟨effect, present, named⟩ := List.mem_filterMap.mp read
      apply List.mem_flatMap.mpr
      refine ⟨effect, present, ?_⟩
      cases effect <;> simp at named
      all_goals simp [named]
  cases reserved : name.startsWith "_noctium_" with
  | false => rfl
  | true => exact False.elim (List.any_eq_false.mp clear name sourceMember reserved)

private theorem actual_read_name_scope (state : List StateDecl) (entry : Entrypoint)
    (plan : Impact.Plan) (accepted : Impact.lower state entry = .ok plan)
    (unguarded : entry.effectGuards.all Option.isNone = true)
    (scalar : ScalarStateEffects entry.effects)
    (noPagedMapWrites : MapWriteItemsDisjoint entry.pagedBindings entry.effects.zipIdx) :
    let reads := plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs)
    reads.Pairwise (fun left right => left.name ≠ right.name) ∧
      ∀ read ∈ reads,
        read.name ∉ entry.circuit.inputs.map (·.name) ++ entry.circuit.outputs.map (·.name) := by
  let ordinal := Impact.publicInputReadCount entry.circuit.inputs
  let reads := plan.reads.drop ordinal
  have clear := scalar_source_names_clear state entry plan accepted
  obtain ⟨distinctDestinations, freshDestinations⟩ :=
    GenericStateEffectValidation.lower_scalar_read_destinations_fresh_unique
      state entry plan accepted scalar
  have destinationsClear : ∀ name ∈ scalarReadDestinations entry.effects,
      name.startsWith "_noctium_" = false := by
    intro name member
    apply clear name
    simp [member]
  obtain ⟨distinctNames, origins⟩ := ScalarReadNames.readChunkNames_fresh_unique
    entry.effects ordinal scalar distinctDestinations destinationsClear
  have metadata := ScalarEffectReadFacts.lower_postPublic_read_metadata state entry plan accepted
    (GenericStateEffectFold.unguarded_read_scope entry unguarded scalar)
  obtain ⟨inputPlan, prefixAccepted, metadata⟩ := metadata
  have noPagedTargets : MapWriteTargetsDisjoint entry.pagedBindings entry.effects := by
    intro effect member
    apply noPagedMapWrites effect
    simpa only [List.zipIdx_map_fst] using member
  have inputBindings : inputPlan.pagedBindings = entry.pagedBindings :=
    Impact.publicInputPlan_pagedBindings entry.circuit.inputs
      {pagedBindings := entry.pagedBindings} inputPlan prefixAccepted
  have noPagedInput : MapWriteTargetsDisjoint inputPlan.pagedBindings entry.effects := by
    rw [inputBindings]
    exact noPagedTargets
  have markerChunks := readChunksWithPagedMarkers_eq_readChunks inputPlan.pagedBindings
    entry.effects inputPlan.reads.length scalar noPagedInput
  have inputReadCount := GenericStateAdmissionPrefix.publicInputPlan_readCount_from
    entry.circuit.inputs {pagedBindings := entry.pagedBindings} inputPlan rfl prefixAccepted
  have names : reads.map Impact.Read.name = (readChunks entry.effects ordinal).flatten.map Prod.fst := by
    have markerNames : reads.map Impact.Read.name =
        (ScalarSourceReadTape.readChunksWithPagedMarkers inputPlan.pagedBindings
          entry.effects inputPlan.reads.length).flatten.map Prod.fst := by
      simpa only [List.map_map, Function.comp_def, readMetadata] using
        congrArg (List.map Prod.fst) metadata
    rw [markerChunks, inputReadCount] at markerNames
    exact markerNames
  constructor
  · apply List.Pairwise.of_map (fun read : Impact.Read => read.name)
    · intro left right different
      exact different
    · rw [names]
      exact List.nodup_iff_pairwise_ne.mp distinctNames
  · intro read member inBase
    have nameMember : read.name ∈ (readChunks entry.effects ordinal).flatten.map Prod.fst := by
      rw [← names]
      exact List.mem_map_of_mem member
    rcases origins read.name nameMember with source | ⟨position, _, generated⟩
    · apply freshDestinations read.name source
      simpa only [initialEffectTypeEnv, List.map_append, List.map_map, Function.comp_def]
        using inBase
    · have notReserved := clear read.name (List.mem_append_left _ inBase)
      rw [generated, ScalarReadNames.absenceName_reserved] at notReserved
      cases notReserved

/-- A satisfying emitted scalar relation and checked execution of its exact
Impact plan authenticate the reads and determine the ordered source successor.
The guard schedule may be empty or explicitly mark every effect unguarded.
For admitted normalized fields and unguarded native input requirements, the
relation groups match the guarded expected observations, while the raw expected
groups match the complete checked VM schedule.
The final equations retain the original source return checks and identify
the decoded Output observation for admitted scalar returns. -/
theorem lowerEntrypoint_checked_state
    (state : List StateDecl) (entry : Entrypoint) (rewrites : Zkir.Rewrites)
    (ctx : EvalContext) (hash : Hash) (implementation : HashAgreement ctx hash)
    (values : EvalEnv) (witness : Assignment) (streams : InputStreams)
    (groups : List (List Scalar)) (json : Lean.Json) (call : NativeRelationJson.ScalarCall)
    (rows : Array Lean.Json) (plan : Impact.Plan)
    (initial : LedgerState) (slots : List NativeState.Slot)
    (native : List NativeState.Op) (final : NativeState.Machine)
    (lowered : Zkir.lowerEntrypoint state entry rewrites = .ok json)
    (decoded : NativeRelationJson.decodeScalarCall json = .ok call)
    (rowsParsed : Native.arrayField json "instructions" = .ok rows)
    (profile : ScalarValidationOpcodeProfile.checkedScalarOpcodeProfile
      rows.toList.zipIdx call.body.instructions = true)
    (satisfies : CircuitSatisfies hash call.body streams witness groups)
    (planAccepted : Impact.lower state (Passes.pruneEntrypoint entry) = .ok plan)
    (inputSchema : ∀ expected,
      Native.expectedEntrypoint state (Passes.pruneEntrypoint entry) = .ok expected →
        ∀ required ∈ expected.rawInputs ++ expected.inputs, required.ty.isForeign = false)
    (inputs : CanonicalInputs entry.circuit values witness)
    (circuitScope : ScalarCircuitAdmission entry.circuit)
    (contextBindings : ctx.pagedBindings = entry.pagedBindings)
    (unguarded : entry.effectGuards.all Option.isNone = true)
    (effectScope : ScalarStateEffects entry.effects)
    (noPagedMapWrites : MapWriteItemsDisjoint entry.pagedBindings entry.effects.zipIdx)
    (availability : ∀ outputs, entry.circuit.run ctx values = .ok outputs →
      ∀ inputPlan, inputPlan.pagedBindings = entry.pagedBindings →
        GenericStateEffectFold.EffectAvailability (entryEffectContext ctx entry) state
          (outputs ++ values, initial)
          inputPlan entry.effects.zipIdx)
    (operands : ∀ effect ∈ entry.effects, ScalarOperands effect)
    (plainReads : ∀ read ∈ plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs),
      read.components = [] ∧ (scalarType? read.ty).isSome = true ∧
        read.ty.validate {poseidon2 := true, stateCells := true, stateMaps := true} = .ok ())
    (guardAdmission : ∀ guard ∈ plan.guards, ScalarExpression guard)
    (admittedState : GenericStateEncoding.AdmittedState state initial slots)
    (evaluated : (do
      let outputs ← entry.circuit.outputs.mapM (evalOutput ctx values)
      let reads ← decodeReads
        (plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs)) witness
      GenericStateOps.evalPlan (entryEffectContext ctx entry)
        ((outputs ++ values) ++ reads) plan) = .ok native)
    (checked : NativeState.run native (GenericStateEncoding.initial slots) = some final) :
    ∃ (outputs readValues finalEnv : EvalEnv) (finalTypes : TypeEnv)
      (next : LedgerState) (finalSlots : List NativeState.Slot) (finalReads : List NativeState.Cell),
      entry.circuit.run ctx values = .ok outputs ∧
      decodeReads (plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs))
        witness = .ok readValues ∧
      ValidatedEffects state (initialEffectTypeEnv entry) entry.effects finalTypes ∧
      runEffectsWithGuardsAndEnv (entryEffectContext ctx entry)
        entry.effects entry.effectGuards (outputs ++ values)
        {initial with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []} =
        .ok (finalEnv, next) ∧
      GenericStateEncoding.encodeState state next = some finalSlots ∧
      final = ⟨[.vector finalSlots], finalReads⟩ ∧
      GenericStatePrefixEnvironment.AgreesOnTypes finalTypes finalEnv
        ((outputs ++ values) ++ readValues) ∧
      ((∀ expected,
        Native.expectedEntrypoint state (Passes.pruneEntrypoint entry) = .ok expected →
          ∀ input ∈ expected.inputs, input.activityGuard = none) →
        (∀ operation ∈ plan.operations, ∀ field ∈ operation.fields, ScalarExpression field) →
        ∃ expected,
          Native.expectedEntrypoint state (Passes.pruneEntrypoint entry) = .ok expected ∧
          Noctium.Verification.RangeDedupAcceptedArray.expectedImpactPayloads
            hash witness expected = some groups ∧
          expected.groups.map (List.map (interpret hash witness)) =
            (NativeState.groups native).map (List.map some)) ∧
      entry.run ctx values initial = (do
        let returned ← Entrypoint.evalReturns (entryEffectContext ctx entry) entry finalEnv
        pure (outputs ++ returned, next)) ∧
      (((∀ output ∈ entry.returns, ∃ _ : ScalarType output.ty, ScalarExpression output.value) →
        ∃ returned, entry.run ctx values initial = .ok (outputs ++ returned, next) ∧
          call.body.returns witness =
            returned.map (fun binding => scalar (valueNumber binding.2)))) ∧
      (∃ aliases, ScalarNormalization.TypedEnvironment hash witness aliases
        ((outputs ++ values) ++ readValues)
        (plan.typeEnvironment (Passes.pruneEntrypoint entry))) := by
  let ep := Passes.pruneEntrypoint entry
  let reset := {initial with
    unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []}
  have resetEq : reset = initial := admittedState.unshielded_frame
  have noPagedPruned : MapWriteItemsDisjoint ep.pagedBindings ep.effects.zipIdx := by
    simpa only [ep, Passes.pruneEntrypoint] using noPagedMapWrites
  obtain ⟨distinctReads, separateReads⟩ :=
    actual_read_name_scope state ep plan planAccepted unguarded effectScope noPagedPruned
  obtain ⟨frame, outputs, readValues, source, readDecoded, base, typedPlan, readBounds, guards, readFresh, frameAccepted⟩ :=
    ScalarSourceFrame.lowerEntrypoint_sourceFrame_and_guards
      state entry rewrites ctx hash implementation values witness streams groups json call rows
      plan lowered decoded rowsParsed profile satisfies planAccepted inputSchema inputs circuitScope
      plainReads separateReads distinctReads guardAdmission
  have evaluatedOutputs := (circuit_run_steps ctx entry.circuit values outputs source).2
  let effectCtx := entryEffectContext ctx ep
  have effectImplementation : HashAgreement effectCtx hash := by
    refine ⟨?_, ?_⟩
    · simpa [effectCtx, entryEffectContext] using implementation.modulus
    · intro domain left right
      simpa [effectCtx, entryEffectContext] using implementation.calls domain left right
  have planEvaluatedEffect :
      GenericStateOps.evalPlan effectCtx
        ((outputs ++ values) ++ readValues) plan = .ok native := by
    have evaluatedEffect : (do
        let outputs ← entry.circuit.outputs.mapM (evalOutput ctx values)
        let reads ← decodeReads
          (plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs)) witness
        GenericStateOps.evalPlan effectCtx ((outputs ++ values) ++ reads) plan) = .ok native := by
      simpa [effectCtx, entryEffectContext, ep, Passes.pruneEntrypoint] using evaluated
    simpa only [evaluatedOutputs, readDecoded, Bind.bind, Except.bind] using evaluatedEffect
  have guardValuesEffect : ∀ guard ∈ plan.guards,
      guard.eval effectCtx
        ((outputs ++ values ++ readValues)) = .ok true := by
    intro guard member
    have evalInvariant := Expr.eval_pagedBindingMaps ctx
      ((outputs ++ values ++ readValues)) ep.pagedBindings ep.pagedBindingsV2 guard
    simpa [effectCtx, entryEffectContext, ep, Passes.pruneEntrypoint] using
      evalInvariant.trans (guards guard member)
  have initialAgreement := GenericStatePrefixEnvironment.initial_from_typed hash witness frame.1
    (initialEffectTypeEnv ep) (outputs ++ values) readValues base
  have scope := GenericStateEffectFold.unguarded_read_scope ep unguarded effectScope
  have readFacts := ScalarEffectReadFacts.lower_read_facts state ep plan (outputs ++ values)
    witness planAccepted scope readFresh
    (fun read member => (plainReads read member).2.2) readBounds
  have encoded : GenericStateEncoding.encodeState state reset = some slots := by
    rw [show GenericStateEncoding.encodeState state reset =
      GenericStateEncoding.encodeState state initial from encoding_clear_unshielded state initial]
    exact admittedState.encoded
  have effectAvailability : ∀ inputPlan,
      inputPlan.pagedBindings = ep.pagedBindings →
      GenericStateEffectFold.EffectAvailability
        effectCtx state
        (outputs ++ values, reset) inputPlan ep.effects.zipIdx := by
    intro inputPlan inputBindings
    have sourceRun : entry.circuit.run ctx values = .ok outputs := source
    have sourceAvailability := availability outputs sourceRun inputPlan (by
      simpa only [ep, Passes.pruneEntrypoint] using inputBindings)
    simpa [effectCtx, entryEffectContext, ep, Passes.pruneEntrypoint, resetEq] using sourceAvailability
  obtain ⟨finalTypes, finalEnv, next, finalSlots, finalReads,
    validated, effects, stateEncoded, layout, agreement, finalComplete⟩ :=
    GenericStateEffectFold.lower_checked_effects effectCtx state ep plan (outputs ++ values)
      readValues witness reset slots native final planAccepted unguarded effectScope operands
      (public_inputs_scalar entry values witness inputs) readDecoded distinctReads readFacts
      noPagedPruned effectAvailability guardValuesEffect
      initialAgreement encoded admittedState.distinctDeclarations admittedState.slotBound
      implementation.modulus planEvaluatedEffect checked
  have sourceEffects :
      runEffectsWithGuardsAndEnv effectCtx entry.effects entry.effectGuards
        (outputs ++ values) reset =
        .ok (finalEnv, next) := by
    simpa [effectCtx, entryEffectContext, ep, Passes.pruneEntrypoint] using effects
  have disclosure : Disclosure.entrypoint entry = .ok () := by
    rw [← Passes.pruneEntrypoint_disclosure]
    exact lower_disclosure state ep plan planAccepted
  have sourceRun :
      entry.run ctx values initial = (do
        let returned ← Entrypoint.evalReturns effectCtx entry finalEnv
        pure (outputs ++ returned, next)) := by
    have installedEffectCtx :
        {({ctx with pagedBindings := entry.pagedBindings}) with
          pagedBindingsV2 := entry.pagedBindingsV2} = effectCtx := by
      simp [effectCtx, entryEffectContext, ep, Passes.pruneEntrypoint]
    unfold Entrypoint.run
    simp only [disclosure, source, Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [installedEffectCtx]
    rw [sourceEffects]
  obtain ⟨expected, expectedAccepted, requirements⟩ :=
    RangeDedupAcceptedEntrypoint.lowerEntrypoint_scalarCall_sourceRequirements
      rewrites lowered decoded rowsParsed profile inputSchema
  obtain ⟨assertions, bounds, _⟩ := requirements satisfies
  have scalarReads := ScalarSourceFrame.plain_scalar_read_scope ep plan (fun read member =>
    ⟨(plainReads read member).1, (plainReads read member).2.1⟩)
  refine ⟨outputs, readValues, finalEnv, finalTypes, next, finalSlots, finalReads, source,
    readDecoded, validated, sourceEffects, stateEncoded, layout, agreement, ?_, sourceRun, ?_,
    ⟨frame.1, typedPlan⟩⟩
  · intro inputGuards fields
    obtain ⟨_, groupExpected, _, acceptedGroups, payloads⟩ :=
      RangeDedupAcceptedEntrypoint.lowerEntrypoint_scalarCall_impactPayloads
        rewrites lowered decoded rowsParsed profile inputSchema inputGuards
    have sameExpected := Except.ok.inj (acceptedGroups.symm.trans expectedAccepted)
    subst groupExpected
    obtain ⟨collectedFrame, collectedBounds, collectedAssertions, normalized, collected,
      boundMembers, assertionMembers⟩ := GenericStateCircuitParts.expectedEntrypoint_operations
        state ep expected plan planAccepted expectedAccepted scalarReads
    have sameFrame := Except.ok.inj (normalized.symm.trans frameAccepted)
    subst collectedFrame
    have supported := GenericStateOps.evalPlan_supported effectCtx
      ((outputs ++ values) ++ readValues) plan native planEvaluatedEffect
    obtain ⟨schedule, scheduleEvaluated, nativeGroups⟩ :=
      ScalarImpactOperationMeaning.collectPlan_scalar_schedule
        state ep plan planAccepted effectCtx hash effectImplementation witness frame.1
        ((outputs ++ values) ++ readValues) typedPlan
        frame.2.1 expected.groups collectedBounds collectedAssertions supported fields
        (fun bound member => bounds bound (boundMembers bound member))
        (fun term member => assertions term (assertionMembers term member)) collected
    have scheduleExact := Except.ok.inj (scheduleEvaluated.symm.trans planEvaluatedEffect)
    subst schedule
    exact ⟨expected, expectedAccepted, payloads satisfies, nativeGroups⟩
  · intro scalarReturns
    obtain ⟨returnExpected, acceptedReturns, observations⟩ :=
      RangeDedupAcceptedEntrypoint.lowerEntrypoint_scalarCall_returnValues
        rewrites lowered decoded rowsParsed profile inputSchema
    have sameExpected := Except.ok.inj (acceptedReturns.symm.trans expectedAccepted)
    subst returnExpected
    obtain ⟨returnFrame, normalized, frameChecked, normalizedReturns, returnTerms,
      boundMembers, assertionMembers⟩ :=
      GenericStateCircuitParts.expectedEntrypoint_scalar_returns
        state ep expected plan planAccepted expectedAccepted scalarReads
        (fun output member => by
          obtain ⟨support, _⟩ := scalarReturns output member
          exact ⟨support⟩)
    have sameFrame := Except.ok.inj (frameChecked.symm.trans frameAccepted)
    subst returnFrame
    obtain ⟨validatedTypes, returnChain, checkedReturns⟩ :=
      GenericStateEffectValidation.lower_validated_effects_and_returns
        state ep plan planAccepted effectScope
    have sameTypes := ValidatedEffects.final_unique returnChain validated
    subst validatedTypes
    have validReturns : ∀ output ∈ entry.returns,
        output.value.validate Capabilities.scalarFragment finalTypes = .ok () := by
      intro output member
      rw [Capabilities.scalarFragment, ← GenericStateCaps.expr_validate_source_crypto]
      exact checkedReturns output member
    have typedFinal : TypedEnvironment hash witness frame.1
        ((outputs ++ values) ++ readValues) finalTypes := by
      refine ⟨typedPlan.aliases, finalComplete ?_⟩
      intro name ty lookup
      obtain ⟨raw, value, found, typed⟩ := base.complete name ty lookup
      exact ⟨raw, value, by rw [List.lookup_append, found]; rfl, typed⟩
    obtain ⟨returned, returnEvaluation, returnMeaning⟩ :=
      ScalarReturnSoundness.normalized_scalar_return_values
        effectCtx entry hash effectImplementation witness frame.1 finalEnv
        ((outputs ++ values) ++ readValues)
        finalTypes typedFinal agreement entry.returns normalized
        (fun output member => by
          obtain ⟨support, _⟩ := scalarReturns output member
          exact ⟨support⟩)
        (fun output member => (scalarReturns output member).choose_spec)
        validReturns normalizedReturns
        (fun bound member => bounds bound (boundMembers bound member))
        (fun term member => assertions term (assertionMembers term member))
    have runReturns : Entrypoint.evalReturns effectCtx entry finalEnv = .ok returned :=
      returnEvaluation
    refine ⟨returned, ?_, ?_⟩
    · simp [sourceRun, runReturns, Bind.bind, Except.bind, Pure.pure, Except.pure]
    · have observed := observations satisfies
      rw [returnTerms, List.map_map] at observed
      have exactReturns := observed.symm.trans returnMeaning
      have fields := congrArg (List.map (fun value : Option Scalar => value.getD zero)) exactReturns
      simpa [List.map_map, Function.comp_def] using fields

end Noctium.Verification.ScalarStateSoundness
