import Noctium.Verification.ScalarCellCallNativeRun
import Noctium.Verification.ScalarCellSoundnessRequirements
import Noctium.Verification.ScalarCellSoundnessScope
import Noctium.Verification.ScalarStateSoundness

namespace Noctium.Verification.ScalarCellNativeTranscript

open Lean Backend NativeRelation NativeRelationJson NativeState ScalarNormalization
open GenericStateEffectValidation GenericStateInputValues
open GenericStatePrefixEnvironment
open ScalarLowering ScalarWitnessConstruction ScalarLedgerWitnessPreflight
open ScalarCellSourceReads
open ScalarValidationOpcodeProfile (checkedScalarOpcodeProfile)

private def entryEffectContext (ctx : EvalContext) (entry : Entrypoint) : EvalContext :=
  {({ctx with pagedBindings := entry.pagedBindings}) with
    pagedBindingsV2 := entry.pagedBindingsV2}

private theorem transcript_bind_ok {α β : Type} {first : Except String α}
    {next : α → Except String β} {result : β} :
    (first >>= next) = .ok result ↔ ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

private theorem cell_effect_availability_of_fold (ctx : EvalContext)
    (state : List StateDecl) {items : List (Effect × Nat)}
    (cellScope : ∀ item ∈ items,
      GenericStateCellAdmission.ScalarCellEffect state item.1)
    (frame final : SourceEffects.Frame) (before : Impact.Plan)
    (success : SourceEffects.fold ctx (items.map Prod.fst) frame = .ok final) :
    GenericStateEffectFold.EffectAvailability ctx state frame before items := by
  induction items generalizing frame final before with
  | nil => exact True.intro
  | cons item rest ih =>
    cases item with
    | mk effect index =>
      change SourceEffects.fold ctx (effect :: List.map Prod.fst rest) frame = .ok final at success
      rw [SourceEffects.fold_cons] at success
      obtain ⟨middle, first, later⟩ := transcript_bind_ok.mp success
      have tailScope : ∀ next ∈ rest,
          GenericStateCellAdmission.ScalarCellEffect state next.1 := by
        intro next member
        exact cellScope next (List.mem_cons_of_mem (effect, index) member)
      have tailAvailability : ∀ nextFrame nextPlan,
          SourceEffects.step ctx effect frame = .ok nextFrame →
          Impact.appendEffectWithActivity state effect none before = .ok nextPlan →
          GenericStateEffectFold.EffectAvailability ctx state nextFrame nextPlan rest := by
        intro nextFrame nextPlan step _
        have sameFrame : nextFrame = middle := Except.ok.inj (step.symm.trans first)
        subst nextFrame
        exact ih tailScope middle final nextPlan later
      have headScope : GenericStateCellAdmission.ScalarCellEffect state effect :=
        cellScope (effect, index) (by simp)
      cases headScope with
      | readCell name destination ty _ _ =>
        have readAvailable : GenericStateEffectStep.SourceReadAvailable ctx frame.2
            (.readCell name destination ty) :=
          GenericStateReadAuthentication.sourceStep_readCell_available ctx frame.1 frame.2
            name destination ty middle first
        have writeAvailable : GenericStateEffectStep.SourceWriteAvailable ctx frame.2 before
            (.readCell name destination ty) := by
          trivial
        exact ⟨readAvailable, writeAvailable, tailAvailability⟩
      | writeCell name ty value _ _ =>
        have readAvailable : GenericStateEffectStep.SourceReadAvailable ctx frame.2
            (.writeCell name ty value) := by
          trivial
        have singletonSuccess : ∃ finalEnv finalState,
            runEffectsWithEnv ctx [.writeCell name ty value] frame.1 frame.2 =
              .ok (finalEnv, finalState) := by
          exact ⟨middle.1, middle.2, by simpa [SourceEffects.step] using first⟩
        have unbound := runEffectsWithEnv_singleton_writeCell_success_unboundTarget
          ctx frame.1 frame.2 name ty value singletonSuccess
        have v2Unbound := runEffectsWithEnv_singleton_writeCell_success_v2Unbound
          ctx frame.1 frame.2 name ty value singletonSuccess
        have writeAvailable : GenericStateEffectStep.SourceWriteAvailable ctx frame.2 before
            (.writeCell name ty value) := by
          exact ⟨unbound, v2Unbound⟩
        exact ⟨readAvailable, writeAvailable, tailAvailability⟩

/-- From a successful admitted unguarded scalar-cell call, construct a
satisfying witness for the decoded default ZKIR and run the accepted Impact
plan in the VM model. Its ordered groups match the circuit, and its encoded
successor and decoded circuit returns match the original source call. -/
theorem lowerEntrypoint_checked_native_transcript
    (ctx : EvalContext) (hash : Hash) (implementation : HashAgreement ctx hash)
    (declarations : List StateDecl) (entry : Entrypoint) (plan : Impact.Plan)
    (values result : EvalEnv) (initial next : LedgerState)
    (inputs : NativeRelation.Assignment) (initialSlots : List Slot)
    {json : Json} {call : ScalarCall}
    (lowered : Zkir.lowerEntrypoint declarations entry = .ok json)
    (decoded : decodeScalarCall json = .ok call)
    (planAccepted : Impact.lower declarations (Passes.pruneEntrypoint entry) = .ok plan)
    (profile : checkedScalarOpcodeProfile
      (defaultEntrypointRows entry plan).toList.zipIdx call.body.instructions = true)
    (admittedInputs : CanonicalInputs entry.circuit values inputs)
    (circuitAdmission : ScalarCircuitAdmission entry.circuit)
    (returnScope : ∀ output ∈ entry.returns,
      ∃ _ : ScalarType output.ty, ScalarExpression output.value)
    (unguarded : entry.effectGuards = [])
    (cellScope : ScalarCellEffects declarations entry.effects)
    (cellOperands : ∀ effect ∈ entry.effects, ScalarCellOperand effect)
    (admittedState : GenericStateEncoding.AdmittedState declarations initial initialSlots)
    (contextBindings : ctx.pagedBindings = entry.pagedBindings)
    (success : entry.run ctx values initial = .ok (result, next)) :
    ∃ expected outputs finalEnv entries witness readValues native finalSlots
      stateFinalTypes returned,
      Native.expectedEntrypoint declarations (Passes.pruneEntrypoint entry) = .ok expected ∧
      entry.circuit.run ctx values = .ok outputs ∧
      sourceReadInputs (entryEffectContext ctx entry) entry.effects
        (Impact.publicInputReadCount entry.circuit.inputs)
        (outputs ++ values,
          {initial with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []}) =
        .ok (entries, (finalEnv, next)) ∧
      (∀ input ∈ entry.circuit.inputs,
        witness ("%input_" ++ input.name) = inputs ("%input_" ++ input.name)) ∧
      CircuitSatisfies hash call.body
        ⟨ScalarValidatedProgram.inputValues expected .public
            (ScalarCellWitnessReadSeed.seedReadValues inputs entries),
          ScalarValidatedProgram.inputValues expected .private
            (ScalarCellWitnessReadSeed.seedReadValues inputs entries)⟩
        witness (call.body.groups witness) ∧
      call.arguments.map witness = expected.rawInputs.map
        (fun input => ScalarCellWitnessReadSeed.seedReadValues inputs entries input.identifier) ∧
      decodeReads (plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs))
        witness = .ok readValues ∧
      GenericStateOps.evalPlan (entryEffectContext ctx entry)
        ((outputs ++ values) ++ readValues) plan = .ok native ∧
      NativeState.run native (GenericStateEncoding.initial initialSlots) =
        some ⟨[.vector finalSlots],
          ScalarCellNativePublicPrefix.sourcePublicCells entry.circuit.inputs inputs ++
            ScalarCellNativeTrace.tapeCells entries⟩ ∧
      ValidatedEffects declarations
        (initialEffectTypeEnv (Passes.pruneEntrypoint entry)) entry.effects stateFinalTypes ∧
      runEffectsWithGuardsAndEnv (entryEffectContext ctx entry)
        entry.effects entry.effectGuards (outputs ++ values)
        {initial with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []} =
        .ok (finalEnv, next) ∧
      GenericStatePrefixEnvironment.AgreesOnTypes stateFinalTypes finalEnv
        ((outputs ++ values) ++ readValues) ∧
      GenericStateEncoding.encodeState declarations next = some finalSlots ∧
      Noctium.Verification.RangeDedupAcceptedArray.expectedImpactPayloads
        hash witness expected = some (call.body.groups witness) ∧
      expected.groups.map (List.map (interpret hash witness)) =
        (NativeState.groups native).map (List.map some) ∧
      Entrypoint.evalReturns (entryEffectContext ctx entry) entry finalEnv = .ok returned ∧
      result = outputs ++ returned ∧
      call.body.returns witness = returned.map (fun binding => scalar (valueNumber binding.2)) ∧
      ∃ aliases, TypedEnvironment hash witness aliases
        ((outputs ++ values) ++ readValues)
        (plan.typeEnvironment (Passes.pruneEntrypoint entry)) := by
  have requirements (expected : Native.Expected)
      (accepted : Native.expectedEntrypoint declarations (Passes.pruneEntrypoint entry) =
        .ok expected) :=
    ScalarCellSoundnessRequirements.accepted_scalar_cell_soundness_requirements
      declarations entry plan expected values inputs planAccepted accepted admittedInputs
      unguarded cellScope
  obtain ⟨effectScope, effectOperands, plainReads⟩ :=
    ScalarCellSoundnessScope.lowerEntrypoint_premises declarations entry plan planAccepted
      unguarded cellScope cellOperands
  have compatible := ScalarCellPublicFields.canonical_inputs_scalar_compatible
    entry.circuit values inputs admittedInputs
  have admittedPlan := ScalarCellPlanAdmission.lower_admission declarations
    (Passes.pruneEntrypoint entry) plan planAccepted unguarded compatible cellScope
    cellOperands returnScope
  obtain ⟨jsonPlan, _, planFromJson, _, _, actualRows⟩ :=
    Zkir.lowerEntrypoint_validation_and_instructions declarations entry json lowered
  have samePlan := Except.ok.inj (planFromJson.symm.trans planAccepted)
  cases samePlan
  have rowsParsed : Native.arrayField json "instructions" =
      .ok (defaultEntrypointRows entry plan) := by
    simpa [defaultEntrypointRows] using actualRows
  let rows := defaultEntrypointRows entry plan
  obtain ⟨expected, outputs, finalEnv, entries, witness, readValues, native, finalSlots,
      expectedAccepted, circuitRun, sourceTape, bindings, satisfies, arguments,
      readDecoded, planEvaluated, stateEncoded, nativeRun⟩ :=
    ScalarCellNativeTrace.lowerEntrypoint_construct_scalar_cell_execution
      ctx hash implementation declarations entry plan values result initial next inputs initialSlots
      lowered decoded planAccepted profile admittedInputs circuitAdmission returnScope
      unguarded cellScope cellOperands admittedState success
  have witnessInputs : CanonicalInputs entry.circuit values witness := by
    refine ⟨admittedInputs.unique, admittedInputs.declared, admittedInputs.complete, ?_⟩
    intro input member value found canonical
    rw [bindings input member]
    exact admittedInputs.binding input member value found canonical
  have unguardedAll : entry.effectGuards.all Option.isNone = true := by
    simp [unguarded]
  have outputEvaluation : entry.circuit.outputs.mapM (evalOutput ctx values) = .ok outputs :=
    (circuit_run_steps ctx entry.circuit values outputs circuitRun).2
  let effectCtx := entryEffectContext ctx entry
  have sourceTapeCtx : sourceReadInputs effectCtx entry.effects
      (Impact.publicInputReadCount entry.circuit.inputs)
      (outputs ++ values,
        {initial with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []}) =
        .ok (entries, (finalEnv, next)) := by
    have installedTape := sourceTape
    change sourceReadInputs effectCtx entry.effects
      (Impact.publicInputReadCount entry.circuit.inputs)
      (outputs ++ values,
        {initial with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []}) =
      .ok (entries, (finalEnv, next)) at installedTape
    exact installedTape
  have planEvaluatedEffectCtx := planEvaluated
  change GenericStateOps.evalPlan effectCtx ((outputs ++ values) ++ readValues) plan = .ok native
      at planEvaluatedEffectCtx
  have planEvaluatedRight :
      GenericStateOps.evalPlan effectCtx (outputs ++ (values ++ readValues)) plan = .ok native := by
    simpa [List.append_assoc] using planEvaluatedEffectCtx
  have evaluated : (do
      let outputs ← entry.circuit.outputs.mapM (evalOutput ctx values)
      let reads ← decodeReads
        (plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs)) witness
      GenericStateOps.evalPlan effectCtx ((outputs ++ values) ++ reads) plan) = .ok native := by
    simp [outputEvaluation, readDecoded, planEvaluatedRight, Bind.bind, Except.bind]
  have noPagedMapWrites : GenericStateCheckedReadTrace.MapWriteItemsDisjoint
      entry.pagedBindings entry.effects.zipIdx := by
    intro effect member
    have effectMember : effect ∈ entry.effects := by
      simpa only [List.zipIdx_map_fst] using member
    cases cellScope effect effectMember <;>
      simp [GenericStateCheckedReadTrace.MapWriteTargetDisjoint,
        GuardedEffectPrefix.ReadTraceNoPagedMapWrite]
  let reset : LedgerState := {initial with
    unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []}
  have sourceFold : SourceEffects.fold effectCtx entry.effects
      (outputs ++ values, reset) = .ok (finalEnv, next) :=
    ScalarCellSourceReads.sourceReadInputs_frame effectCtx entry.effects
      (Impact.publicInputReadCount entry.circuit.inputs)
      (outputs ++ values, reset) (finalEnv, next) entries sourceTape
  have resetEq : reset = initial := admittedState.unshielded_frame
  have sourceFoldInitial : SourceEffects.fold effectCtx entry.effects
      (outputs ++ values, initial) = .ok (finalEnv, next) := by
    rw [← resetEq]
    exact sourceFold
  have sourceFoldIndexed : SourceEffects.fold effectCtx
      (entry.effects.zipIdx.map Prod.fst) (outputs ++ values, initial) = .ok (finalEnv, next) := by
    simpa only [List.zipIdx_map_fst] using sourceFoldInitial
  have indexedCellScope : ∀ item ∈ entry.effects.zipIdx,
      GenericStateCellAdmission.ScalarCellEffect declarations item.1 := by
    intro item member
    apply cellScope item.1
    have effectMember : item.1 ∈ (entry.effects.zipIdx).map Prod.fst :=
      List.mem_map_of_mem member
    simpa only [List.zipIdx_map_fst] using effectMember
  have availability : ∀ stateOutputs,
      entry.circuit.run ctx values = .ok stateOutputs →
      ∀ inputPlan, inputPlan.pagedBindings = entry.pagedBindings →
        GenericStateEffectFold.EffectAvailability effectCtx declarations
          (stateOutputs ++ values, initial) inputPlan entry.effects.zipIdx := by
    intro stateOutputs sourceCircuit inputPlan _inputBindings
    have sameOutputs : stateOutputs = outputs := Except.ok.inj (sourceCircuit.symm.trans circuitRun)
    subst stateOutputs
    exact cell_effect_availability_of_fold effectCtx declarations indexedCellScope
      (outputs ++ values, initial) (finalEnv, next) inputPlan sourceFoldIndexed
  let final : NativeState.Machine := ⟨[.vector finalSlots],
    ScalarCellNativePublicPrefix.sourcePublicCells entry.circuit.inputs inputs ++
      ScalarCellNativeTrace.tapeCells entries⟩
  have checked : NativeState.run native (GenericStateEncoding.initial initialSlots) = some final :=
    nativeRun
  obtain ⟨stateOutputs, stateReads, stateFinalEnv, stateFinalTypes, stateNext,
      stateFinalSlots, stateFinalReads, stateCircuitRun, stateReadDecoded,
      effectsValidated, effectsEvaluated, _, _, agreement,
      groupExact, sourceRun, returnExact, typedEnvironment⟩ :=
    ScalarStateSoundness.lowerEntrypoint_checked_state
      declarations entry .disabled ctx hash implementation values witness
      ⟨ScalarValidatedProgram.inputValues expected .public
          (ScalarCellWitnessReadSeed.seedReadValues inputs entries),
        ScalarValidatedProgram.inputValues expected .private
          (ScalarCellWitnessReadSeed.seedReadValues inputs entries)⟩
      (call.body.groups witness) json call rows plan initial initialSlots native final
      lowered decoded rowsParsed profile satisfies planAccepted
      (fun expected accepted => (requirements expected accepted).1) witnessInputs
      circuitAdmission contextBindings unguardedAll effectScope noPagedMapWrites availability
      effectOperands plainReads admittedPlan.planGuards admittedState evaluated checked
  have sameOutputs : stateOutputs = outputs := Except.ok.inj (stateCircuitRun.symm.trans circuitRun)
  subst stateOutputs
  have sameReads : stateReads = readValues := Except.ok.inj (stateReadDecoded.symm.trans readDecoded)
  subst stateReads
  obtain ⟨groupExpected, acceptedGroups, guardedGroups, rawGroups⟩ :=
    groupExact (fun expected accepted => (requirements expected accepted).2)
      (ScalarCellPlanAdmission.admitted_operation_fields admittedPlan)
  have sameExpected := Except.ok.inj (acceptedGroups.symm.trans expectedAccepted)
  subst groupExpected
  obtain ⟨returned, returnedRun, returnedExact⟩ := returnExact returnScope
  have resultStateEq : (outputs ++ returned, stateNext) = (result, next) :=
    Except.ok.inj (returnedRun.symm.trans success)
  have resultShape : result = outputs ++ returned := by
    exact (congrArg Prod.fst resultStateEq).symm
  have nextShape : stateNext = next := congrArg Prod.snd resultStateEq
  subst stateNext
  have sourceFold := ScalarCellSourceReads.sourceReadInputs_frame effectCtx entry.effects
    (Impact.publicInputReadCount entry.circuit.inputs)
    (outputs ++ values,
      {initial with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []})
    (finalEnv, next) entries sourceTapeCtx
  have sourceEffects : runEffectsWithGuardsAndEnv effectCtx entry.effects entry.effectGuards
      (outputs ++ values)
      {initial with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []} =
      .ok (finalEnv, next) := by
    simpa [unguarded, runEffectsWithGuardsAndEnv, SourceEffects.runEffectsWithEnv_eq_fold]
      using sourceFold
  have sameSourceFrame : (stateFinalEnv, next) = (finalEnv, next) :=
    Except.ok.inj (effectsEvaluated.symm.trans sourceEffects)
  have envEq : stateFinalEnv = finalEnv := congrArg Prod.fst sameSourceFrame
  subst stateFinalEnv
  have returnedEvaluation : Entrypoint.evalReturns effectCtx entry finalEnv = .ok returned := by
    have sourceRunEffectCtx := sourceRun
    change entry.run ctx values initial = (do
      let returned ← Entrypoint.evalReturns effectCtx entry finalEnv
      pure (outputs ++ returned, next)) at sourceRunEffectCtx
    rw [sourceRunEffectCtx] at returnedRun
    cases evalReturnsResult : Entrypoint.evalReturns effectCtx entry finalEnv with
    | error message => simp [evalReturnsResult, Bind.bind, Except.bind] at returnedRun
    | ok sourceValues =>
      have pairEq : (outputs ++ sourceValues, next) = (outputs ++ returned, next) := by
        simpa [evalReturnsResult, Bind.bind, Except.bind, Pure.pure, Except.pure]
          using returnedRun
      have returnsEq : sourceValues = returned := by
        apply List.append_cancel_left
        exact congrArg Prod.fst pairEq
      simp [returnsEq]
  have planEvaluatedCtx : GenericStateOps.evalPlan effectCtx
      ((outputs ++ values) ++ readValues) plan = .ok native := by
    simpa [List.append_assoc] using planEvaluatedRight
  exact ⟨expected, outputs, finalEnv, entries, witness, readValues, native, finalSlots,
    stateFinalTypes, returned, expectedAccepted, circuitRun, sourceTapeCtx, bindings,
    satisfies, arguments,
    readDecoded, planEvaluatedCtx, nativeRun, effectsValidated, effectsEvaluated,
    agreement, stateEncoded, guardedGroups, rawGroups, returnedEvaluation,
    resultShape, returnedExact, typedEnvironment⟩

end Noctium.Verification.ScalarCellNativeTranscript
