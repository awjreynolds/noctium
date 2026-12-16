import Noctium.Verification.GenericStateConverseEffectFold
import Noctium.Verification.GenericStateConverseCheckedPlan
import Noctium.Verification.GenericStateConversePublicPrefix
import Noctium.Verification.GuardedScalarWitness
import Noctium.Verification.GuardedVmReadTranscript
import Noctium.Verification.GuardedPlanAssertions

namespace Noctium.Verification.GenericStateConverseNativeTrace

open Backend NativeRelation ScalarNormalization NativeState
open GenericStateEffectValidation GenericStateCheckedReadTrace
open ScalarCellWitnessReadSeed (seedReadValues)
open ScalarGuardedPlanAdmission (ScalarEffect)

private def entryEffectContext (ctx : EvalContext) (entrypoint : Entrypoint) : EvalContext :=
  {ctx with pagedBindings := entrypoint.pagedBindings, pagedBindingsV2 := entrypoint.pagedBindingsV2}

private theorem expression_eval_entrypointBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding)
    (bindingsV2 : List PagedOpaqueV2Binding) (env : EvalEnv) {ty : Ty}
    (expression : Expr ty) :
    expression.eval {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env = expression.eval ctx env := by
  exact Expr.eval_pagedBindingMaps ctx env bindings bindingsV2 expression

private theorem runConstraints_entrypointBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding)
    (bindingsV2 : List PagedOpaqueV2Binding) (env : EvalEnv) (conditions : List (Expr .bool)) :
    runConstraints {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env conditions =
      runConstraints ctx env conditions := by
  induction conditions with
  | nil => rfl
  | cons condition rest ih =>
    have head := expression_eval_entrypointBindings ctx bindings bindingsV2 env condition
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
      simp [evalOutput, expression_eval_entrypointBindings]
    simp [List.mapM_cons, head, ih]

private theorem evalAligned_entrypointBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding)
    (bindingsV2 : List PagedOpaqueV2Binding) (env : EvalEnv) (aligned : Impact.Aligned) :
    GenericStateOps.evalAligned {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env aligned =
      GenericStateOps.evalAligned ctx env aligned := by
  cases aligned with
  | field expression => simp [GenericStateOps.evalAligned, expression_eval_entrypointBindings]
  | bit value => rfl
  | bitExpr expression => simp [GenericStateOps.evalAligned, expression_eval_entrypointBindings]
  | _ => simp [GenericStateOps.evalAligned]

private theorem evalOp_entrypointBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding)
    (bindingsV2 : List PagedOpaqueV2Binding) (env : EvalEnv) (operation : Impact.Op) :
    GenericStateOps.evalOp {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env operation =
      GenericStateOps.evalOp ctx env operation := by
  cases operation with
  | mapIndex slot key => cases key <;>
      simp [GenericStateOps.evalOp, GenericStateOps.evalAligned,
        expression_eval_entrypointBindings]
  | push aligned storage =>
      simp [GenericStateOps.evalOp, evalAligned_entrypointBindings]
  | popeq aligned => simp [GenericStateOps.evalOp, evalAligned_entrypointBindings]
  | _ => simp [GenericStateOps.evalOp]

private theorem evalOps_entrypointBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding)
    (bindingsV2 : List PagedOpaqueV2Binding) (env : EvalEnv) (operations : List Impact.Op) :
    operations.mapM (GenericStateOps.evalOp {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env) =
      operations.mapM (GenericStateOps.evalOp ctx env) := by
  induction operations with
  | nil => rfl
  | cons operation rest ih =>
      simp only [List.mapM_cons, evalOp_entrypointBindings, ih]

private theorem circuit_run_entrypointBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding)
    (bindingsV2 : List PagedOpaqueV2Binding) (circuit : Circuit) (env result : EvalEnv)
    (inputs : Assignment) (modulus : ctx.modulus = Field.modulus)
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

/-- A successful source call constructs the ordered scalar read lanes and a
checked run of its actual emitted guarded plan. The final native root encodes
the source successor. -/
theorem source_call_native_trace (state : List StateDecl)
    (sourceEntry : Entrypoint) (plan : Impact.Plan)
    (ctx : EvalContext) (values result : EvalEnv)
    (inputs : Assignment) (initial next : LedgerState) (slots : List Slot)
    (admittedInputs : CanonicalInputs sourceEntry.circuit values inputs)
    (admittedState : GenericStateEncoding.AdmittedState state initial slots)
    (lowered : Impact.lower state (Passes.pruneEntrypoint sourceEntry) = .ok plan)
    (effects : ∀ effect ∈ sourceEntry.effects, ScalarEffect state effect)
    (modulus : ctx.modulus = Field.modulus)
    (success : sourceEntry.run ctx values initial = .ok (result, next)) :
    let cutoff := Impact.publicInputReadCount sourceEntry.circuit.inputs
    let reads := plan.reads.drop cutoff
    let effectCtx := (entryEffectContext ctx (Passes.pruneEntrypoint sourceEntry))
    ∃ outputs finalEnv returned records readValues finalSlots finalReads,
      sourceEntry.circuit.run ctx values = .ok outputs ∧
      sourceEntry.evalReturns effectCtx finalEnv = .ok returned ∧ result = outputs ++ returned ∧
      ScalarSourceReadTape.sourceReadInputsWithPagedMarkers effectCtx
        (Passes.pruneEntrypoint sourceEntry).effectGuards
        (Passes.pruneEntrypoint sourceEntry).pagedBindings
        (Passes.pruneEntrypoint sourceEntry).effects.zipIdx cutoff
        (outputs ++ values,
          {initial with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []}) =
        .ok (records, (finalEnv, next)) ∧
      reads.map readMetadata = (records.map Prod.fst).map readMetadata ∧
      (∀ record ∈ records, ScalarCellSourceReads.CanonicalReadRecord record) ∧
      (∀ input ∈ sourceEntry.circuit.inputs,
        seedReadValues inputs records ("%input_" ++ input.name) = inputs ("%input_" ++ input.name)) ∧
      GenericStateInputValues.decodeReads reads (seedReadValues inputs records) = .ok readValues ∧
      GenericStateCheckedSchedule.CheckedPlan effectCtx (Passes.pruneEntrypoint sourceEntry)
        plan values (seedReadValues inputs records) slots ⟨[.vector finalSlots], finalReads⟩ ∧
      GenericStateEncoding.encodeState state next = some finalSlots ∧
      (sourceEntry.effectGuards.all Option.isNone = _root_.Bool.true →
        ∀ assertion ∈ plan.guards,
          assertion.eval effectCtx ((outputs ++ values) ++ readValues) = .ok _root_.Bool.true) := by
  let ep := Passes.pruneEntrypoint sourceEntry
  let effectCtx := {ctx with pagedBindings := ep.pagedBindings, pagedBindingsV2 := ep.pagedBindingsV2}
  have noEpBindings := GenericStateAcceptedSoundness.lower_no_paged_bindings
    state ep plan lowered
  obtain ⟨outputs, finalEnv, returned, records, readValues, circuit, returns, resultShape,
    recorded, metadata, preserved, decoded, _⟩ :=
    GenericStateConverseSource.source_assignment_of_entry_run ctx state sourceEntry plan
      values result initial next slots inputs lowered effects admittedState modulus success
  have canonical := (ScalarSourceReadTape.sourceReadInputsWithPagedMarkers_sound effectCtx
    ep.effectGuards ep.pagedBindings ep.effects.zipIdx
    (Impact.publicInputReadCount sourceEntry.circuit.inputs) _
    (finalEnv, next) records recorded).2.2
  have prunedRun : ep.circuit.run ctx values = .ok outputs := by
    simpa only [ep, Passes.pruneEntrypoint, Passes.pruneCircuit_run] using circuit
  have prunedInputs : CanonicalInputs ep.circuit values inputs := by
    exact ⟨admittedInputs.unique, admittedInputs.declared, admittedInputs.complete,
      admittedInputs.binding⟩
  have prunedRunEffectCtx : ep.circuit.run effectCtx values = .ok outputs := by
    exact circuit_run_entrypointBindings ctx ep.pagedBindings ep.pagedBindingsV2 ep.circuit values outputs inputs modulus
      prunedInputs prunedRun
  have circuitValid := lower_circuit_validated_source state ep plan lowered
  rw [GenericStateCaps.circuit_validate_source_crypto] at circuitValid
  have scope := ScalarGuardedActivityAdmission.lower_guarded_scalar_read_scope
    state ep plan lowered effects
  have scalarEffects := ScalarGuardedActivityAdmission.scalar_state_effects_of_admitted
    state ep.effects effects
  obtain ⟨finalTypes, validated, _⟩ :=
    lower_validated_guarded_effects_and_returns state ep plan lowered scalarEffects
  let descriptors := plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)
  obtain ⟨_, fresh, distinct⟩ :=
    ScalarGuardedReadAdmission.lower_read_admission state ep plan lowered effects
  have freshTypes : ∀ descriptor ∈ descriptors, descriptor.name ∉ (initialEffectTypeEnv ep).map Prod.fst := by
    simpa only [initialEffectTypeEnv, List.map_append, List.map_map, Function.comp_def] using fresh
  have namesDistinct : (descriptors.map (·.name)).Nodup :=
    List.nodup_iff_pairwise_ne.mpr
      (List.Pairwise.map (fun descriptor : Impact.Read => descriptor.name)
        (fun _ _ different => different) distinct)
  obtain ⟨initialAgrees, _, candidates⟩ :=
    ScalarCellEffectEvaluation.call_candidate_scope ctx ep values outputs readValues inputs
      descriptors records prunedInputs circuitValid prunedRun metadata canonical namesDistinct
      freshTypes decoded
  obtain ⟨_, inputPlan, publicNative, publicCells, _, prefixAccepted, _,
    prefixEval, _, prefixRun⟩ :=
    GenericStateConversePublicPrefix.source_public_prefix state ep plan ctx values outputs
      readValues inputs [.vector slots] [] lowered prunedInputs prunedRun modulus
  have prefixAcceptedEmpty : Impact.publicInputPlan ep.circuit.inputs {} = .ok inputPlan := by
    simpa [noEpBindings] using prefixAccepted
  have inputPlanBindings : inputPlan.pagedBindings = ep.pagedBindings := by
    simpa using Impact.publicInputPlan_pagedBindings ep.circuit.inputs
      {pagedBindings := ep.pagedBindings} inputPlan prefixAccepted
  have publicPrefixEval : inputPlan.operations.mapM
      (GenericStateOps.evalOp effectCtx ((outputs ++ values) ++ readValues)) = .ok publicNative := by
    rw [show inputPlan.operations.mapM
        (GenericStateOps.evalOp effectCtx ((outputs ++ values) ++ readValues)) =
      inputPlan.operations.mapM
        (GenericStateOps.evalOp ctx ((outputs ++ values) ++ readValues)) by
          simpa [effectCtx] using evalOps_entrypointBindings ctx ep.pagedBindings ep.pagedBindingsV2
            ((outputs ++ values) ++ readValues) inputPlan.operations]
    exact prefixEval
  obtain ⟨offsets, chunkPrefix, chunks, _, chunkPrefixAccepted, compiled, _⟩ :=
    GuardedPlanActivity.lower_field_guards state ep plan lowered scope
  have prefixEq := Except.ok.inj (chunkPrefixAccepted.symm.trans prefixAccepted)
  subst chunkPrefix
  have admittedItems : ∀ item ∈ ep.effects.zipIdx, ScalarEffect state item.1 := by
    intro item present
    apply effects
    change item.1 ∈ ep.effects
    rw [← List.zipIdx_map_fst 0 ep.effects]
    exact List.mem_map_of_mem present
  obtain ⟨groups, finalSlots, finalReads, evaluated, trace, encoded, _, assertions⟩ :=
    GenericStateConverseEffectFold.source_effects_native effectCtx state ep ep.effects.zipIdx
      (initialEffectTypeEnv ep) finalTypes _ (finalEnv, next)
      (Impact.publicInputReadCount ep.circuit.inputs) records ((outputs ++ values) ++ readValues)
      slots publicCells inputPlan plan offsets chunks validated compiled admittedItems scope
      rfl inputPlanBindings
      (GenericStateAdmissionPrefix.publicInputPlan_readCount ep.circuit.inputs inputPlan
        prefixAcceptedEmpty).symm recorded candidates initialAgrees admittedState.encoded
      admittedState.distinctDeclarations admittedState.slotBound modulus
  have checked := GenericStateConverseCheckedPlan.checked_of_constructed_trace state ep plan effectCtx
    values (seedReadValues inputs records) outputs readValues slots
    ⟨[.vector finalSlots], finalReads⟩ offsets inputPlan chunks publicNative groups publicCells
    scope prunedRunEffectCtx decoded prefixAcceptedEmpty compiled publicPrefixEval evaluated
    prefixRun trace
  refine ⟨outputs, finalEnv, returned, records, readValues, finalSlots, finalReads,
    circuit, returns, resultShape, recorded, metadata, canonical, preserved, decoded,
    checked, encoded, ?_⟩
  intro alwaysActive
  apply assertions alwaysActive
  · exact (GenericStateAdmissionPrefix.publicInputPlan_readCount ep.circuit.inputs
      inputPlan prefixAcceptedEmpty).symm
  · rw [Impact.publicInputPlan_guards ep.circuit.inputs
      {pagedBindings := ep.pagedBindings} inputPlan prefixAccepted]
    simp

local instance : ReflBEq Ty where
  rfl := by
    intro ty
    cases ty with
    | foreign kind => cases kind <;> rename_i curve <;> cases curve <;> rfl
    | _ => simp [BEq.beq, instBEqTy.beq]

/-- On an admitted successful source call, the executable builder reaches
the checked artifact assembly with exactly the source read seed and native
trace. Assembly itself still has to satisfy the emitted rows. -/
theorem source_call_build_reduces_to_artifact (state : List StateDecl)
    (sourceEntry : Entrypoint) (ctx : EvalContext) (hash : Hash)
    (values result : EvalEnv) (inputs : Assignment)
    (initial next : LedgerState) (slots : List Slot) (bytes : ArtifactBytes.Bytes)
    (rewrites : Zkir.Rewrites) (artifact : Lean.Json)
    (admittedInputs : CanonicalInputs sourceEntry.circuit values inputs)
    (admittedState : GenericStateEncoding.AdmittedState state initial slots)
    (loweredArtifact : Zkir.lowerEntrypoint state sourceEntry rewrites = .ok artifact)
    (effects : ∀ effect ∈ sourceEntry.effects, ScalarEffect state effect)
    (modulus : ctx.modulus = Field.modulus)
    (success : sourceEntry.run ctx values initial = .ok (result, next)) :
    ∃ plan outputs finalEnv records base readValues operations finalSlots finalReads,
      let ep := Passes.pruneEntrypoint sourceEntry
      let seed := seedReadValues base records
      let transcript : GuardedStatementConsumption.Inputs :=
        ⟨operations.flatMap ImpactStatementScalar.opFields, finalReads.map Cell.value⟩
      let effectCtx := entryEffectContext ctx ep
      sourceEntry.circuit.run ctx values = .ok outputs ∧
      ScalarSourceReadTape.sourceReadInputsWithPagedMarkers effectCtx
        ep.effectGuards ep.pagedBindings ep.effects.zipIdx
        (Impact.publicInputReadCount ep.circuit.inputs) (outputs ++ values, initial) =
        .ok (records, (finalEnv, next)) ∧
      CanonicalInputs sourceEntry.circuit values base ∧
      (∀ input ∈ sourceEntry.circuit.inputs,
        seed ("%input_" ++ input.name) = base ("%input_" ++ input.name)) ∧
      Impact.lower state ep = .ok plan ∧
      GenericStateInputValues.decodeReads
        (plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)) seed = .ok readValues ∧
      GuardedPlanExecution.evalPlan effectCtx ((outputs ++ values) ++ readValues) plan = .ok operations ∧
      NativeState.run operations (GenericStateEncoding.initial slots) =
        some ⟨[.vector finalSlots], finalReads⟩ ∧
      GenericStateEncoding.encodeState state next = some finalSlots ∧
      GuardedScalarWitness.buildSourceCall effectCtx hash state sourceEntry values initial bytes rewrites =
        (GuardedScalarWitness.build hash seed bytes artifact transcript).map
          (fun built => ⟨artifact, seed, transcript, built⟩) := by
  let ep := Passes.pruneEntrypoint sourceEntry
  let effectCtx := entryEffectContext ctx ep
  have prunedInputs : CanonicalInputs ep.circuit values inputs :=
    ⟨admittedInputs.unique, admittedInputs.declared, admittedInputs.complete, admittedInputs.binding⟩
  obtain ⟨sourceInputs, sourceInputsRun, runtimeInputs⟩ :=
    GuardedScalarWitness.source_inputs_seed_canonical ep values inputs prunedInputs
  let base : Assignment := fun name => (sourceInputs.lookup name).getD zero
  have baseAdmitted : CanonicalInputs sourceEntry.circuit values base :=
    ⟨runtimeInputs.unique, runtimeInputs.declared, runtimeInputs.complete, runtimeInputs.binding⟩
  obtain ⟨plan, _, lowered, _, _, _⟩ :=
    Zkir.lowerEntrypoint_validation_and_instructions_with_rewrites state sourceEntry
      rewrites artifact loweredArtifact
  obtain ⟨outputs, finalEnv, _, records, readValues, finalSlots, finalReads,
    circuit, _, _, recorded, metadata, _, preserved, decoded, checked, encoded, _⟩ :=
    source_call_native_trace state sourceEntry plan ctx values result base initial next slots
      baseAdmitted admittedState lowered effects modulus success
  have prunedRun : ep.circuit.run ctx values = .ok outputs := by
    simpa only [ep, Passes.pruneEntrypoint, Passes.pruneCircuit_run] using circuit
  have prunedRunEffectCtx : ep.circuit.run effectCtx values = .ok outputs := by
    simpa [effectCtx, entryEffectContext] using
      circuit_run_entrypointBindings ctx ep.pagedBindings ep.pagedBindingsV2 ep.circuit values outputs base modulus
        (by exact ⟨baseAdmitted.unique, baseAdmitted.declared,
          baseAdmitted.complete, baseAdmitted.binding⟩) prunedRun
  have sourceCircuitEffectCtx : sourceEntry.circuit.run effectCtx values = .ok outputs := by
    exact circuit_run_entrypointBindings ctx ep.pagedBindings ep.pagedBindingsV2 sourceEntry.circuit values outputs base modulus
      baseAdmitted circuit
  have noEpBindings := GenericStateAcceptedSoundness.lower_no_paged_bindings
    state ep plan lowered
  obtain ⟨operations, evaluated, nativeRun⟩ :=
    GuardedScalarCandidateState.run_of_checked_candidates effectCtx ep plan values
      (seedReadValues base records) slots outputs readValues ⟨[.vector finalSlots], finalReads⟩
      prunedRunEffectCtx decoded checked
  rw [admittedState.unshielded_frame] at recorded
  refine ⟨plan, outputs, finalEnv, records, base, readValues, operations, finalSlots, finalReads,
    circuit, recorded, baseAdmitted, preserved, lowered, decoded, evaluated, nativeRun, encoded, ?_⟩
  change ScalarSourceReadTape.sourceReadInputsWithPagedMarkers effectCtx
    ep.effectGuards ep.pagedBindings ep.effects.zipIdx
    (Impact.publicInputReadCount ep.circuit.inputs) (outputs ++ values, initial) =
    .ok (records, (finalEnv, next)) at recorded
  change (plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)).map readMetadata =
    (records.map Prod.fst).map readMetadata at metadata
  change GenericStateInputValues.decodeReads
    (plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs))
    (seedReadValues base records) = .ok readValues at decoded
  have recordedPlain : ScalarSourceReadTape.sourceReadInputs effectCtx
      ep.effectGuards ep.effects.zipIdx (Impact.publicInputReadCount ep.circuit.inputs)
      (outputs ++ values, initial) = .ok (records, (finalEnv, next)) := by
    rw [← ScalarSourceReadTape.sourceReadInputsWithPagedMarkers_noBindings effectCtx
      ep.effectGuards ep.effects.zipIdx (Impact.publicInputReadCount ep.circuit.inputs)
      (outputs ++ values, initial)]
    simpa [noEpBindings] using recorded
  have evaluatedEffectCtx : GuardedPlanExecution.evalPlan effectCtx
      (outputs ++ values ++ readValues) plan = .ok operations := by
    simpa [effectCtx] using evaluated
  have sourceCircuitEffectCtx' : sourceEntry.circuit.run
      (entryEffectContext ctx (Passes.pruneEntrypoint sourceEntry)) values =
        .ok outputs := by
    simpa [effectCtx, ep, entryEffectContext] using sourceCircuitEffectCtx
  have recordedPlainEffectCtx' : ScalarSourceReadTape.sourceReadInputs
      (entryEffectContext ctx (Passes.pruneEntrypoint sourceEntry))
      (Passes.pruneEntrypoint sourceEntry).effectGuards
      (Passes.pruneEntrypoint sourceEntry).effects.zipIdx
      (Impact.publicInputReadCount (Passes.pruneEntrypoint sourceEntry).circuit.inputs)
      (outputs ++ values, initial) = .ok (records, (finalEnv, next)) := by
    simpa [effectCtx, ep, entryEffectContext] using recordedPlain
  have evaluatedEffectCtx' : GuardedPlanExecution.evalPlan
      (entryEffectContext ctx (Passes.pruneEntrypoint sourceEntry))
      (outputs ++ values ++ readValues) plan = .ok operations := by
    simpa [effectCtx, ep, entryEffectContext] using evaluatedEffectCtx
  simp only [entryEffectContext] at sourceCircuitEffectCtx' recordedPlainEffectCtx' evaluatedEffectCtx'
  dsimp only [ep, base] at sourceInputsRun recorded recordedPlain metadata decoded
  unfold GuardedScalarWitness.buildSourceCall
  simp only [loweredArtifact, lowered, sourceInputsRun, sourceCircuitEffectCtx', recordedPlainEffectCtx',
    List.map_map, metadata, beq_self_eq_true, ite_true,
    base, decoded, evaluatedEffectCtx', admittedState.initialEncoded,
    nativeRun, encoded, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Except.map, GenericStateEncoding.initial, entryEffectContext]

private theorem expected_scalar_input_source (state : List StateDecl)
    (ep : Entrypoint) (plan : Impact.Plan) (shape : Native.Expected)
    (values : EvalEnv) (base : Assignment)
    (admitted : CanonicalInputs ep.circuit values base)
    (lowered : Impact.lower state ep = .ok plan)
    (expected : Native.expectedEntrypoint state ep = .ok shape)
    (effects : ∀ effect ∈ ep.effects, ScalarEffect state effect) :
    ∀ requirement ∈ shape.rawInputs ++ shape.inputs, ∃ name,
      requirement.identifier = "%input_" ++ name ∧
      name ∈ ep.circuit.inputs.map (·.name) ++
        (plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)).map (·.name) := by
  let reads := plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)
  have initialName (input : Input) (present : input ∈ ep.circuit.inputs)
      (requirement : Native.InputRequirement)
      (ordinary : requirement ∈ Native.Input.requirements input ∨
        requirement ∈ Native.Input.callArgumentRequirements input) :
      requirement.identifier = "%input_" ++ input.name := by
    obtain ⟨_, _, canonical⟩ := admitted.complete input present
    obtain ⟨supported⟩ := GenericStateWriteEvaluation.scalarType_of_canonical canonical
    cases input with
    | mk name ty visibility span =>
      change ScalarType ty at supported
      cases supported <;>
        simp only [Native.Input.requirements, Native.Input.callArgumentRequirements,
          List.mem_singleton, or_self] at ordinary <;>
        cases ordinary <;> rfl
  intro requirement present
  rcases List.mem_append.mp present with raw | body
  · rw [GenericStateCircuitParts.expectedEntrypoint_rawInputs state ep shape expected] at raw
    obtain ⟨input, argMember, presentInSource⟩ := List.mem_flatMap.mp raw
    obtain ⟨_, _, found⟩ := List.mem_filterMap.mp argMember
    have inputPresent := List.mem_of_find?_eq_some found
    exact ⟨input.name, initialName input inputPresent requirement (.inr presentInSource),
      List.mem_append_left _ (List.mem_map_of_mem inputPresent)⟩
  · let core := GenericStateCircuitParts.inputRequirementCore
    have included : core requirement ∈ shape.inputs.map core := List.mem_map_of_mem body
    rw [GenericStateCircuitParts.expectedEntrypoint_inputRequirementCoreMap
      state ep shape plan expected lowered] at included
    obtain ⟨source, sourcePresent, equal⟩ := List.mem_map.mp included
    have identifier : source.identifier = requirement.identifier := congrArg Prod.fst equal
    rcases List.mem_append.mp sourcePresent with circuit | ledger
    · obtain ⟨input, filterPresent, presentInSource⟩ := List.mem_flatMap.mp circuit
      have inputPresent := (List.mem_filter.mp filterPresent).1
      exact ⟨input.name, identifier.symm.trans (initialName input inputPresent source (.inl presentInSource)),
        List.mem_append_left _ (List.mem_map_of_mem inputPresent)⟩
    · obtain ⟨readSpec, readPresent, presentInSource⟩ := List.mem_flatMap.mp ledger
      obtain ⟨⟨name, ty⟩, binding, sourceEq⟩ := List.mem_map.mp presentInSource
      have plain := (ScalarGuardedReadAdmission.lower_read_admission state ep plan lowered effects).1
        readSpec readPresent
      have singleton := GenericStateCheckedReadDecode.supported_plain_read_bindings
        readSpec plain.1 plain.2.1
      rw [singleton] at binding
      cases List.mem_singleton.mp binding
      refine ⟨readSpec.name, identifier.symm.trans ?_,
        List.mem_append_right _ (List.mem_map_of_mem (l := reads) readPresent)⟩
      rw [← sourceEq]
      cases readSpec.ty <;> rfl

/-- A satisfying extension of the source read seed also consumes the transcript
from the actual source and native executions. The source witness builder
therefore succeeds without a separate transcript acceptance premise. -/
theorem source_call_build_of_satisfying_extension (state : List StateDecl)
    (sourceEntry : Entrypoint) (ctx : EvalContext) (hash : Hash)
    (implementation : HashAgreement ctx hash)
    (values result : EvalEnv)
    (initial next : LedgerState) (slots : List Slot) (bytes : ArtifactBytes.Bytes)
    (rewrites : Zkir.Rewrites) (json : Lean.Json)
    (view : GuardedZkirArtifact.View)
    (inputTypes : ∀ input ∈ sourceEntry.circuit.inputs, Nonempty (ScalarType input.ty))
    (admittedState : GenericStateEncoding.AdmittedState state initial slots)
    (emitted : Zkir.lowerEntrypoint state sourceEntry rewrites = .ok json)
    (parsed : (ArtifactBytes.parse bytes).map Lean.Json.compress = .ok json.compress)
    (artifact : GuardedZkirArtifact.check bytes json = .ok view.rows)
    (pinned : GuardedZkirArtifact.decodeView json = .ok view)
    (admitted : ScalarCircuitAdmission sourceEntry.circuit)
    (effects : ∀ effect ∈ sourceEntry.effects, ScalarEffect state effect)
    (guards : ∀ (condition : Expr .bool), some condition ∈ sourceEntry.effectGuards →
      ScalarExpression condition)
    (success : sourceEntry.run ctx values initial = .ok (result, next))
    (extension : ∀ plan outputs finalEnv records base,
      Impact.lower state (Passes.pruneEntrypoint sourceEntry) = .ok plan →
      sourceEntry.circuit.run ctx values = .ok outputs →
      ScalarSourceReadTape.sourceReadInputsWithPagedMarkers
        (entryEffectContext ctx (Passes.pruneEntrypoint sourceEntry))
        (Passes.pruneEntrypoint sourceEntry).effectGuards
        (Passes.pruneEntrypoint sourceEntry).pagedBindings
        (Passes.pruneEntrypoint sourceEntry).effects.zipIdx
        (Impact.publicInputReadCount sourceEntry.circuit.inputs) (outputs ++ values, initial) =
          .ok (records, (finalEnv, next)) →
      CanonicalInputs sourceEntry.circuit values base →
      let seed := seedReadValues base records
      ∃ target,
        (∀ row ∈ view.rows, GuardedImpactTranscript.ordinaryHolds hash target row) ∧
        ∀ name ∈ sourceEntry.circuit.inputs.map (·.name) ++
          (plan.reads.drop (Impact.publicInputReadCount sourceEntry.circuit.inputs)).map (·.name),
          target ("%input_" ++ name) = seed ("%input_" ++ name)) :
    let effectCtx := (entryEffectContext ctx (Passes.pruneEntrypoint sourceEntry))
    ∃ built,
      GuardedScalarWitness.buildSourceCall effectCtx hash state sourceEntry values initial bytes rewrites =
        .ok built := by
  obtain ⟨sourceOutputs, _, _, sourceCircuit, _, _, _⟩ :=
    ScalarLedgerWitnessSource.entrypoint_run_steps ctx sourceEntry values result initial next success
  obtain ⟨inputs, admittedInputs⟩ := canonicalInputs_of_run ctx sourceEntry.circuit values
    sourceOutputs implementation.modulus inputTypes sourceCircuit
  let ep := Passes.pruneEntrypoint sourceEntry
  let effectCtx := entryEffectContext ctx ep
  have effectImplementation : HashAgreement effectCtx hash := by
    refine ⟨?_, ?_⟩
    · simpa [effectCtx, entryEffectContext] using implementation.modulus
    · intro domain left right
      simpa [effectCtx, entryEffectContext] using implementation.calls domain left right
  obtain ⟨plan, outputs, finalEnv, records, base, readValues, operations, finalSlots, finalReads,
    circuit, recorded, baseAdmitted, preserved, lowered, decoded, evaluated, nativeRun, _, build⟩ :=
    source_call_build_reduces_to_artifact state sourceEntry ctx hash values result inputs initial
      next slots bytes rewrites json admittedInputs admittedState emitted effects
      implementation.modulus success
  obtain ⟨target, ordinary, sourceAgreement⟩ :=
    extension plan outputs finalEnv records base lowered circuit recorded baseAdmitted
  let seed := seedReadValues base records
  have targetInputs : CanonicalInputs sourceEntry.circuit values target := by
    refine ⟨baseAdmitted.unique, baseAdmitted.declared, baseAdmitted.complete, ?_⟩
    intro input present value lookup canonical
    have agrees := sourceAgreement input.name
      (List.mem_append_left _ (List.mem_map_of_mem present))
    rw [agrees, preserved input present]
    exact baseAdmitted.binding input present value lookup canonical
  have targetDecoded : GenericStateInputValues.decodeReads
      (plan.reads.drop (Impact.publicInputReadCount sourceEntry.circuit.inputs)) target =
        .ok readValues :=
    (GenericStateInputValues.decodeReads_agree_on _ seed target
      (fun descriptor present => sourceAgreement descriptor.name
        (List.mem_append_right _ (List.mem_map_of_mem present)))).trans decoded
  let final : NativeState.Machine := ⟨[.vector finalSlots], finalReads⟩
  have sourceCircuitEffectCtx : sourceEntry.circuit.run effectCtx values = .ok outputs := by
    exact circuit_run_entrypointBindings ctx sourceEntry.pagedBindings sourceEntry.pagedBindingsV2 sourceEntry.circuit values outputs
      base implementation.modulus baseAdmitted circuit
  have evaluatedEffectCtx : GuardedPlanExecution.evalPlan effectCtx
      ((outputs ++ values) ++ readValues) plan = .ok operations := by
    simpa [effectCtx] using evaluated
  have checked : GuardedScalarCandidateState.runCheckedCandidates effectCtx sourceEntry plan
      values target slots = some final := by
    simpa [GuardedScalarCandidateState.runCheckedCandidates, sourceCircuitEffectCtx, targetDecoded,
      evaluatedEffectCtx, Except.toOption, GenericStateEncoding.initial, final,
      -List.append_assoc] using nativeRun
  obtain ⟨_, shape, _, expectedAccepted, _, _⟩ :=
    Zkir.lowerEntrypoint_validation_and_instructions_with_rewrites state sourceEntry rewrites
      json emitted
  have noEpBindings := GenericStateAcceptedSoundness.lower_no_paged_bindings
    state ep plan lowered
  have noPagedMapWrites : MapWriteItemsDisjoint ep.pagedBindings ep.effects.zipIdx := by
    rw [noEpBindings]
    change MapWriteTargetsDisjoint [] (ep.effects.zipIdx.map Prod.fst)
    rw [List.zipIdx_map_fst]
    intro effect present
    cases effect <;> simp [MapWriteTargetDisjoint,
      GuardedEffectPrefix.ReadTraceNoPagedMapWrite]
  have schema := (GuardedScalarCandidateSchedule.lower_checked_guarded_source_frame
    state sourceEntry rewrites shape plan effectCtx hash effectImplementation values target bytes json view.rows
    emitted artifact ordinary lowered expectedAccepted targetInputs admitted effects).2.1
  have scalarGuards := GuardedPlanAssertions.lower_plan_guards_scalar state
    ep plan lowered effects guards noPagedMapWrites
  have guardAdmission : plan.guards.all
      (fun guard => (ScalarExpressionAdmission.certify guard).isSome) = _root_.Bool.true :=
    List.all_eq_true.mpr (fun condition present =>
      ScalarExpressionAdmission.certify_complete (scalarGuards condition present))
  obtain ⟨_, actualOutputs, actualReads, actualOps, observations, actualCircuit, actualDecoded,
    actualEvaluated, _, _, _, consumed⟩ :=
    GuardedVmReadTranscript.lower_checked_guarded_statement_consumes
      state sourceEntry rewrites shape plan effectCtx hash effectImplementation values target bytes json view.rows
      slots final emitted artifact ordinary lowered expectedAccepted targetInputs admitted effects
      guards guardAdmission checked
  have sameOutputs := Except.ok.inj (actualCircuit.symm.trans sourceCircuitEffectCtx)
  subst actualOutputs
  have sameReads := Except.ok.inj (actualDecoded.symm.trans targetDecoded)
  subst actualReads
  have sameOps := Except.ok.inj (actualEvaluated.symm.trans evaluated)
  subst actualOps
  have prunedBase :
      CanonicalInputs (Passes.pruneEntrypoint sourceEntry).circuit values base :=
    ⟨baseAdmitted.unique, baseAdmitted.declared, baseAdmitted.complete, baseAdmitted.binding⟩
  have inputSources := expected_scalar_input_source state (Passes.pruneEntrypoint sourceEntry)
    plan shape values base prunedBase lowered expectedAccepted effects
  have inputAgreement : ∀ requirement ∈ shape.rawInputs ++ shape.inputs,
      seed requirement.identifier = target requirement.identifier := by
    intro requirement required
    obtain ⟨name, identifier, present⟩ := inputSources requirement required
    rw [identifier]
    exact (sourceAgreement name present).symm
  obtain ⟨rawRows, raw, _⟩ := GuardedZkirArtifact.decodeView_rows pinned
  obtain ⟨_, built, _, assembled, _, _⟩ := GuardedScalarWitness.build_of_lowered_scalar_artifact
    hash seed target state sourceEntry rewrites shape json bytes
    ⟨operations.flatMap ImpactStatementScalar.opFields, finalReads.map Cell.value⟩ view rawRows
    emitted expectedAccepted schema parsed artifact pinned raw inputAgreement
    (fun _ present => ordinary _ present) observations consumed
  change ∃ built,
    GuardedScalarWitness.buildSourceCall
      (entryEffectContext ctx (Passes.pruneEntrypoint sourceEntry))
      hash state sourceEntry values initial bytes rewrites = .ok built
  simp only [entryEffectContext] at build
  simp only [entryEffectContext]
  rw [build, assembled]
  exact ⟨_, rfl⟩


/-- The source and VM trace supply the seed, and the assembler supplies the
candidate values. The accepted producer trace establishes Boolean operand
domains, leaving the explicitly emitted constraints to prove. -/
theorem source_call_build_of_remaining_constraints (state : List StateDecl)
    (sourceEntry : Entrypoint) (ctx : EvalContext) (hash : Hash)
    (implementation : HashAgreement ctx hash)
    (values result : EvalEnv)
    (initial next : LedgerState) (slots : List Slot) (bytes : ArtifactBytes.Bytes)
    (rewrites : Zkir.Rewrites) (json : Lean.Json)
    (view : GuardedZkirArtifact.View) (rawRows : Array Lean.Json)
    (inputTypes : ∀ input ∈ sourceEntry.circuit.inputs, Nonempty (ScalarType input.ty))
    (admittedState : GenericStateEncoding.AdmittedState state initial slots)
    (emitted : Zkir.lowerEntrypoint state sourceEntry rewrites = .ok json)
    (parsed : (ArtifactBytes.parse bytes).map Lean.Json.compress = .ok json.compress)
    (artifact : GuardedZkirArtifact.check bytes json = .ok view.rows)
    (pinned : GuardedZkirArtifact.decodeView json = .ok view)
    (raw : Native.arrayField json "instructions" = .ok rawRows)
    (admitted : ScalarCircuitAdmission sourceEntry.circuit)
    (effects : ∀ effect ∈ sourceEntry.effects, ScalarEffect state effect)
    (guards : ∀ (condition : Expr .bool), some condition ∈ sourceEntry.effectGuards →
      ScalarExpression condition)
    (success : sourceEntry.run ctx values initial = .ok (result, next))
    (remaining : ∀ outputs finalEnv records base,
      sourceEntry.circuit.run ctx values = .ok outputs →
      ScalarSourceReadTape.sourceReadInputsWithPagedMarkers
        (entryEffectContext ctx (Passes.pruneEntrypoint sourceEntry))
        sourceEntry.effectGuards sourceEntry.pagedBindings sourceEntry.effects.zipIdx
        (Impact.publicInputReadCount sourceEntry.circuit.inputs) (outputs ++ values, initial) =
          .ok (records, (finalEnv, next)) →
      CanonicalInputs sourceEntry.circuit values base →
      ∀ candidate, GuardedScalarWitnessAssembly.assemble hash (seedReadValues base records)
          view.header.arguments rawRows.toList view.rows = .ok candidate →
        ∀ pair ∈ rawRows.toList.zip view.rows,
          GuardedScalarWitnessAssembly.ExplicitConstraint hash candidate.val pair.1 pair.2) :
    let effectCtx := (entryEffectContext ctx (Passes.pruneEntrypoint sourceEntry))
    ∃ built,
      GuardedScalarWitness.buildSourceCall effectCtx hash state sourceEntry values initial bytes rewrites =
        .ok built := by
  apply source_call_build_of_satisfying_extension state sourceEntry ctx hash implementation
    values result initial next slots bytes rewrites json view inputTypes admittedState emitted
    parsed artifact pinned admitted effects guards success
  intro plan outputs finalEnv records base lowered circuit recorded baseAdmitted
  let ep := Passes.pruneEntrypoint sourceEntry
  obtain ⟨_, shape, _, shapeAccepted, _, _⟩ :=
    Zkir.lowerEntrypoint_validation_and_instructions_with_rewrites state sourceEntry rewrites
      json emitted
  obtain ⟨scalarSchema, sourceLanes⟩ := GuardedScalarWitness.lowered_scalar_descriptor_scope
    state ep plan shape lowered shapeAccepted effects inputTypes
  obtain ⟨target, ordinary, frame⟩ := GuardedScalarWitness.assemble_of_lowered_scalar_constraints
    hash (seedReadValues base records) state sourceEntry rewrites shape json view rawRows emitted
    shapeAccepted scalarSchema pinned raw (remaining outputs finalEnv records base circuit recorded baseAdmitted)
  refine ⟨target, ordinary, ?_⟩
  intro name present
  exact frame _ (sourceLanes name present)

end Noctium.Verification.GenericStateConverseNativeTrace
