import Noctium.Verification.ScalarStateSoundness
import Noctium.Verification.GuardedScalarOperands
import Noctium.Verification.GenericStateNativeReadNames
import Noctium.Verification.ScalarCellPublicFields

namespace Noctium.Verification.GenericStateAcceptedSoundness

open Backend NativeRelation ScalarNormalization NativeState
open GenericStateCheckedReadTrace
open GenericStateEffectStep GenericStateEffectValidation
open GenericStateEffectFold GuardedEffectPrefix
open ScalarGuardedPlanAdmission (ScalarEffect)

private def entryEffectContext (ctx : EvalContext) (entry : Entrypoint) : EvalContext :=
  {({ctx with pagedBindings := entry.pagedBindings}) with
    pagedBindingsV2 := entry.pagedBindingsV2}

private theorem bind_ok {α β : Type} {first : Except ε α}
    {next : α → Except ε β} {result : β} :
    (first >>= next) = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

private theorem scalarStateEffects_member {effects : List Effect}
    (admitted : ScalarStateEffects effects) :
    ∀ effect ∈ effects, ScalarStateEffect effect := by
  induction admitted with
  | nil => intro effect member; simp at member
  | cons head tail ih =>
    intro effect member
    rcases List.mem_cons.mp member with same | later
    · cases same
      exact head
    · exact ih effect later

private theorem accepted_prechecks_no_paged_bindings (state : List StateDecl)
    (entry : Entrypoint)
    (accepted : Entrypoint.validateEffectPrechecks stateEffectCaps state entry = .ok ()) :
    entry.pagedBindings = [] := by
  unfold Entrypoint.validateEffectPrechecks at accepted
  simp only [bind_ok] at accepted
  rcases accepted with ⟨_, _, accepted⟩
  rcases accepted with ⟨_, _, accepted⟩
  rcases accepted with ⟨_, _, accepted⟩
  cases views : (decide (entry.callInputViews.length ≤ 256) &&
      uniqueNames (entry.callInputViews.map (·.name))) with
  | false => simp [views, Bind.bind, Except.bind] at accepted
  | true =>
    simp only [views, ite_true] at accepted
    simp only [bind_ok] at accepted
    rcases accepted with ⟨_, _, accepted⟩
    cases metadata : (entry.effectGuards.isEmpty ||
        entry.effectGuards.length == entry.effects.length) with
    | false => simp [metadata, Bind.bind, Except.bind] at accepted
    | true =>
      simp only [metadata, ite_true] at accepted
      cases bindings : entry.pagedBindings with
      | nil => rfl
      | cons binding rest =>
        have impossible : False := by
          simp [bindings, stateEffectCaps, Bind.bind, Except.bind] at accepted
        exact False.elim impossible

private theorem accepted_prechecks_no_paged_bindings_v2 (state : List StateDecl)
    (entry : Entrypoint)
    (accepted : Entrypoint.validateEffectPrechecks stateEffectCaps state entry = .ok ()) :
    entry.pagedBindingsV2 = [] := by
  have noV1 := accepted_prechecks_no_paged_bindings state entry accepted
  unfold Entrypoint.validateEffectPrechecks at accepted
  simp only [bind_ok] at accepted
  rcases accepted with ⟨_, _, accepted⟩
  rcases accepted with ⟨_, _, accepted⟩
  rcases accepted with ⟨_, _, accepted⟩
  cases views : (decide (entry.callInputViews.length ≤ 256) &&
      uniqueNames (entry.callInputViews.map (·.name))) with
  | false => simp [views, Bind.bind, Except.bind] at accepted
  | true =>
    simp only [views, ite_true] at accepted
    simp only [bind_ok] at accepted
    rcases accepted with ⟨_, _, accepted⟩
    cases metadata : (entry.effectGuards.isEmpty ||
        entry.effectGuards.length == entry.effects.length) with
    | false => simp [metadata, Bind.bind, Except.bind] at accepted
    | true =>
      simp only [metadata, ite_true] at accepted
      cases bindings : entry.pagedBindingsV2 with
      | nil => rfl
      | cons binding rest =>
        have impossible : False := by
          simp [noV1, bindings, stateEffectCaps, uniqueNames, Bind.bind, Except.bind,
            throw, throwThe, MonadExceptOf.throw, Pure.pure, Except.pure] at accepted
        exact False.elim impossible

/-- Default Impact lowering uses ledger capabilities, which reject every
entrypoint with paged bindings before admitting its plan. Target-aware lowering
has a separate theorem and does not satisfy this restriction. -/
theorem lower_no_paged_bindings (state : List StateDecl) (entry : Entrypoint)
    (plan : Impact.Plan) (accepted : Impact.lower state entry = .ok plan) :
    entry.pagedBindings = [] := by
  have validated := GenericStateEffectValidation.lower_source_validated
    state entry plan accepted
  unfold Entrypoint.validate at validated
  rcases bind_ok.mp validated with ⟨_, prefixAccepted, _⟩
  unfold Entrypoint.validateEffectPrefix at prefixAccepted
  rcases bind_ok.mp prefixAccepted with ⟨_, prechecks, _⟩
  exact accepted_prechecks_no_paged_bindings state entry prechecks

/-- Default scalar lowering disables target 330, so the IR precheck rejects
every V2 paged-state binding for an accepted generic-state entrypoint. -/
theorem lower_no_paged_bindings_v2 (state : List StateDecl) (entry : Entrypoint)
    (plan : Impact.Plan) (accepted : Impact.lower state entry = .ok plan) :
    entry.pagedBindingsV2 = [] := by
  have validated := GenericStateEffectValidation.lower_source_validated
    state entry plan accepted
  unfold Entrypoint.validate at validated
  rcases bind_ok.mp validated with ⟨_, prefixAccepted, _⟩
  unfold Entrypoint.validateEffectPrefix at prefixAccepted
  rcases bind_ok.mp prefixAccepted with ⟨_, prechecks, _⟩
  exact accepted_prechecks_no_paged_bindings_v2 state entry prechecks

theorem effect_availability_of_empty_paged_bindings (ctx : EvalContext)
    (state : List StateDecl) (frame : SourceEffects.Frame) (before : Impact.Plan)
    (items : List (Effect × Nat))
    (ctxEmpty : ctx.pagedBindings = []) (planEmpty : before.pagedBindings = [])
    (ctxV2Empty : ctx.pagedBindingsV2 = [])
    (admitted : ∀ item ∈ items, ScalarStateEffect item.1) :
    EffectAvailability ctx state frame before items := by
  induction items generalizing frame before with
  | nil => exact True.intro
  | cons item rest ih =>
    rcases item with ⟨effect, index⟩
    have headAdmitted := admitted (effect, index) (by simp)
    have restAdmitted : ∀ later ∈ rest, ScalarStateEffect later.1 := by
      intro later member
      exact admitted later (List.mem_cons_of_mem _ member)
    have traceScope : ReadTraceEffect none effect := by
      cases headAdmitted <;> constructor
    have noPagedWrite : ReadTraceNoPagedMapWrite before.pagedBindings effect := by
      cases effect <;> simp [ReadTraceNoPagedMapWrite, planEmpty] <;> trivial
    refine ⟨?_, ?_, ?_⟩
    · cases headAdmitted <;> simp [SourceReadAvailable, ctxEmpty, ctxV2Empty]
    · cases headAdmitted with
      | writeCell => simp [SourceWriteAvailable, ctxEmpty, ctxV2Empty]
      | writeMap => simp [SourceWriteAvailable, ctxEmpty, ctxV2Empty, planEmpty]
      | _ => trivial
    · intro nextFrame nextPlan sourceStep appendStep
      have bindingsPreserved := appendEffectWithActivity_pagedBindings state effect none
        before nextPlan traceScope noPagedWrite appendStep
      have nextPlanEmpty : nextPlan.pagedBindings = [] := by
        rw [bindingsPreserved, planEmpty]
      exact ih nextFrame nextPlan nextPlanEmpty restAdmitted


private theorem scalarExpr_eval_pagedBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (bindingsV2 : List PagedOpaqueV2Binding)
    (env : EvalEnv) {ty : Ty} (expression : Expr ty)
    (_supported : ScalarExpression expression) :
    expression.eval {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env =
      expression.eval ctx env :=
  Expr.eval_pagedBindingMaps ctx env bindings bindingsV2 expression

private theorem runConstraints_pagedBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (bindingsV2 : List PagedOpaqueV2Binding)
    (env : EvalEnv) (conditions : List (Expr .bool))
    (supported : ∀ condition ∈ conditions, ScalarExpression condition) :
    runConstraints {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env conditions =
      runConstraints ctx env conditions := by
  induction conditions with
  | nil => rfl
  | cons condition rest ih =>
    have head := scalarExpr_eval_pagedBindings ctx bindings bindingsV2 env condition
      (supported condition (by simp))
    have restSupported : ∀ item ∈ rest, ScalarExpression item := by
      intro item member
      exact supported item (by simp [member])
    have tail := ih restSupported
    simp only [runConstraints, head, tail]

private theorem evalOutputs_pagedBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (bindingsV2 : List PagedOpaqueV2Binding)
    (env : EvalEnv) (outputs : List Output)
    (supported : ∀ output ∈ outputs, ScalarExpression output.value) :
    outputs.mapM (evalOutput {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env) =
      outputs.mapM (evalOutput ctx env) := by
  induction outputs with
  | nil => rfl
  | cons output rest ih =>
    have headEval := scalarExpr_eval_pagedBindings ctx bindings bindingsV2 env output.value
      (supported output (by simp))
    have head : evalOutput {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env output =
        evalOutput ctx env output := by
      simp [evalOutput, headEval]
    have restSupported : ∀ item ∈ rest, ScalarExpression item.value := by
      intro item member
      exact supported item (by simp [member])
    have tail := ih restSupported
    simp only [List.mapM_cons, head, tail]

private theorem circuit_run_pagedBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (bindingsV2 : List PagedOpaqueV2Binding)
    (circuit : Circuit)
    (values result : EvalEnv) (inputs : Assignment)
    (modulus : ctx.modulus = Field.modulus)
    (admittedInputs : CanonicalInputs circuit values inputs)
    (admitted : ScalarCircuitAdmission circuit)
    (success : circuit.run ctx values = .ok result) :
    circuit.run {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} values = .ok result := by
  let effectCtx := {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2}
  have validation : circuit.validate (evaluationCapabilities ctx) = .ok () := by
    cases validationResult : circuit.validate (evaluationCapabilities ctx) with
    | error diagnostic => simp [Circuit.run, validationResult, Bind.bind, Except.bind] at success
    | ok validationValue =>
      have valueEq : validationValue = () := Subsingleton.elim _ _
      rw [valueEq] at validationResult
  have targetValidation : circuit.validate (evaluationCapabilities effectCtx) = .ok () := by
    simpa [effectCtx, evaluationCapabilities] using validation
  obtain ⟨sourceConstraints, sourceOutputs⟩ :=
    ScalarNormalization.circuit_run_steps ctx circuit values result success
  have targetConstraints : runConstraints effectCtx values circuit.constraints = .ok () := by
    rw [show runConstraints effectCtx values circuit.constraints =
      runConstraints ctx values circuit.constraints by
        simpa [effectCtx] using runConstraints_pagedBindings ctx bindings bindingsV2 values
          circuit.constraints admitted.constraints]
    exact sourceConstraints
  have targetOutputs : circuit.outputs.mapM (evalOutput effectCtx values) = .ok result := by
    rw [show circuit.outputs.mapM (evalOutput effectCtx values) =
      circuit.outputs.mapM (evalOutput ctx values) by
        simpa [effectCtx] using evalOutputs_pagedBindings ctx bindings bindingsV2 values
          circuit.outputs (fun output member => (admitted.outputs output member).choose_spec)]
    exact sourceOutputs
  have targetModulus : effectCtx.modulus = Field.modulus := by
    simpa [effectCtx] using modulus
  exact ScalarNormalization.circuit_run_preflight effectCtx targetModulus circuit values result
    inputs admittedInputs targetValidation targetConstraints targetOutputs

private theorem evalOp_pagedBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (bindingsV2 : List PagedOpaqueV2Binding)
    (env : EvalEnv) (operation : Impact.Op)
    (supported : GenericStateOps.ScalarOperation operation)
    (fields : ∀ field ∈ operation.fields, ScalarExpression field) :
    GenericStateOps.evalOp {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env operation =
      GenericStateOps.evalOp ctx env operation := by
  cases operation with
  | dup | index _ _ | member | insert _ => rfl
  | mapIndex slot key =>
    cases key with
    | field expression =>
      have expressionSupported : ScalarExpression expression := by
        apply fields expression
        simp [Impact.Op.fields, Impact.Aligned.fields]
      simp only [GenericStateOps.evalOp, GenericStateOps.evalAligned]
      simp [scalarExpr_eval_pagedBindings ctx bindings bindingsV2 env expression expressionSupported]
    | foreignKey _ _ | bit _ | bitExpr _ | bytes32 _ | bytes _ _ | compress _
      | compressString _ | nativeFields _ | counter _ | u128 _ =>
      cases supported
  | push value storage =>
    cases value with
    | field expression =>
      have expressionSupported : ScalarExpression expression := by
        apply fields expression
        simp [Impact.Op.fields, Impact.Aligned.fields]
      simp only [GenericStateOps.evalOp, GenericStateOps.evalAligned]
      simp [scalarExpr_eval_pagedBindings ctx bindings bindingsV2 env expression expressionSupported]
    | bit _ => rfl
    | bitExpr expression =>
      have selectSupported :
          ScalarExpression (.select expression (.native 1) (.native 0)) := by
        apply fields (.select expression (.native 1) (.native 0))
        simp [Impact.Op.fields, Impact.Aligned.fields]
      cases selectSupported with
      | select _ _ _ _ expressionSupported _ _ =>
        simp only [GenericStateOps.evalOp, GenericStateOps.evalAligned]
        simp [scalarExpr_eval_pagedBindings ctx bindings bindingsV2 env expression expressionSupported]
    | _ => cases supported
  | popeq value =>
    cases value with
    | field expression =>
      have expressionSupported : ScalarExpression expression := by
        apply fields expression
        simp [Impact.Op.fields, Impact.Aligned.fields]
      simp only [GenericStateOps.evalOp, GenericStateOps.evalAligned]
      simp [scalarExpr_eval_pagedBindings ctx bindings bindingsV2 env expression expressionSupported]
    | bit _ => rfl
    | bitExpr expression =>
      have selectSupported :
          ScalarExpression (.select expression (.native 1) (.native 0)) := by
        apply fields (.select expression (.native 1) (.native 0))
        simp [Impact.Op.fields, Impact.Aligned.fields]
      cases selectSupported with
      | select _ _ _ _ expressionSupported _ _ =>
        simp only [GenericStateOps.evalOp, GenericStateOps.evalAligned]
        simp [scalarExpr_eval_pagedBindings ctx bindings bindingsV2 env expression expressionSupported]
    | _ => cases supported
  | _ => cases supported

theorem evalPlan_pagedBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (bindingsV2 : List PagedOpaqueV2Binding)
    (env : EvalEnv) (plan : Impact.Plan)
    (admitted : ScalarOperationSyntax.AdmittedOps plan.operations) :
    GenericStateOps.evalPlan {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env plan =
      GenericStateOps.evalPlan ctx env plan := by
  unfold GenericStateOps.evalPlan
  have evalOperations : ∀ operations,
      ScalarOperationSyntax.AdmittedOps operations →
      operations.mapM (GenericStateOps.evalOp {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env) =
        operations.mapM (GenericStateOps.evalOp ctx env) := by
    intro operations
    induction operations with
    | nil => intro _; rfl
    | cons operation rest ih =>
      intro admittedOperations
      have operationAdmission := admittedOperations operation (by simp)
      have head := evalOp_pagedBindings ctx bindings bindingsV2 env operation
        operationAdmission.1 operationAdmission.2
      have restAdmitted : ScalarOperationSyntax.AdmittedOps rest := by
        intro item member
        exact admittedOperations item (List.mem_cons_of_mem _ member)
      have tail := ih restAdmitted
      simp only [List.mapM_cons, head, tail]
  exact evalOperations plan.operations admitted

/-- Arbitrary satisfaction of the actual decoded scalar call and a checked
run of the emitted unconditional Impact plan force the original source call
to succeed. The VM consumes the same public groups as the relation and its
final root is the encoding of the source successor. -/
theorem accepted_entrypoint_run_sound (state : List StateDecl)
    (entry : Entrypoint) (json : Lean.Json) (call : NativeRelationJson.ScalarCall)
    (ctx : EvalContext) (hash : Hash) (implementation : HashAgreement ctx hash)
    (values : EvalEnv) (witness : Assignment)
    (streams : InputStreams) (publicGroups : List (List Scalar))
    (admittedInputs : CanonicalInputs entry.circuit values witness)
    (circuitScope : ScalarCircuitAdmission entry.circuit)
    (effects : ∀ effect ∈ entry.effects, ScalarEffect state effect)
    (alwaysActive : entry.effectGuards.all Option.isNone = true)
    (returnScope : ∀ output ∈ entry.returns,
      ∃ _ : ScalarType output.ty, ScalarExpression output.value)
    (lowered : Zkir.lowerEntrypoint state entry = .ok json)
    (decoded : NativeRelationJson.decodeScalarCall json = .ok call)
    (rows : Array Lean.Json) (rowsParsed : Native.arrayField json "instructions" = .ok rows)
    (profile : ScalarValidationOpcodeProfile.checkedScalarOpcodeProfile
      rows.toList.zipIdx call.body.instructions = true)
    (satisfies : CircuitSatisfies hash call.body streams witness publicGroups)
    (initial : LedgerState) (slots : List NativeState.Slot)
    (admittedState : GenericStateEncoding.AdmittedState state initial slots)
    (plan : Impact.Plan) (planAccepted : Impact.lower state (Passes.pruneEntrypoint entry) = .ok plan)
    (scalarSchema : ∀ expected,
      Native.expectedEntrypoint state (Passes.pruneEntrypoint entry) = .ok expected →
      (∀ required ∈ expected.rawInputs ++ expected.inputs, required.ty.isForeign = false) ∧
      (∀ required ∈ expected.inputs, required.activityGuard = none))
    (native : List NativeState.Op) (final : NativeState.Machine)
    (evaluated : (do
      let outputs ← entry.circuit.outputs.mapM (evalOutput ctx values)
      let reads ← GenericStateInputValues.decodeReads
        (plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs)) witness
      GenericStateOps.evalPlan ctx ((outputs ++ values) ++ reads) plan) = .ok native)
    (checked : NativeState.run native (GenericStateEncoding.initial slots) = some final) :
    ∃ outputs returned next nextSlots finalReads,
      entry.run ctx values initial = .ok (outputs ++ returned, next) ∧
      GenericStateEncoding.encodeState state next = some nextSlots ∧
      final = ⟨[.vector nextSlots], finalReads⟩ ∧
      ∃ expected,
        Native.expectedEntrypoint state (Passes.pruneEntrypoint entry) = .ok expected ∧
        Noctium.Verification.RangeDedupAcceptedArray.expectedImpactPayloads
          hash witness expected = some publicGroups ∧
        expected.groups.map (List.map (interpret hash witness)) =
          (NativeState.groups native).map (List.map some) ∧
      call.body.returns witness = returned.map (fun binding => scalar (valueNumber binding.2)) := by
  let ep := Passes.pruneEntrypoint entry
  let effectCtx := entryEffectContext ctx entry
  have noEpBindings := lower_no_paged_bindings state ep plan planAccepted
  have noBindings : entry.pagedBindings = [] := by
    simpa [ep, Passes.pruneEntrypoint] using noEpBindings
  have noEpBindingsV2 := lower_no_paged_bindings_v2 state ep plan planAccepted
  have noBindingsV2 : entry.pagedBindingsV2 = [] := by
    simpa [ep, Passes.pruneEntrypoint] using noEpBindingsV2
  have noPagedMapWrites : MapWriteItemsDisjoint entry.pagedBindings entry.effects.zipIdx := by
    rw [noBindings]
    change MapWriteTargetsDisjoint [] (entry.effects.zipIdx.map Prod.fst)
    rw [List.zipIdx_map_fst]
    intro effect member
    cases effect <;> simp [MapWriteTargetDisjoint,
      GuardedEffectPrefix.ReadTraceNoPagedMapWrite]
  have noEpMapWrites : MapWriteItemsDisjoint ep.pagedBindings ep.effects.zipIdx := by
    simpa only [ep, Passes.pruneEntrypoint] using noPagedMapWrites
  have effectImplementation : HashAgreement effectCtx hash := by
    refine ⟨?_, ?_⟩
    · change ctx.modulus = Field.modulus
      exact implementation.modulus
    · intro domain left right
      change ctx.poseidon2 domain left right = Except.ok (hash [domain, left, right])
      exact implementation.calls domain left right
  have readAdmission := (ScalarGuardedReadAdmission.lower_read_admission
    state ep plan planAccepted effects).1
  have scalarEffects := ScalarGuardedActivityAdmission.scalar_state_effects_of_admitted
    state entry.effects effects
  have scalarStateEffect := scalarStateEffects_member scalarEffects
  have indexedScalarEffects : ∀ item ∈ entry.effects.zipIdx,
      ScalarStateEffect item.1 := by
    intro item member
    apply scalarStateEffect item.1
    have projected : item.1 ∈ (entry.effects.zipIdx).map Prod.fst :=
      List.mem_map_of_mem member
    simpa only [List.zipIdx_map_fst] using projected
  have availability : ∀ outputs, entry.circuit.run effectCtx values = .ok outputs →
      ∀ inputPlan, inputPlan.pagedBindings = entry.pagedBindings →
        EffectAvailability effectCtx state (outputs ++ values, initial)
          inputPlan entry.effects.zipIdx := by
    intro outputs _ inputPlan inputBindings
    have ctxEmpty : effectCtx.pagedBindings = [] := by
      simp [effectCtx, entryEffectContext, noBindings]
    have ctxV2Empty : effectCtx.pagedBindingsV2 = [] := by
      simp [effectCtx, entryEffectContext, noBindingsV2]
    have planEmpty : inputPlan.pagedBindings = [] := by
      rw [inputBindings, noBindings]
    exact effect_availability_of_empty_paged_bindings effectCtx state
      (outputs ++ values, initial) inputPlan entry.effects.zipIdx
      ctxEmpty planEmpty ctxV2Empty indexedScalarEffects
  have operands (effect : Effect) (present : effect ∈ entry.effects) :=
    GuardedScalarOperands.of_admitted (effects effect present)
  have guardScope : ∀ condition, some condition ∈ ep.effectGuards →
      ScalarExpression condition := by
    intro condition member
    have allNone := List.all_eq_true.mp alwaysActive (some condition) member
    simp at allNone
  have planGuards := GuardedPlanAssertions.lower_plan_guards_scalar
    state ep plan planAccepted effects guardScope noEpMapWrites
  have scalarOps := ScalarGuardedPlanAdmission.lower_admitted_ops
    state ep plan planAccepted
    (ScalarCellPublicFields.canonical_inputs_scalar_compatible entry.circuit values witness admittedInputs)
    effects guardScope
  have outputEvaluations :
      entry.circuit.outputs.mapM (evalOutput effectCtx values) =
        entry.circuit.outputs.mapM (evalOutput ctx values) := by
    simpa [effectCtx, entryEffectContext] using evalOutputs_pagedBindings ctx entry.pagedBindings
      entry.pagedBindingsV2 values
      entry.circuit.outputs
      (fun output member => (circuitScope.outputs output member).choose_spec)
  have planEvaluations : ∀ environment,
      GenericStateOps.evalPlan effectCtx environment plan =
        GenericStateOps.evalPlan ctx environment plan := by
    intro environment
    simpa [effectCtx, entryEffectContext] using evalPlan_pagedBindings ctx entry.pagedBindings
      entry.pagedBindingsV2
      environment plan scalarOps
  have evaluatedEffect : (do
      let outputs ← entry.circuit.outputs.mapM (evalOutput effectCtx values)
      let reads ← GenericStateInputValues.decodeReads
        (plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs)) witness
      GenericStateOps.evalPlan effectCtx ((outputs ++ values) ++ reads) plan) = .ok native := by
    simpa only [outputEvaluations, planEvaluations] using evaluated
  obtain ⟨outputs, _, _, _, next, finalSlots, finalReads, effectCircuitRun, _, _, _, encoded,
    layout, _, groups, _, returns, _⟩ :=
    ScalarStateSoundness.lowerEntrypoint_checked_state state entry .disabled effectCtx hash
      effectImplementation
      values witness streams publicGroups json call rows plan initial slots native final
      lowered decoded rowsParsed profile satisfies planAccepted
      (fun expected accepted => (scalarSchema expected accepted).1)
      admittedInputs circuitScope rfl alwaysActive scalarEffects noPagedMapWrites availability
      operands readAdmission planGuards admittedState evaluatedEffect checked
  have disclosure : Disclosure.entrypoint entry = .ok () := by
    rw [← Passes.pruneEntrypoint_disclosure]
    exact ScalarStateSoundness.lower_disclosure state ep plan planAccepted
  have restoredCircuitRun : entry.circuit.run ctx values = .ok outputs := by
    have restored := circuit_run_pagedBindings effectCtx ctx.pagedBindings
      ctx.pagedBindingsV2 entry.circuit
      values outputs witness effectImplementation.modulus admittedInputs circuitScope
      effectCircuitRun
    simpa [effectCtx, entryEffectContext] using restored
  have runContextInvariant : entry.run ctx values initial =
      entry.run effectCtx values initial := by
    unfold Entrypoint.run
    rw [disclosure, restoredCircuitRun, effectCircuitRun]
    simp [effectCtx, entryEffectContext, Bind.bind, Except.bind, Pure.pure, Except.pure]
  obtain ⟨returned, source, output⟩ := returns returnScope
  have sourceOriginal : entry.run ctx values initial = .ok (outputs ++ returned, next) := by
    rw [runContextInvariant]
    exact source
  obtain ⟨_, expected, _, expectedAccepted, _, _⟩ :=
    Zkir.lowerEntrypoint_validation_and_instructions state entry json lowered
  have groupFacts := groups (fun expected accepted => (scalarSchema expected accepted).2)
    (fun operation member => (scalarOps operation member).2)
  obtain ⟨groupExpected, acceptedGroups, guardedGroups, rawGroups⟩ := groupFacts
  have sameExpected := Except.ok.inj (acceptedGroups.symm.trans expectedAccepted)
  subst groupExpected
  exact ⟨outputs, returned, next, finalSlots, finalReads, sourceOriginal, encoded, layout,
    expected, expectedAccepted, guardedGroups, rawGroups, output⟩

end Noctium.Verification.GenericStateAcceptedSoundness
