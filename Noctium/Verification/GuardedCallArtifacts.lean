import Noctium.Verification.GuardedOutputRows
import Noctium.Verification.GuardedReturnTypeFrame
import Noctium.Verification.GuardedVmReadTranscript
import Noctium.Verification.GuardedZkirStateSoundness
import Noctium.Verification.ScalarReturnSoundness
import Noctium.Verification.ScalarStateSoundness
import Noctium.Verification.GenericStateLedgerAllocation
import Noctium.Verification.GenericStateAcceptedSoundness

namespace Noctium.Verification.GuardedCallArtifacts

open Backend NativeRelation ScalarNormalization
open GenericStateCircuitParts
open GenericStateInputValues (decodeReads)
open GenericStatePrefixEnvironment (AgreesOnTypes)
open GenericStateEffectStep
open GuardedImpactObservation GuardedImpactTranscript
open GuardedScalarCandidateState (runCheckedCandidates)
open GuardedStatementConsumption
open ScalarGuardedPlanAdmission (ScalarEffect)

private def entryEffectContext (ctx : EvalContext) (ep : Entrypoint) : EvalContext :=
  {({ctx with pagedBindings := ep.pagedBindings}) with
    pagedBindingsV2 := ep.pagedBindingsV2}

private def runtimeEntryEffectContext (ctx : EvalContext) (ep : Entrypoint) : EvalContext :=
  {ctx with pagedBindings := ep.pagedBindings, pagedBindingsV2 := ep.pagedBindingsV2}

private theorem scalarExpr_eval_pagedBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (bindingsV2 : List PagedOpaqueV2Binding)
    (env : EvalEnv) {ty : Ty} (expression : Expr ty)
    (_supported : ScalarExpression expression) :
    expression.eval {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env =
      expression.eval ctx env :=
  Expr.eval_pagedBindingMaps ctx env bindings bindingsV2 expression

private def ScalarActivityGuard : Option (Expr .bool) → Prop
  | none => True
  | some condition => ScalarExpression condition

private theorem evalActivity_pagedBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (bindingsV2 : List PagedOpaqueV2Binding)
    (env : EvalEnv) (guard : Option (Expr .bool))
    (supported : ScalarActivityGuard guard) :
    GuardedPlanExecution.evalActivity
        {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env guard =
      GuardedPlanExecution.evalActivity ctx env guard := by
  cases guard with
  | none => rfl
  | some condition =>
    simp [GuardedPlanExecution.evalActivity, scalarExpr_eval_pagedBindings
      ctx bindings bindingsV2 env condition supported]

private theorem evalActivities_pagedBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (bindingsV2 : List PagedOpaqueV2Binding)
    (env : EvalEnv)
    (guards : List (Option (Expr .bool)))
    (supported : ∀ guard ∈ guards, ScalarActivityGuard guard) :
    guards.mapM (GuardedPlanExecution.evalActivity
      {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env) =
      guards.mapM (GuardedPlanExecution.evalActivity ctx env) := by
  induction guards with
  | nil => rfl
  | cons guard rest ih =>
    have head := evalActivity_pagedBindings ctx bindings bindingsV2 env guard
      (supported guard (by simp))
    have restSupported : ∀ item ∈ rest, ScalarActivityGuard item := by
      intro item membership
      exact supported item (List.mem_cons_of_mem guard membership)
    have tail := ih restSupported
    simp only [List.mapM_cons, head, tail]

private theorem evalOp_pagedBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (bindingsV2 : List PagedOpaqueV2Binding)
    (env : EvalEnv) (operation : Impact.Op)
    (admitted : GenericStateOps.ScalarOperation operation)
    (fields : ∀ field ∈ operation.fields, ScalarExpression field) :
    GenericStateOps.evalOp
      {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env operation =
      GenericStateOps.evalOp ctx env operation := by
  cases operation with
  | dup => rfl
  | index _ _ => rfl
  | «member» => rfl
  | «insert» _ => rfl
  | mapIndex slot key =>
    cases key with
    | field expression =>
      have expressionSupported : ScalarExpression expression := by
        apply fields expression
        simp [Impact.Op.fields, Impact.Aligned.fields]
      simp only [GenericStateOps.evalOp, GenericStateOps.evalAligned]
      simp [scalarExpr_eval_pagedBindings ctx bindings bindingsV2 env expression expressionSupported]
    | foreignKey _ _ | bit _ | bitExpr _ | bytes32 _ | bytes _ _ | compress _
      | compressString _ | nativeFields _ | «counter» _ | u128 _ => cases admitted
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
    | _ => cases admitted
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
    | _ => cases admitted
  | _ => cases admitted

private theorem evalOperation_pagedBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (bindingsV2 : List PagedOpaqueV2Binding)
    (env : EvalEnv) (activity : Option _root_.Bool)
    (operation : Impact.Op) (admitted : GenericStateOps.ScalarOperation operation)
    (fields : ∀ field ∈ operation.fields, ScalarExpression field) :
    GuardedPlanExecution.evalOperation
      {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env activity operation =
      GuardedPlanExecution.evalOperation ctx env activity operation := by
  cases activity with
  | none =>
    change Except.map List.singleton
      (GenericStateOps.evalOp
        {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env operation) =
      Except.map List.singleton (GenericStateOps.evalOp ctx env operation)
    exact congrArg (Except.map List.singleton)
      (evalOp_pagedBindings ctx bindings bindingsV2 env operation admitted fields)
  | some active =>
    cases active
    · rfl
    · change Except.map List.singleton
        (GenericStateOps.evalOp
          {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env operation) =
        Except.map List.singleton (GenericStateOps.evalOp ctx env operation)
      exact congrArg (Except.map List.singleton)
        (evalOp_pagedBindings ctx bindings bindingsV2 env operation admitted fields)

private theorem evalOperations_pagedBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (bindingsV2 : List PagedOpaqueV2Binding)
    (env : EvalEnv) (operations : List Impact.Op)
    (activities : List (Option _root_.Bool))
    (admitted : ScalarOperationSyntax.AdmittedOps operations) :
    (operations.zip activities).mapM (fun item =>
      GuardedPlanExecution.evalOperation
        {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2}
        env item.2 item.1) =
    (operations.zip activities).mapM (fun item =>
      GuardedPlanExecution.evalOperation ctx env item.2 item.1) := by
  induction operations generalizing activities with
  | nil => rfl
  | cons operation rest ih =>
    cases activities with
    | nil => rfl
    | cons activity activities =>
      have operationAdmission := admitted operation (by simp)
      have head := evalOperation_pagedBindings ctx bindings bindingsV2 env activity operation
        operationAdmission.1 operationAdmission.2
      have restAdmitted : ScalarOperationSyntax.AdmittedOps rest := by
        intro item membership
        exact admitted item (List.mem_cons_of_mem operation membership)
      have tail := ih activities restAdmitted
      simp only [List.zip_cons_cons, List.mapM_cons, head, tail]

private def guardedEvalPlanBody (ctx : EvalContext) (env : EvalEnv) (plan : Impact.Plan) :
    Except String (List NativeState.Op) :=
  match (GuardedPlanActivity.operationGuards plan).mapM
      (GuardedPlanExecution.evalActivity ctx env) with
  | .error message => .error message
  | .ok activities =>
    match (plan.operations.zip activities).mapM (fun item =>
        GuardedPlanExecution.evalOperation ctx env item.2 item.1) with
    | .error message => .error message
    | .ok perOperation => .ok perOperation.flatten

private theorem evalPlanBody_pagedBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (bindingsV2 : List PagedOpaqueV2Binding)
    (env : EvalEnv) (plan : Impact.Plan)
    (admitted : ScalarOperationSyntax.AdmittedOps plan.operations)
    (guardsAdmitted : ∀ condition, some condition ∈ plan.activityGuards →
      ScalarExpression condition) :
    guardedEvalPlanBody
      {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env plan =
      guardedEvalPlanBody ctx env plan := by
  have operationGuardsSupported : ∀ guard ∈ GuardedPlanActivity.operationGuards plan,
      ScalarActivityGuard guard := by
    intro guard membership
    by_cases empty : plan.activityGuards.isEmpty
    · simp [GuardedPlanActivity.operationGuards, empty] at membership
      cases guard <;> simp_all [ScalarActivityGuard]
    · have guardMember : guard ∈ plan.activityGuards := by
        simpa [GuardedPlanActivity.operationGuards, empty] using membership
      cases guard with
      | none => trivial
      | some condition => exact guardsAdmitted condition guardMember
  have sameActivities := evalActivities_pagedBindings ctx bindings bindingsV2 env
    (GuardedPlanActivity.operationGuards plan) operationGuardsSupported
  unfold guardedEvalPlanBody
  rw [sameActivities]
  cases activityResult :
      (GuardedPlanActivity.operationGuards plan).mapM
        (GuardedPlanExecution.evalActivity ctx env) with
  | error message => rfl
  | ok activities =>
    have sameOperations := evalOperations_pagedBindings ctx bindings bindingsV2 env
      plan.operations activities admitted
    simp only
    rw [sameOperations]

private theorem evalPlan_pagedBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (bindingsV2 : List PagedOpaqueV2Binding)
    (env : EvalEnv) (plan : Impact.Plan)
    (admitted : ScalarOperationSyntax.AdmittedOps plan.operations)
    (guardsAdmitted : ∀ condition, some condition ∈ plan.activityGuards →
      ScalarExpression condition) :
    GuardedPlanExecution.evalPlan
      {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env plan =
      GuardedPlanExecution.evalPlan ctx env plan := by
  unfold GuardedPlanExecution.evalPlan
  change (if (GuardedPlanActivity.operationGuards plan).length = plan.operations.length
      then guardedEvalPlanBody
        {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env plan
      else .error "Impact operation activity guard count mismatch") =
    (if (GuardedPlanActivity.operationGuards plan).length = plan.operations.length
      then guardedEvalPlanBody ctx env plan
      else .error "Impact operation activity guard count mismatch")
  rw [evalPlanBody_pagedBindings ctx bindings bindingsV2 env plan admitted guardsAdmitted]

private theorem guarded_effect_availability_of_empty_paged_bindings
    (ctx : EvalContext) (state : List StateDecl) (effectEntry : Entrypoint)
    (frame : SourceEffects.Frame) (before : Impact.Plan) (items : List (Effect × Nat))
    (ctxEmpty : ctx.pagedBindings = []) (ctxV2Empty : ctx.pagedBindingsV2 = [])
    (planEmpty : before.pagedBindings = [])
    (scope : GenericStateCheckedReadTrace.GuardedScalarReadEffects effectEntry.effectGuards items) :
    GuardedStateEffectFold.EffectAvailability ctx state effectEntry frame before items := by
  induction items generalizing frame before with
  | nil => exact True.intro
  | cons item rest ih =>
    rcases item with ⟨effect, index⟩
    have headScope :
        GenericStateCheckedReadTrace.GuardedScalarReadEffect
          (effectEntry.effectGuardAt index) effect := by
      simpa [Entrypoint.effectGuardAt] using scope (effect, index) (by simp)
    have traceScope : GuardedEffectPrefix.ReadTraceEffect
        (effectEntry.effectGuardAt index) effect :=
      GenericStateCheckedReadTrace.guardedScalarReadEffect_prefixScope headScope
    have noPagedWrite : GuardedEffectPrefix.ReadTraceNoPagedMapWrite before.pagedBindings effect := by
      cases effect <;> simp [GuardedEffectPrefix.ReadTraceNoPagedMapWrite, planEmpty]
    have headAvailability :
        GuardedStateEffectFold.GuardedEffectStepAvailability ctx frame before
          (effectEntry.effectGuardAt index) effect := by
      cases guardProof : effectEntry.effectGuardAt index with
      | none =>
        rw [guardProof] at headScope
        cases headScope with
        | unguarded effectScope =>
          cases effectScope <;>
            simp [GuardedStateEffectFold.GuardedEffectStepAvailability,
              GenericStateEffectStep.SourceReadAvailable,
              GenericStateEffectStep.SourceWriteAvailable, ctxEmpty, ctxV2Empty, planEmpty]
      | some condition =>
        rw [guardProof] at headScope
        cases headScope with
        | «require» _ _ =>
          simp [GuardedStateEffectFold.GuardedEffectStepAvailability,
            GuardedStateEffectFold.GuardedWriteTargetAvailable,
            GenericStateEffectStep.SourceReadAvailable]
        | readCell _ _ _ _ =>
          simp [GuardedStateEffectFold.GuardedEffectStepAvailability,
            GuardedStateEffectFold.GuardedWriteTargetAvailable,
            GenericStateEffectStep.SourceReadAvailable, ctxEmpty, ctxV2Empty]
        | readMap _ _ _ _ _ _ =>
          simp [GuardedStateEffectFold.GuardedEffectStepAvailability,
            GuardedStateEffectFold.GuardedWriteTargetAvailable,
            GenericStateEffectStep.SourceReadAvailable]
        | writeCell _ _ _ _ =>
          simp [GuardedStateEffectFold.GuardedEffectStepAvailability,
            GuardedStateEffectFold.GuardedWriteTargetAvailable,
            GenericStateEffectStep.SourceReadAvailable, ctxEmpty, ctxV2Empty]
        | writeMap _ _ _ _ _ _ =>
          simp [GuardedStateEffectFold.GuardedEffectStepAvailability,
            GuardedStateEffectFold.GuardedWriteTargetAvailable,
            GenericStateEffectStep.SourceReadAvailable, ctxEmpty, ctxV2Empty, planEmpty]
    have tailScope :
        GenericStateCheckedReadTrace.GuardedScalarReadEffects effectEntry.effectGuards rest := by
      intro later membership
      exact scope later (List.mem_cons_of_mem _ membership)
    refine ⟨headAvailability, ?_⟩
    intro nextFrame nextPlan sourceStep appendStep
    have bindingsPreserved := GuardedEffectPrefix.appendEffectWithActivity_pagedBindings
      state effect (effectEntry.effectGuardAt index) before nextPlan traceScope noPagedWrite appendStep
    have nextPlanEmpty : nextPlan.pagedBindings = [] := by
      rw [bindingsPreserved, planEmpty]
    exact ih nextFrame nextPlan nextPlanEmpty tailScope

/-- The checked return requirements evaluate in the actual final source
environment. The typed complete frame supplies the interpretation used by
the expected artifact, while the effect proof transports it to source. -/
private theorem expected_returns_after_checked_call
    (state : List StateDecl) (sourceEntry : Entrypoint)
    (expected : Native.Expected) (plan : Impact.Plan)
    (ctx : EvalContext) (hash : Hash) (implementation : HashAgreement ctx hash)
    (assignment : Assignment) (frame : OutputFrame)
    (finalEnv complete : EvalEnv) (finalTypes : TypeEnv)
    (planAccepted : Impact.lower state (Passes.pruneEntrypoint sourceEntry) = .ok plan)
    (expectedAccepted : Native.expectedEntrypoint state (Passes.pruneEntrypoint sourceEntry) = .ok expected)
    (normalizedFrame : normalizeOutputs
      (entrypointSeedAliases (Passes.pruneEntrypoint sourceEntry) plan)
      (Passes.pruneEntrypoint sourceEntry).circuit.outputs = .ok frame)
    (scalarReads : ∀ readSpec ∈
      (plan.reads.drop (Impact.publicInputReadCount sourceEntry.circuit.inputs)).flatMap
        Impact.Read.scalarReads, scalarAliasReadType readSpec.ty)
    (typed : TypedEnvironment hash assignment frame.1 complete finalTypes)
    (agreement : AgreesOnTypes finalTypes finalEnv complete)
    (returns : ∀ returnValue ∈ sourceEntry.returns,
      returnValue.value.validate GenericStateEffectValidation.stateEffectCaps finalTypes = .ok ())
    (admittedReturns : ∀ returnValue ∈ sourceEntry.returns,
      Nonempty (ScalarType returnValue.ty) ∧ ScalarExpression returnValue.value)
    (assertions : ∀ term ∈ expected.assertions, interpret hash assignment term = some one)
    (bounds : ∀ bound ∈ expected.bounds,
      ∃ value, interpret hash assignment bound.1 = some value ∧ value.val ≤ bound.2) :
    ∃ returned,
      sourceEntry.evalReturns ctx finalEnv = .ok returned ∧
      expected.returns.map (interpret hash assignment) =
        returned.map (fun binding => some (scalar (valueNumber binding.2))) := by
  let ep := Passes.pruneEntrypoint sourceEntry
  obtain ⟨returnFrame, normalTerms, frameAccepted, normalized, expectedTerms,
    boundMembers, assertionMembers⟩ :=
    expectedEntrypoint_scalar_returns state ep expected plan planAccepted expectedAccepted
      scalarReads (fun item present => (admittedReturns item present).1)
  have sameFrame := Except.ok.inj (frameAccepted.symm.trans normalizedFrame)
  subst returnFrame
  have returnScope : ∀ returnValue ∈ sourceEntry.returns,
      returnValue.value.validate Capabilities.scalarFragment finalTypes = .ok () := by
    intro returnValue present
    rw [Capabilities.scalarFragment, ← GenericStateCaps.expr_validate_source_crypto]
    simpa [GenericStateEffectValidation.stateEffectCaps, Capabilities.source] using returns returnValue present
  obtain ⟨returned, evaluated, interpreted⟩ :=
    ScalarReturnSoundness.normalized_scalar_return_values ctx sourceEntry hash implementation
      assignment frame.1 finalEnv complete finalTypes typed agreement sourceEntry.returns
      normalTerms (fun item present => (admittedReturns item present).1)
      (fun item present => (admittedReturns item present).2) returnScope normalized
      (fun bound present => bounds bound (boundMembers bound present))
      (fun term present => assertions term (assertionMembers term present))
  refine ⟨returned, evaluated, ?_⟩
  simpa only [expectedTerms, List.map_map, Function.comp_def] using interpreted

/-- The checked artifacts and encoded initial state describe one guarded
scalar call. Its VM acceptance determines the ZKIR transcript and source
post-state. Successful Impact statement construction supplies the metadata
header used to project the same public instance from ZKIR. Admitted scalar
returns use the same final source environment and checked output row.
Entrypoint.run installs the entry's paged bindings before effects, so the
ledger plan and source effect result use that entry-scoped context. -/
theorem lower_checked_guarded_call_artifacts
    (state : List StateDecl) (sourceEntry : Entrypoint)
    (expected : Native.Expected) (plan : Impact.Plan)
    (ctx : EvalContext) (hash : Hash) (implementation : HashAgreement ctx hash)
    (values : EvalEnv) (assignment : Assignment)
    (zkirBytes : ArtifactBytes.Bytes) (json : Lean.Json) (rows : List GuardedScalarRows.Row)
    (initial : LedgerState) (slots : List NativeState.Slot) (final : NativeState.Machine)
    (emitted : Zkir.lowerEntrypoint state sourceEntry = .ok json)
    (artifact : GuardedZkirArtifact.check zkirBytes json = .ok rows)
    (ordinary : ∀ row ∈ rows, ordinaryHolds hash assignment row)
    (planAccepted : Impact.lower state (Passes.pruneEntrypoint sourceEntry) = .ok plan)
    (expectedAccepted :
      Native.expectedEntrypoint state (Passes.pruneEntrypoint sourceEntry) = .ok expected)
    (inputs : CanonicalInputs sourceEntry.circuit values assignment)
    (admitted : ScalarCircuitAdmission sourceEntry.circuit)
    (effects : ∀ effect ∈ sourceEntry.effects, ScalarEffect state effect)
    (guardsAdmitted : ∀ condition, some condition ∈ sourceEntry.effectGuards →
      ScalarExpression condition)
    (guardAdmission : plan.guards.all
      (fun guard => (ScalarExpressionAdmission.certify guard).isSome) = _root_.Bool.true)
    (admittedState : GenericStateEncoding.AdmittedState state initial slots)
    (checked : runCheckedCandidates ctx sourceEntry plan values assignment slots = some final)
    (profile : TargetProfile) (contractName : Lean.Name) (ctor : Option Constructor)
    (standaloneFile : _root_.Bool) (impactBytes : ArtifactBytes.Bytes) (budget : Nat)
    (keyWidth : Nat → Option Nat)
    (statementAdmitted :
      ImpactPlanStatementAgreement.admitsScalarPlan keyWidth plan = _root_.Bool.true)
    (statementMatched : ImpactPlanStatementAgreement.matchesBytes budget impactBytes
      (Compiler.nativePlanJson profile contractName state ctor (Passes.pruneEntrypoint sourceEntry)
        plan standaloneFile) = _root_.Bool.true) :
    let ep := Passes.pruneEntrypoint sourceEntry
    let effectCtx := entryEffectContext ctx ep
    let body := ((Zkir.lowerEntrypointBody ep plan).run {}).2
    (GuardedZkirArtifact.decodeBytes zkirBytes).map GuardedZkirArtifact.View.rows = .ok rows ∧
    body.next ≤ body.outputDefinitions ∧
    body.outputDefinitions ≤ body.instructions.size * Native.maxVectorLength ∧
    body.instructions.size ≤ Native.maxInstructions ∧
    ∃ (result candidates : EvalEnv) (operations : List NativeState.Op)
        (observations : List Observation),
      let complete := (result ++ values) ++ candidates
      let streams : Inputs :=
        ⟨operations.flatMap ImpactStatementScalar.opFields, final.reads.map NativeState.Cell.value⟩
      sourceEntry.circuit.run ctx values = .ok result ∧
      decodeReads (plan.reads.drop (Impact.publicInputReadCount sourceEntry.circuit.inputs))
        assignment = .ok candidates ∧
      GuardedPlanExecution.evalPlan effectCtx complete plan = .ok operations ∧
      NativeState.run operations ⟨[.vector slots], []⟩ = some final ∧
      consumeArtifact zkirBytes assignment streams = some observations ∧
      (∃ minimum, ∀ fuel, minimum ≤ fuel → ∃ raw,
        ArtifactBytes.parse impactBytes = .ok raw ∧
        ImpactPlanAgreement.evaluatePlan fuel effectCtx complete raw = some operations ∧
        ImpactTranscriptSchedule.evaluateSchedule fuel effectCtx complete keyWidth raw =
          some (observationActivity observations) ∧
        ∀ metadata fields,
          ImpactPlanStatement.fromBytes fuel effectCtx complete keyWidth impactBytes metadata =
            some fields →
          ∃ header : ImpactCallStatement.Header,
            ImpactPlanStatement.headerFor metadata operations (observationActivity observations) =
              some header ∧
            fromArtifact zkirBytes assignment header streams =
              some ⟨fields, observationActivity observations⟩ ∧
            ImpactPlanStatementAgreement.fromEntrypoint effectCtx complete state ep metadata =
              some fields) ∧
      ∃ finalTypes finalEnv finalState finalSlots,
        runEffectsWithGuardsAndEnv effectCtx ep.effects ep.effectGuards (result ++ values) initial =
          .ok (finalEnv, finalState) ∧
        GenericStateEncoding.encodeState state finalState = some finalSlots ∧
        final.stack = [.vector finalSlots] ∧
        AgreesOnTypes finalTypes finalEnv complete ∧
        (∀ returnValue ∈ ep.returns,
          returnValue.value.validate GenericStateEffectValidation.stateEffectCaps finalTypes = .ok ()) ∧
        ((∀ returnValue ∈ ep.returns,
            Nonempty (ScalarType returnValue.ty) ∧ ScalarExpression returnValue.value) →
          ∃ returned,
            sourceEntry.evalReturns effectCtx finalEnv = .ok returned ∧
            sourceEntry.run ctx values initial = .ok (result ++ returned, finalState) ∧
            GuardedOutputRows.emittedReturnValues assignment rows =
              returned.map (fun binding => scalar (valueNumber binding.2))) := by
  let ep := Passes.pruneEntrypoint sourceEntry
  let effectCtx := entryEffectContext ctx ep
  have epPagedBindingsEmpty : ep.pagedBindings = [] :=
    GenericStateAcceptedSoundness.lower_no_paged_bindings state ep plan planAccepted
  have epPagedBindingsV2Empty : ep.pagedBindingsV2 = [] :=
    GenericStateAcceptedSoundness.lower_no_paged_bindings_v2 state ep plan planAccepted
  have sourcePagedBindingsEmpty : sourceEntry.pagedBindings = [] := by
    simpa [ep, Passes.pruneEntrypoint] using epPagedBindingsEmpty
  have sourcePagedBindingsV2Empty : sourceEntry.pagedBindingsV2 = [] := by
    simpa [ep, Passes.pruneEntrypoint] using epPagedBindingsV2Empty
  have effectCtxEmpty : effectCtx.pagedBindings = [] := by
    simp [effectCtx, entryEffectContext, epPagedBindingsEmpty]
  have effectCtxV2Empty : effectCtx.pagedBindingsV2 = [] := by
    simp [effectCtx, entryEffectContext, epPagedBindingsV2Empty]
  have noPagedMapWrites : GenericStateCheckedReadTrace.MapWriteItemsDisjoint
      sourceEntry.pagedBindings sourceEntry.effects.zipIdx := by
    rw [sourcePagedBindingsEmpty]
    change ∀ effect ∈ (sourceEntry.effects.zipIdx).map Prod.fst,
      GuardedEffectPrefix.ReadTraceNoPagedMapWrite [] effect
    intro effect _
    cases effect <;> simp [GuardedEffectPrefix.ReadTraceNoPagedMapWrite]
  have effectCtxAgreement : HashAgreement effectCtx hash := by
    refine ⟨?_, ?_⟩
    · change ctx.modulus = Field.modulus
      exact implementation.modulus
    · intro domain left right
      change ctx.poseidon2 domain left right = Except.ok (hash [domain, left, right])
      exact implementation.calls domain left right
  obtain ⟨exactRows, result, candidates, operations, observations, executed, decoded,
    evaluated, vmRun, _, _, consumed⟩ :=
    GuardedVmReadTranscript.lower_checked_guarded_statement_consumes
      state sourceEntry .disabled expected plan ctx hash implementation values assignment
      zkirBytes json rows slots final emitted artifact ordinary planAccepted expectedAccepted
      inputs admitted effects guardsAdmitted guardAdmission checked
  obtain ⟨_, schema, compatible, plainReads, distinctReads, scalarReads, frame, framedResult, framedCandidates,
    normalized, framedExecuted, framedDecoded, baseTyped, typedPlan, fresh, aliases, _⟩ :=
    GuardedScalarCandidateSchedule.lower_checked_guarded_source_frame
      state sourceEntry .disabled expected plan ctx hash implementation values assignment
      zkirBytes json rows emitted artifact ordinary planAccepted expectedAccepted inputs admitted effects
  have sameResult : framedResult = result := Except.ok.inj
    ((show sourceEntry.circuit.run ctx values = .ok framedResult by
      simpa only [Passes.pruneEntrypoint, Passes.pruneCircuit_run] using framedExecuted).symm.trans executed)
  subst framedResult
  have sameCandidates := Except.ok.inj (framedDecoded.symm.trans decoded)
  subst framedCandidates
  have scope := ScalarGuardedActivityAdmission.lower_guarded_scalar_read_scope
    state ep plan planAccepted effects
  have noPagedTargets : ∀ inputPlan,
      Impact.publicInputPlan ep.circuit.inputs {pagedBindings := ep.pagedBindings} = .ok inputPlan →
      GenericStateCheckedReadTrace.MapWriteTargetsDisjoint inputPlan.pagedBindings ep.effects := by
    intro inputPlan inputAccepted
    have inputBindings := Impact.publicInputPlan_pagedBindings ep.circuit.inputs
      {pagedBindings := ep.pagedBindings} inputPlan inputAccepted
    have noPagedInput : GenericStateCheckedReadTrace.MapWriteItemsDisjoint
        inputPlan.pagedBindings ep.effects.zipIdx := by
      rw [inputBindings]
      simpa [ep, Passes.pruneEntrypoint] using noPagedMapWrites
    have zippedEffects : (ep.effects.zipIdx).map Prod.fst = ep.effects := by
      induction ep.effects with
      | nil => rfl
      | cons effect rest ih => simp
    change GenericStateCheckedReadTrace.MapWriteTargetsDisjoint inputPlan.pagedBindings
      ((ep.effects.zipIdx).map Prod.fst) at noPagedInput
    rw [zippedEffects] at noPagedInput
    exact noPagedInput
  have readGuards (readSpec : Impact.Read)
      (present : readSpec ∈ plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs))
      (condition : Expr .bool) (selected : readSpec.guard = some condition) :
      ScalarExpression condition :=
    guardsAdmitted condition (GuardedReadDescriptorTrace.lower_post_public_read_guard_mem
      state ep plan planAccepted scope noPagedTargets readSpec present condition selected)
  have scalarEffects := ScalarGuardedActivityAdmission.scalar_state_effects_of_admitted
    state sourceEntry.effects effects
  have operands (effect : Effect) (present : effect ∈ sourceEntry.effects) :=
    GuardedScalarOperands.of_admitted (effects effect present)
  have contextBindings : sourceEntry.pagedBindings = effectCtx.pagedBindings := by
    simp [effectCtx, entryEffectContext, ep, Passes.pruneEntrypoint]
  have contextBindingsV2 : sourceEntry.pagedBindingsV2 = effectCtx.pagedBindingsV2 := by
    simp [effectCtx, entryEffectContext, ep, Passes.pruneEntrypoint]
  have entryScope :
      GenericStateCheckedReadTrace.GuardedScalarReadEffects ep.effectGuards ep.effects.zipIdx := by
    simpa [ep, Passes.pruneEntrypoint] using scope
  have availabilityForEntry : ∀ inputPlan,
      inputPlan.pagedBindings = ep.pagedBindings →
      GuardedStateEffectFold.EffectAvailability
        effectCtx state ep
        (result ++ values, initial) inputPlan ep.effects.zipIdx := by
    intro inputPlan inputBindings
    have inputPlanEmpty : inputPlan.pagedBindings = [] :=
      inputBindings.trans epPagedBindingsEmpty
    exact guarded_effect_availability_of_empty_paged_bindings effectCtx state ep
      (result ++ values, initial) inputPlan ep.effects.zipIdx effectCtxEmpty
      effectCtxV2Empty inputPlanEmpty entryScope
  have activityGuardsAdmitted : ∀ guard, some guard ∈ plan.activityGuards →
      ScalarExpression guard := by
    intro guard present
    have guardChecks := (Bool.and_eq_true_iff.mp statementAdmitted).2
    have checkedGuard := List.all_eq_true.mp guardChecks (some guard) present
    have certified : (ScalarExpressionAdmission.certify guard).isSome = _root_.Bool.true := by
      simpa using checkedGuard
    cases proof : ScalarExpressionAdmission.certify guard with
    | none => simp [proof] at certified
    | some supported => exact supported.down
  have evaluatedForEntry : GuardedPlanExecution.evalPlan effectCtx
      ((result ++ values) ++ candidates) plan = .ok operations := by
    have admittedPlanOperations := ScalarGuardedPlanAdmission.lower_admitted_ops
      state ep plan planAccepted compatible effects guardsAdmitted
    have contextInvariant := evalPlan_pagedBindings ctx ep.pagedBindings ep.pagedBindingsV2
      ((result ++ values) ++ candidates) plan admittedPlanOperations activityGuardsAdmitted
    simpa [effectCtx, entryEffectContext] using contextInvariant.trans evaluated
  obtain ⟨_, _, artifactAgreement, finalTypes, finalEnv, finalState, finalSlots, finalReads,
    sourceRun, finalEncoded, layout, agree, validated, returns⟩ :=
    GuardedZkirStateSoundness.lowerEntrypoint_checked_guarded_state
      state sourceEntry .disabled effectCtx hash effectCtxAgreement assignment zkirBytes json rows plan expected
      frame (result ++ values) candidates initial slots operations final emitted artifact ordinary
      planAccepted expectedAccepted schema normalized baseTyped scope noPagedMapWrites
      availabilityForEntry contextBindings contextBindingsV2 plainReads fresh distinctReads
      aliases readGuards guardAdmission decoded scalarEffects operands compatible
      admittedState.encoded admittedState.distinctDeclarations admittedState.slotBound evaluatedForEntry
      vmRun observations consumed profile contractName ctor standaloneFile
      impactBytes budget keyWidth statementAdmitted statementMatched
  obtain ⟨boundedPlan, bounded, names, definitions, rowLimit⟩ :=
    GenericStateLedgerAllocation.lowerEntrypoint_allocation_bounds
      state sourceEntry json emitted
  have equalPlan := Except.ok.inj (bounded.symm.trans planAccepted)
  subst boundedPlan
  refine ⟨exactRows, names, definitions, rowLimit, result, candidates, operations, observations,
    executed, decoded, evaluatedForEntry,
    vmRun, consumed, ?_, finalTypes, finalEnv, finalState, finalSlots, sourceRun, finalEncoded,
    congrArg NativeState.Machine.stack layout, agree, returns, ?_⟩
  · obtain ⟨minimum, agreement⟩ := artifactAgreement
    refine ⟨minimum, ?_⟩
    intro fuel enough
    obtain ⟨raw, parsed, native, activity, _, fields⟩ := agreement fuel enough
    exact ⟨raw, parsed, native, activity, fields⟩
  · intro admittedReturns
    have typedFinal := GuardedReturnTypeFrame.lower_guarded_return_type_frame
      state ep plan hash assignment frame.1 ((result ++ values) ++ candidates) finalTypes
      planAccepted effects scope validated typedPlan
    have schemaFor (other : Native.Expected)
        (accepted : Native.expectedEntrypoint state ep = .ok other) :
        ∀ requirement ∈ other.rawInputs ++ other.inputs,
          requirement.ty.isForeign = _root_.Bool.false := by
      have same := Except.ok.inj (accepted.symm.trans expectedAccepted)
      subst other
      exact schema
    obtain ⟨rowExpected, rowAccepted, assertions, bounds, _, outputMeaning⟩ :=
      GuardedOutputRows.lowerEntrypoint_guardedOutputValues .disabled emitted artifact schemaFor ordinary
    have sameExpected := Except.ok.inj (rowAccepted.symm.trans expectedAccepted)
    subst rowExpected
    obtain ⟨returned, evaluatedReturns, returnMeaning⟩ := expected_returns_after_checked_call
      state sourceEntry expected plan effectCtx hash effectCtxAgreement assignment frame
      finalEnv ((result ++ values) ++ candidates) finalTypes planAccepted expectedAccepted
      normalized scalarReads typedFinal agree returns admittedReturns assertions bounds
    have disclosure : Disclosure.entrypoint sourceEntry = .ok () := by
      rw [← Passes.pruneEntrypoint_disclosure]
      exact ScalarStateSoundness.lower_disclosure state ep plan planAccepted
    have sourceEffects :
        runEffectsWithGuardsAndEnv effectCtx sourceEntry.effects sourceEntry.effectGuards
          (result ++ values) initial = .ok (finalEnv, finalState) := sourceRun
    have runAccepted : sourceEntry.run ctx values initial = .ok (result ++ returned, finalState) := by
      have sourceCtxEq : runtimeEntryEffectContext ctx sourceEntry = effectCtx := by
        simp [effectCtx, runtimeEntryEffectContext, entryEffectContext, ep,
          Passes.pruneEntrypoint]
      have sourceEffectsAtRuntime :
          runEffectsWithGuardsAndEnv (runtimeEntryEffectContext ctx sourceEntry)
            sourceEntry.effects sourceEntry.effectGuards (result ++ values) initial =
              .ok (finalEnv, finalState) := by
        rw [sourceCtxEq]
        exact sourceEffects
      have evaluatedReturnsAtRuntime :
          Entrypoint.evalReturns (runtimeEntryEffectContext ctx sourceEntry) sourceEntry finalEnv =
            .ok returned := by
        rw [sourceCtxEq]
        exact evaluatedReturns
      have sourceEffectsAtRuntimeRecord := sourceEffectsAtRuntime
      dsimp [runtimeEntryEffectContext] at sourceEffectsAtRuntimeRecord
      have evaluatedReturnsAtRuntimeRecord := evaluatedReturnsAtRuntime
      dsimp [runtimeEntryEffectContext] at evaluatedReturnsAtRuntimeRecord
      unfold Entrypoint.run
      simp only [disclosure, executed, Bind.bind, Except.bind, Pure.pure, Except.pure,
        admittedState.unshielded_frame, sourceEffectsAtRuntimeRecord,
        evaluatedReturnsAtRuntimeRecord]
    refine ⟨returned, evaluatedReturns, runAccepted, ?_⟩
    apply (List.map_inj_right (f := some) (fun _ _ => Option.some.inj)).mp
    simpa only [List.map_map, Function.comp_def] using outputMeaning.symm.trans returnMeaning

end Noctium.Verification.GuardedCallArtifacts
