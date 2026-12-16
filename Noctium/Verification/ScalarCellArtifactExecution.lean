import Noctium.Verification.ArtifactCertificate
import Noctium.Verification.GenericStateAcceptedSoundness
import Noctium.Verification.GenericStateCheckedSchedule
import Noctium.Verification.ImpactTypedEnvironment
import Noctium.Verification.ScalarCellImpactByteEvaluation
import Noctium.Verification.ScalarCellNativeTranscript
import Noctium.Verification.ScalarCellZkirByteBinding

namespace Noctium.Verification.ScalarCellArtifactExecution

open Lean Backend NativeRelation NativeRelationJson ScalarNormalization
open NativePrivacy
open ScalarCellSourceReads ScalarLedgerWitnessPreflight
open ScalarValidationOpcodeProfile (checkedScalarOpcodeProfile)

private def entryEffectContext (ctx : EvalContext) (ep : Entrypoint) : EvalContext :=
  {({ctx with pagedBindings := ep.pagedBindings}) with
    pagedBindingsV2 := ep.pagedBindingsV2}

private def pagedBindingContext (ctx : EvalContext) (bindings : List PagedOpaqueBinding)
    (bindingsV2 : List PagedOpaqueV2Binding) : EvalContext :=
  {({ctx with pagedBindings := bindings}) with pagedBindingsV2 := bindingsV2}

private theorem scalarExpr_eval_pagedBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (bindingsV2 : List PagedOpaqueV2Binding)
    (env : EvalEnv) {ty : Ty}
    (expression : Expr ty) (supported : ScalarExpression expression) :
    expression.eval (pagedBindingContext ctx bindings bindingsV2) env =
      expression.eval ctx env := by
  exact Expr.eval_pagedBindingMaps ctx env bindings bindingsV2 expression

private theorem runConstraints_pagedBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (bindingsV2 : List PagedOpaqueV2Binding)
    (env : EvalEnv) (conditions : List (Expr .bool))
    (supported : ∀ condition ∈ conditions, ScalarExpression condition) :
    runConstraints (pagedBindingContext ctx bindings bindingsV2) env conditions =
      runConstraints ctx env conditions := by
  induction conditions with
  | nil => rfl
  | cons condition rest ih =>
    have head := scalarExpr_eval_pagedBindings ctx bindings bindingsV2 env condition
      (supported condition (by simp))
    have restSupported : ∀ item ∈ rest, ScalarExpression item := by
      intro item hmem
      exact supported item (List.mem_cons_of_mem _ hmem)
    have tail := ih restSupported
    cases evaluation : condition.eval ctx env with
    | error message => simp [runConstraints, head, evaluation]
    | ok value =>
      cases value <;> simp [runConstraints, head, evaluation, tail]

private theorem evalOutputs_pagedBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (bindingsV2 : List PagedOpaqueV2Binding)
    (env : EvalEnv) (outItems : List Output)
    (supported : ∀ outItem ∈ outItems, ScalarExpression outItem.value) :
    outItems.mapM (evalOutput (pagedBindingContext ctx bindings bindingsV2) env) =
      outItems.mapM (evalOutput ctx env) := by
  induction outItems with
  | nil => rfl
  | cons outItem rest ih =>
    have headEval := scalarExpr_eval_pagedBindings ctx bindings bindingsV2 env outItem.value
      (supported outItem (by simp))
    have head : evalOutput (pagedBindingContext ctx bindings bindingsV2) env outItem =
        evalOutput ctx env outItem := by
      simp [evalOutput, headEval]
    have restSupported : ∀ item ∈ rest, ScalarExpression item.value := by
      intro item hmem
      exact supported item (List.mem_cons_of_mem _ hmem)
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
    circuit.run (pagedBindingContext ctx bindings bindingsV2) values = .ok result := by
  let effectCtx := pagedBindingContext ctx bindings bindingsV2
  have validation : circuit.validate (evaluationCapabilities ctx) = .ok () := by
    cases validationResult : circuit.validate (evaluationCapabilities ctx) with
    | error diagnostic => simp [Circuit.run, validationResult, Bind.bind, Except.bind] at success
    | ok validationValue =>
      have valueEq : validationValue = () := Subsingleton.elim _ _
      rw [valueEq] at validationResult
  have targetValidation : circuit.validate (evaluationCapabilities effectCtx) = .ok () := by
        simpa [effectCtx, pagedBindingContext, evaluationCapabilities] using validation
  obtain ⟨sourceConstraints, sourceOutputs⟩ :=
    ScalarNormalization.circuit_run_steps ctx circuit values result success
  have targetConstraints : runConstraints effectCtx values circuit.constraints = .ok () := by
    rw [show runConstraints effectCtx values circuit.constraints =
      runConstraints ctx values circuit.constraints by
        simpa [effectCtx, pagedBindingContext] using runConstraints_pagedBindings ctx bindings bindingsV2 values
          circuit.constraints admitted.constraints]
    exact sourceConstraints
  have targetOutputs : circuit.outputs.mapM (evalOutput effectCtx values) = .ok result := by
    rw [show circuit.outputs.mapM (evalOutput effectCtx values) =
      circuit.outputs.mapM (evalOutput ctx values) by
        simpa [effectCtx, pagedBindingContext] using evalOutputs_pagedBindings ctx bindings bindingsV2 values
          circuit.outputs (fun outputBinding hmem =>
            (admitted.outputs outputBinding hmem).choose_spec)]
    exact sourceOutputs
  have targetModulus : effectCtx.modulus = Field.modulus := by
    simpa [effectCtx, pagedBindingContext] using modulus
  simpa [effectCtx] using ScalarNormalization.circuit_run_preflight effectCtx targetModulus
    circuit values result inputs admittedInputs targetValidation targetConstraints targetOutputs

private theorem sourceRun_pagedBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (bindingsV2 : List PagedOpaqueV2Binding)
    (sourceEntry : Entrypoint)
    (values result : EvalEnv) (initial next : LedgerState) (inputs : Assignment)
    (modulus : ctx.modulus = Field.modulus)
    (admittedInputs : CanonicalInputs sourceEntry.circuit values inputs)
    (admitted : ScalarCircuitAdmission sourceEntry.circuit)
    (success : sourceEntry.run ctx values initial = .ok (result, next)) :
    sourceEntry.run (pagedBindingContext ctx bindings bindingsV2) values initial =
      .ok (result, next) := by
  obtain ⟨outputs, _, _, circuitSuccess, _, _, _⟩ :=
    ScalarLedgerWitnessSource.entrypoint_run_steps ctx sourceEntry values result initial next success
  have scopedCircuitSuccess := circuit_run_pagedBindings ctx bindings bindingsV2
    sourceEntry.circuit values outputs
    inputs modulus admittedInputs admitted circuitSuccess
  unfold Entrypoint.run at success ⊢
  cases disclosure : Disclosure.entrypoint sourceEntry with
  | error _ => simp [disclosure, Bind.bind, Except.bind] at success
  | ok accepted =>
    cases accepted
    rw [circuitSuccess] at success
    rw [scopedCircuitSuccess]
    cases ctx
    simp only [disclosure, pagedBindingContext, Bind.bind, Except.bind,
      Pure.pure, Except.pure] at success ⊢
    exact success

private theorem evalReturns_pagedBindings (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (bindingsV2 : List PagedOpaqueV2Binding)
    (sourceEntry : Entrypoint) (env : EvalEnv)
    (supported : ∀ outItem ∈ sourceEntry.returns,
      ∃ _ : ScalarType outItem.ty, ScalarExpression outItem.value) :
    Entrypoint.evalReturns (pagedBindingContext ctx bindings bindingsV2) sourceEntry env =
      Entrypoint.evalReturns ctx sourceEntry env := by
  cases sourceEntry with
  | mk name circuit callInputs callInputViews effects returnBindings returnViews span effectSpans
      effectGuards pagedBindings pagedBindingsV2 =>
    induction returnBindings with
    | nil => rfl
    | cons outItem rest ih =>
      obtain ⟨_, expressionSupported⟩ := supported outItem (by simp)
      have headEval := scalarExpr_eval_pagedBindings ctx bindings bindingsV2 env outItem.value
        expressionSupported
      have restSupported : ∀ item ∈ rest,
          ∃ _ : ScalarType item.ty, ScalarExpression item.value := by
        intro item hmem
        exact supported item (List.mem_cons_of_mem _ hmem)
      have tailEval := ih restSupported
      simp only [Entrypoint.evalReturns] at tailEval
      simp only [Entrypoint.evalReturns, List.mapM_cons]
      rw [tailEval]
      rw [headEval]
      simp only [canonical_eq]
      simp [pagedBindingContext] <;> rfl

private theorem except_bind_ok {α β ε} {first : Except ε α}
    {next : α → Except ε β} {result : β} :
    (first >>= next) = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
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
    (aliases : Backend.Native.AliasEnvironment)
    (operations : List Impact.Op) (initialBounds : List (Backend.Native.Term × Nat))
    (result : List (List Backend.Native.Term) × List (Backend.Native.Term × Nat) × List Backend.Native.Term)
    (accepted : Backend.Native.collectOperations span aliases operations initialBounds = .ok result) :
    result.1.length = (operations.map (fun operation => operation.fieldGroups.length)).sum := by
  unfold Backend.Native.collectOperations at accepted
  rcases except_bind_ok.mp accepted with ⟨pieces, piecesAccepted, resultAccepted⟩
  have pieceCounts := list_mapM_map_eq operations
    (Backend.Native.collectOperation span aliases) pieces
    (fun piece => piece.1.length) (fun operation => operation.fieldGroups.length)
    piecesAccepted (fun operation piece stepAccepted =>
      collectOperation_groupCount span aliases operation piece stepAccepted)
  have groupsShape := congrArg Prod.fst (Except.ok.inj resultAccepted)
  rw [← groupsShape, List.length_flatMap, pieceCounts]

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
      intro item hmem
      exact allNone item (List.mem_cons_of_mem _ hmem)
    simp only [List.mapM_cons, GenericStateCircuitParts.normalizeActivityGuard, ih restNone]
    rfl

private theorem list_mapM_of_map_some {α β} (function : α → Option β)
    {items : List α} {values : List β}
    (matched : items.map function = values.map some) :
    items.mapM function = some values := by
  induction items generalizing values with
  | nil => cases values <;> simp_all
  | cons head tail ih =>
    cases values with
    | nil => simp at matched
    | cons value rest =>
      simp only [List.map_cons, List.cons.injEq] at matched
      simp [List.mapM_cons, matched.1, ih matched.2]

private theorem expectedImpactPayloadsFrom_constantOne
    (hash : Hash) (inputs : Assignment) (expected : Backend.Native.Expected)
    (guardShape : expected.groupGuards =
      List.replicate expected.groups.length (.constant 1)) :
    ∀ {ordinal count payloads}, ordinal + count = expected.groups.length →
      (expected.groups.drop ordinal).map
        (fun group => group.map (interpret hash inputs)) =
          payloads.map (List.map some) →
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
        have headSelected : (expected.groups.drop ordinal)[0]? = some group := by
          simp [suffix]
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
        have payloadValues := list_mapM_of_map_some (interpret hash inputs) headMeaning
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
    (hash : Hash) (inputs : Assignment) (expected : Backend.Native.Expected)
    (payloads : List (List Scalar))
    (guardShape : expected.groupGuards =
      List.replicate expected.groups.length (.constant 1))
    (meaning : expected.groups.map (fun group => group.map (interpret hash inputs)) =
      payloads.map (List.map some)) :
    RangeDedupAcceptedArray.expectedImpactPayloads hash inputs expected = some payloads := by
  unfold RangeDedupAcceptedArray.expectedImpactPayloads
  apply expectedImpactPayloadsFrom_constantOne hash inputs expected guardShape
  · simp
  · simpa using meaning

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

private theorem scalarType_aliasReadType {ty : Ty} (supported : Nonempty (ScalarType ty)) :
    GenericStateCircuitParts.scalarAliasReadType ty := by
  rcases supported with ⟨scalarType⟩
  cases scalarType with
  | native => exact Or.inl rfl
  | bool => exact Or.inr (Or.inl rfl)
  | uint maximum => exact Or.inr (Or.inr ⟨maximum, rfl⟩)

private theorem singletonFieldGroupCount (operations : List Impact.Op)
    (single : ∀ operation ∈ operations, operation.fieldGroups = [operation.fields]) :
    (operations.map (fun operation => operation.fieldGroups.length)).sum = operations.length := by
  induction operations with
  | nil => rfl
  | cons operation rest ih =>
    have operationSingle := single operation (by simp)
    have restSingle : ∀ later ∈ rest, later.fieldGroups = [later.fields] := by
      intro later present
      exact single later (List.mem_cons_of_mem _ present)
    have restCount := ih restSingle
    simpa [operationSingle, restCount] using (Nat.add_comm 1 rest.length)

private theorem expected_all_active_group_guards (state : List StateDecl)
    (sourceEntry : Entrypoint) (expected : Backend.Native.Expected) (plan : Impact.Plan)
    (keyWidth : Nat → Option Nat)
    (lowered : Impact.lower state sourceEntry = .ok plan)
    (expectedAccepted : Native.expectedEntrypoint state sourceEntry = .ok expected)
    (planAdmitted : ImpactPlanStatementAgreement.admitsScalarPlan keyWidth plan = _root_.Bool.true)
    (cellEffects : ScalarCellEffects state sourceEntry.effects)
    (unguarded : sourceEntry.effectGuards = []) :
    expected.groupGuards = List.replicate expected.groups.length (.constant 1) := by
  have sourceScope := ScalarCellPlanScope.lower_scope state sourceEntry plan lowered unguarded cellEffects
  have planValid := Impact.lower_validated state sourceEntry plan lowered
  obtain ⟨guardShape, _⟩ := plan.validate_activity_success sourceEntry planValid
  have single := ImpactPlanStatementAgreement.admitsScalarPlan_single_groups planAdmitted
  obtain ⟨_, _, _, widths⟩ := ImpactTranscriptSchedule.scalar_source_shapes plan guardShape single
  have sourceLength : (GenericStateCircuitParts.activityGuardSources plan).length =
      plan.operations.length := by
    calc
      _ = (plan.operations.flatMap (fun operation => operation.fieldGroups.map List.length)).length :=
        ImpactTranscriptSchedule.sourceGroupGuards_length plan guardShape single
      _ = plan.operations.length := by simp [widths]
  obtain ⟨partsPlan, outputFrame, aliases, inputState, conditions, guards,
    constraintCollection, guardCollection, operationFrame, returnsFrame, activities,
    partsLowered, _, _, _, _, _, _, _, operationsAccepted, _, _, _, groupsShape, _, _, _, _, _, _⟩ :=
    GenericStateCircuitParts.expectedEntrypoint_parts state sourceEntry expected expectedAccepted
  have samePlan : partsPlan = plan := Except.ok.inj (partsLowered.symm.trans lowered)
  subst partsPlan
  have operationGroupCount := collectOperations_groupCount sourceEntry.span aliases plan.operations
    outputFrame.2.1 operationFrame operationsAccepted
  have fieldGroupCount := singletonFieldGroupCount plan.operations single
  have groupsLength : expected.groups.length = plan.operations.length := by
    calc
      expected.groups.length = operationFrame.1.length := congrArg List.length groupsShape
      _ = (plan.operations.map (fun operation => operation.fieldGroups.length)).sum :=
        operationGroupCount
      _ = plan.operations.length := fieldGroupCount
  have scalarReads : ∀ descriptor ∈
      (plan.reads.drop (Impact.publicInputReadCount sourceEntry.circuit.inputs)).flatMap
        Impact.Read.scalarReads, GenericStateCircuitParts.scalarAliasReadType descriptor.ty := by
    intro descriptor present
    obtain ⟨sourceRead, sourceMember, scalarMember⟩ := List.mem_flatMap.mp present
    obtain ⟨plain, scalarType⟩ := sourceScope.2 sourceRead sourceMember
    have readSame : descriptor = sourceRead := by
      rw [Impact.Read.scalarReads, plain.1] at scalarMember
      simpa using scalarMember
    subst descriptor
    exact scalarType_aliasReadType scalarType
  obtain ⟨activityFrame, activity, _, normalizedActivity, guardShapeExpected, _, _⟩ :=
    GenericStateCircuitParts.expectedEntrypoint_activity state sourceEntry expected plan
      lowered expectedAccepted scalarReads
  have sourcesNone := activityGuardSources_all_none plan sourceScope.1
  let sources := GenericStateCircuitParts.activityGuardSources plan
  have normalizedNone := activitySources_normalize_none sourceEntry activityFrame.1 sources
    sourcesNone
  have activityShape : activity = sources.map
      (fun _ => ({term := Backend.Native.Term.constant 1} : Backend.Native.Normalized)) :=
    Except.ok.inj (normalizedActivity.symm.trans normalizedNone)
  have mappedTerms :
      List.map (fun normalized : Backend.Native.Normalized => normalized.term)
        (sources.map (fun _ => ({term := Backend.Native.Term.constant 1} : Backend.Native.Normalized))) =
          List.replicate sources.length (Backend.Native.Term.constant 1) := by
    induction sources with
    | nil => rfl
    | cons source rest ih =>
      simp only [List.map_cons]
      exact congrArg (List.cons (Backend.Native.Term.constant 1)) ih
  rw [guardShapeExpected, activityShape]
  rw [mappedTerms, sourceLength, groupsLength]

/-- Every effect is unconditional, and the metadata uses a shape accepted by
the production entrypoint validator. -/
def AllNoneEffectGuards (sourceEntry : Entrypoint) : Prop :=
  (sourceEntry.effectGuards.isEmpty || sourceEntry.effectGuards.length == sourceEntry.effects.length) = Bool.true ∧
    sourceEntry.effectGuards.all Option.isNone = Bool.true

private def withoutEffectGuards (sourceEntry : Entrypoint) : Entrypoint :=
  { sourceEntry with effectGuards := [] }

private theorem effectGuardAt_eq_none (sourceEntry : Entrypoint)
    (guards : AllNoneEffectGuards sourceEntry) (index : Nat) :
    sourceEntry.effectGuardAt index = none :=
  GuardedEffectEvaluation.all_none_guard_at sourceEntry.effectGuards guards.2 index

private theorem effectGuardOptionAt_eq_none (sourceEntry : Entrypoint)
    (guards : AllNoneEffectGuards sourceEntry) (index : Nat) :
    sourceEntry.effectGuards[index]?.getD none = none := by
  change sourceEntry.effectGuardAt index = none
  exact effectGuardAt_eq_none sourceEntry guards index

private theorem clearedGuardAt (sourceEntry : Entrypoint) (index : Nat) :
    (withoutEffectGuards sourceEntry).effectGuardAt index = none := by
  simp [Entrypoint.effectGuardAt, withoutEffectGuards]

private theorem validate_withoutEffectGuards (caps : Capabilities) (state : List StateDecl)
    (sourceEntry : Entrypoint) (guards : AllNoneEffectGuards sourceEntry)
    (noPagedBindings : sourceEntry.pagedBindings = []) :
    (withoutEffectGuards sourceEntry).validate caps state = sourceEntry.validate caps state := by
  have prechecks : Entrypoint.validateEffectPrechecks caps state (withoutEffectGuards sourceEntry) =
      Entrypoint.validateEffectPrechecks caps state sourceEntry := by
    cases sourceEntry with
    | mk name circuit callInputs callInputViews effects returns returnViews span effectSpans effectGuards pagedBindings =>
      have noBindings : pagedBindings = [] := noPagedBindings
      simp [Entrypoint.validateEffectPrechecks, withoutEffectGuards, guards.1, noBindings]
      all_goals rfl
  have checkEffect (effect : Effect) (index : Nat) (env : TypeEnv) :
      Entrypoint.validateEffectStep caps state (withoutEffectGuards sourceEntry) effect index env =
        Entrypoint.validateEffectStep caps state sourceEntry effect index env := by
    unfold Entrypoint.validateEffectStep Entrypoint.validateEffectGuard
    rw [clearedGuardAt, effectGuardAt_eq_none sourceEntry guards]
    dsimp only
    rfl
  unfold Entrypoint.validate Entrypoint.validateEffectPrefix Entrypoint.validateEffectLoop
  rw [prechecks]
  have effects : (withoutEffectGuards sourceEntry).effects = sourceEntry.effects := rfl
  simp only [effects, checkEffect]
  rfl

private theorem disclosure_withoutEffectGuards (sourceEntry : Entrypoint)
    (guards : AllNoneEffectGuards sourceEntry) :
    Disclosure.entrypoint (withoutEffectGuards sourceEntry) = Disclosure.entrypoint sourceEntry := by
  simp only [Disclosure.entrypoint, clearedGuardAt, effectGuardAt_eq_none sourceEntry guards]
  rfl

private theorem lower_withoutEffectGuards (state : List StateDecl) (sourceEntry : Entrypoint)
    (guards : AllNoneEffectGuards sourceEntry) (noPagedBindings : sourceEntry.pagedBindings = []) :
    Impact.lower state (withoutEffectGuards sourceEntry) = Impact.lower state sourceEntry := by
  have append (initial : Impact.Plan) :
      Impact.appendEffectsGuardedWithBoundaries state sourceEntry.effects [] initial =
        Impact.appendEffectsGuardedWithBoundaries state sourceEntry.effects sourceEntry.effectGuards
          initial := by
    simp only [Impact.appendEffectsGuardedWithBoundaries, guards.1, List.isEmpty_nil,
      Bool.true_or, ite_true, List.getElem?_nil, Option.getD_none,
      GuardedEffectEvaluation.all_none_guard_at sourceEntry.effectGuards guards.2]
  unfold Impact.lower Impact.lowerWithEffectBoundaries
  rw [validate_withoutEffectGuards _ _ sourceEntry guards noPagedBindings,
    disclosure_withoutEffectGuards sourceEntry guards]
  rw [show Impact.sourceNames (withoutEffectGuards sourceEntry) = Impact.sourceNames sourceEntry from rfl]
  simp only [withoutEffectGuards, append]
  rfl

private theorem expected_withoutEffectGuards (state : List StateDecl) (sourceEntry : Entrypoint)
    (guards : AllNoneEffectGuards sourceEntry) (noPagedBindings : sourceEntry.pagedBindings = []) :
    Native.expectedEntrypoint state (withoutEffectGuards sourceEntry) =
      Native.expectedEntrypoint state sourceEntry := by
  simp only [Native.expectedEntrypoint,
    lower_withoutEffectGuards state sourceEntry guards noPagedBindings]
  rfl

private theorem run_withoutEffectGuards (ctx : EvalContext) (sourceEntry : Entrypoint)
    (guards : AllNoneEffectGuards sourceEntry) (values : EvalEnv) (initial : LedgerState) :
    (withoutEffectGuards sourceEntry).run ctx values initial = sourceEntry.run ctx values initial := by
  have noGuard (index : Nat) : sourceEntry.effectGuards[index]?.getD none = none :=
    effectGuardOptionAt_eq_none sourceEntry guards index
  have execute (runCtx : EvalContext) (env : EvalEnv) (state : LedgerState) :
      runEffectsWithGuardsAndEnv runCtx sourceEntry.effects [] env state =
        runEffectsWithGuardsAndEnv runCtx sourceEntry.effects sourceEntry.effectGuards env state := by
    simp [runEffectsWithGuardsAndEnv, guards.1, guards.2, noGuard]
  unfold Entrypoint.run
  rw [disclosure_withoutEffectGuards sourceEntry guards]
  simp only [withoutEffectGuards, execute]
  rfl

private theorem lowerZkir_withoutEffectGuards (state : List StateDecl) (sourceEntry : Entrypoint)
    (guards : AllNoneEffectGuards (Passes.pruneEntrypoint sourceEntry))
    (noPagedBindings : (Passes.pruneEntrypoint sourceEntry).pagedBindings = []) :
    Zkir.lowerEntrypoint state (withoutEffectGuards sourceEntry) = Zkir.lowerEntrypoint state sourceEntry := by
  change (Zkir.lowerPrunedEntrypoint state (withoutEffectGuards (Passes.pruneEntrypoint sourceEntry)) >>= _) =
    (Zkir.lowerPrunedEntrypoint state (Passes.pruneEntrypoint sourceEntry) >>= _)
  simp only [Zkir.lowerPrunedEntrypoint,
    lower_withoutEffectGuards _ _ guards noPagedBindings,
    expected_withoutEffectGuards _ _ guards noPagedBindings]
  rfl

/-- Compose checked byte parsing and independent build identity with the
scalar-cell source proof. The call bytes retain the raw header. The plan
bytes must parse to the full emitted plan tree and pass the operation schedule
check. Source reads use the entry-scoped paged bindings installed by
`Entrypoint.run`. Other context-dependent facts remain stated at the caller
context and follow from scalar-expression invariance. The result concerns
Lean's byte and VM models. -/
theorem lowerEntrypoint_checked_artifact_execution
    (profile : TargetProfile) (contractName : Name) (ctor : Option Constructor)
    (standaloneFile : _root_.Bool)
    (ctx : EvalContext) (hash : Hash) (implementation : HashAgreement ctx hash)
    (declarations : List StateDecl) (ep : Entrypoint) (plan : Impact.Plan)
    (values result : EvalEnv) (initial next : LedgerState)
    (inputs : NativeRelation.Assignment) (initialSlots : List NativeState.Slot)
    (authority : ArtifactCertificate.Authority) (build : ArtifactCertificate.BuildIdentity)
    (sourceIdentity : String) (planBytes callBytes : ArtifactBytes.Bytes) (budget : Nat)
    (keyWidth : Nat → Option Nat) {call : ScalarCall}
    (authenticated : ArtifactCertificate.Authenticated authority build sourceIdentity planBytes callBytes)
    (lowered : Zkir.lowerEntrypoint declarations ep = .ok (ArtifactBytes.tree callBytes))
    (callDecoded : ScalarCellZkirByteBinding.decodeScalarCallBytes callBytes = .ok call)
    (planAccepted : Impact.lower declarations (Passes.pruneEntrypoint ep) = .ok plan)
    (planParsed : ArtifactBytes.parse planBytes =
      .ok (Compiler.nativePlanJson profile contractName declarations ctor
        (Passes.pruneEntrypoint ep) plan standaloneFile))
    (planMatched : ImpactPlanStatementAgreement.matchesBytes budget planBytes
      (Compiler.nativePlanJson profile contractName declarations ctor
        (Passes.pruneEntrypoint ep) plan standaloneFile) = Bool.true)
    (planAdmitted : ImpactPlanStatementAgreement.admitsScalarPlan keyWidth plan = Bool.true)
    (opcodeProfile : checkedScalarOpcodeProfile
      (defaultEntrypointRows ep plan).toList.zipIdx call.body.instructions = Bool.true)
    (admittedInputs : CanonicalInputs ep.circuit values inputs)
    (circuitAdmission : ScalarCircuitAdmission ep.circuit)
    (returnScope : ∀ declaredReturn ∈ ep.returns,
      ∃ _ : ScalarType declaredReturn.ty, ScalarExpression declaredReturn.value)
    (guards : AllNoneEffectGuards ep)
    (cellScope : ScalarCellEffects declarations ep.effects)
    (cellOperands : ∀ effect ∈ ep.effects, ScalarCellOperand effect)
    (admittedState : GenericStateEncoding.AdmittedState declarations initial initialSlots)
    (success : ep.run ctx values initial = .ok (result, next)) :
    let planTree := Compiler.nativePlanJson profile contractName declarations ctor
      (Passes.pruneEntrypoint ep) plan standaloneFile
    ExactArtifactBinding ArtifactBytes.Bytes ArtifactCertificate.BuildIdentity sourceIdentity planBytes callBytes
      planTree (ArtifactBytes.tree callBytes) build ArtifactBytes.parse (ArtifactCertificate.Authenticated authority) ∧
    ∃ expected outputs finalEnv entries assignment readValues operations finalSlots returned,
      Native.expectedEntrypoint declarations (Passes.pruneEntrypoint ep) = .ok expected ∧
      sourceReadInputs (entryEffectContext ctx ep)
        ep.effects (Impact.publicInputReadCount ep.circuit.inputs)
        (outputs ++ values,
          {initial with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []}) =
        .ok (entries, (finalEnv, next)) ∧
      CircuitSatisfies hash call.body
        ⟨ScalarValidatedProgram.inputValues expected .public
            (ScalarCellWitnessReadSeed.seedReadValues inputs entries),
          ScalarValidatedProgram.inputValues expected .private
            (ScalarCellWitnessReadSeed.seedReadValues inputs entries)⟩
        assignment (NativeState.groups operations) ∧
      call.arguments.map assignment = expected.rawInputs.map
        (fun input => ScalarCellWitnessReadSeed.seedReadValues inputs entries input.identifier) ∧
      GenericStateInputValues.decodeReads
        (plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)) assignment = .ok readValues ∧
      GenericStateCheckedSchedule.CheckedPlan ctx ep plan values assignment initialSlots
        ⟨[.vector finalSlots],
          ScalarCellNativePublicPrefix.sourcePublicCells ep.circuit.inputs inputs ++
            ScalarCellNativeTrace.tapeCells entries⟩ ∧
      (∃ minimum, ∀ fuel, minimum ≤ fuel →
        ImpactPlanAgreement.evaluatePlan fuel ctx ((outputs ++ values) ++ readValues) planTree =
          some operations ∧
        ImpactPlanAgreement.runPlanBytes fuel ctx ((outputs ++ values) ++ readValues) planBytes
          (GenericStateEncoding.initial initialSlots) =
          some ⟨[.vector finalSlots],
            ScalarCellNativePublicPrefix.sourcePublicCells ep.circuit.inputs inputs ++
              ScalarCellNativeTrace.tapeCells entries⟩) ∧
      GenericStateEncoding.encodeState declarations next = some finalSlots ∧
      ep.evalReturns ctx finalEnv = .ok returned ∧ result = outputs ++ returned ∧
      call.body.returns assignment = returned.map (fun binding => scalar (valueNumber binding.2)) := by
  -- Reuse the empty-guard proof after transporting the actual lowering and source run.
  let plain := withoutEffectGuards ep
  let effectCtx := entryEffectContext ctx ep
  have prunedGuards : AllNoneEffectGuards (Passes.pruneEntrypoint ep) := guards
  have noPlainBindings : (Passes.pruneEntrypoint ep).pagedBindings =
      [] := GenericStateAcceptedSoundness.lower_no_paged_bindings declarations
        (Passes.pruneEntrypoint ep) plan planAccepted
  have plainLowered : Zkir.lowerEntrypoint declarations plain = .ok (ArtifactBytes.tree callBytes) :=
    (lowerZkir_withoutEffectGuards declarations ep prunedGuards noPlainBindings).trans lowered
  have plainPlan : Impact.lower declarations (Passes.pruneEntrypoint plain) = .ok plan :=
    (lower_withoutEffectGuards declarations (Passes.pruneEntrypoint ep) prunedGuards
      noPlainBindings).trans planAccepted
  have effectImplementation : HashAgreement effectCtx hash := by
    refine ⟨?_, ?_⟩
    · change ctx.modulus = Field.modulus
      exact implementation.modulus
    · intro domain left right
      change ctx.poseidon2 domain left right = Except.ok (hash [domain, left, right])
      exact implementation.calls domain left right
  have effectSuccess : ep.run effectCtx values initial = .ok (result, next) := by
    simpa [effectCtx, entryEffectContext, pagedBindingContext] using sourceRun_pagedBindings ctx
      ep.pagedBindings ep.pagedBindingsV2 ep values result
      initial next inputs implementation.modulus admittedInputs circuitAdmission success
  have plainRun : plain.run effectCtx values initial = .ok (result, next) :=
    (run_withoutEffectGuards effectCtx ep guards values initial).trans effectSuccess
  have plainContextBindings : effectCtx.pagedBindings = plain.pagedBindings := rfl
  obtain ⟨callParsed, decoded⟩ := ScalarCellZkirByteBinding.checked_tree callDecoded
  obtain ⟨expected, outputs, finalEnv, entries, assignment, readValues, operations, finalSlots, _,
    returned, expectedAccepted, circuitRun, tape, _, satisfies, arguments, readDecoded,
    evaluated, nativeRun, _, _, _, encoded, groups, groupMeaning, returnEvaluated,
    resultShape, returns, typedFrame⟩ :=
    ScalarCellNativeTranscript.lowerEntrypoint_checked_native_transcript
      effectCtx hash effectImplementation declarations plain plan values result initial next inputs initialSlots
      plainLowered decoded plainPlan opcodeProfile admittedInputs circuitAdmission returnScope
      rfl cellScope cellOperands admittedState plainContextBindings plainRun
  obtain ⟨sourceOutputs, _, _, sourceCircuitRun, _, _, _⟩ :=
    ScalarLedgerWitnessSource.entrypoint_run_steps ctx ep values result initial next success
  have sourceCircuitScoped := circuit_run_pagedBindings ctx ep.pagedBindings ep.pagedBindingsV2
    ep.circuit values
    sourceOutputs inputs implementation.modulus admittedInputs circuitAdmission sourceCircuitRun
  have circuitRunScoped : ep.circuit.run effectCtx values = .ok outputs := by
    simpa [plain, withoutEffectGuards] using circuitRun
  have sameOutputs : outputs = sourceOutputs :=
    Except.ok.inj (circuitRunScoped.symm.trans sourceCircuitScoped)
  have circuitRunCaller : ep.circuit.run ctx values = .ok outputs := by
    rw [sameOutputs]
    exact sourceCircuitRun
  have expectedActual : Native.expectedEntrypoint declarations (Passes.pruneEntrypoint ep) =
      .ok expected :=
    (expected_withoutEffectGuards declarations (Passes.pruneEntrypoint ep) prunedGuards
      noPlainBindings).symm.trans
      expectedAccepted
  have plainExpected : Native.expectedEntrypoint declarations
      (Passes.pruneEntrypoint plain) = .ok expected := expectedAccepted
  have plainCellEffects : ScalarCellEffects declarations
      (Passes.pruneEntrypoint plain).effects := by
    intro effect hmem
    have effectMember : effect ∈ ep.effects := by
      simpa [plain, withoutEffectGuards, Passes.pruneEntrypoint] using hmem
    exact cellScope effect effectMember
  have expectedGuards := expected_all_active_group_guards declarations
    (Passes.pruneEntrypoint plain) expected plan keyWidth plainPlan plainExpected
    planAdmitted plainCellEffects rfl
  have expectedPayloads := expectedImpactPayloads_constantOne hash assignment expected
    (NativeState.groups operations) expectedGuards groupMeaning
  have callGroups : call.body.groups assignment = NativeState.groups operations := by
    have payloadEquality := Option.some.inj (expectedPayloads.symm.trans groups)
    exact payloadEquality.symm
  have circuitSatisfaction : CircuitSatisfies hash call.body
      ⟨ScalarValidatedProgram.inputValues expected .public
          (ScalarCellWitnessReadSeed.seedReadValues inputs entries),
        ScalarValidatedProgram.inputValues expected .private
          (ScalarCellWitnessReadSeed.seedReadValues inputs entries)⟩
      assignment (NativeState.groups operations) := by
    exact ⟨satisfies.instructions, satisfies.publicInputs, satisfies.privateInputs, callGroups⟩
  obtain ⟨_, typedEnvironment⟩ := typedFrame
  have compatibleBase := ScalarCellPublicFields.canonical_inputs_scalar_compatible
    ep.circuit values inputs admittedInputs
  have prunedInputs : (Passes.pruneEntrypoint plain).circuit.inputs = ep.circuit.inputs := by
    simp [plain, withoutEffectGuards, Passes.pruneEntrypoint, Passes.pruneCircuit]
  have compatible : ∀ input ∈ (Passes.pruneEntrypoint plain).circuit.inputs,
      Impact.publicInputScalarCompatible input := by
    intro input hmem
    have inputMember : input ∈ ep.circuit.inputs := by
      rw [← prunedInputs]
      exact hmem
    exact compatibleBase input inputMember
  have scalarEffects : ∀ effect ∈ (Passes.pruneEntrypoint plain).effects,
      ScalarGuardedPlanAdmission.ScalarEffect declarations effect := by
    intro effect hmem
    have effectMember : effect ∈ ep.effects := by
      simpa [plain, withoutEffectGuards, Passes.pruneEntrypoint] using hmem
    exact .cell effect (cellScope effect effectMember) (cellOperands effect effectMember)
  have guardScope : ∀ condition,
      some condition ∈ (Passes.pruneEntrypoint plain).effectGuards → ScalarExpression condition := by
    intro condition hmem
    have impossible : False := by
      simp [plain, withoutEffectGuards, Passes.pruneEntrypoint] at hmem
    exact False.elim impossible
  have operationAdmission := ScalarGuardedPlanAdmission.lower_admitted_ops declarations
    (Passes.pruneEntrypoint plain) plan plainPlan compatible scalarEffects guardScope
  have evalPlanContextEq := GenericStateAcceptedSoundness.evalPlan_pagedBindings
    ctx ep.pagedBindings ep.pagedBindingsV2 ((outputs ++ values) ++ readValues) plan operationAdmission
  have evaluatedCaller : GenericStateOps.evalPlan ctx ((outputs ++ values) ++ readValues) plan =
      .ok operations := by
    rw [← evalPlanContextEq]
    exact evaluated
  have guardedEval := ScalarCellImpactByteEvaluation.guarded_evalPlan_eq_scalarCell
    declarations (Passes.pruneEntrypoint plain) plan ctx ((outputs ++ values) ++ readValues)
    plainPlan rfl cellScope
  rw [evaluatedCaller] at guardedEval
  dsimp only [plain, withoutEffectGuards] at readDecoded nativeRun
  have returnPlainEq : Entrypoint.evalReturns effectCtx plain finalEnv =
      Entrypoint.evalReturns effectCtx ep finalEnv := rfl
  have returnContextEq : Entrypoint.evalReturns effectCtx plain finalEnv =
      Entrypoint.evalReturns ctx ep finalEnv := by
    rw [returnPlainEq]
    simpa [effectCtx, entryEffectContext, pagedBindingContext] using evalReturns_pagedBindings ctx ep.pagedBindings
      ep.pagedBindingsV2 ep finalEnv returnScope
  change Entrypoint.evalReturns effectCtx plain finalEnv = .ok returned at returnEvaluated
  rw [returnContextEq] at returnEvaluated
  have checkedCandidates : GenericStateCheckedSchedule.CheckedPlan ctx ep plan values assignment
      initialSlots ⟨[.vector finalSlots],
        ScalarCellNativePublicPrefix.sourcePublicCells ep.circuit.inputs inputs ++
          ScalarCellNativeTrace.tapeCells entries⟩ := by
    simpa [GenericStateCheckedSchedule.CheckedPlan, GuardedScalarCandidateState.runCheckedCandidates,
      circuitRunCaller, readDecoded, guardedEval, Except.toOption, GenericStateEncoding.initial,
      -List.append_assoc] using nativeRun
  obtain ⟨minimum, byteAgrees⟩ := ScalarCellImpactByteEvaluation.evaluations_fromBytes_agree
    profile contractName declarations ctor (Passes.pruneEntrypoint plain) plan standaloneFile
    ctx implementation.modulus (ImpactTypedEnvironment.of_normalization typedEnvironment)
    keyWidth planAdmitted budget planBytes plainPlan rfl cellScope planMatched evaluatedCaller
  refine ⟨⟨planParsed, callParsed, authenticated⟩, expected, outputs, finalEnv, entries, assignment,
    readValues, operations, finalSlots, returned, expectedActual, tape, ?_, arguments, readDecoded,
    checkedCandidates, ⟨minimum, ?_⟩, encoded, returnEvaluated, resultShape, returns⟩
  · exact circuitSatisfaction
  · intro fuel enough
    obtain ⟨raw, parsed, evaluatedAtFuel⟩ := byteAgrees fuel enough
    rw [Except.ok.inj (parsed.symm.trans planParsed)] at evaluatedAtFuel
    refine ⟨evaluatedAtFuel, ?_⟩
    unfold ImpactPlanAgreement.runPlanBytes
    simpa only [planParsed, Except.toOption, Bind.bind, Option.bind_some, evaluatedAtFuel] using nativeRun

end Noctium.Verification.ScalarCellArtifactExecution
