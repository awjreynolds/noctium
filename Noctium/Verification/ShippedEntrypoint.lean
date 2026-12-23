import Noctium.Verification.GenericStateConverseCompleteness
import Noctium.Verification.ShippedRewrites

/-! Source correspondence for the ledger artifact an ordinary build ships.
Soundness starts from the shipped lowering alone. Completeness also needs the
same entrypoint to lower with rewrites off, because the witness is built for
the longer array and then carried through both passes. -/

namespace Noctium.Verification.ShippedEntrypoint

open Lean Backend NativeRelation NativeRelationJson ScalarNormalization NativeState
open GenericStateCheckedReadTrace GenericStateEffectStep GenericStateEffectValidation
open GenericStateEffectFold ScalarLedgerWitnessPreflight ShippedRewrites
open ScalarGuardedPlanAdmission (ScalarEffect)
open ScalarWitnessConstruction (InputFrame)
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

private theorem evalOutputs_bindings (ctx : EvalContext) (outputs : List Output)
    (values : EvalEnv) (bindings : List PagedOpaqueBinding)
    (bindingsV2 : List PagedOpaqueV2Binding) :
    outputs.mapM (evalOutput
      {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} values) =
      outputs.mapM (evalOutput ctx values) := by
  congr 1
  funext outputItem
  simp [evalOutput, Expr.eval_pagedBindingMaps]

private theorem scalarEffect_of_mem {effects : List Effect} (admitted : ScalarStateEffects effects)
    {effect : Effect} (inside : effect ∈ effects) : ScalarStateEffect effect := by
  induction admitted with
  | nil => simp at inside
  | cons head _ ih =>
    rcases List.mem_cons.mp inside with same | later
    · exact same ▸ head
    · exact ih later

/-- Any assignment that satisfies the shipped scalar call, together with a
checked run of the Impact plan it names, forces the original source call to
succeed. The final VM root encodes the source successor, and the ordered
public groups and returned values are those of the source. No fact about the
build with rewrites off is needed. -/
theorem shipped_entrypoint_run_sound (state : List StateDecl)
    (sourceEntry : Entrypoint) (shipped : Json) (call : ScalarCall)
    (ctx : EvalContext) (hash : Hash) (implementation : HashAgreement ctx hash)
    (values : EvalEnv) (assignment : NativeRelation.Assignment)
    (streams : InputStreams) (publicGroups : List (List Scalar))
    (admittedInputs : CanonicalInputs sourceEntry.circuit values assignment)
    (circuitScope : ScalarCircuitAdmission sourceEntry.circuit)
    (effects : ∀ effect ∈ sourceEntry.effects, ScalarEffect state effect)
    (alwaysActive : sourceEntry.effectGuards.all Option.isNone = _root_.Bool.true)
    (returnScope : ∀ outputItem ∈ sourceEntry.returns,
      ∃ _ : ScalarType outputItem.ty, ScalarExpression outputItem.value)
    (lowered : Zkir.lowerEntrypoint state sourceEntry defaultRewrites = .ok shipped)
    (decoded : decodeScalarCall shipped = .ok call)
    (rows : Array Json) (rowsParsed : Native.arrayField shipped "instructions" = .ok rows)
    (profile : ScalarValidationOpcodeProfile.checkedScalarOpcodeProfile
      rows.toList.zipIdx call.body.instructions = _root_.Bool.true)
    (satisfies : CircuitSatisfies hash call.body streams assignment publicGroups)
    (initial : LedgerState) (slots : List Slot)
    (admittedState : GenericStateEncoding.AdmittedState state initial slots)
    (plan : Impact.Plan)
    (planAccepted : Impact.lower state (Passes.pruneEntrypoint sourceEntry) = .ok plan)
    (scalarSchema : ∀ expected,
      Native.expectedEntrypoint state (Passes.pruneEntrypoint sourceEntry) = .ok expected →
      (∀ required ∈ expected.rawInputs ++ expected.inputs,
        required.ty.isForeign = _root_.Bool.false) ∧
      (∀ required ∈ expected.inputs, required.activityGuard = none))
    (native : List NativeState.Op) (final : Machine)
    (evaluated : (do
      let outputs ← sourceEntry.circuit.outputs.mapM (evalOutput ctx values)
      let reads ← GenericStateInputValues.decodeReads
        (plan.reads.drop (Impact.publicInputReadCount sourceEntry.circuit.inputs)) assignment
      GenericStateOps.evalPlan ctx ((outputs ++ values) ++ reads) plan) = .ok native)
    (checked : NativeState.run native (GenericStateEncoding.initial slots) = some final) :
    ∃ outputs returned next nextSlots finalReads,
      sourceEntry.run ctx values initial = .ok (outputs ++ returned, next) ∧
      GenericStateEncoding.encodeState state next = some nextSlots ∧
      final = ⟨[.vector nextSlots], finalReads⟩ ∧
      ∃ expected,
        Native.expectedEntrypoint state (Passes.pruneEntrypoint sourceEntry) = .ok expected ∧
        RangeDedupAcceptedArray.expectedImpactPayloads hash assignment expected =
          some publicGroups ∧
        expected.groups.map (List.map (interpret hash assignment)) =
          (NativeState.groups native).map (List.map some) ∧
      call.body.returns assignment =
        returned.map (fun binding => scalar (valueNumber binding.2)) := by
  let ep := Passes.pruneEntrypoint sourceEntry
  let effectCtx := {ctx with
    pagedBindings := sourceEntry.pagedBindings, pagedBindingsV2 := sourceEntry.pagedBindingsV2}
  have noBindings : sourceEntry.pagedBindings = [] :=
    GenericStateAcceptedSoundness.lower_no_paged_bindings state ep plan planAccepted
  have noBindingsV2 : sourceEntry.pagedBindingsV2 = [] :=
    GenericStateAcceptedSoundness.lower_no_paged_bindings_v2 state ep plan planAccepted
  have noPagedWrites :
      MapWriteItemsDisjoint sourceEntry.pagedBindings sourceEntry.effects.zipIdx := by
    rw [noBindings]
    change MapWriteTargetsDisjoint [] (sourceEntry.effects.zipIdx.map Prod.fst)
    rw [List.zipIdx_map_fst]
    intro effect _
    cases effect <;> simp [MapWriteTargetDisjoint, GuardedEffectPrefix.ReadTraceNoPagedMapWrite]
  have scalarEffects := ScalarGuardedActivityAdmission.scalar_state_effects_of_admitted
    state sourceEntry.effects effects
  have indexedEffects : ∀ item ∈ sourceEntry.effects.zipIdx, ScalarStateEffect item.1 :=
    fun _ inside => scalarEffect_of_mem scalarEffects (List.fst_mem_of_mem_zipIdx inside)
  have guardScope : ∀ condition, some condition ∈ ep.effectGuards → ScalarExpression condition := by
    intro condition inside
    simpa using List.all_eq_true.mp alwaysActive (some condition) inside
  have scalarOps := ScalarGuardedPlanAdmission.lower_admitted_ops state ep plan planAccepted
    (ScalarCellPublicFields.canonical_inputs_scalar_compatible sourceEntry.circuit values assignment
      admittedInputs) effects guardScope
  have evaluatedEffect : (do
      let outputs ← sourceEntry.circuit.outputs.mapM (evalOutput effectCtx values)
      let reads ← GenericStateInputValues.decodeReads
        (plan.reads.drop (Impact.publicInputReadCount sourceEntry.circuit.inputs)) assignment
      GenericStateOps.evalPlan effectCtx ((outputs ++ values) ++ reads) plan) = .ok native := by
    simpa only [effectCtx, evalOutputs_bindings,
      GenericStateAcceptedSoundness.evalPlan_pagedBindings ctx _ _ _ plan scalarOps]
      using evaluated
  obtain ⟨outputs, _, _, _, next, finalSlots, finalReads, circuitRun, _, _, _, encoded,
    layout, _, groups, _, returns, _⟩ :=
    ScalarStateSoundness.lowerEntrypoint_checked_state state sourceEntry defaultRewrites
      effectCtx hash
      ⟨implementation.modulus, implementation.calls⟩
      values assignment streams publicGroups shipped call rows plan initial slots native final
      lowered decoded rowsParsed profile satisfies planAccepted
      (fun expected accepted => (scalarSchema expected accepted).1)
      admittedInputs circuitScope rfl alwaysActive scalarEffects noPagedWrites
      (fun outputs _ inputPlan inputBindings =>
        GenericStateAcceptedSoundness.effect_availability_of_empty_paged_bindings effectCtx state
          (outputs ++ values, initial) inputPlan sourceEntry.effects.zipIdx noBindings
          (inputBindings.trans noBindings) noBindingsV2 indexedEffects)
      (fun effect present => GuardedScalarOperands.of_admitted (effects effect present))
      (ScalarGuardedReadAdmission.lower_read_admission state ep plan planAccepted effects).1
      (GuardedPlanAssertions.lower_plan_guards_scalar state ep plan planAccepted effects guardScope
        noPagedWrites)
      admittedState evaluatedEffect checked
  obtain ⟨returned, source, outputItem⟩ := returns returnScope
  have sourceRun : sourceEntry.run ctx values initial = .ok (outputs ++ returned, next) := by
    rw [← source]
    unfold Entrypoint.run
    simp only [effectCtx, circuit_run_bindings]
  obtain ⟨expected, expectedAccepted, payloads, exactGroups⟩ :=
    groups (fun expected accepted => (scalarSchema expected accepted).2)
      (fun operation inside => (scalarOps operation inside).2)
  exact ⟨outputs, returned, next, finalSlots, finalReads, sourceRun, encoded, layout,
    expected, expectedAccepted, payloads, exactGroups, outputItem⟩

/-- Every successful source run has a satisfying assignment for the shipped
scalar call. The same plan runs in the modelled VM, produces the shipped
public groups and ends at the encoding of the source successor.

`rewritesOff`, `baselineDecoded` and `profile` depend only on the entrypoint.
They hold the build with rewrites off to the bounds the witness constructor
uses, and the replay decides them for each checked operation. -/
theorem shipped_entrypoint_run_complete (state : List StateDecl)
    (sourceEntry : Entrypoint) (baseline shipped : Json) (baselineCall call : ScalarCall)
    (ctx : EvalContext) (hash : Hash) (implementation : HashAgreement ctx hash)
    (values result : EvalEnv) (inputs : NativeRelation.Assignment)
    (initial next : LedgerState) (slots : List Slot)
    (admittedInputs : CanonicalInputs sourceEntry.circuit values inputs)
    (admittedState : GenericStateEncoding.AdmittedState state initial slots)
    (circuitScope : ScalarCircuitAdmission sourceEntry.circuit)
    (effects : ∀ effect ∈ sourceEntry.effects, ScalarEffect state effect)
    (alwaysActive : sourceEntry.effectGuards.all Option.isNone = _root_.Bool.true)
    (noReturns : sourceEntry.returns = [])
    (plan : Impact.Plan)
    (planAccepted : Impact.lower state (Passes.pruneEntrypoint sourceEntry) = .ok plan)
    (rewritesOff : Zkir.lowerEntrypoint state sourceEntry = .ok baseline)
    (baselineDecoded : decodeScalarCall baseline = .ok baselineCall)
    (profile : ScalarValidationOpcodeProfile.checkedScalarOpcodeProfile
      (defaultEntrypointRows sourceEntry plan).toList.zipIdx baselineCall.body.instructions =
        _root_.Bool.true)
    (lowered : Zkir.lowerEntrypoint state sourceEntry defaultRewrites = .ok shipped)
    (decoded : decodeScalarCall shipped = .ok call)
    (source : sourceEntry.run ctx values initial = .ok (result, next)) :
    ∃ expected outputs finalEnv records assignment operations finalSlots finalReads streams,
      Native.expectedEntrypoint state (Passes.pruneEntrypoint sourceEntry) = .ok expected ∧
      Native.validate {expected with assertions := expected.assertions.eraseDups} shipped =
        .ok () ∧
      let ep := Passes.pruneEntrypoint sourceEntry
      let effectCtx := {ctx with
        pagedBindings := ep.pagedBindings, pagedBindingsV2 := ep.pagedBindingsV2}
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
      NativeState.run operations (GenericStateEncoding.initial slots) =
        some ⟨[.vector finalSlots], finalReads⟩ ∧
      GenericStateCheckedSchedule.CheckedPlan effectCtx ep
        plan values assignment slots ⟨[.vector finalSlots], finalReads⟩ ∧
      GenericStateEncoding.encodeState state next = some finalSlots := by
  obtain ⟨expected, outputs, finalEnv, records, assignment, operations, finalSlots, finalReads,
    streams, expectedAccepted, _, tape, frame, canonical, arguments, satisfies, vm, checked,
    encoded⟩ :=
    GenericStateConverseCompleteness.accepted_entrypoint_run_complete state sourceEntry baseline
      baselineCall ctx hash implementation values result inputs initial next slots admittedInputs
      admittedState circuitScope effects alwaysActive noReturns plan planAccepted rewritesOff
      baselineDecoded profile source
  obtain ⟨_, sameExpected, _, _, accepted, _, shippedValid, _, _⟩ :=
    lowerEntrypoint_shipped_rows rewritesOff lowered
  cases Except.ok.inj (accepted.symm.trans expectedAccepted)
  obtain ⟨sameArguments, same⟩ :=
    shipped_entrypoint_relation_iff rewritesOff lowered baselineDecoded decoded
  exact ⟨expected, outputs, finalEnv, records, assignment, operations, finalSlots, finalReads,
    streams, expectedAccepted, shippedValid, tape, frame, canonical, sameArguments ▸ arguments,
    ((same _ _ _ _ _).mp satisfies.withObservedReturns).circuit, vm, checked, encoded⟩

end Noctium.Verification.ShippedEntrypoint
