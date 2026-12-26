import Noctium.Verification.ShippedRewrites
import Noctium.Verification.ShippedWitness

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
      sourceEntry.circuit.run ctx values = .ok outputs ∧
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
  have : FlatRoot state := ⟨admittedState.slotBound⟩
  let ep := Passes.pruneEntrypoint sourceEntry
  have scalarEffects := ScalarGuardedActivityAdmission.scalar_state_effects_of_admitted
    state sourceEntry.effects effects
  have guardScope : ∀ condition, some condition ∈ ep.effectGuards → ScalarExpression condition := by
    intro condition inside
    simpa using List.all_eq_true.mp alwaysActive (some condition) inside
  have scalarOps := ScalarGuardedPlanAdmission.lower_admitted_ops state ep plan planAccepted
    (ScalarCellPublicFields.canonical_inputs_scalar_compatible sourceEntry.circuit values assignment
      admittedInputs) effects guardScope
  obtain ⟨outputs, _, _, _, next, finalSlots, finalReads, circuitRun, _, _, _, encoded,
    layout, _, groups, _, returns, _⟩ :=
    ScalarStateSoundness.lowerEntrypoint_checked_state state sourceEntry defaultRewrites
      ctx hash implementation values assignment streams publicGroups shipped call rows plan initial slots native final
      lowered decoded rowsParsed profile satisfies planAccepted
      (fun expected accepted => (scalarSchema expected accepted).1)
      admittedInputs circuitScope alwaysActive scalarEffects
      (fun effect present => GuardedScalarOperands.of_admitted (effects effect present))
      (ScalarGuardedReadAdmission.lower_read_admission state ep plan planAccepted effects).1
      (GuardedPlanAssertions.lower_plan_guards_scalar state ep plan planAccepted effects guardScope)
      admittedState evaluated checked
  obtain ⟨returned, source, outputItem⟩ := returns returnScope
  obtain ⟨expected, expectedAccepted, payloads, exactGroups⟩ :=
    groups (fun expected accepted => (scalarSchema expected accepted).2)
      (fun operation inside => (scalarOps operation inside).2.1)
  exact ⟨outputs, returned, next, finalSlots, finalReads,
    circuitRun, source, encoded, layout,
    expected, expectedAccepted, payloads, exactGroups, outputItem⟩

/-- Every successful source run has a satisfying assignment for the shipped
scalar call. The same plan runs in the modelled VM, produces the shipped
public groups and ends at the encoding of the source successor.

`rewritesOff`, `baselineDecoded`, `profile` and `activeGroups` depend only on the entrypoint.
They hold the build with rewrites off to the bounds the witness constructor
uses. `activeGroups` says the entrypoint publishes every group unconditionally.
The replay decides all four for each checked operation. -/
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
    (returnScope : ∀ outputItem ∈ sourceEntry.returns,
      ∃ _ : ScalarType outputItem.ty, ScalarExpression outputItem.value)
    (plan : Impact.Plan)
    (planAccepted : Impact.lower state (Passes.pruneEntrypoint sourceEntry) = .ok plan)
    (rewritesOff : Zkir.lowerEntrypoint state sourceEntry = .ok baseline)
    (baselineDecoded : decodeScalarCall baseline = .ok baselineCall)
    (profile : ScalarValidationOpcodeProfile.checkedScalarOpcodeProfile
      (defaultEntrypointRows sourceEntry plan).toList.zipIdx baselineCall.body.instructions =
        _root_.Bool.true)
    (activeGroups : ∀ expected,
      Native.expectedEntrypoint state (Passes.pruneEntrypoint sourceEntry) = .ok expected →
      expected.groupGuards = List.replicate expected.groups.length (.constant 1))
    (lowered : Zkir.lowerEntrypoint state sourceEntry defaultRewrites = .ok shipped)
    (decoded : decodeScalarCall shipped = .ok call)
    (source : sourceEntry.run ctx values initial = .ok (result, next)) :
    ∃ expected outputs finalEnv records assignment operations finalSlots finalReads streams,
      Native.expectedEntrypoint state (Passes.pruneEntrypoint sourceEntry) = .ok expected ∧
      Native.validate {expected with assertions := expected.assertions.eraseDups} shipped =
        .ok () ∧
      let ep := Passes.pruneEntrypoint sourceEntry
      ScalarSourceReadTape.sourceReadInputs ctx
        ep.effectGuards ep.effects.zipIdx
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
      GenericStateCheckedSchedule.CheckedPlan ctx ep
        plan values assignment slots ⟨[.vector finalSlots], finalReads⟩ ∧
      (do
        let outputs ← sourceEntry.circuit.outputs.mapM (evalOutput ctx values)
        let reads ← GenericStateInputValues.decodeReads
          (plan.reads.drop (Impact.publicInputReadCount sourceEntry.circuit.inputs)) assignment
        GenericStateOps.evalPlan ctx ((outputs ++ values) ++ reads) plan) = .ok operations ∧
      GenericStateEncoding.encodeState state next = some finalSlots := by
  obtain ⟨expected, outputs, finalEnv, records, assignment, operations, finalSlots, finalReads,
    streams, expectedAccepted, _, tape, frame, canonical, arguments, satisfies, checked,
    evaluated, vm, encoded⟩ :=
    ShippedWitness.baseline_run_complete state sourceEntry baseline baselineCall ctx hash
      implementation values result inputs initial next slots admittedInputs admittedState
      circuitScope effects alwaysActive returnScope plan planAccepted rewritesOff baselineDecoded
      profile activeGroups source
  obtain ⟨_, sameExpected, _, _, accepted, _, shippedValid, _, _⟩ :=
    lowerEntrypoint_shipped_rows rewritesOff lowered
  cases Except.ok.inj (accepted.symm.trans expectedAccepted)
  obtain ⟨sameArguments, same⟩ :=
    shipped_entrypoint_relation_iff rewritesOff lowered baselineDecoded decoded
  exact ⟨expected, outputs, finalEnv, records, assignment, operations, finalSlots, finalReads,
    streams, expectedAccepted, shippedValid, tape, frame, canonical, sameArguments ▸ arguments,
    ((same _ _ _ _ _).mp satisfies.withObservedReturns).circuit, vm, checked, evaluated,
    encoded⟩

end Noctium.Verification.ShippedEntrypoint
