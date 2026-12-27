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
  have : FlatRoot state := ⟨admittedState.slotBound⟩
  let ep := Passes.pruneEntrypoint entry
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
  have operands (effect : Effect) (present : effect ∈ entry.effects) :=
    GuardedScalarOperands.of_admitted (effects effect present)
  have guardScope : ∀ condition, some condition ∈ ep.effectGuards →
      ScalarExpression condition := by
    intro condition member
    have allNone := List.all_eq_true.mp alwaysActive (some condition) member
    simp at allNone
  have planGuards := GuardedPlanAssertions.lower_plan_guards_scalar
    state ep plan planAccepted effects guardScope
  have scalarOps := ScalarGuardedPlanAdmission.lower_admitted_ops
    state ep plan planAccepted
    (ScalarCellPublicFields.canonical_inputs_scalar_compatible entry.circuit values witness admittedInputs)
    effects guardScope
  obtain ⟨outputs, _, _, _, next, finalSlots, finalReads, _, _, _, _, encoded,
    layout, _, groups, _, returns, _⟩ :=
    ScalarStateSoundness.lowerEntrypoint_checked_state state entry .disabled ctx hash
      implementation
      values witness streams publicGroups json call rows plan initial slots native final
      lowered decoded rowsParsed profile satisfies planAccepted
      (fun expected accepted => (scalarSchema expected accepted).1)
      admittedInputs circuitScope alwaysActive scalarEffects
      operands readAdmission planGuards admittedState evaluated checked
  obtain ⟨returned, source, output⟩ := returns returnScope
  obtain ⟨_, expected, _, expectedAccepted, _, _⟩ :=
    FlatRoot.lowerEntrypoint_validation_and_instructions state entry json lowered
  have groupFacts := groups (fun expected accepted => (scalarSchema expected accepted).2)
    (fun operation member => (scalarOps operation member).2.1)
  obtain ⟨groupExpected, acceptedGroups, guardedGroups, rawGroups⟩ := groupFacts
  have sameExpected := Except.ok.inj (acceptedGroups.symm.trans expectedAccepted)
  subst groupExpected
  exact ⟨outputs, returned, next, finalSlots, finalReads, source, encoded, layout,
    expected, expectedAccepted, guardedGroups, rawGroups, output⟩

end Noctium.Verification.GenericStateAcceptedSoundness
