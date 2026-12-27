import Noctium.Verification.GuardedCallArtifacts
import Noctium.Verification.ShippedRewrites
import Noctium.Verification.ShippedWitness

/-! Source correspondence for shipped artifacts whose effects run under
guards. The strict call decoder refuses such files, so these theorems use the
guarded row view and the transcript that its guarded rows consume. -/

namespace Noctium.Verification.ShippedGuarded

open Lean Backend NativeRelation ScalarNormalization
open GenericStateInputValues (decodeReads)
open GuardedImpactTranscript (ordinaryHolds)
open GuardedOutputRows (emittedReturnValues)
open GuardedStatementConsumption (consumeArtifact)
open ScalarGuardedPlanAdmission (ScalarEffect)

/-- The VM operations that the guarded plan names on one assignment. Values of
cells read by the call come from the assignment, and an operation whose guard
is false contributes nothing. This evaluates the output expressions and the
effect guards, but none of the circuit constraints or effect conditions. -/
def planOperations (sourceEntry : Entrypoint) (plan : Impact.Plan) (ctx : EvalContext)
    (values : EvalEnv) (assignment : NativeRelation.Assignment) :
    Except String (List NativeState.Op) := do
  let outputs ← sourceEntry.circuit.outputs.mapM (evalOutput ctx values)
  let reads ← decodeReads
    (plan.reads.drop (Impact.publicInputReadCount sourceEntry.circuit.inputs)) assignment
  GuardedPlanExecution.evalPlan ctx ((outputs ++ values) ++ reads) plan

/-- Any assignment that satisfies the ordinary rows of an emitted guarded
artifact, together with a checked run of the guarded plan it names, forces the
source call to succeed. The final VM root encodes the source successor, the
artifact consumes exactly the transcript of that run and it returns the source
values. -/
theorem guarded_entrypoint_run_sound (state : List StateDecl) (sourceEntry : Entrypoint)
    (rewrites : Zkir.Rewrites) (plan : Impact.Plan)
    (ctx : EvalContext) (hash : Hash) (implementation : HashAgreement ctx hash)
    (values : EvalEnv) (assignment : NativeRelation.Assignment)
    (bytes : ArtifactBytes.Bytes) (json : Json) (rows : List GuardedScalarRows.Row)
    (initial : LedgerState) (slots : List NativeState.Slot)
    (native : List NativeState.Op) (final : NativeState.Machine)
    (lowered : Zkir.lowerEntrypoint state sourceEntry rewrites = .ok json)
    (artifact : GuardedZkirArtifact.check bytes json = .ok rows)
    (ordinary : ∀ row ∈ rows, ordinaryHolds hash assignment row)
    (planAccepted : Impact.lower state (Passes.pruneEntrypoint sourceEntry) = .ok plan)
    (admittedInputs : CanonicalInputs sourceEntry.circuit values assignment)
    (circuitScope : ScalarCircuitAdmission sourceEntry.circuit)
    (effects : ∀ effect ∈ sourceEntry.effects, ScalarEffect state effect)
    (guardScope : ∀ condition, some condition ∈ sourceEntry.effectGuards →
      ScalarExpression condition)
    (returnScope : ∀ item ∈ sourceEntry.returns,
      ∃ _ : ScalarType item.ty, ScalarExpression item.value)
    (admittedState : GenericStateEncoding.AdmittedState state initial slots)
    (evaluated : planOperations sourceEntry plan ctx values assignment = .ok native)
    (checked : NativeState.run native ⟨[.vector slots], []⟩ = some final) :
    ∃ outputs returned next nextSlots finalReads observations,
      sourceEntry.circuit.run ctx values = .ok outputs ∧
      sourceEntry.run ctx values initial = .ok (outputs ++ returned, next) ∧
      GenericStateEncoding.encodeState state next = some nextSlots ∧
      final = ⟨[.vector nextSlots], finalReads⟩ ∧
      consumeArtifact bytes assignment ⟨native.flatMap ImpactStatementScalar.opFields,
        finalReads.map NativeState.Cell.value⟩ = some observations ∧
      emittedReturnValues assignment rows =
        returned.map (fun binding => scalar (valueNumber binding.2)) := by
  have : FlatRoot state := ⟨admittedState.slotBound⟩
  let ep := Passes.pruneEntrypoint sourceEntry
  have scope := ScalarGuardedActivityAdmission.lower_guarded_scalar_read_scope state ep plan
    planAccepted effects
  have planGuards : plan.guards.all
      (fun guard => (ScalarExpressionAdmission.certify guard).isSome) = _root_.Bool.true := by
    refine List.all_eq_true.mpr fun guard inside => ?_
    exact ScalarExpressionAdmission.certify_complete
      (GuardedPlanAssertions.lower_plan_guards_scalar state ep plan planAccepted effects
        guardScope guard inside)
  obtain ⟨_, expected, _, expectedAccepted, _⟩ :=
    FlatRoot.lowerEntrypoint_validation_and_instructions_with_rewrites state sourceEntry rewrites
      json
      lowered
  obtain ⟨_, schema, _, _, _, scalarReads, frame, outputs, readValues, normalized, circuitRun,
    decoded, _, typedPlan, _, _, _⟩ :=
    GuardedScalarCandidateSchedule.lower_checked_guarded_source_frame state sourceEntry rewrites
      expected plan ctx hash implementation values assignment bytes json rows lowered
      artifact ordinary planAccepted expectedAccepted admittedInputs circuitScope effects
  have circuitRun : sourceEntry.circuit.run ctx values = .ok outputs := by
    simpa only [ep, Passes.pruneEntrypoint, Passes.pruneCircuit_run] using circuitRun
  have operations : GuardedPlanExecution.evalPlan ctx ((outputs ++ values) ++ readValues)
      plan = .ok native := by
    simpa only [planOperations,
      (circuit_run_steps ctx sourceEntry.circuit values outputs circuitRun).2, decoded,
      Bind.bind, Except.bind] using evaluated
  have candidates : GuardedScalarCandidateState.runCheckedCandidates ctx sourceEntry plan
      values assignment slots = some final := by
    simp only [GuardedScalarCandidateState.runCheckedCandidates, circuitRun, decoded, operations,
      Except.toOption, Option.bind_eq_bind, Option.bind_some, checked]
  obtain ⟨_, _, _, operations', finalTypes, finalEnv, next, nextSlots, finalReads, circuitRun',
    decoded', _, _, sourceEffects, encoded, layout, agrees, validated, returnTypes⟩ :=
    GuardedScalarCandidateState.lower_checked_guarded_candidate_state state sourceEntry rewrites
      expected plan ctx hash implementation values assignment bytes json rows initial
      slots final lowered artifact ordinary planAccepted expectedAccepted admittedInputs
      circuitScope effects
      guardScope planGuards admittedState.encoded admittedState.distinctDeclarations
      admittedState.slotBound candidates
  cases Except.ok.inj (circuitRun'.symm.trans circuitRun)
  cases Except.ok.inj (decoded'.symm.trans decoded)
  obtain ⟨_, _, _, consumedOperations, observations, circuitRun', decoded', evaluated', _, _, _,
    consumed⟩ :=
    GuardedVmReadTranscript.lower_checked_guarded_statement_consumes state sourceEntry rewrites
      expected plan ctx hash implementation values assignment bytes json rows slots
      final lowered artifact ordinary planAccepted expectedAccepted admittedInputs circuitScope
      effects guardScope planGuards candidates
  cases Except.ok.inj (circuitRun'.symm.trans circuitRun)
  cases Except.ok.inj (decoded'.symm.trans decoded)
  cases Except.ok.inj (evaluated'.symm.trans operations)
  obtain ⟨_, accepted, assertions, bounds, _, outputMeaning⟩ :=
    GuardedOutputRows.lowerEntrypoint_guardedOutputValues rewrites lowered artifact
      (fun other found => Except.ok.inj (expectedAccepted.symm.trans found) ▸ schema) ordinary
  cases Except.ok.inj (accepted.symm.trans expectedAccepted)
  obtain ⟨returned, evaluatedReturns, returnMeaning⟩ :=
    GuardedCallArtifacts.expected_returns_after_checked_call state sourceEntry expected plan
      ctx hash implementation assignment frame finalEnv
      ((outputs ++ values) ++ readValues) finalTypes planAccepted expectedAccepted normalized
      scalarReads
      (GuardedReturnTypeFrame.lower_guarded_return_type_frame state ep plan hash assignment
        frame.1 _ finalTypes planAccepted effects scope validated typedPlan)
      agrees returnTypes
      (fun item inside => let ⟨scalarType, admitted⟩ := returnScope item inside
        ⟨⟨scalarType⟩, admitted⟩)
      assertions bounds
  have disclosure : Disclosure.entrypoint sourceEntry = .ok () := by
    rw [← Passes.pruneEntrypoint_disclosure]
    exact ScalarStateSoundness.lower_disclosure state ep plan planAccepted
  refine ⟨outputs, returned, next, nextSlots, finalReads, observations, circuitRun, ?_,
    encoded, layout, by simpa only [layout] using consumed, ?_⟩
  · unfold Entrypoint.run
    simp only [disclosure, circuitRun, Bind.bind, Except.bind, Pure.pure, Except.pure,
      admittedState.unshielded_frame]
    simp only [sourceEffects, evaluatedReturns]
  · apply (List.map_inj_right (f := some) (fun _ _ => Option.some.inj)).mp
    simpa only [List.map_map, Function.comp_def] using outputMeaning.symm.trans returnMeaning

end Noctium.Verification.ShippedGuarded
