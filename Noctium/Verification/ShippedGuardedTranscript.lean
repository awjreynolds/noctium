import Noctium.Verification.ShippedGuarded
import Noctium.Verification.ShippedTranscript

/-! What a shipped guarded artifact fixes. The rows outside the transcript and the
fields that the artifact consumes leave only the active operations of the
compiled plan, and they keep every circuit input in its source range. -/

namespace Noctium.Verification.ShippedGuardedTranscript

open Lean Backend NativeRelation ScalarNormalization
open GuardedImpactTranscript (ordinaryHolds)
open GuardedStatementConsumption (consumeArtifact)
open ScalarGuardedPlanAdmission (ScalarEffect)
open ShippedApplicability (inputsApplicable)
open ShippedGuarded (planOperations)
open ShippedTranscript (Fits planFits)

/-- The statement fields of operations that fit are their groups in order. -/
theorem statement_fields {operations : List NativeState.Op} (fits : ∀ op ∈ operations, Fits op) :
    operations.flatMap ImpactStatementScalar.opFields =
      (NativeState.groups operations).flatten := by
  rw [List.flatMap_def, NativeState.groups]
  refine congrArg List.flatten (List.map_congr_left fun op inside => ?_)
  apply ImpactStatementScalar.opFields_eq_nativeFields
  have fit := fits op inside
  cases op <;> first | trivial | exact fit

/-- The active operations of a fitting plan fit on every assignment. -/
theorem planOperations_fits {sourceEntry : Entrypoint} {plan : Impact.Plan} {ctx : EvalContext}
    {values : EvalEnv} {assignment : NativeRelation.Assignment} {native : List NativeState.Op}
    (fitting : plan.operations.all planFits = _root_.Bool.true)
    (evaluated : planOperations sourceEntry plan ctx values assignment = .ok native) :
    ∀ op ∈ native, Fits op := by
  unfold planOperations at evaluated
  cases outputs : sourceEntry.circuit.outputs.mapM (evalOutput ctx values) with
  | error message => simp [outputs, Bind.bind, Except.bind] at evaluated
  | ok outputs' =>
    cases reads : GenericStateInputValues.decodeReads (plan.reads.drop
        (Impact.publicInputReadCount sourceEntry.circuit.inputs)) assignment with
    | error message => simp [outputs, reads, Bind.bind, Except.bind] at evaluated
    | ok reads' =>
      simp only [outputs, reads, Bind.bind, Except.bind] at evaluated
      intro op inside
      obtain ⟨operation, planned, source⟩ :=
        GuardedNativeInsertDepth.evalPlan_source evaluated inside
      exact ShippedTranscript.evalOp_fits (List.all_eq_true.mp fitting operation planned) source

variable {state : List StateDecl} {sourceEntry : Entrypoint} {rewrites : Zkir.Rewrites}
  {plan : Impact.Plan} {hash : Hash} {assignment : NativeRelation.Assignment}
  {bytes : ArtifactBytes.Bytes} {json : Json} {rows : List GuardedScalarRows.Row}

/-- Operations whose fields a guarded artifact consumes are the plan's active
operations. In particular the plan evaluates. -/
theorem consumed_operations [FlatRoot state] {ctx : EvalContext}
    (implementation : HashAgreement ctx hash)
    {values : EvalEnv} (lowered : Zkir.lowerEntrypoint state sourceEntry rewrites = .ok json)
    (artifact : GuardedZkirArtifact.check bytes json = .ok rows)
    (ordinary : ∀ row ∈ rows, ordinaryHolds hash assignment row)
    (planAccepted : Impact.lower state (Passes.pruneEntrypoint sourceEntry) = .ok plan)
    (admittedInputs : CanonicalInputs sourceEntry.circuit values assignment)
    (circuitScope : ScalarCircuitAdmission sourceEntry.circuit)
    (effects : ∀ effect ∈ sourceEntry.effects, ScalarEffect state effect)
    (guardScope : ∀ condition, some condition ∈ sourceEntry.effectGuards →
      ScalarExpression condition)
    (fitting : plan.operations.all planFits = _root_.Bool.true)
    {operations : List NativeState.Op} (fits : ∀ op ∈ operations, Fits op) {reads : List Scalar}
    {observations : List GuardedImpactObservation.Observation}
    (consumed : consumeArtifact bytes assignment
      ⟨operations.flatMap ImpactStatementScalar.opFields, reads⟩ = some observations) :
    planOperations sourceEntry plan ctx values assignment = .ok operations := by
  obtain ⟨_, expected, _, expectedAccepted, _⟩ :=
    FlatRoot.lowerEntrypoint_validation_and_instructions_with_rewrites state sourceEntry
      rewrites json lowered
  obtain ⟨exactRows, _, outputs, readValues, published, active, _, circuit, decoded, _, observed,
    evaluated, groups⟩ :=
    GuardedScalarCandidateSchedule.lower_checked_guarded_candidate_schedule state sourceEntry
      rewrites expected plan ctx hash implementation values assignment bytes json rows lowered
      artifact ordinary planAccepted expectedAccepted admittedInputs circuitScope effects guardScope
  have planned : planOperations sourceEntry plan ctx values assignment = .ok active := by
    simpa only [planOperations,
      (circuit_run_steps ctx sourceEntry.circuit values outputs circuit).2, decoded, Bind.bind, Except.bind] using evaluated
  obtain ⟨view, viewDecoded, _, rowsConsumed⟩ :=
    GuardedStatementConsumption.consumeArtifact_sound bytes assignment _ observations consumed
  rw [viewDecoded] at exactRows
  cases Except.ok.inj exactRows
  obtain ⟨seen, fields, _⟩ :=
    (GuardedStatementConsumption.consumeRows_iff assignment _ _ observations).mp rowsConsumed
  cases Option.some.inj (seen.symm.trans observed)
  have flat : (NativeState.groups operations).flatten = (NativeState.groups active).flatten := by
    rw [groups, ← GuardedStatementConsumption.activePayloads_filter, ← statement_fields fits]
    exact fields
  rw [ShippedTranscript.flat_inj fits (planOperations_fits fitting planned) flat]
  exact planned

/-- The rows outside the transcript keep every circuit input in its source range. -/
theorem ordinary_ranges [FlatRoot state]
    (applicable : inputsApplicable sourceEntry.circuit = _root_.Bool.true)
    (lowered : Zkir.lowerEntrypoint state sourceEntry rewrites = .ok json)
    (artifact : GuardedZkirArtifact.check bytes json = .ok rows)
    (planAccepted : Impact.lower state (Passes.pruneEntrypoint sourceEntry) = .ok plan)
    (effects : ∀ effect ∈ sourceEntry.effects, ScalarEffect state effect)
    (ordinary : ∀ row ∈ rows, ordinaryHolds hash assignment row) :
    ∀ input ∈ sourceEntry.circuit.inputs,
      (assignment ("%input_" ++ input.name)).val ≤ Native.sourceMaximum input.ty := by
  have scalars := List.all_eq_true.mp (Bool.and_eq_true_iff.mp applicable).2
  have schema := fun expected accepted =>
    GuardedScalarCandidateSchedule.lower_nonforeign_input_schema state
      (Passes.pruneEntrypoint sourceEntry) plan expected planAccepted accepted effects
      fun input inside => (Option.isSome_iff_exists.mp (scalars input inside)).elim
        fun support _ => ⟨support⟩
  obtain ⟨_, _, parsed, decoded⟩ := GuardedZkirArtifact.check_sound artifact
  obtain ⟨expected, expectedAccepted, requirements⟩ :=
    GuardedZkirRequirements.lowerEntrypoint_guardedRows_sourceRequirements rewrites lowered parsed
      decoded schema
  exact ShippedTranscript.required_ranges applicable expectedAccepted
    (schema expected expectedAccepted) (requirements ordinary).2.2

end Noctium.Verification.ShippedGuardedTranscript
