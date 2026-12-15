import Noctium.Verification.GenericStateConverseNativeTrace
import Noctium.Verification.GenericStateLedgerAllocation
import Noctium.Verification.GuardedCallArtifacts

namespace Noctium.Verification.GenericStateLedgerWitness

open Lean Backend NativeRelation NativeState
open ScalarNormalization
open ScalarGuardedPlanAdmission (ScalarEffect)
open ScalarCellWitnessReadSeed (seedReadValues)
open GuardedScalarWitnessAssembly

/-- The stages use the production prelude, exact post-public read descriptors,
guarded operation groups, and declared contract returns in emission order. -/
theorem lowerEntrypointBody_eq_stages (sourceEntry : Entrypoint) (plan : Impact.Plan) :
    Zkir.lowerEntrypointBody sourceEntry plan = (do
      Zkir.lowerEntrypointInputs sourceEntry
      Zkir.lowerConstraints sourceEntry.circuit.constraints
      Zkir.lowerEntrypointAliases sourceEntry
      Zkir.lowerLedgerReads sourceEntry plan
      Zkir.lowerConstraints plan.guards
      Zkir.lowerLedgerOperations plan
      let returned ← Zkir.lowerReturnFields sourceEntry.returns
      Zkir.emit "output" [("vals", toJson returned)]) := rfl

/-- The admitted producer profile checks the residual constraints on the
deterministic assignment built from the source lanes. In particular, being
decodable as a scalar row alone supplies no admissibility for an assertion. -/
def checkProducerProfile (hash : Hash) (seed : Assignment)
    (view : GuardedZkirArtifact.View) (rawRows : Array Json) : _root_.Bool :=
  match assemble hash seed view.header.arguments rawRows.toList view.rows with
  | .error _ => _root_.Bool.false
  | .ok candidate => (rawRows.toList.zip view.rows).all (fun (raw, row) =>
      checkExplicitConstraint hash candidate.val raw row)

private theorem checkProducerProfile_sound (hash : Hash) (seed : Assignment)
    (view : GuardedZkirArtifact.View) (rawRows : Array Json)
    (profile : checkProducerProfile hash seed view rawRows = _root_.Bool.true)
    (candidate : FramedAssignment seed (view.header.arguments ++ inputOutputs view.rows))
    (assembled : assemble hash seed view.header.arguments rawRows.toList view.rows = .ok candidate) :
    ∀ pair ∈ rawRows.toList.zip view.rows, ExplicitConstraint hash candidate.val pair.1 pair.2 := by
  unfold checkProducerProfile at profile
  rw [assembled] at profile
  intro pair present
  exact checkExplicitConstraint_sound hash candidate.val pair.1 pair.2
    (List.all_eq_true.mp profile pair present)

/-- Construct a guarded witness from the source execution and the admitted
producer profile. Each partial Impact group keeps its guard and position.
Consumption binds the active groups and reads to the exact modeled VM run,
whose final vector encodes the source successor. -/
theorem lowered_body_source_witness
    (state : List StateDecl) (sourceEntry : Entrypoint) (ctx : EvalContext)
    (hash : Hash) (implementation : HashAgreement ctx hash)
    (values result : EvalEnv) (inputs : Assignment)
    (initial next : LedgerState) (slots : List Slot)
    (bytes : ArtifactBytes.Bytes) (json : Json)
    (view : GuardedZkirArtifact.View) (rawRows : Array Json)
    (admittedInputs : CanonicalInputs sourceEntry.circuit values inputs)
    (admittedState : GenericStateEncoding.AdmittedState state initial slots)
    (emitted : Zkir.lowerEntrypoint state sourceEntry = .ok json)
    (parsed : (ArtifactBytes.parse bytes).map Json.compress = .ok json.compress)
    (artifact : GuardedZkirArtifact.check bytes json = .ok view.rows)
    (pinned : GuardedZkirArtifact.decodeView json = .ok view)
    (raw : Native.arrayField json "instructions" = .ok rawRows)
    (admitted : ScalarCircuitAdmission sourceEntry.circuit)
    (effects : ∀ effect ∈ sourceEntry.effects, ScalarEffect state effect)
    (guards : ∀ (condition : Expr .bool), some condition ∈ sourceEntry.effectGuards →
      ScalarExpression condition)
    (success : sourceEntry.run ctx values initial = .ok (result, next))
    (producerProfile : ∀ outputs finalEnv records base,
      sourceEntry.circuit.run ctx values = .ok outputs →
      ScalarSourceReadTape.sourceReadInputsWithPagedMarkers
        {ctx with pagedBindings := sourceEntry.pagedBindings, pagedBindingsV2 := sourceEntry.pagedBindingsV2}
        sourceEntry.effectGuards sourceEntry.pagedBindings sourceEntry.effects.zipIdx
        (Impact.publicInputReadCount sourceEntry.circuit.inputs) (outputs ++ values, initial) =
          .ok (records, (finalEnv, next)) →
      CanonicalInputs sourceEntry.circuit values base →
      checkProducerProfile hash (seedReadValues base records) view rawRows = _root_.Bool.true) :
    ∃ plan outputs finalEnv records base readValues operations finalSlots finalReads built,
      let ep := Passes.pruneEntrypoint sourceEntry
      let effectCtx := {ctx with pagedBindings := ep.pagedBindings, pagedBindingsV2 := ep.pagedBindingsV2}
      let body := ((Zkir.lowerEntrypointBody ep plan).run {}).2
      Impact.lower state ep = .ok plan ∧
      body.instructions = rawRows ∧
      body.next ≤ body.outputDefinitions ∧
      body.outputDefinitions ≤ body.instructions.size * Native.maxVectorLength ∧
      body.instructions.size ≤ Native.maxInstructions ∧
      ScalarSourceReadTape.sourceReadInputsWithPagedMarkers effectCtx
        ep.effectGuards ep.pagedBindings ep.effects.zipIdx
        (Impact.publicInputReadCount ep.circuit.inputs) (outputs ++ values, initial) =
          .ok (records, (finalEnv, next)) ∧
      GenericStateInputValues.decodeReads
        (plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs))
          built.checked.assignment = .ok readValues ∧
      GuardedPlanExecution.evalPlan effectCtx ((outputs ++ values) ++ readValues) plan =
        .ok operations ∧
      NativeState.run operations (GenericStateEncoding.initial slots) =
        some ⟨[.vector finalSlots], finalReads⟩ ∧
      GenericStateEncoding.encodeState state next = some finalSlots ∧
      GuardedScalarWitness.buildSourceCall effectCtx hash state sourceEntry values initial bytes =
        .ok built ∧
      built.expected = json ∧ built.seed = seedReadValues base records ∧
      built.checked.view = view ∧
      built.transcript = ⟨operations.flatMap ImpactStatementScalar.opFields,
        finalReads.map Cell.value⟩ ∧
      GuardedImpactTranscript.emittedObservations built.checked.assignment view.rows =
        some built.checked.observations ∧
      built.transcript.transcriptInputs =
        GuardedImpactObservation.activePayloads built.checked.observations ∧
      built.transcript.transcriptOutputs =
        GuardedScalarInput.activeReadValues
          (GuardedInputTranscript.emittedPublicReads built.checked.assignment view.rows) := by
  let ep := Passes.pruneEntrypoint sourceEntry
  let effectCtx := {ctx with pagedBindings := ep.pagedBindings, pagedBindingsV2 := ep.pagedBindingsV2}
  have scalarInputs : ∀ input ∈ sourceEntry.circuit.inputs, Nonempty (ScalarType input.ty) := by
    intro input present
    obtain ⟨_, _, canonical⟩ := admittedInputs.complete input present
    exact ⟨ScalarWitnessConstruction.scalarTypeOfCanonicalInput canonical⟩
  obtain ⟨completed, builtCall⟩ :=
    GenericStateConverseNativeTrace.source_call_build_of_remaining_constraints state sourceEntry
      ctx hash implementation values result initial next slots bytes .disabled json view rawRows
      scalarInputs admittedState emitted parsed artifact pinned raw admitted effects guards success
      (by
        intro outputs finalEnv records base circuit tape canonical candidate assembled
        exact checkProducerProfile_sound hash (seedReadValues base records) view rawRows
          (producerProfile outputs finalEnv records base circuit tape canonical) candidate assembled)
  obtain ⟨plan, outputs, finalEnv, records, base, readValues, operations, finalSlots, finalReads,
    _, tape, _, _, planAccepted, readDecoded, evaluated, vm, encoded, reduced⟩ :=
    GenericStateConverseNativeTrace.source_call_build_reduces_to_artifact state sourceEntry
      ctx hash values result inputs initial next slots bytes .disabled json admittedInputs admittedState
      emitted effects implementation.modulus success
  obtain ⟨boundedPlan, bounded, names, definitions, rows⟩ :=
    GenericStateLedgerAllocation.lowerEntrypoint_allocation_bounds state sourceEntry json emitted
  have samePlan := Except.ok.inj (bounded.symm.trans planAccepted)
  subst boundedPlan
  obtain ⟨emittedPlan, _, exactPlan, _, _, exactRows⟩ :=
    Zkir.lowerEntrypoint_validation_and_instructions state sourceEntry json emitted
  have planEqual := Except.ok.inj (exactPlan.symm.trans planAccepted)
  subst emittedPlan
  let transcript : GuardedStatementConsumption.Inputs :=
    ⟨operations.flatMap ImpactStatementScalar.opFields, finalReads.map Cell.value⟩
  cases assembled : GuardedScalarWitness.build hash (seedReadValues base records)
      bytes json transcript with
  | error message =>
    change _ = (GuardedScalarWitness.build hash (seedReadValues base records) bytes json
      transcript).map _ at reduced
    rw [builtCall, assembled] at reduced
    cases reduced
  | ok checked =>
    have checkedBuilt : GuardedScalarWitness.buildSourceCall effectCtx hash state sourceEntry values
        initial bytes = .ok ⟨json, seedReadValues base records, transcript, checked⟩ := by
      change GuardedScalarWitness.buildSourceCall
        {ctx with pagedBindings := ep.pagedBindings, pagedBindingsV2 := ep.pagedBindingsV2}
        hash state sourceEntry values initial bytes =
          .ok ⟨json, seedReadValues base records, transcript, checked⟩
      change GuardedScalarWitness.buildSourceCall
        {ctx with pagedBindings := ep.pagedBindings, pagedBindingsV2 := ep.pagedBindingsV2}
        hash state sourceEntry values initial bytes = _ at reduced
      rw [reduced]
      change (GuardedScalarWitness.build hash (seedReadValues base records) bytes json
        transcript).map _ = _
      rw [assembled]
      rfl
    have sameView : checked.view = view := Except.ok.inj (checked.pinned.symm.trans pinned)
    obtain ⟨actual, actualBytes, _, consumed⟩ :=
      GuardedStatementConsumption.consumeArtifact_sound bytes checked.assignment transcript
        checked.observations checked.consumed
    have exactByteRows := (GuardedZkirArtifact.check_sound artifact).1
    rw [actualBytes] at exactByteRows
    have actualRowShape : actual.rows = view.rows := Except.ok.inj exactByteRows
    obtain ⟨observations, payloads, reads, _⟩ :=
      (GuardedStatementConsumption.consumeRows_iff checked.assignment actual.rows
        transcript checked.observations).mp consumed
    rw [actualRowShape] at observations reads
    have readAgreement := checked.seed_decodeReads_eq state sourceEntry plan .disabled base
      records planAccepted effects scalarInputs emitted
    have readWitness := readAgreement.trans readDecoded
    exact ⟨plan, outputs, finalEnv, records, base, readValues, operations, finalSlots, finalReads,
      ⟨json, seedReadValues base records, transcript, checked⟩, planAccepted,
      Except.ok.inj (exactRows.symm.trans raw), names, definitions, rows, tape, readWitness,
      evaluated, vm, encoded, checkedBuilt, rfl, rfl, sameView, rfl, observations, payloads, reads⟩

end Noctium.Verification.GenericStateLedgerWitness
