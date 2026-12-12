import Noctium.Verification.ArtifactCertificate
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

private theorem clearedGuardAt (sourceEntry : Entrypoint) (index : Nat) :
    (withoutEffectGuards sourceEntry).effectGuardAt index = none := by
  simp [Entrypoint.effectGuardAt, withoutEffectGuards]

private theorem validate_withoutEffectGuards (caps : Capabilities) (state : List StateDecl)
    (sourceEntry : Entrypoint) (guards : AllNoneEffectGuards sourceEntry) :
    (withoutEffectGuards sourceEntry).validate caps state = sourceEntry.validate caps state := by
  have prechecks : Entrypoint.validateEffectPrechecks caps state (withoutEffectGuards sourceEntry) =
      Entrypoint.validateEffectPrechecks caps state sourceEntry := by
    simp only [Entrypoint.validateEffectPrechecks, withoutEffectGuards, guards.1,
      List.isEmpty_nil, Bool.true_or, ite_true]
    rfl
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
    (guards : AllNoneEffectGuards sourceEntry) :
    Impact.lower state (withoutEffectGuards sourceEntry) = Impact.lower state sourceEntry := by
  have append (initial : Impact.Plan) :
      Impact.appendEffectsGuardedWithBoundaries state sourceEntry.effects [] initial =
        Impact.appendEffectsGuardedWithBoundaries state sourceEntry.effects sourceEntry.effectGuards
          initial := by
    simp only [Impact.appendEffectsGuardedWithBoundaries, guards.1, List.isEmpty_nil,
      Bool.true_or, ite_true, List.getElem?_nil, Option.getD_none,
      GuardedEffectEvaluation.all_none_guard_at sourceEntry.effectGuards guards.2]
  unfold Impact.lower Impact.lowerWithEffectBoundaries
  rw [validate_withoutEffectGuards _ _ sourceEntry guards,
    disclosure_withoutEffectGuards sourceEntry guards]
  rw [show Impact.sourceNames (withoutEffectGuards sourceEntry) = Impact.sourceNames sourceEntry from rfl]
  simp only [withoutEffectGuards, append]
  rfl

private theorem expected_withoutEffectGuards (state : List StateDecl) (sourceEntry : Entrypoint)
    (guards : AllNoneEffectGuards sourceEntry) :
    Native.expectedEntrypoint state (withoutEffectGuards sourceEntry) =
      Native.expectedEntrypoint state sourceEntry := by
  simp only [Native.expectedEntrypoint, lower_withoutEffectGuards state sourceEntry guards]
  rfl

private theorem run_withoutEffectGuards (ctx : EvalContext) (sourceEntry : Entrypoint)
    (guards : AllNoneEffectGuards sourceEntry) (values : EvalEnv) (initial : LedgerState) :
    (withoutEffectGuards sourceEntry).run ctx values initial = sourceEntry.run ctx values initial := by
  have execute (env : EvalEnv) (state : LedgerState) :
      runEffectsWithGuardsAndEnv ctx sourceEntry.effects [] env state =
        runEffectsWithGuardsAndEnv ctx sourceEntry.effects sourceEntry.effectGuards env state := by
    conv =>
      rhs
      unfold runEffectsWithGuardsAndEnv
      rw [guards.1, guards.2]
    rfl
  unfold Entrypoint.run
  rw [disclosure_withoutEffectGuards sourceEntry guards]
  simp only [withoutEffectGuards, execute]
  rfl

private theorem lowerZkir_withoutEffectGuards (state : List StateDecl) (sourceEntry : Entrypoint)
    (guards : AllNoneEffectGuards (Passes.pruneEntrypoint sourceEntry)) :
    Zkir.lowerEntrypoint state (withoutEffectGuards sourceEntry) = Zkir.lowerEntrypoint state sourceEntry := by
  change (Zkir.lowerPrunedEntrypoint state (withoutEffectGuards (Passes.pruneEntrypoint sourceEntry)) >>= _) =
    (Zkir.lowerPrunedEntrypoint state (Passes.pruneEntrypoint sourceEntry) >>= _)
  simp only [Zkir.lowerPrunedEntrypoint, lower_withoutEffectGuards _ _ guards,
    expected_withoutEffectGuards _ _ guards]
  rfl

/-- Compose checked byte parsing and independent build identity with the
scalar-cell source proof. The call bytes retain the raw header. The plan
bytes must parse to the full emitted plan tree and pass the operation schedule
check. The result concerns Lean's byte and VM models. -/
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
      sourceReadInputs ctx ep.effects (Impact.publicInputReadCount ep.circuit.inputs)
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
  have prunedGuards : AllNoneEffectGuards (Passes.pruneEntrypoint ep) := guards
  have plainLowered : Zkir.lowerEntrypoint declarations plain = .ok (ArtifactBytes.tree callBytes) :=
    (lowerZkir_withoutEffectGuards declarations ep prunedGuards).trans lowered
  have plainPlan : Impact.lower declarations (Passes.pruneEntrypoint plain) = .ok plan :=
    (lower_withoutEffectGuards declarations (Passes.pruneEntrypoint ep) prunedGuards).trans planAccepted
  have plainRun : plain.run ctx values initial = .ok (result, next) :=
    (run_withoutEffectGuards ctx ep guards values initial).trans success
  obtain ⟨callParsed, decoded⟩ := ScalarCellZkirByteBinding.checked_tree callDecoded
  obtain ⟨expected, outputs, finalEnv, entries, assignment, readValues, operations, finalSlots, _,
    returned, expectedAccepted, circuitRun, tape, _, satisfies, arguments, readDecoded,
    evaluated, nativeRun, _, _, _, encoded, groups, returnEvaluated, resultShape, returns, typedFrame⟩ :=
    ScalarCellNativeTranscript.lowerEntrypoint_checked_native_transcript
      ctx hash implementation declarations plain plan values result initial next inputs initialSlots
      plainLowered decoded plainPlan opcodeProfile admittedInputs circuitAdmission returnScope
      rfl cellScope cellOperands admittedState plainRun
  have expectedActual : Native.expectedEntrypoint declarations (Passes.pruneEntrypoint ep) =
      .ok expected :=
    (expected_withoutEffectGuards declarations (Passes.pruneEntrypoint ep) prunedGuards).symm.trans
      expectedAccepted
  obtain ⟨_, typedEnvironment⟩ := typedFrame
  have guardedEval := ScalarCellImpactByteEvaluation.guarded_evalPlan_eq_scalarCell
    declarations (Passes.pruneEntrypoint plain) plan ctx ((outputs ++ values) ++ readValues)
    plainPlan rfl cellScope
  rw [evaluated] at guardedEval
  dsimp only [plain, withoutEffectGuards] at circuitRun readDecoded nativeRun
  have checkedCandidates : GenericStateCheckedSchedule.CheckedPlan ctx ep plan values assignment
      initialSlots ⟨[.vector finalSlots],
        ScalarCellNativePublicPrefix.sourcePublicCells ep.circuit.inputs inputs ++
          ScalarCellNativeTrace.tapeCells entries⟩ := by
    simpa [GenericStateCheckedSchedule.CheckedPlan, GuardedScalarCandidateState.runCheckedCandidates,
      circuitRun, readDecoded, guardedEval, Except.toOption, GenericStateEncoding.initial,
      -List.append_assoc] using nativeRun
  obtain ⟨minimum, byteAgrees⟩ := ScalarCellImpactByteEvaluation.evaluations_fromBytes_agree
    profile contractName declarations ctor (Passes.pruneEntrypoint plain) plan standaloneFile
    ctx implementation.modulus (ImpactTypedEnvironment.of_normalization typedEnvironment)
    keyWidth planAdmitted budget planBytes plainPlan rfl cellScope planMatched evaluated
  refine ⟨⟨planParsed, callParsed, authenticated⟩, expected, outputs, finalEnv, entries, assignment,
    readValues, operations, finalSlots, returned, expectedActual, tape, ?_, arguments, readDecoded,
    checkedCandidates, ⟨minimum, ?_⟩, encoded, returnEvaluated, resultShape, returns⟩
  · rw [← groups]
    exact satisfies
  · intro fuel enough
    obtain ⟨raw, parsed, evaluatedAtFuel⟩ := byteAgrees fuel enough
    rw [Except.ok.inj (parsed.symm.trans planParsed)] at evaluatedAtFuel
    refine ⟨evaluatedAtFuel, ?_⟩
    unfold ImpactPlanAgreement.runPlanBytes
    simpa only [planParsed, Except.toOption, Bind.bind, Option.bind_some, evaluatedAtFuel] using nativeRun

end Noctium.Verification.ScalarCellArtifactExecution
