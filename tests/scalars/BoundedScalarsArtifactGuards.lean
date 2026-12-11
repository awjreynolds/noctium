import Noctium.Verification.ScalarCellArtifactExecution
import examples.BoundedScalars

namespace BoundedScalarsArtifactGuards

open Noctium Noctium.Backend Noctium.Verification
open NativeRelation NativeRelationJson ScalarNormalization
open ScalarCellArtifactExecution ScalarCellSourceReads ScalarLedgerWitnessPreflight
open ScalarValidationOpcodeProfile (checkedScalarOpcodeProfile)

private def sourceApply : Entrypoint :=
  (BoundedScalars.entrypoints.find? (·.name == "apply")).getD
    { name := "", circuit := { name := "" } }

private theorem sourceApply_guards : AllNoneEffectGuards sourceApply := ⟨rfl, rfl⟩

-- Check the source's nonempty list so this test exercises the bridge.
example : sourceApply.effectGuards = [none, none, none] := rfl

private def activeReadGuard : Entrypoint :=
  { sourceApply with effectGuards := [some (.bool Bool.true), none, none] }

example : ¬ AllNoneEffectGuards activeReadGuard := by
  intro guards
  have rejected : Bool.false = Bool.true := guards.2
  cases rejected

private def shortenedGuardList : Entrypoint :=
  { sourceApply with effectGuards := [none] }

example : ¬ AllNoneEffectGuards shortenedGuardList := by
  intro guards
  have rejected : Bool.false = Bool.true := guards.1
  cases rejected

private def emittedPlan : Impact.Plan :=
  (Impact.lower BoundedScalars.state (Passes.pruneEntrypoint sourceApply)).toOption.getD {}

#guard match Zkir.lowerEntrypoint BoundedScalars.state sourceApply with
  | .ok program => (decodeScalarCall program).isOk
  | .error _ => Bool.false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem planAccepted :
    (Impact.lower BoundedScalars.state (Passes.pruneEntrypoint sourceApply)).isOk = Bool.true := by
  decide +kernel

private theorem loweredPlan :
    Impact.lower BoundedScalars.state (Passes.pruneEntrypoint sourceApply) = .ok emittedPlan := by
  have ok := planAccepted
  cases lowered : Impact.lower BoundedScalars.state (Passes.pruneEntrypoint sourceApply) with
  | error diagnostic => simp [lowered, Except.isOk, Except.toBool] at ok
  | ok plan => simp [emittedPlan, lowered, Except.toOption]

private def planTree (profile : TargetProfile) : Lean.Json :=
  Compiler.nativePlanJson profile `BoundedScalars BoundedScalars.state
    BoundedScalars.constructor (Passes.pruneEntrypoint sourceApply) emittedPlan Bool.false

/-- Instantiate the exact-artifact theorem on the real production call and
plan. Authentication, decoded bytes, admissibility, and source success are
still obligations of the operation pilot. -/
theorem checked_apply_artifact_execution
    (profile : TargetProfile)
    (ctx : EvalContext) (hash : Hash) (implementation : HashAgreement ctx hash)
    (values result : EvalEnv) (initial next : LedgerState)
    (inputs : Assignment) (initialSlots : List NativeState.Slot)
    (authority : ArtifactCertificate.Authority) (build : ArtifactCertificate.BuildIdentity)
    (sourceIdentity : String) (planBytes callBytes : ArtifactBytes.Bytes) (budget : Nat)
    (keyWidth : Nat → Option Nat) {call : ScalarCall}
    (authenticated : ArtifactCertificate.Authenticated authority build sourceIdentity planBytes callBytes)
    (lowered : Zkir.lowerEntrypoint BoundedScalars.state sourceApply =
      .ok (ArtifactBytes.tree callBytes))
    (callDecoded : ScalarCellZkirByteBinding.decodeScalarCallBytes callBytes = .ok call)
    (planParsed : ArtifactBytes.parse planBytes = .ok (planTree profile))
    (planMatched : ImpactPlanStatementAgreement.matchesBytes budget planBytes
      (planTree profile) = Bool.true)
    (planAdmitted : ImpactPlanStatementAgreement.admitsScalarPlan keyWidth emittedPlan = Bool.true)
    (opcodeProfile : checkedScalarOpcodeProfile
      (defaultEntrypointRows sourceApply emittedPlan).toList.zipIdx call.body.instructions = Bool.true)
    (admittedInputs : CanonicalInputs sourceApply.circuit values inputs)
    (circuitAdmission : ScalarCircuitAdmission sourceApply.circuit)
    (returnScope : ∀ returned ∈ sourceApply.returns,
      ∃ _ : ScalarType returned.ty, ScalarExpression returned.value)
    (cellScope : ScalarCellEffects BoundedScalars.state sourceApply.effects)
    (cellOperands : ∀ effect ∈ sourceApply.effects, ScalarCellOperand effect)
    (admittedState : GenericStateEncoding.AdmittedState BoundedScalars.state initial initialSlots)
    (success : sourceApply.run ctx values initial = .ok (result, next)) :
    NativePrivacy.ExactArtifactBinding ArtifactBytes.Bytes ArtifactCertificate.BuildIdentity
      sourceIdentity planBytes callBytes (planTree profile) (ArtifactBytes.tree callBytes)
      build ArtifactBytes.parse (ArtifactCertificate.Authenticated authority) ∧
    ∃ finalSlots, GenericStateEncoding.encodeState BoundedScalars.state next = some finalSlots ∧
      ∃ outputs readValues publicReads minimum, ∀ fuel, minimum ≤ fuel →
        ImpactPlanAgreement.runPlanBytes fuel ctx ((outputs ++ values) ++ readValues) planBytes
          (GenericStateEncoding.initial initialSlots) =
          some ⟨[.vector finalSlots], publicReads⟩ := by
  obtain ⟨binding, _, outputs, _, _, _, readValues, _, finalSlots, _, _, _, _, _, _, _,
    ⟨minimum, evaluated⟩, encoded, _⟩ :=
    lowerEntrypoint_checked_artifact_execution profile `BoundedScalars BoundedScalars.constructor
      Bool.false ctx hash implementation BoundedScalars.state sourceApply emittedPlan
      values result initial next inputs initialSlots authority build sourceIdentity planBytes callBytes
      budget keyWidth authenticated lowered callDecoded loweredPlan planParsed
      planMatched planAdmitted opcodeProfile admittedInputs circuitAdmission returnScope
      sourceApply_guards cellScope cellOperands admittedState success
  exact ⟨binding, finalSlots, encoded, outputs, readValues, _, minimum,
    fun fuel enough => (evaluated fuel enough).2⟩

#print axioms checked_apply_artifact_execution

end BoundedScalarsArtifactGuards
