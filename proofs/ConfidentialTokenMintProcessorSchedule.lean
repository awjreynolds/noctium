import proofs.ConfidentialTokenMintProcessorSound
import proofs.ConfidentialTokenMintProcessorTranscript
import proofs.ConfidentialTokenMintSoundness

/-! Recover the independent Impact schedule from the admitted typed mint run.
The checked plan fixes the padded width, independently of guard choices. -/

namespace OpenZeppelinPort.ConfidentialTokenMintProcessorSchedule

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation (MintProgram decode)
open ConfidentialTokenMintProcessorTyped (TypedState observe)
open ConfidentialTokenMintProcessorWhole (runFinished)
open ConfidentialTokenMintProcessorSound (Admission runFinished_satisfies skipRows_eq)
open ConfidentialTokenMintProcessorTranscript (scan checked_groups scan_shape activeFields skipEntry)

/-- The transcript scan recovers all three processor observations, including
the exact admitted active tape and one skip marker for each Impact row. -/
theorem checked_run_schedule {zkir impact : ArtifactBytes.Bytes} {program : MintProgram}
    {ctx : EvalContext} {initial final : TypedState} {args : List Scalar}
    {streams : InputStreams} {active : List Scalar}
    (checked : ConfidentialTokenMintSoundness.check zkir impact = Bool.true)
    (decoded : decode (ArtifactBytes.tree zkir) = .ok program)
    (modulus : ctx.modulus = Field.modulus)
    (admitted : Admission program initial args streams active)
    (accepted : runFinished ctx initial program.rows = some final) :
    scan (observe final).native program.rows =
      some ⟨final.scalar.groups, active, final.scalar.skips⟩ ∧
    final.scalar.groups.flatten.length = 298 ∧ final.scalar.skips.length = 75 := by
  -- Processor soundness holds for every auxiliary scalar hash. The scan
  -- reads only native wires, so the choice of hash drops out.
  obtain ⟨sat, consumed, skipped⟩ := runFinished_satisfies ctx (fun _ => zero)
    program initial final args streams active modulus admitted accepted
  obtain ⟨⟨groups, tape, skips⟩, scanned, sameGroups, sameTape, sameSkips⟩ := checked_groups sat
  dsimp only at sameGroups sameTape sameSkips
  change active = program.rows.flatMap (activeFields (observe final).native) at consumed
  rw [← skipRows_eq] at skipped
  change final.scalar.skips = program.rows.flatMap (skipEntry (observe final).native) at skipped
  rw [sameGroups, sameTape, sameSkips, ← consumed, ← skipped] at scanned
  simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨reads, _⟩, _⟩, guards⟩ := checked
  have planCheck := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp reads).1).1).2
  have planDecoded := (ConfidentialTokenMintNativeReads.check_sound reads).2.2.1
  have projected := ConfidentialTokenMintGroupAgreement.checked_project
    reads guards decoded planDecoded sat
  have shape := ConfidentialTokenMintImpactGroups.checked_shape planCheck planDecoded projected
  have width : (ConfidentialTokenMintImpactGroups.planWidths
      ConfidentialTokenMintImpactPlan.expected).sum = 298 := by decide +kernel
  refine ⟨scanned, ?_, (scan_shape scanned).symm.trans shape.2⟩
  rw [List.length_flatten, shape.1, width]

end OpenZeppelinPort.ConfidentialTokenMintProcessorSchedule
