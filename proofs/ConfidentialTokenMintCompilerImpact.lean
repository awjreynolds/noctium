import proofs.ConfidentialTokenMintComparison
import proofs.ConfidentialTokenMintPreservation
import proofs.ConfidentialTokenMintRustImpactCompleteness

namespace OpenZeppelinPort.ConfidentialTokenMintCompilerImpact

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintSupply ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintComparison (Files)
open ConfidentialTokenMintInputCompleteness (Inputs)
open ConfidentialTokenMintImpactMachine (Ledger execute encode)
open ConfidentialTokenMintPlanEvaluation (trace)
open ConfidentialTokenMintProcessorTranscript (activeFields skipEntry)
open ConfidentialTokenMintRustImpactRefinement (rustImpactRows)
open ConfidentialTokenMintRustImpactCompleteness (initial mint_impact_complete)
open ConfidentialTokenMintTranscript (instantiateTranscript)
open ConfidentialTokenMintNativeMemo (readOutputs)

/-- The assignment and public groups constructed from the actual source mint
also run the modeled upstream Impact branch of the comparison-enabled build.
The externally supplied header is preserved. This theorem projects the
assignment into field memory, leaving the other Rust instructions outside
the statement. -/
theorem source_impact_complete
    {baseline optimized : Files}
    (comparison : ConfidentialTokenMintComparison.check baseline optimized = Bool.true)
    (verified : ConfidentialTokenMintSoundness.check
      baseline.relation.toList baseline.impact.toList = Bool.true)
    (coverage : ConfidentialTokenMintProcessorTyped.checkCoverage
      optimized.relation.toList = Bool.true)
    {ctx : EvalContext} (laws : ConfidentialTokenMintOracles.Laws ctx)
    (hash : Hash) (i : Inputs) (outputs : EvalEnv)
    {state next : LedgerState} {ms : Option (List (List Value))} {old : Option Nat}
    (history : MintHistory state i.recipient ms old)
    (room : (ms.getD []).length < 2 ^ 64 - 1)
    {supply : Scalar}
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply.val))
    (supplyBound : supply.val ≤ uint128Max)
    {before : Ledger} (encoded : encode state = some before)
    (success : mintEntry.run ctx i.source state = .ok (outputs, next))
    (binding commitment : Scalar) :
    ∃ program plan after w groups ops final,
      ConfidentialTokenMintRelation.decode (ArtifactBytes.tree optimized.relation.toList) =
        .ok program ∧
      ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree optimized.impact.toList) =
        .ok plan ∧
      encode next = some after ∧
      Satisfies ctx hash program w i.arguments (i.streams w) groups ∧
      readOutputs groups = some outputs ∧
      instantiateTranscript ctx plan i.arguments (i.streams w) groups = some ops ∧
      execute before ops = some ⟨after, (trace w.native).reads⟩ ∧
      rustImpactRows (initial w.native
        ⟨binding, commitment, program.rows.flatMap (activeFields w.native)⟩) program.rows =
        some final ∧
      final.cursor = (program.rows.flatMap (activeFields w.native)).length ∧
      final.pis = [binding, commitment] ++ groups.flatten ∧
      final.piSkips = program.rows.flatMap (skipEntry w.native) ∧
      program.rows.length = 317 ∧ final.pis.length = 300 ∧ final.piSkips.length = 75 := by
  obtain ⟨_, _, _, _, _, _, same⟩ := ConfidentialTokenMintComparison.check_sound comparison
  rw [same] at verified
  have gates := verified
  simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at gates
  obtain ⟨⟨⟨reads, _⟩, _⟩, guards⟩ := gates
  have planCheck := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp reads).1).1).2
  obtain ⟨parsed, parsedPlan, planDecoded, _, program, decoded, _⟩ :=
    ConfidentialTokenMintNativeReads.check_sound reads
  obtain ⟨after, post, w, groups, ops, sat, _, _, reported, transcript, machine⟩ :=
    ConfidentialTokenMintPreservation.source_execution verified
      (by rw [parsed]; exact decoded)
      (by rw [parsedPlan]; exact planDecoded)
      laws hash i outputs history room supplyCell supplyBound encoded success
  obtain ⟨final, _, run, _, _, exhausted, _, rows, fields, positions, width, count⟩ :=
    mint_impact_complete reads guards planCheck decoded planDecoded coverage sat
      ⟨binding, commitment, program.rows.flatMap (activeFields w.native)⟩ rfl
  exact ⟨program, _, after, w, groups, ops, final, decoded, planDecoded, post,
    sat, reported, transcript, machine, run, exhausted, fields, positions, rows, width, count⟩

end OpenZeppelinPort.ConfidentialTokenMintCompilerImpact
