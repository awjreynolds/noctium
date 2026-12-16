import proofs.ConfidentialTokenMintPreservation

namespace OpenZeppelinPort.ConfidentialTokenMintProcessorLedger

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation (MintProgram decode)
open ConfidentialTokenMintNativeMeaning (Satisfies Witness)
open ConfidentialTokenMintCompleteness (Matched)
open ConfidentialTokenMintSupply (mintEntry)
open ConfidentialTokenMintSourceInputs (reconstruct)
open ConfidentialTokenMintNativeMemo (readOutputs)
open ConfidentialTokenMintImpactMachine (Ledger encode execute)
open ConfidentialTokenMintPlanEvaluation (actualOps trace)
open ConfidentialTokenMintTranscript (instantiateTranscript)

variable {zkir impact : ArtifactBytes.Bytes} {program : MintProgram}

private theorem checked_components
    (sourceChecked : ConfidentialTokenMintSoundness.check zkir impact = Bool.true) :
    ConfidentialTokenMintNativeReads.check zkir impact = Bool.true ∧
    ConfidentialTokenMintNativeGuards.check zkir = Bool.true := by
  simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at sourceChecked
  exact ⟨sourceChecked.1.1.1, sourceChecked.2⟩

/-- The source artifact check validates parsing, so decoding the checked
tree also identifies the program obtained directly from the bytes. -/
theorem parsed_program
    (sourceChecked : ConfidentialTokenMintSoundness.check zkir impact = Bool.true)
    (decoded : decode (ArtifactBytes.tree zkir) = .ok program) :
    (ArtifactBytes.parse zkir).bind decode = .ok program := by
  have reads := (checked_components sourceChecked).1
  rw [(ConfidentialTokenMintNativeReads.check_sound reads).1]
  exact decoded

/-- With authenticated account, membership and supply reads, the decoded
Impact plan instantiates the operations taking the encoded ledger to the
same successor as the reconstructed source call, including the read log. -/
theorem checked_ledger_execution
    {ctx : EvalContext} {hash : Hash} {w : Witness} {args : List Scalar}
    {streams : InputStreams} {groups : List (List Scalar)}
    {state : LedgerState} {ms : Option (List (List Value))} {old : Option Nat} {before : Ledger}
    (sourceChecked : ConfidentialTokenMintSoundness.check zkir impact = Bool.true)
    (decoded : decode (ArtifactBytes.tree zkir) = .ok program)
    (sat : Satisfies ctx hash program w args streams groups)
    (matched : Matched state w ms old)
    (encoded : encode state = some before) :
    ∃ plan after ops env outputs next,
      ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree impact) = .ok plan ∧
      reconstruct args streams = some env ∧ readOutputs groups = some outputs ∧
      mintEntry.run ctx env state = .ok (outputs, next) ∧ encode next = some after ∧
      instantiateTranscript ctx plan args streams groups = some ops ∧
      execute before ops = some ⟨after, (trace w.native).reads⟩ := by
  obtain ⟨reads, guards⟩ := checked_components sourceChecked
  have planDecoded := (ConfidentialTokenMintNativeReads.check_sound reads).2.2.1
  have transcript := ConfidentialTokenMintGroupAgreement.checked_transcript
    reads guards decoded planDecoded sat
  obtain ⟨env, outputs, next, after, inputs, reported, run, post, executed⟩ :=
    ConfidentialTokenMintPreservation.execution sourceChecked (parsed_program sourceChecked decoded)
      sat matched encoded
  exact ⟨_, after, actualOps w.native, env, outputs, next, planDecoded, inputs, reported, run,
    post, transcript, executed⟩

end OpenZeppelinPort.ConfidentialTokenMintProcessorLedger
