import proofs.ConfidentialTokenMintSoundness
import proofs.ConfidentialTokenMintProcessorSound

/-! Connect the checked typed processor fragment to the existing source-level
mint credit theorem. This is conditional on explicit artifact checks, host
admission, and a successful typed run. It does not establish a Rust VM
refinement. -/

namespace OpenZeppelinPort.ConfidentialTokenMintProcessorOperation

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintSupply
open ConfidentialTokenMintRelation (MintProgram decode)
open ConfidentialTokenMintProcessorTyped (TypedState observe)
open ConfidentialTokenMintProcessorWhole (runFinished)
open ConfidentialTokenMintProcessorSound (Admission checked_run_satisfies)
open ConfidentialTokenMintSourceInputs (reconstruct environment)
open ConfidentialTokenMintNativeReads (recipient)
open ConfidentialTokenMintNativeMemo (readOutputs)

/-- A successful checked typed processor run reconstructs the source mint
call and credits the recipient's pending balance by the same amount written
to public supply. The account-read bundle includes the actual registered and
pending records, epoch/history facts, and memo capacity. The encryption model,
key, prior decryption, covered-balance bound, UInt128 supply bound, and all
artifact and host checks stay explicit. -/
theorem checked_processor_credits_recipient {G : Type}
    {ctx : EvalContext}
    (model : MintJubjubModel ctx G)
    {zkir impact : ArtifactBytes.Bytes} {program : MintProgram}
    (sourceChecked : ConfidentialTokenMintSoundness.check zkir impact = .true)
    (processorChecked : ConfidentialTokenMintProcessorWhole.checkedArtifact zkir = .true)
    (parsedProgram : (ArtifactBytes.parse zkir).bind decode = .ok program)
    (decodedProgram : decode (ArtifactBytes.tree zkir) = .ok program)
    {hash : Hash} {initial final : TypedState}
    {args : List Scalar} {streams : InputStreams} {active : List Scalar}
    (modulus : ctx.modulus = Field.modulus)
    (admitted : Admission program initial args streams active)
    (accepted : runFinished ctx initial program.rows = some final)
    {state : LedgerState} {ms : Option (List (List Value))} {old : Option Nat}
    (account : ConfidentialTokenMintPrefixConstruction.AccountReads state
      (observe final) ms old)
    (supplyCell : state.cells.lookup "totalSupply" =
      some (.uint uint128Max ((observe final).native "%input_oldSupply").val))
    (supplyBound : ((observe final).native "%input_oldSupply").val ≤ uint128Max)
    (oldAmount secret : Nat)
    (key : model.point
      (((observe final).native "%input_recipientKey_x").val,
       ((observe final).native "%input_recipientKey_y").val) = model.encode secret)
    (prior : model.decrypt secret
      (((observe final).native "%input_previousPending_c1x").val,
       ((observe final).native "%input_previousPending_c1y").val)
      (((observe final).native "%input_previousPending_c2x").val,
       ((observe final).native "%input_previousPending_c2y").val) = model.encode oldAmount)
    (covered : oldAmount ≤ ((observe final).native "%input_oldSupply").val) :
    ∃ env outputs next next1 next2,
      reconstruct args streams = some env ∧
      readOutputs final.scalar.groups = some outputs ∧
      mintEntry.run ctx env state = .ok (outputs, next) ∧
      next.cells.lookup "totalSupply" = some (.uint uint128Max
        (((observe final).native "%input_oldSupply").val +
          ((observe final).native "%input_value").val)) ∧
      mintPendingAt next (recipient (observe final).native) =
        some (mintPendingCiphertext next1.1 next1.2 next2.1 next2.2) ∧
      model.decrypt secret next1 next2 = model.encode
        (oldAmount + ((observe final).native "%input_value").val) ∧
      oldAmount + ((observe final).native "%input_value").val ≤
        ((observe final).native "%input_oldSupply").val +
          ((observe final).native "%input_value").val ∧
      ((observe final).native "%input_oldSupply").val +
        ((observe final).native "%input_value").val ≤ uint128Max ∧
      oldAmount + ((observe final).native "%input_value").val < Jubjub.scalarOrder ∧
      ∀ candidate, candidate ≤ uint128Max →
        model.decrypt secret next1 next2 = model.encode candidate →
        candidate = oldAmount + ((observe final).native "%input_value").val := by
  let w := observe final
  have processor := checked_run_satisfies program ctx hash initial final args streams active
    processorChecked decodedProgram modulus admitted accepted
  obtain ⟨_, _, _, sat, _, _⟩ := processor
  have nativeReads : ConfidentialTokenMintNativeReads.check zkir impact = .true := by
    simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at sourceChecked
    obtain ⟨⟨⟨reads, _⟩, _⟩, _⟩ := sourceChecked
    exact reads
  have inputs := ConfidentialTokenMintSourceInputs.checked_inputs nativeReads
    decodedProgram sat
  obtain ⟨env, outputs, next, reconstructed, outputGroups, sourceRun, _, _, _, _⟩ :=
    ConfidentialTokenMintSoundness.native_to_source sourceChecked parsedProgram sat account supplyCell
  have envEq : env = environment w streams := by
    apply Option.some.inj
    exact reconstructed.symm.trans inputs.1
  have address : env.lookup "recipient" = some (.bytes 32 (recipient w.native)) := by
    rw [envEq]
    rfl
  have amount : env.lookup "value" = some (.uint uint128Max (w.native "%input_value").val) := by
    rw [envEq]
    rfl
  have credit := mint_recipient_credit ctx model env outputs state next (recipient w.native)
    (w.native "%input_oldSupply").val (w.native "%input_value").val oldAmount secret
    ((w.native "%input_recipientKey_x").val, (w.native "%input_recipientKey_y").val)
    ((w.native "%input_previousPending_c1x").val, (w.native "%input_previousPending_c1y").val)
    ((w.native "%input_previousPending_c2x").val, (w.native "%input_previousPending_c2y").val)
    sat.modulus supplyCell supplyBound address amount account.records key prior covered sourceRun
  obtain ⟨supplyWrite, amountCovered, sumBound, next1, next2, pending, decrypts,
    amountFits, unique⟩ := credit
  exact ⟨env, outputs, next, next1, next2, reconstructed, outputGroups, sourceRun,
    supplyWrite, pending, decrypts, amountCovered, sumBound, amountFits, unique⟩

#print axioms checked_processor_credits_recipient

end OpenZeppelinPort.ConfidentialTokenMintProcessorOperation
