import proofs.ConfidentialTokenMintPrefixConstruction
import proofs.ConfidentialTokenMintOutputAgreement
import proofs.ConfidentialTokenMintLayout

namespace OpenZeppelinPort.ConfidentialTokenMintSoundness

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintSupply ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintNativeCredit ConfidentialTokenMintNativeMemo
open ConfidentialTokenMintSourceInputs ConfidentialTokenMintOutputAgreement
open ConfidentialTokenMintPrefixConstruction
open ConfidentialTokenMintTranscript (results)

def check (zkir impact : ArtifactBytes.Bytes) : _root_.Bool :=
  ConfidentialTokenMintNativeReads.check zkir impact &&
  ConfidentialTokenMintNativeCredit.check zkir &&
  ConfidentialTokenMintNativeSeed.check zkir &&
  ConfidentialTokenMintNativeGuards.check zkir

theorem checked_layout {zkir impact : ArtifactBytes.Bytes}
    (verified : check zkir impact = Bool.true) :
    (ArtifactBytes.parse zkir).bind ConfidentialTokenMintRelation.decode =
      .ok ConfidentialTokenMintLayout.expected ∧
    (ArtifactBytes.parse impact).bind ConfidentialTokenMintImpactPlan.decode =
      .ok ConfidentialTokenMintImpactPlan.expected := by
  simp only [check, Bool.and_eq_true] at verified
  obtain ⟨⟨⟨reads, credit⟩, seed⟩, guards⟩ := verified
  obtain ⟨parsed, program⟩ := ConfidentialTokenMintLayout.exact_program credit seed guards
  obtain ⟨_, parsedPlan, plan, _⟩ := ConfidentialTokenMintNativeReads.check_sound reads
  rw [parsed, parsedPlan]
  exact ⟨program, plan⟩

theorem disclosure : Disclosure.entrypoint mintEntry = .ok () := by
  with_unfolding_all rfl

/-- Every satisfying mint assignment on the decoded bytes yields a successful
source call on the same inputs, provided the account reads are authentic and
the ledger has memo capacity. No source evaluation success is assumed. -/
theorem native_to_source {zkir impact : ArtifactBytes.Bytes}
    (verified : check zkir impact = Bool.true)
    {p : ConfidentialTokenMintRelation.MintProgram}
    (program : (ArtifactBytes.parse zkir).bind ConfidentialTokenMintRelation.decode = .ok p)
    {ctx : EvalContext} {hash : Hash} {w : Witness} {args : List Scalar}
    {streams : InputStreams} {groups : List (List Scalar)}
    (sat : Satisfies ctx hash p w args streams groups)
    {state : LedgerState} {ms : Option (List (List Value))} {old : Option Nat}
    (account : AccountReads state w ms old)
    (supply : state.cells.lookup "totalSupply" =
      some (.uint uint128Max (w.native "%input_oldSupply").val)) :
    let recipient := ConfidentialTokenMintNativeReads.recipient w.native
    let total := (w.native "%v137").val
    ∃ env outputs next, reconstruct args streams = some env ∧
      readOutputs groups = some outputs ∧
      mintEntry.run ctx env state = .ok (outputs, next) ∧
      total = (w.native "%input_oldSupply").val + (w.native "%input_value").val ∧
      next.cells.lookup "totalSupply" = some (.uint uint128Max total) ∧
      mintPendingAt next recipient = some (mintPendingCiphertext
        (next1 w).1 (next1 w).2 (next2 w).1 (next2 w).2) ∧
      MintHistory next recipient (some ([.native (memoPoint w).1, .native (memoPoint w).2,
        .native (w.native "%v116").val] :: ms.getD []))
        (some (w.native "%input_epoch").val) ∧
      MintAccountFrame recipient (supplyUpdatedState (mintInitial state) total) next := by
  simp only [check, Bool.and_eq_true] at verified
  obtain ⟨⟨⟨reads, credit⟩, seed⟩, guards⟩ := verified
  obtain ⟨parsed, _⟩ := ConfidentialTokenMintNativeReads.check_sound reads
  rw [parsed] at program
  change ConfidentialTokenMintRelation.decode (ArtifactBytes.tree zkir) = .ok p at program
  have inputs := (checked_inputs reads program sat).1
  obtain ⟨circuit, returned⟩ := output_agreement reads credit seed guards program sat inputs
  obtain ⟨prefEnv, prefState, pre⟩ := checked_prefix reads guards program sat account
  let effectCtx := mintEffectContext ctx
  have effectModulus : effectCtx.modulus = Field.modulus := by
    simpa [effectCtx, mintEffectContext] using sat.modulus
  have targetUnbound : totalSupplyTargetUnbound effectCtx := by
    simp [effectCtx, mintEffectContext, totalSupplyTargetUnbound]
  have meaning := (ConfidentialTokenMintNativeCredit.check_sound credit).1
  obtain ⟨_, _, sum, bound, _⟩ := checked_observations meaning program sat
  have fits : (w.native "%input_oldSupply").val + (w.native "%input_value").val ≤ uint128Max := by
    unfold uint128Max
    omega
  have effects := mint_guarded_representable effectCtx _ (mintInitial state)
    (w.native "%input_oldSupply").val (w.native "%input_value").val prefEnv prefState
    effectModulus targetUnbound supply rfl (by omega) (by omega) pre fits
  let next := supplyUpdatedState prefState (w.native "%v137").val
  have run : mintEntry.run ctx (environment w streams) state = .ok (results w, next) := by
    unfold Entrypoint.run Entrypoint.evalReturns
    rw [mint_returns_empty, disclosure]
    simp only [Bind.bind, Except.bind, circuit]
    change (runMintEffects effectCtx (results w ++ environment w streams) (mintInitial state) >>=
      fun frame => Except.ok (results w ++ [], frame.2)) = _
    unfold next
    rw [effects, List.append_nil, sum]
    rfl
  exact ⟨_, _, next, inputs, returned, run, sum,
    (writes_agree reads credit seed guards program sat inputs supply account.history run).2⟩

end OpenZeppelinPort.ConfidentialTokenMintSoundness
