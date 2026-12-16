import proofs.ConfidentialTokenMintMemoConstruction
import proofs.ConfidentialTokenMintSourceConstraints
import proofs.ConfidentialTokenMintTranscript
import proofs.ConfidentialTokenMintOperation
import proofs.ConfidentialTokenMintHistory

namespace OpenZeppelinPort.ConfidentialTokenMintOutputAgreement
open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintNativeCredit ConfidentialTokenMintNativeMemo
open ConfidentialTokenMintSourceInputs ConfidentialTokenMintSupply
open ConfidentialTokenMintTranscript (results)

variable {zkir impact : ArtifactBytes.Bytes} {ctx : EvalContext} {hash : Hash} {p : MintProgram}
    {w : Witness} {args : List Scalar} {streams : InputStreams} {groups : List (List Scalar)}
    {env outputs : EvalEnv}

/-- Both pairs of coordinates and all three memo fields agree. Recover the
source input environment from the call and tapes, without supplying outputs
or auxiliary wire values to the source evaluator. -/
theorem output_agreement
    (reads : ConfidentialTokenMintNativeReads.check zkir impact = Bool.true)
    (credit : ConfidentialTokenMintNativeCredit.check zkir = Bool.true)
    (seed : ConfidentialTokenMintNativeSeed.check zkir = Bool.true)
    (guards : ConfidentialTokenMintNativeGuards.check zkir = Bool.true)
    (decoded : decode (ArtifactBytes.tree zkir) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups)
    (inputs : reconstruct args streams = some env) :
    mintEntry.circuit.run ctx env = .ok (results w) ∧ readOutputs groups = some (results w) := by
  rw [(checked_inputs reads decoded sat).1] at inputs
  cases inputs
  refine ⟨?_, checked_output_bindings guards decoded sat⟩
  rw [checked_run reads decoded sat,
    ConfidentialTokenMintSourceConstraints.checked_constraints seed credit decoded sat]
  exact ConfidentialTokenMintMemoConstruction.checked_outputs seed credit decoded sat

/-- For a successful entrypoint on reconstructed inputs, the checked public
statement determines the actual source writes. The public old supply must
match the entering ledger. History children may be absent independently. -/
theorem writes_agree
    (reads : ConfidentialTokenMintNativeReads.check zkir impact = Bool.true)
    (credit : ConfidentialTokenMintNativeCredit.check zkir = Bool.true)
    (seed : ConfidentialTokenMintNativeSeed.check zkir = Bool.true)
    (guards : ConfidentialTokenMintNativeGuards.check zkir = Bool.true)
    (decoded : decode (ArtifactBytes.tree zkir) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups)
    (inputs : reconstruct args streams = some env)
    {state next : LedgerState} {oldMemos : Option (List (List Value))} {oldEpoch : Option Nat}
    (supply : state.cells.lookup "totalSupply" =
      some (.uint uint128Max (w.native "%input_oldSupply").val))
    (history : MintHistory state (ConfidentialTokenMintNativeReads.recipient w.native)
      oldMemos oldEpoch)
    (success : mintEntry.run ctx env state = .ok (outputs, next)) :
    let account := ConfidentialTokenMintNativeReads.recipient w.native
    let total := (w.native "%v137").val
    readOutputs groups = some outputs ∧
    next.cells.lookup "totalSupply" = some (.uint uint128Max total) ∧
    mintPendingAt next account = some (mintPendingCiphertext
      (next1 w).1 (next1 w).2 (next2 w).1 (next2 w).2) ∧
    MintHistory next account (some ([.native (memoPoint w).1, .native (memoPoint w).2,
      .native (w.native "%v116").val] :: oldMemos.getD []))
      (some (w.native "%input_epoch").val) ∧
    MintAccountFrame account (supplyUpdatedState (mintInitial state) total) next := by
  obtain ⟨_, circuit, _⟩ := mint_run_steps ctx env state outputs next success
  obtain ⟨computed, observed⟩ := output_agreement reads credit seed guards decoded sat inputs
  have outputEq := Except.ok.inj (circuit.symm.trans computed)
  rw [← outputEq] at observed
  have meaning := (ConfidentialTokenMintNativeCredit.check_sound credit).1
  obtain ⟨_, _, sum, bound, _⟩ := checked_observations meaning decoded sat
  have supplyBound : (w.native "%input_oldSupply").val ≤ uint128Max := by
    unfold uint128Max
    omega
  rw [(checked_inputs reads decoded sat).1] at inputs
  cases inputs
  let account := ConfidentialTokenMintNativeReads.recipient w.native
  obtain ⟨_, _, _, _, _, _, _, _, step⟩ :=
    mint_operation_success ctx _ outputs state next account _ (w.native "%input_value").val
      sat.modulus supply supplyBound rfl rfl success
  obtain ⟨_, _, _, _, _, _, historyEq, stored⟩ :=
    mint_history_success ctx _ outputs state next account _ (w.native "%input_epoch").val
      oldMemos oldEpoch sat.modulus supply supplyBound rfl rfl history success
  have pending := step.stored
  have resultEq := step.result
  rw [outputEq] at resultEq historyEq
  simp only [results, mintCircuitOutputs, List.cons.injEq, Prod.mk.injEq, Value.native.injEq]
    at resultEq historyEq
  dsimp only
  rw [sum]
  refine ⟨observed, step.written, ?_, ?_, step.frame⟩
  · unfold account at pending
    grind
  · unfold account at stored
    grind

end OpenZeppelinPort.ConfidentialTokenMintOutputAgreement
