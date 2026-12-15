import proofs.ConfidentialTokenMintOutputAgreement

namespace OpenZeppelinPort.ConfidentialTokenMintUpdates
open Noctium ConfidentialTokenMintSupply

def Updated (state next : LedgerState) (name : String) (addr : List Nat) (value : LedgerValue) :=
  ∃ entries, state.trees.lookup name = some (.map entries) ∧
    next.trees.lookup name = some (.map (updateAssoc (.bytes 32 addr) value entries))

open Noctium.Verification NativeRelation
open ConfidentialTokenMintNativeMeaning ConfidentialTokenMintSourceInputs
open ConfidentialTokenMintTranscript (results)
open ConfidentialTokenMintNativeReads (recipient)

theorem updates {ctx : EvalContext} {w : Witness} {streams : InputStreams}
    {state next : LedgerState} {ms : Option (List (List Value))} {old : Option Nat}
    (modulus : ctx.modulus = Field.modulus)
    (history : MintHistory state (recipient w.native) ms old)
    (supply : state.cells.lookup "totalSupply" = some (.uint uint128Max (w.native "%input_oldSupply").val))
    (bound : (w.native "%input_oldSupply").val + (w.native "%input_value").val ≤ uint128Max)
    (run : mintEntry.run ctx (environment w streams) state = .ok (results w, next)) :
    Updated state next "pending" (recipient w.native)
      (mintPendingCiphertext (w.native "%v110").val (w.native "%v111").val
        (w.native "%v112").val (w.native "%v113").val) ∧
    Updated state next "memos" (recipient w.native)
      (.list ([.native (w.native "%v114").val, .native (w.native "%v115").val,
        .native (w.native "%v116").val] :: ms.getD [])) ∧
    Updated state next "creditEpochs" (recipient w.native)
      (.scalar (.uint (2 ^ 64 - 1) (w.native "%input_epoch").val)) := by
  obtain ⟨_, _, env, mid, prefixRun, last⟩ :=
    mint_run_success ctx _ state _ next _ (w.native "%input_value").val modulus supply rfl
      (by omega) (by omega) run
  obtain ⟨memoEntries, epochEntries, memos, epochs, priorList, priorEpoch⟩ := history
  obtain ⟨_, _, _, _, memoRoot, epochRoot, _, _, memoEq, epochEq⟩ :=
    mint_prefix_memo_epoch (mintEffectContext ctx) _ (mintInitial state) env mid (recipient w.native)
      (w.native "%v114").val (w.native "%v115").val (w.native "%v116").val
      (w.native "%input_epoch").val _ _ ms old rfl rfl rfl rfl rfl memos epochs
      priorList priorEpoch prefixRun
  rw [memoEq] at memoRoot
  rw [epochEq] at epochRoot
  rw [last]
  exact ⟨mint_prefix_writes_pending (mintEffectContext ctx) _ (mintInitial state) env mid (recipient w.native)
    _ _ _ _ rfl rfl rfl rfl rfl prefixRun, ⟨_, memos, memoRoot⟩, ⟨_, epochs, epochRoot⟩⟩

end OpenZeppelinPort.ConfidentialTokenMintUpdates
