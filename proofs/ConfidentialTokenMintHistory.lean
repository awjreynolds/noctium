import proofs.ConfidentialTokenMintMemo
import proofs.ConfidentialTokenMintRun

namespace OpenZeppelinPort.ConfidentialTokenMintSupply
open Noctium

/-- Existing map roots hold optional entries. Prior memo contents are preserved
without revalidation. Missing children are
permitted independently. No assumptions about intermediate resets or writes. -/
def MintHistory (state : LedgerState) (recipient : List Nat)
    (memos : Option (List (List Value))) (epoch : Option Nat) : Prop :=
  ∃ ms es, state.trees.lookup "memos" = some (.map ms) ∧
    state.trees.lookup "creditEpochs" = some (.map es) ∧
    ms.lookup (.bytes 32 recipient) = memos.map LedgerValue.list ∧
    es.lookup (.bytes 32 recipient) =
      epoch.map (fun n => LedgerValue.scalar (.uint (2 ^ 64 - 1) n))

theorem mint_history_success (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState) (recipient : List Nat) (supply epoch : Nat)
    (oldMemos : Option (List (List Value))) (oldEpoch : Option Nat)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (address : env.lookup "recipient" = some (.bytes 32 recipient))
    (epochInput : env.lookup "epoch" = some (.uint (2 ^ 64 - 1) epoch))
    (history : MintHistory state recipient oldMemos oldEpoch)
    (run : mintEntry.run ctx env state = .ok (outputs, next)) :
    epoch = oldEpoch.getD 0 + 1 ∧ epoch ≤ 2 ^ 64 - 1 ∧
    ∃ next1 next2 memo memoAmount,
      outputs = mintCircuitOutputs next1 next2 memo memoAmount ∧
      MintHistory next recipient
        (some ([.native memo.1, .native memo.2, .native memoAmount] :: oldMemos.getD []))
        (some epoch) := by
  obtain ⟨_, circuit, _⟩ := mint_run_steps ctx env state outputs next run
  obtain ⟨value, _, _, _, next1, next2, memo, memoAmount, _, amount, _, _, _, _, _,
    result, credit⟩ := mint_circuit_success ctx env outputs circuit
  obtain ⟨_, _, prefEnv, prefState, pre, finalState⟩ :=
    mint_run_success ctx env state outputs next supply value modulus supplyCell amount
      supplyBound credit.1 run
  obtain ⟨ms, es, memos, epochs, priorList, priorEpoch⟩ := history
  have step := mint_prefix_memo_epoch (mintEffectContext ctx) (outputs ++ env) (mintInitial state)
    prefEnv prefState recipient memo.1 memo.2 memoAmount epoch ms es oldMemos oldEpoch
    ((mint_output_fresh ctx env outputs circuit "recipient" (by decide)).trans address)
    (by rw [result]; rfl) (by rw [result]; rfl) (by rw [result]; rfl)
    ((mint_output_fresh ctx env outputs circuit "epoch" (by decide)).trans epochInput)
    memos epochs priorList priorEpoch pre
  obtain ⟨advanced, bound, ms', es', rootM, rootE, items, storedEpoch, _, _⟩ := step
  rw [finalState]
  exact ⟨advanced, bound, next1, next2, memo, memoAmount, result, ms', es', rootM, rootE,
    items, storedEpoch⟩

#print axioms mint_history_success
end OpenZeppelinPort.ConfidentialTokenMintSupply
