import proofs.ConfidentialTokenMintRunExamples
import proofs.ConfidentialTokenMintAccountFrame

namespace OpenZeppelinPort.ConfidentialTokenMintHistoryExamples

open Noctium OpenZeppelinPort.ConfidentialTokenMintSupply
open OpenZeppelinPort.ConfidentialTokenMintRunExamples

private def address : List Nat := 9 :: List.replicate 31 0
private def epochMax : Nat := 2 ^ 64 - 1
private def base := initial (uint128Max - 1)
private def newMemo : List Value := [.native 3, .native 6, .native 8]
private def oldMemo : List Value := [.native 11, .native 12, .native 13]

private def replaceRoot (state : LedgerState) (name : String)
    (child : Option LedgerValue) : LedgerState :=
  let entries := match child with
    | none => []
    | some v => [(Value.bytes 32 address, v)]
  {state with trees := updateAssoc name (.map entries) state.trees}

private def noMemos := replaceRoot base "memos" none
private def noEpoch := replaceRoot base "creditEpochs" none
private def neither := replaceRoot noMemos "creditEpochs" none

/-- Run the whole entry with the example oracles. Observe both stored children
at the input address. An error yields no successor. -/
private def history (state : LedgerState) (epoch : Nat) :=
  (mintEntry.run testContext (inputs epoch 1) state).map fun (_, next) =>
    (mintAccountLookup next "memos" address, mintAccountLookup next "creditEpochs" address)

theorem absent_memos_keep_epoch :
    history noMemos 6 = .ok (some (.list [newMemo]), some (.scalar (.uint epochMax 6))) := by
  with_unfolding_all rfl

theorem absent_epoch_keeps_memos :
    history noEpoch 1 = .ok (some (.list [newMemo, oldMemo]), some (.scalar (.uint epochMax 1))) := by
  with_unfolding_all rfl

theorem first_credit_initializes_both :
    history neither 1 = .ok (some (.list [newMemo]), some (.scalar (.uint epochMax 1))) := by
  with_unfolding_all rfl

theorem first_credit_rejects_stale_epoch :
    history neither 6 = .error "state transition guard failed" := by
  with_unfolding_all rfl

theorem maximum_epoch_rejects_wrap :
    history (replaceRoot base "creditEpochs" (some (.scalar (.uint epochMax epochMax)))) 0 =
      .error "Counter addition overflow" := by
  with_unfolding_all rfl

/-- The source evaluator checks the list container on push. This synthetic
one-field Bool record survives unchanged beneath the new three-field memo.
A successful source mint therefore supplies no validation of older records. -/
theorem malformed_prior_memo_is_preserved :
    history (replaceRoot base "memos" (some (.list [[.bool _root_.Bool.true]]))) 6 =
      .ok (some (.list [newMemo, [.bool _root_.Bool.true]]),
        some (.scalar (.uint epochMax 6))) := by
  with_unfolding_all rfl

end OpenZeppelinPort.ConfidentialTokenMintHistoryExamples
