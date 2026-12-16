import proofs.ConfidentialTokenApproveMemoLedger
import proofs.ConfidentialTokenBurnFromLedger

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply
open ConfidentialTokenApprove (OwnerMemo escrowFront write_owner_memo)
open ConfidentialTokenOutputFrame (input_unshadowed)

/-- The guarded epoch updates preserve both escrow keys and all three memo
outputs. The final supply update leaves the written memo in the same record. -/
theorem burnFrom_written_memo (ctx : EvalContext) (env values outputs : EvalEnv)
    (state next : LedgerState) (owner spender : List Nat) (ephemeral : Nat × Nat) (amount : Nat)
    (ownerAt : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spenderId" = some (.bytes 32 spender))
    (x : values.lookup "result.ownerMemoEphemeralX" = some (.native ephemeral.1))
    (y : values.lookup "result.ownerMemoEphemeralY" = some (.native ephemeral.2))
    (amountAt : values.lookup "result.ownerMemoAmount" = some (.native amount))
    (circuit : burnFromEntry.circuit.run ctx env = .ok values)
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    OwnerMemo next owner spender ephemeral amount := by
  obtain ⟨_, effects⟩ := burnFrom_effects ctx env values outputs state next circuit run
  obtain ⟨before, input, after, updated, kept, step, trees⟩ :=
    burnFrom_write_frame _ _ _ _ _ _ burnFrom_write_shape effects
  rw [write_action] at step
  have ownerRead := (input_unshadowed ctx _ _ _ "fromAddress" circuit
    (by simp [ownerAt])).trans ownerAt
  have spenderRead := (input_unshadowed ctx _ _ _ "spenderId" circuit
    (by simp [spenderAt])).trans spenderAt
  have preserved (name : String) (listed : name ∈ escrowWriteNames) {v : Value}
      (found : values.lookup name = some v) : before.lookup name = some v :=
    kept name listed v (by simp [List.lookup_append, found])
  unfold OwnerMemo
  rw [trees]
  exact write_owner_memo (mintEffectContext ctx) before after input updated owner spender
    ephemeral amount (escrowPath 1000 18 41) (escrowFront burnFromWrite) rfl
    (fun _ evaluated => escrow_path_eval (kept _ (by decide) _ ownerRead)
      (kept _ (by decide) _ spenderRead) evaluated)
    (preserved _ (by decide) x) (preserved _ (by decide) y)
    (preserved _ (by decide) amountAt) step

end OpenZeppelinPort.ConfidentialTokenBurnFrom
