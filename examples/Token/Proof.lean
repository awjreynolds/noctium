import Contract
import Noctium.Verification.EntryTactic

namespace Token.Accounting
open Noctium Noctium.Verification.Entry

def debit := Token.entrypoints[0]'(by decide)

def balance (state : LedgerState) (account : Nat) : Option Value :=
  (state.maps.lookup "balances").bind (·.lookup (.native account))

def amountOf (tokens : Nat) : Value := .uint 4294967295 tokens

theorem debitMoves {ctx : EvalContext} {inputs outputs : EvalEnv} {before after : LedgerState}
    (h : debit.run ctx inputs before = .ok (outputs, after)) :
    ∃ account amount held, inputs.lookup "account" = some (.native account) ∧
      inputs.lookup "amount" = some (amountOf amount) ∧
      balance before account = some (amountOf held) ∧ amount ≤ held ∧
      balance after account = some (amountOf (held - amount)) ∧
      ∀ other, other ≠ account → balance after other = balance before other := by
  open_entry h
  refine ⟨account_value, amount_value, available_value, (ref_ok account_given).1,
    (ref_ok amount_given).1, ?_, checked_2, ?_, fun other apart => ?_⟩
  · simp [balance, amountOf, balances_map, available_stored]
  · simp [balance, amountOf, after_is, lookup_update]
  · simp [balance, after_is, balances_map, lookup_update, apart]

end Token.Accounting
