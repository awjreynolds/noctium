import Contract
import Noctium.Verification.EntryAcceptTactic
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

def Balances (ctx : EvalContext) (state : LedgerState) : Prop :=
  ∃ rows, state.maps.lookup "balances" = some rows ∧ TypedRows ctx .native (.uint 4294967295) rows

theorem balancesStart {ctx : EvalContext} {owner supply : Nat} (field : ctx.modulus = Field.modulus)
    (ownerFits : owner < Field.modulus) (supplyFits : supply ≤ 4294967295) :
    Balances ctx {maps := [("balances", [(.native owner, amountOf supply)])]} := by
  refine ⟨_, rfl, fun row inside => ?_⟩
  cases List.mem_singleton.mp inside
  have wide : 4294967295 < Field.modulus := by decide +kernel
  exact ⟨owner, supply, rfl, fits_native.mpr (field ▸ ownerFits),
    fits_uint.mpr ⟨by decide, supplyFits, by omega⟩⟩

theorem balancesKept {ctx : EvalContext} {inputs outputs : EvalEnv} {before after : LedgerState}
    (balances : Balances ctx before) (h : debit.run ctx inputs before = .ok (outputs, after)) :
    Balances ctx after := by
  open_entry h
  obtain ⟨rows, found, typed⟩ := balances
  cases found.symm.trans balances_map
  refine ⟨_, by rw [after_is, setMap_maps]; rfl, fun row inside => ?_⟩
  rcases List.mem_cons.mp inside with rfl | inside
  · exact ⟨account_value, available_value - amount_value, rfl, (ref_ok account_given).2,
      fits_uint.mpr ⟨by decide, by omega, by omega⟩⟩
  · exact typed row (List.mem_filter.mp inside).1

theorem debitAllowed {ctx : EvalContext} {before : LedgerState} {account amount : Nat}
    (field : ctx.modulus = Field.modulus) (balances : Balances ctx before) :
    (∃ result, debit.run ctx [("account", .native account), ("amount", amountOf amount)] before =
      .ok result) ↔ ∃ held, balance before account = some (amountOf held) ∧ amount ≤ held := by
  constructor
  · rintro ⟨⟨outputs, after⟩, ran⟩
    obtain ⟨_, _, held, same, paid, stored, enough, _⟩ := debitMoves ran
    cases same
    cases paid
    exact ⟨held, stored, enough⟩
  · rintro ⟨held, stored, enough⟩
    obtain ⟨rows, balances_map, typed⟩ := balances
    have found : rows.lookup (.native account) = some (amountOf held) := by
      simpa [balance, balances_map] using stored
    have known : (rows.lookup (Value.pack .native account)).isSome = _root_.Bool.true :=
      congrArg Option.isSome found
    obtain ⟨_, _, inside, _⟩ := List.lookup_eq_some_iff.mp found
    obtain ⟨key, value, row, account_fits, held_fits⟩ :=
      typed (.native account, amountOf held) (by rw [inside]; simp)
    change (Value.native account, amountOf held) = (Value.native key, amountOf value) at row
    cases row
    have small := fits_uint.mp held_fits
    have amount_fits : Fits ctx (.uint 4294967295) amount := fits_uint.mpr (by omega)
    have rest_fits : Fits ctx (.uint 4294967295) (held - amount) := fits_uint.mpr (by omega)
    accept_entry

end Token.Accounting
