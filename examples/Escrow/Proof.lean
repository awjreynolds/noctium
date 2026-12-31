import Contract
import Noctium.Verification.EntryTactic
import Noctium.Verification.EntryTime

namespace Escrow.Accounting
open Noctium Noctium.Verification.Entry

def release := Escrow.entrypoints[0]'(by decide)
def refund := Escrow.entrypoints[1]'(by decide)

def credit (state : LedgerState) (account : List Nat) :=
  (state.maps.lookup "credits").bind (·.lookup (.bytes 32 account))

def Settled (before after : LedgerState) (account : List Nat) (amount : Nat) : Prop :=
  before.cells.lookup "locked" = some (.uint 255 amount) ∧ 0 < amount ∧
  credit before account = none ∧ credit after account = some (.uint 255 amount) ∧
  (∀ other, other ≠ account → credit after other = credit before other) ∧
  after.cells = updateAssoc "locked" (.uint 255 0) before.cells ∧ after.events = before.events

theorem releasePaysSeller {ctx : EvalContext} {inputs outputs : EvalEnv} {before after : LedgerState}
    (h : release.run ctx inputs before = .ok (outputs, after)) :
    ∃ secret buyer seller arbiter deadline time amount,
      inputs.lookup "secret" = some (.bytes 32 secret) ∧
      before.cells.lookup "buyer" = some (.bytes 32 buyer) ∧
      before.cells.lookup "seller" = some (.bytes 32 seller) ∧
      before.cells.lookup "arbiter" = some (.bytes 32 arbiter) ∧
      before.cells.lookup "deadline" = some (.uint (2^64 - 1) deadline) ∧
      ctx.blockTimeSeconds = some time ∧ time < 2^64 ∧ time < deadline ∧
      (ctx.persistentHash32 secret = .ok buyer ∨ ctx.persistentHash32 secret = .ok arbiter) ∧
      Settled before after seller amount ∧ outputs = [] := by
  open_entry h
  refine ⟨secret_value, payer_value, payee_value, judge_value, limit_value, early_time, amount_value,
    (ref_ok secret_given).1, payer_stored, payee_stored, judge_stored, limit_stored, early_bound,
    early_bound_2, checked_2, ?_, ⟨amount_stored, checked_1, ?_, ?_, fun other apart => ?_,
      by rw [after_is]; rfl, by rw [after_is]; rfl⟩, outputs_are⟩
  · simpa [checked_3_hash] using checked_3
  · simp [credit, credits_map, credits_absent]
  · simp [credit, after_is, lookup_update]
  · simp [credit, after_is, credits_map, lookup_update, apart]

theorem refundPaysBuyer {ctx : EvalContext} {inputs outputs : EvalEnv} {before after : LedgerState}
    (h : refund.run ctx inputs before = .ok (outputs, after)) :
    ∃ secret buyer deadline time amount, inputs.lookup "secret" = some (.bytes 32 secret) ∧
      before.cells.lookup "buyer" = some (.bytes 32 buyer) ∧
      before.cells.lookup "deadline" = some (.uint (2^64 - 1) deadline) ∧
      ctx.blockTimeSeconds = some time ∧ time < 2^64 ∧ deadline ≤ time ∧
      ctx.persistentHash32 secret = .ok buyer ∧
      Settled before after buyer amount ∧ outputs = [] := by
  open_entry h
  refine ⟨secret_value, payer_value, limit_value, due_time, amount_value,
    (ref_ok secret_given).1, payer_stored, limit_stored, due_bound, due_bound_2, ?_,
    checked_3_hash, ⟨amount_stored, checked_1, ?_, ?_, fun other apart => ?_,
      by rw [after_is]; rfl, by rw [after_is]; rfl⟩, outputs_are⟩
  · simpa using checked_2
  · simp [credit, credits_map, credits_absent]
  · simp [credit, after_is, lookup_update]
  · simp [credit, after_is, credits_map, lookup_update, apart]

def Settlement (before after : LedgerState) : Prop :=
  ∃ ctx inputs outputs, release.run ctx inputs before = .ok (outputs, after) ∨
    refund.run ctx inputs before = .ok (outputs, after)

private theorem paid {before after : LedgerState} (h : Settlement before after) :
    ∃ account amount, Settled before after account amount := by
  obtain ⟨_, _, _, released | refunded⟩ := h
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, moved, _⟩ := releasePaysSeller released
    exact ⟨_, _, moved⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, moved, _⟩ := refundPaysBuyer refunded
    exact ⟨_, _, moved⟩

theorem staysClosed {before after later : LedgerState} (first : Settlement before after) :
    ¬ Settlement after later := by
  intro second
  obtain ⟨_, _, _, _, _, _, _, closed, _⟩ := paid first
  obtain ⟨_, _, locked, positive, _⟩ := paid second
  rw [closed, lookup_update, ite_eq_left rfl] at locked
  cases locked
  exact Nat.lt_irrefl _ positive

run_cmd do
  for root in [``releasePaysSeller, ``refundPaysBuyer, ``staysClosed] do
    for used in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains used do
        throwError "unapproved axiom {used} in {root}"

end Escrow.Accounting
