import Contract
import Noctium.Verification.EntryTactic

namespace Pausable.Accounting
open Noctium Noctium.Verification.Entry Noctium.Verification.Outcomes

@[entry_rule] theorem emptyEvent {ctx : EvalContext} {env next : EvalEnv}
    {state after : LedgerState} {kind : EventKind}
    (h : runEffectWithEnv ctx (.emitEvent kind (.bytesLiteral kind.payloadSize []))
      env state = .ok (next, after)) :
    env = next ∧ {state with events := state.events ++ [(kind, [])]} = after := by
  simp only [runEffectWithEnv] at h
  obtain ⟨payload, evaluated, h⟩ := bind_ok.mp h
  rw [Expr.eval] at evaluated
  split at evaluated <;> first | contradiction | skip
  cases evaluated
  cases h
  exact ⟨rfl, rfl⟩

def balanceOf := Pausable.entrypoints[0]'(by decide)
def pause := Pausable.entrypoints[1]'(by decide)

theorem balanceOfReturnsStored {ctx : EvalContext} {inputs outputs : EvalEnv}
    {before after : LedgerState} (h : balanceOf.run ctx inputs before = .ok (outputs, after)) :
    ∃ account balances held, inputs.lookup "account" = some (.uint 255 account) ∧
      before.maps.lookup "balances" = some balances ∧
      (balances.lookup (.uint 255 account)).isSome = _root_.Bool.true ∧
      balances.lookup (.uint 255 account) = some (.uint 4294967295 held) ∧
      outputs = [("balance", .uint 4294967295 held)] ∧ after = before.resetCallEffects := by
  open_entry h
  exact ⟨account_value, balances_entries, held_value, (ref_ok account_given).1, balances_map,
    checked_1, held_stored, outputs_are, after_is⟩

theorem pauseEmitsOnce {ctx : EvalContext} {inputs outputs : EvalEnv} {before after : LedgerState}
    (h : pause.run ctx inputs before = .ok (outputs, after)) :
    ∃ secret guardian, inputs.lookup "secret" = some (.bytes 32 secret) ∧
      before.cells.lookup "guardian" = some (.bytes 32 guardian) ∧
      ctx.persistentHash32 secret = .ok guardian ∧
      before.cells.lookup "paused" = some (.bool _root_.Bool.false) ∧
      after = {setCell before.resetCallEffects "paused" (.bool _root_.Bool.true) with
        events := before.events ++ [(.paused, [])]} ∧
      outputs = [] := by
  open_entry h
  exact ⟨secret_value, expected_value, (ref_ok secret_given).1, expected_stored, checked_1_hash,
    checked_2 ▸ stopped_stored, after_is, outputs_are⟩

run_cmd do
  for root in [``balanceOfReturnsStored, ``pauseEmitsOnce] do
    for used in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains used do
        throwError "unapproved axiom {used} in {root}"

end Pausable.Accounting
