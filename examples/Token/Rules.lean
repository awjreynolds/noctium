import Proof
import Noctium.Verification.FirstState

namespace Token.Accounting
open Noctium Noctium.Verification.Entry

theorem debitRule {ctx : EvalContext} {before : LedgerState} {rows : List (Value × Value)}
    (account amount : Nat) (field : ctx.modulus = Field.modulus)
    (stored : before.maps.lookup "balances" = some rows)
    (typed : TypedRows ctx .native (.uint 4294967295) rows) :
    let call := debit.run ctx [("account", .native account), ("amount", amountOf amount)] before
    ((∃ result, call = .ok result) ↔
      ∃ held, balance before account = some (amountOf held) ∧ amount ≤ held) ∧
    ∀ outputs after, call = .ok (outputs, after) →
      outputs = [] ∧ ∃ held, balance before account = some (amountOf held) ∧
        after = setMap before.resetCallEffects "balances"
          (updateAssoc (.native account) (amountOf (held - amount)) rows) := by
  refine ⟨debitAllowed field ⟨rows, stored, typed⟩, ?_⟩
  intro outputs after ran
  open_entry ran
  cases (ref_ok account_given).1
  cases (ref_ok amount_given).1
  exact ⟨outputs_are, available_value, by simp [balance, amountOf, stored, available_stored],
    after_is⟩

private theorem singleInsert {ctor : Constructor} {ctx : EvalContext} {env : EvalEnv}
    {fields : List StateDecl} {state after : LedgerState}
    {key : Expr .native} {value : Expr (.uint 4294967295)}
    (maps : ctor.mapInserts = [⟨"balances", ⟨.native, key⟩, .uint 4294967295, value⟩])
    (actions : ctor.actions = []) (counters : ctor.counterIncrements = [])
    (sets : ctor.setInserts = []) :
    ctor.runActions ctx env fields state = .ok after ↔
      ∃ next, runEffectWithEnv ctx (.writeMap "balances" .native (.uint 4294967295) key value)
        env state = .ok (next, after) := by
  unfold Constructor.runActions
  simp only [maps, actions, counters, sets]
  have single : runEffectWithEnv ctx (.writeMap "balances" .native (.uint 4294967295) key value)
      env state = runEffectsWithGuardsAndEnv ctx
        [.writeMap "balances" .native (.uint 4294967295) key value] [none] env state :=
    (runEffectsWithEnv_singleton _ _ _ _).symm
  rw [single]
  generalize step : runEffectsWithGuardsAndEnv ctx
      [.writeMap "balances" .native (.uint 4294967295) key value] [none] env state = result
  rcases result with reason | ⟨next, written⟩ <;>
    simp [step, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem firstState : Noctium.Verification.FirstState Token fun ((owner, supply) : Nat × Nat) => {
    allowed := owner < Field.modulus ∧ supply ≤ 4294967295
    ledger := {maps := [("balances", [(.native owner, amountOf supply)])]} } := by
  refine .of_success ⟨((0 : Nat), (0 : Nat)), by decide +kernel⟩ ?_ ?_
  · rintro ctx field ⟨(owner : Nat), (supply : Nat)⟩ ⟨valid, small⟩
    have key : Fits ctx .native owner := fits_native.mpr (field ▸ valid)
    have value : Fits ctx (.uint 4294967295) supply :=
      fits_uint.mpr ⟨by decide, small, field ▸ Nat.lt_of_le_of_lt small (by decide +kernel)⟩
    apply (Constructor.run_iff _ _ _ _ _).mpr
    refine ⟨rfl, _, _, rfl, rfl, ?_⟩
    apply (singleInsert rfl rfl rfl rfl).mpr
    exact ⟨_, accept_writeMap (entries := []) (known_disclose (known_here key))
      (known_disclose (known_there rfl (known_here value))) rfl (by simp [TypedRows])⟩
  · rintro ctx field ⟨(owner : Nat), (supply : Nat)⟩ ledger ran
    obtain ⟨_, start, initialized, _, _, inserted⟩ := (Constructor.run_iff _ _ _ _ _).mp ran
    obtain ⟨_, step⟩ := (singleInsert rfl rfl rfl rfl).mp inserted
    obtain ⟨_, _, _, _, key, value, _⟩ := effect_writeMap step
    obtain ⟨found, valid⟩ := ref_ok (value_disclose key)
    obtain ⟨stored, small⟩ := ref_ok (value_disclose value)
    cases Option.some.inj found
    cases Option.some.inj stored
    exact ⟨field ▸ fits_native.mp valid, (fits_uint.mp small).2.1⟩

end Token.Accounting
