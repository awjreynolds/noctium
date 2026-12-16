import proofs.ConfidentialTokenBurnSupply
import proofs.ConfidentialTokenTransferLedger

namespace OpenZeppelinPort.ConfidentialTokenBurn

open Noctium ConfidentialTokenMintSupply MintTrace ConfidentialTokenTransferLedger
open Noctium.Verification.SourceEffects

/-- The account and four circuit coordinates remain available through the
supply read. Composite reads append fields after existing bindings. -/
private def keepsBinding (name : String) : Effect → _root_.Bool
  | .readCell _ dest _ | .memberPath _ dest _ => dest != name
  | .readCompositePath .. | .require .. => _root_.Bool.true
  | _ => _root_.Bool.false

private theorem binding_step (ctx : EvalContext) (effect : Effect)
    (env env' : EvalEnv) (state next : LedgerState) (name : String) (value : Value)
    (ok : keepsBinding name effect = _root_.Bool.true)
    (bound : env.lookup name = some value)
    (run : runEffectWithEnv ctx effect env state = .ok (env', next)) :
    env'.lookup name = some value := by
  cases effect <;> simp only [keepsBinding, _root_.Bool.false_eq_true] at ok
  all_goals
    dsimp [runEffectWithEnv] at run
    repeat' first
      | (cases run; exact bound)
      | mint_peel_success run
      | split at run
  all_goals
    first
    | rw [List.lookup_cons, beq_false_of_ne (bne_iff_ne.mp ok).symm]
      exact bound
    | rw [List.lookup_append, bound]
      rfl

private theorem binding_prefix (ctx : EvalContext) (effects : List Effect)
    (env env' : EvalEnv) (state next : LedgerState) (name : String) (value : Value)
    (ok : effects.all (keepsBinding name) = _root_.Bool.true)
    (bound : env.lookup name = some value)
    (run : runEffectsWithEnv (installed ctx) effects env state = .ok (env', next)) :
    env'.lookup name = some value := by
  induction effects generalizing env state with
  | nil => cases run; exact bound
  | cons head tail ih =>
    rw [List.all_cons, _root_.Bool.and_eq_true] at ok
    rw [runEffectsWithEnv_cons_unpaged (installed ctx) rfl rfl] at run
    obtain ⟨⟨middle, ledger⟩, step, rest⟩ := bind_ok run
    exact ih middle ledger ok.2 (binding_step _ _ _ _ _ _ _ _ ok.1 bound step) rest

private def balanceWrite : Effect :=
  .writeCompositePath "balances"
    [.mk (.bytes 32) (.disclose
      ⟨"examples/openzeppelin/ConfidentialToken.lean", 746, 20⟩ (.ref "accountId"))]
    (.structure "OpenZeppelinPort.ConfidentialToken.SpendableCiphertext")
    [.mk .native (.ref "result.nextC1X"), .mk .native (.ref "result.nextC1Y"),
     .mk .native (.ref "result.nextC2X"), .mk .native (.ref "result.nextC2Y")]

private theorem write_suffix :
    burnEntry.effects.drop 13 = [balanceWrite, burnSupplyWrite] := by
  unfold burnEntry balanceWrite burnSupplyWrite burnSupplyValue
  with_unfolding_all rfl

private theorem supply_preserves_trees (ctx : EvalContext) (env env' : EvalEnv)
    (state next : LedgerState)
    (run : runEffectWithEnv ctx burnSupplyWrite env state = .ok (env', next)) :
    next.trees = state.trees := by
  dsimp [burnSupplyWrite, runEffectWithEnv] at run
  repeat' first | rfl | mint_peel_success run | split at run

private theorem written_lookup (ctx : EvalContext) (env env' : EvalEnv)
    (state next : LedgerState) (account : List Nat) (w x y z : Nat)
    (address : env.lookup "accountId" = some (.bytes 32 account))
    (wInput : env.lookup "result.nextC1X" = some (.native w))
    (xInput : env.lookup "result.nextC1Y" = some (.native x))
    (yInput : env.lookup "result.nextC2X" = some (.native y))
    (zInput : env.lookup "result.nextC2Y" = some (.native z))
    (run : runEffectWithEnv ctx balanceWrite env state = .ok (env', next)) :
    spendableAt next account = some (spendableCiphertext w x y z) := by
  unfold balanceWrite at run
  obtain ⟨selected, path⟩ := write_path_of_success ctx env env' state next
    "balances" _ _ _ run
  have key := sender_path ctx env _ account selected address path
  subst selected
  obtain ⟨_, entries, _, written⟩ := four_field_write ctx env env' state next
    "balances" _ _ (.bytes 32 account)
    "result.nextC1X" "result.nextC1Y" "result.nextC2X" "result.nextC2Y"
    w x y z path wInput xInput yInput zInput run
  unfold spendableAt spendableCiphertext
  rw [written]
  change (updateAssoc (.bytes 32 account) _ entries).lookup (.bytes 32 account) = _
  have same : (Value.bytes 32 account == Value.bytes 32 account) =
      _root_.Bool.true := by
    change (32 == 32 && account == account) = _root_.Bool.true
    simp
  rw [updateAssoc, List.lookup_cons, same]

private theorem split_write {ctx : EvalContext} {env outputs : EvalEnv}
    {state next : LedgerState}
    (run : burnEntry.run ctx env state = .ok (outputs, next)) :
    ∃ values preEnv writtenEnv writtenState,
      burnEntry.circuit.run ctx env = .ok values ∧
      runEffectsWithEnv (installed ctx) (burnEntry.effects.take 13)
        (values ++ env) (initial state) = .ok (preEnv, initial state) ∧
      runEffectWithEnv (installed ctx) balanceWrite preEnv (initial state) =
        .ok (writtenEnv, writtenState) ∧ next.trees = writtenState.trees := by
  obtain ⟨values, finalEnv, circuit, effects⟩ := run_steps ctx env outputs state next run
  obtain ⟨_, _, _, noGuards, aligned, _⟩ := burn_operations
  rw [runEffectsWithGuardsAndEnv, aligned, noGuards] at effects
  have completed : runEffectsWithEnv (installed ctx) burnEntry.effects
      (values ++ env) (initial state) = .ok (finalEnv, next) := by
    repeat' first | exact effects | mint_peel_success effects
  rw [← List.take_append_drop 13 burnEntry.effects, write_suffix] at completed
  unfold runEffectsWithEnv at completed
  rw [List.foldlM_append] at completed
  obtain ⟨⟨preEnv, preState⟩, before, after⟩ := bind_ok completed
  change runEffectsWithEnv (installed ctx) [balanceWrite, burnSupplyWrite]
    preEnv preState = .ok (finalEnv, next) at after
  rw [runEffectsWithEnv_cons_unpaged (installed ctx) rfl rfl] at after
  obtain ⟨⟨writtenEnv, writtenState⟩, balanceRun, last⟩ := bind_ok after
  change runEffectsWithEnv (installed ctx) [burnSupplyWrite]
    writtenEnv writtenState = .ok (finalEnv, next) at last
  rw [runEffectsWithEnv_cons_unpaged (installed ctx) rfl rfl] at last
  obtain ⟨⟨doneEnv, doneState⟩, supply, doneRun⟩ := bind_ok last
  change Except.ok (doneEnv, doneState) = Except.ok (ε := String) (finalEnv, next) at doneRun
  cases doneRun
  have trees := supply_preserves_trees _ _ _ _ _ supply
  have unchanged := reads_preserve "accountId" (installed ctx) rfl rfl
    (burnEntry.effects.take 13) (values ++ env) preEnv (initial state) preState
    (by unfold burnEntry; with_unfolding_all rfl) before
  rw [unchanged.1] at before balanceRun
  exact ⟨values, preEnv, writtenEnv, writtenState, circuit, before, balanceRun, trees⟩

/-- The complete successful burn stores exactly the four coordinates from
its debit circuit under the caller's account, even after the supply write. -/
theorem burn_written_ciphertext (ctx : EvalContext) (env outputs values : EvalEnv)
    (state next : LedgerState) (account : List Nat) (w x y z : Nat)
    (address : env.lookup "accountId" = some (.bytes 32 account))
    (circuit : burnEntry.circuit.run ctx env = .ok values)
    (wInput : values.lookup "result.nextC1X" = some (.native w))
    (xInput : values.lookup "result.nextC1Y" = some (.native x))
    (yInput : values.lookup "result.nextC2X" = some (.native y))
    (zInput : values.lookup "result.nextC2Y" = some (.native z))
    (run : burnEntry.run ctx env state = .ok (outputs, next)) :
    spendableAt next account = some (spendableCiphertext w x y z) := by
  obtain ⟨results, preEnv, _, _, same, before, balanceRun, trees⟩ := split_write run
  rw [circuit] at same
  cases same
  have keep := binding_prefix ctx (burnEntry.effects.take 13)
    (values ++ env) preEnv (initial state) (initial state)
  have accountKept := ConfidentialTokenOutputFrame.input_unshadowed ctx burnEntry.circuit
    env values "accountId" circuit (by simp [address])
  unfold spendableAt
  rw [trees]
  refine written_lookup _ _ _ _ _ account w x y z ?_ ?_ ?_ ?_ ?_ balanceRun
  · exact keep _ _ (by unfold burnEntry; with_unfolding_all rfl) (accountKept.trans address) before
  · exact keep _ _ (by unfold burnEntry; with_unfolding_all rfl) (by rw [List.lookup_append, wInput]; rfl) before
  · exact keep _ _ (by unfold burnEntry; with_unfolding_all rfl) (by rw [List.lookup_append, xInput]; rfl) before
  · exact keep _ _ (by unfold burnEntry; with_unfolding_all rfl) (by rw [List.lookup_append, yInput]; rfl) before
  · exact keep _ _ (by unfold burnEntry; with_unfolding_all rfl) (by rw [List.lookup_append, zInput]; rfl) before

/-- When a direct burn succeeds, the spendable map changes at exactly
one key. The returned map preserves the order of all other entries. -/
theorem burn_tree_update {ctx : EvalContext} {env outputs : EvalEnv}
    {state next : LedgerState} {account : List Nat} {src : List (Value × LedgerValue)}
    {value : LedgerValue}
    (address : env.lookup "accountId" = some (.bytes 32 account))
    (prior : state.trees.lookup "balances" = some (.map src))
    (written : spendableAt next account = some value)
    (run : burnEntry.run ctx env state = .ok (outputs, next)) :
    next.trees = updateAssoc "balances" (.map (updateAssoc (.bytes 32 account) value src)) state.trees := by
  obtain ⟨values, preEnv, _, _, circuit, before, balanceRun, trees⟩ := split_write run
  have kept := ConfidentialTokenOutputFrame.input_unshadowed ctx burnEntry.circuit
    env values "accountId" circuit (by simp [address])
  have key := binding_prefix ctx (burnEntry.effects.take 13) _ _ _ _ "accountId" _
    (by unfold burnEntry; with_unfolding_all rfl) (kept.trans address) before
  dsimp only [balanceWrite, runEffectWithEnv] at balanceRun
  mint_peel_success balanceRun
  rename_i path evaluated
  have pathEq := sender_path (installed ctx) preEnv _ account path key evaluated
  subst path
  mint_peel_success balanceRun
  rename_i fields obtained
  simp only [initial, prior] at balanceRun
  cases balanceRun
  unfold spendableAt at written
  rw [trees] at written ⊢
  change (updateAssoc (.bytes 32 account)
    (.composite (.structure "OpenZeppelinPort.ConfidentialToken.SpendableCiphertext") fields)
    src).lookup (.bytes 32 account) = some value at written
  rw [updateAssoc, List.lookup_cons, show (Value.bytes 32 account == Value.bytes 32 account) =
    _root_.Bool.true by change (32 == 32 && account == account) = _root_.Bool.true; simp] at written
  cases written
  rfl

end OpenZeppelinPort.ConfidentialTokenBurn
