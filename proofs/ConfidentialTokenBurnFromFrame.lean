import proofs.ConfidentialTokenBurnFromCaller

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace

/-- The tree names written by the guarded burn effects are known before
evaluation, even when the counter initialization depends on membership. -/
def keepsTree (query : String) : Effect → _root_.Bool
  | .readCell .. | .memberPath .. | .readCompositePath .. | .require .. |
      .counterRead .. | .writeCell .. => _root_.Bool.true
  | .emptyMapPath name _ | .counterReset name _ | .counterAdjust name .. |
      .writeCompositePath name .. => name != query
  | _ => _root_.Bool.false

private theorem other_tree (entries : List (String × LedgerValue)) (payload : LedgerValue)
    {name query : String} (other : (name != query) = _root_.Bool.true) :
    (updateAssoc name payload entries).lookup query = entries.lookup query := by
  have different := (bne_iff_ne.mp other).symm
  rw [updateAssoc, List.lookup_cons, beq_false_of_ne different]
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨key, value⟩ := pair
    by_cases equal : key = name
    · subst key
      simpa [List.lookup_cons, beq_false_of_ne different] using ih
    · simp only [List.filter_cons, beq_false_of_ne equal, _root_.Bool.not_false, ite_true,
        List.lookup_cons, ih]

private theorem reset_tree (state next : LedgerState) (name query : String) (keys : List Value)
    (other : (name != query) = _root_.Bool.true)
    (run : (mint_semantics_helper% resetMapAt) state name keys = .ok next) :
    next.trees.lookup query = state.trees.lookup query := by
  mint_unfold_semantics resetMapAt
  repeat' first
    | contradiction
    | (cases run; rfl)
    | (cases run; exact other_tree _ _ other)
    | split at run

private abbrev TreeFrame := EvalEnv × LedgerState

set_option maxHeartbeats 1800000 in
private theorem active_tree (ctx : EvalContext) (query : String) (frame after : TreeFrame)
    (effect : Effect) (ok : keepsTree query effect = _root_.Bool.true)
    (active : (mint_semantics_helper% runGuardedActiveEffect) ctx frame.1 frame.2 effect =
      .ok after) : after.2.trees.lookup query = frame.2.trees.lookup query := by
  mint_unfold_semantics runGuardedActiveEffect
  cases effect <;> simp only [keepsTree, _root_.Bool.false_eq_true] at ok
  all_goals
    dsimp only at active
    repeat' first
      | (cases active; rfl)
      | (cases active; exact other_tree _ _ ok)
      | (cases active; exact reset_tree _ _ _ _ _ ok (by assumption))
      | mint_peel_success active
      | split at active

private theorem step_tree (ctx : EvalContext) (query : String) (frame after : TreeFrame)
    (effect : Effect) (guard : Option (Expr .bool)) (ok : keepsTree query effect = _root_.Bool.true)
    (supported : supportedGuard effect guard = _root_.Bool.true)
    (run : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2 effect guard =
      .ok after) : after.2.trees.lookup query = frame.2.trees.lookup query := by
  cases guard with
  | none =>
    rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at run
    exact active_tree ctx query frame after effect ok run
  | some condition =>
    cases effect <;> simp [supportedGuard] at supported
    all_goals
      mint_unfold_semantics runGuardedEffectStep
      dsimp only at run
      repeat' first
        | (cases run; rfl)
        | (apply active_tree ctx query frame _ _ ok; assumption)
        | contradiction
        | mint_peel_success run
        | split at run

theorem loop_keeps_tree (ep : Entrypoint) (ctx : EvalContext) (query : String)
    (items : List (Effect × Nat)) (start finish : EvalEnv × LedgerState)
    (ok : items.all (fun i => keepsTree query i.1 && supportedGuard i.1 (callerGuard ep i.2)) =
      _root_.Bool.true)
    (run : forIn items start (callerStep ep ctx) = .ok finish) :
    finish.2.trees.lookup query = start.2.trees.lookup query := by
  induction items generalizing start with
  | nil => cases run; rfl
  | cons head tail ih =>
    rw [List.all_cons, _root_.Bool.and_eq_true, _root_.Bool.and_eq_true] at ok
    rw [List.forIn_cons] at run
    obtain ⟨progress, stepping, remaining⟩ := bind_ok run
    unfold callerStep at stepping
    obtain ⟨⟨env, next⟩, action, yielded⟩ := bind_ok stepping
    cases yielded
    exact (ih (env, next) ok.2 remaining).trans
      (step_tree ctx query start (env, next) _ _ ok.1.1 ok.1.2 action)

/-- A delegated burn changes escrow, spend epochs and supply. Both key
registrations and spendable records survive for the next approval. -/
theorem burnFrom_frame (ctx : EvalContext) (env outputs : EvalEnv) (state next : LedgerState)
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    next.trees.lookup "encryptionKeys" = state.trees.lookup "encryptionKeys" ∧
    next.trees.lookup "balances" = state.trees.lookup "balances" := by
  obtain ⟨_, legacy, v2, aligned, guarded, _⟩ := burnFrom_operations
  unfold Entrypoint.run at run
  cases disclosure : Disclosure.entrypoint burnFromEntry with
  | error diagnostic => rw [disclosure] at run; contradiction
  | ok accepted =>
    cases accepted
    rw [disclosure] at run
    simp only [Bind.bind, Except.bind] at run
    obtain ⟨values, _, remaining⟩ := bind_ok run
    obtain ⟨⟨finalEnv, finalState⟩, effects, returned⟩ := bind_ok remaining
    obtain ⟨_, _, doneRun⟩ := bind_ok returned
    cases doneRun
    rw [legacy, v2] at effects
    have loop := entry_loop burnFromEntry {ctx with pagedBindings := [], pagedBindingsV2 := []}
      (values ++ env) finalEnv
      (ConfidentialTokenBurn.initial state) finalState aligned guarded effects
    exact ⟨loop_keeps_tree _ _ "encryptionKeys" _ _ _ (by with_unfolding_all rfl) loop,
      loop_keeps_tree _ _ "balances" _ _ _ (by with_unfolding_all rfl) loop⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom
