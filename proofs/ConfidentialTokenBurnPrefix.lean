import proofs.ConfidentialTokenMintFrame
import Noctium.Verification.SourceEffects

namespace OpenZeppelinPort.ConfidentialTokenBurn

open Noctium ConfidentialTokenMintSupply

def burnEntry : Entrypoint := OpenZeppelinPort.ConfidentialToken.entrypoints[5]'(by decide)

/-- These reads and assertions leave the ledger and the selected name unchanged.
Check composite destinations too, so the result also covers absent bindings. -/
def readOnly (binding : String) : Effect → _root_.Bool
  | .readCell _ dest _ | .memberPath _ dest _ => dest != binding
  | .readCompositePath _ _ _ _ dests => dests.all (fun dest => dest.1 != binding)
  | .require .. => _root_.Bool.true
  | _ => _root_.Bool.false

private theorem checked_bindings_fresh (binding : String) (ctx : EvalContext) (dests : List (String × Ty))
    (values : List Value) (typeError canonicalError : String) (added : EvalEnv)
    (fresh : dests.all (fun dest => dest.1 != binding) = _root_.Bool.true)
    (checked : (mint_semantics_helper% checkedRecordBindings) ctx dests values
      typeError canonicalError = .ok added) :
    added.lookup binding = none := by
  have names : ∀ item ∈ dests.zip values, item.1.1 ≠ binding := by
    intro item membership
    exact bne_iff_ne.mp (List.all_eq_true.mp fresh _ (List.of_mem_zip membership).1)
  change (if (values.length == dests.length) = _root_.Bool.true then
    (dests.zip values).mapM _ else Except.error typeError) = .ok added at checked
  split at checked
  · generalize dests.zip values = pairs at names checked
    induction pairs generalizing added with
    | nil => cases checked; rfl
    | cons head tail ih =>
      obtain ⟨⟨name, ty⟩, raw⟩ := head
      have ne : binding ≠ name := (names _ List.mem_cons_self).symm
      rw [List.mapM_cons] at checked
      dsimp only at checked
      split at checked
      · split at checked
        · simp only [pure_bind] at checked
          mint_peel_success checked
          cases checked
          rw [List.lookup_cons, beq_false_of_ne ne]
          exact ih _ (fun item mem => names item (List.mem_cons_of_mem _ mem)) (by assumption)
        · cases checked
      · cases checked
  · contradiction

private theorem step_preserves (binding : String) (ctx : EvalContext) (effect : Effect)
    (env env' : EvalEnv) (state next : LedgerState) (ok : readOnly binding effect = _root_.Bool.true)
    (run : runEffectWithEnv ctx effect env state = .ok (env', next)) :
    next = state ∧ env'.lookup binding = env.lookup binding := by
  cases effect <;> simp only [readOnly, _root_.Bool.false_eq_true] at ok
  all_goals
    dsimp [runEffectWithEnv] at run
    repeat' first
      | (cases run; exact ⟨rfl, rfl⟩)
      | mint_peel_success run
      | split at run
  all_goals
    refine ⟨rfl, ?_⟩
    first
    | rw [List.lookup_cons, beq_false_of_ne (bne_iff_ne.mp ok).symm]
    | rw [List.lookup_append]
      cases env.lookup binding with
      | some _ => rfl
      | none => exact checked_bindings_fresh binding _ _ _ _ _ _ ok (by assumption)

theorem reads_preserve (binding : String) (ctx : EvalContext) (legacy : ctx.pagedBindings = [])
    (v2 : ctx.pagedBindingsV2 = []) (effects : List Effect)
    (env env' : EvalEnv) (state next : LedgerState) (ok : effects.all (readOnly binding) = _root_.Bool.true)
    (run : runEffectsWithEnv ctx effects env state = .ok (env', next)) :
    next = state ∧ env'.lookup binding = env.lookup binding := by
  induction effects generalizing env state with
  | nil => cases run; exact ⟨rfl, rfl⟩
  | cons head tail ih =>
    rw [List.all_cons, _root_.Bool.and_eq_true] at ok
    rw [Verification.SourceEffects.runEffectsWithEnv_cons_unpaged ctx legacy v2] at run
    cases step : runEffectWithEnv ctx head env state with
    | error msg => simp [step, Bind.bind, Except.bind] at run
    | ok frame =>
      obtain ⟨middle, ledger⟩ := frame
      simp only [step, Bind.bind, Except.bind] at run
      obtain ⟨rfl, kept⟩ := step_preserves binding ctx head env middle state ledger ok.1 step
      obtain ⟨after, preserved⟩ := ih middle _ ok.2 run
      exact ⟨after, preserved.trans kept⟩

theorem burn_prefix_preserves (ctx : EvalContext) (env env' : EvalEnv) (state next : LedgerState)
    (legacy : ctx.pagedBindings = []) (v2 : ctx.pagedBindingsV2 = [])
    (run : runEffectsWithEnv ctx (burnEntry.effects.take 12) env state = .ok (env', next)) :
    next.cells = state.cells ∧ env'.lookup "value" = env.lookup "value" := by
  have ok : (burnEntry.effects.take 12).all (readOnly "value") = _root_.Bool.true := by
    unfold burnEntry
    with_unfolding_all rfl
  obtain ⟨rfl, kept⟩ := reads_preserve "value" ctx legacy v2 _ env env' state next ok run
  exact ⟨rfl, kept⟩

end OpenZeppelinPort.ConfidentialTokenBurn
