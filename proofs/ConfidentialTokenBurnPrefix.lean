import proofs.ConfidentialTokenMintFrame
import Noctium.Verification.SourceEffects

namespace OpenZeppelinPort.ConfidentialTokenBurn

open Noctium ConfidentialTokenMintSupply

def burnEntry : Entrypoint := OpenZeppelinPort.ConfidentialToken.entrypoints[5]'(by decide)

/-- The first twelve effects check initialization, registration, the sender key
and the old balance. None binds the amount or writes state. -/
private def readOnly : Effect → _root_.Bool
  | .readCell _ dest _ | .memberPath _ dest _ => dest != "value"
  | .readCompositePath _ _ _ _ dests => dests.all (fun dest => dest.1 != "value")
  | .require .. => _root_.Bool.true
  | _ => _root_.Bool.false

private theorem checked_bindings_fresh (ctx : EvalContext) (dests : List (String × Ty))
    (values : List Value) (typeError canonicalError : String) (added : EvalEnv)
    (fresh : dests.all (fun dest => dest.1 != "value") = _root_.Bool.true)
    (checked : (mint_semantics_helper% checkedRecordBindings) ctx dests values
      typeError canonicalError = .ok added) :
    added.lookup "value" = none := by
  have names : ∀ item ∈ dests.zip values, item.1.1 ≠ "value" := by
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
      have ne : "value" ≠ name := (names _ List.mem_cons_self).symm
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

private theorem step_preserves (ctx : EvalContext) (effect : Effect)
    (env env' : EvalEnv) (state next : LedgerState) (ok : readOnly effect = _root_.Bool.true)
    (run : runEffectWithEnv ctx effect env state = .ok (env', next)) :
    next = state ∧ env'.lookup "value" = env.lookup "value" := by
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
      cases env.lookup "value" with
      | some _ => rfl
      | none => exact checked_bindings_fresh _ _ _ _ _ _ ok (by assumption)

private theorem reads_preserve (ctx : EvalContext) (legacy : ctx.pagedBindings = [])
    (v2 : ctx.pagedBindingsV2 = []) (effects : List Effect)
    (env env' : EvalEnv) (state next : LedgerState) (ok : effects.all readOnly = _root_.Bool.true)
    (run : runEffectsWithEnv ctx effects env state = .ok (env', next)) :
    next = state ∧ env'.lookup "value" = env.lookup "value" := by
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
      obtain ⟨rfl, kept⟩ := step_preserves ctx head env middle state ledger ok.1 step
      obtain ⟨after, amount⟩ := ih middle _ ok.2 run
      exact ⟨after, amount.trans kept⟩

theorem burn_prefix_preserves (ctx : EvalContext) (env env' : EvalEnv) (state next : LedgerState)
    (legacy : ctx.pagedBindings = []) (v2 : ctx.pagedBindingsV2 = [])
    (run : runEffectsWithEnv ctx (burnEntry.effects.take 12) env state = .ok (env', next)) :
    next.cells = state.cells ∧ env'.lookup "value" = env.lookup "value" := by
  have ok : (burnEntry.effects.take 12).all readOnly = _root_.Bool.true := by
    unfold burnEntry
    with_unfolding_all rfl
  obtain ⟨rfl, kept⟩ := reads_preserve ctx legacy v2 _ env env' state next ok run
  exact ⟨rfl, kept⟩

end OpenZeppelinPort.ConfidentialTokenBurn
