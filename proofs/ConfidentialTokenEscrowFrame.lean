import proofs.ConfidentialTokenBurnFromFrame
import proofs.ConfidentialTokenBurnPrefix

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply MintTrace ConfidentialTokenBurnFrom

/-- Persistent data used by escrow accounting. Credit memo lists and
transaction-local queues deliberately lie outside this projection. -/
def escrowFrame (state : LedgerState) :=
  (state.cells, state.trees.lookup "encryptionKeys", state.trees.lookup "balances",
    state.trees.lookup "escrow", state.trees.lookup "escrowSpendEpochs")

private def admitted : Effect → _root_.Bool
  | .readCell .. | .require .. | .memberPath .. | .readCompositePath .. => _root_.Bool.true
  | .readPath .. | .counterRead .. => _root_.Bool.true
  | .listReset name _ => name == "memos"
  | _ => _root_.Bool.false

private theorem reset_preserves (state : LedgerState) (payload : LedgerValue) :
    escrowFrame {state with trees := updateAssoc "memos" payload state.trees} =
      escrowFrame state := by
  unfold escrowFrame
  have kept := @other_tree state.trees payload "memos"
  exact Prod.ext rfl (Prod.ext (@kept "encryptionKeys" (by decide))
    (Prod.ext (@kept "balances" (by decide))
      (Prod.ext (@kept "escrow" (by decide)) (@kept "escrowSpendEpochs" (by decide)))))

set_option maxHeartbeats 1600000 in
private theorem single_frame (ctx : EvalContext) (env out : EvalEnv)
    (state next : LedgerState) (effect : Effect) (ok : admitted effect = _root_.Bool.true)
    (run : runEffectWithEnv ctx effect env state = .ok (out, next)) :
    escrowFrame next = escrowFrame state := by
  cases effect <;> simp only [admitted, _root_.Bool.false_eq_true, beq_iff_eq] at ok
  all_goals
    try subst_vars
    dsimp [runEffectWithEnv] at run
    repeat' first
      | (cases run; rfl)
      | (cases run; exact reset_preserves _ _)
      | mint_peel_success run
      | split at run

private theorem plain_frame (ctx : EvalContext) (legacy : ctx.pagedBindings = [])
    (v2 : ctx.pagedBindingsV2 = []) (effects : List Effect)
    (env out : EvalEnv) (state next : LedgerState) (ok : effects.all admitted = _root_.Bool.true)
    (run : runEffectsWithEnv ctx effects env state = .ok (out, next)) :
    escrowFrame next = escrowFrame state := by
  induction effects generalizing env state with
  | nil => cases run; rfl
  | cons head tail ih =>
    rw [List.all_cons, _root_.Bool.and_eq_true] at ok
    rw [Verification.SourceEffects.runEffectsWithEnv_cons_unpaged ctx legacy v2] at run
    obtain ⟨⟨mid, ledger⟩, step, rest⟩ := bind_ok run
    exact (ih mid ledger ok.2 rest).trans (single_frame ctx env mid state ledger head ok.1 step)

private def viewRead : Effect → _root_.Bool
  | .readCell .. | .require .. | .memberPath .. | .readCompositePath .. => _root_.Bool.true
  | _ => _root_.Bool.false

set_option maxHeartbeats 1800000 in
private theorem active_read (ctx : EvalContext) (env : EvalEnv) (after : EvalEnv × LedgerState)
    (state : LedgerState) (effect : Effect) (ok : viewRead effect = _root_.Bool.true)
    (run : (mint_semantics_helper% runGuardedActiveEffect) ctx env state effect =
      .ok after) : after.2 = state := by
  mint_unfold_semantics runGuardedActiveEffect
  cases effect <;> simp only [viewRead, _root_.Bool.false_eq_true] at ok
  all_goals
    dsimp only at run
    repeat' first | (cases run; rfl) | mint_peel_success run | split at run

set_option maxHeartbeats 1800000 in
private theorem guarded_read (ctx : EvalContext) (env out : EvalEnv)
    (state next : LedgerState) (effect : Effect) (guard : Option (Expr .bool))
    (ok : viewRead effect = _root_.Bool.true)
    (run : (mint_semantics_helper% runGuardedEffectStep) ctx env state effect guard =
      .ok (out, next)) : next = state := by
  cases guard with
  | none =>
    rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at run
    exact active_read ctx env (out, next) state effect ok run
  | some condition =>
    cases effect <;> simp only [viewRead, _root_.Bool.false_eq_true] at ok
    all_goals
      mint_unfold_semantics runGuardedEffectStep
      dsimp only at run
      repeat' first
        | (cases run; rfl)
        | contradiction
        | mint_peel_success run
        | split at run
    all_goals
      rename_i val evaluated
      exact active_read ctx env val state _ (by exact rfl) evaluated

private theorem view_loop (ep : Entrypoint) (ctx : EvalContext)
    (items : List (Effect × Nat)) (start finish : EvalEnv × LedgerState)
    (ok : items.all (fun i => viewRead i.1) = _root_.Bool.true)
    (run : forIn items start (callerStep ep ctx) = .ok finish) : finish.2 = start.2 := by
  induction items generalizing start with
  | nil => cases run; rfl
  | cons head tail ih =>
    rw [List.all_cons, _root_.Bool.and_eq_true] at ok
    rw [List.forIn_cons] at run
    obtain ⟨_, stepping, remaining⟩ := bind_ok run
    unfold callerStep at stepping
    obtain ⟨⟨env, next⟩, action, yielded⟩ := bind_ok stepping
    cases yielded
    exact (ih (env, next) ok.2 remaining).trans
      (guarded_read ctx _ _ _ _ _ _ ok.1 action)

inductive Intervening where
  | clearMemos | totalSupply | isRegistered | balanceOf | pendingOf | computeAccountId | allowance

def Intervening.entry : Intervening → Entrypoint
  | .clearMemos => ConfidentialToken.entrypoints[6]'(by decide)
  | .totalSupply => ConfidentialToken.entrypoints[7]'(by decide)
  | .isRegistered => ConfidentialToken.entrypoints[8]'(by decide)
  | .balanceOf => ConfidentialToken.entrypoints[9]'(by decide)
  | .pendingOf => ConfidentialToken.entrypoints[10]'(by decide)
  | .computeAccountId => ConfidentialToken.entrypoints[11]'(by decide)
  | .allowance => ConfidentialToken.entrypoints[13]'(by decide)

def Intervening.name : Intervening → String
  | .clearMemos => "clearMemos"
  | .totalSupply => "totalSupply"
  | .isRegistered => "isRegistered"
  | .balanceOf => "balanceOf"
  | .pendingOf => "pendingOf"
  | .computeAccountId => "computeAccountId"
  | .allowance => "allowance"

private theorem shape (op : Intervening) :
    op.entry.name = op.name ∧ op.entry.pagedBindings = [] ∧ op.entry.pagedBindingsV2 = [] ∧
    (op.entry.effectGuards.isEmpty ||
      op.entry.effectGuards.length == op.entry.effects.length) = _root_.Bool.true ∧
    ((op.entry.effectGuards.all Option.isNone = _root_.Bool.true ∧
      op.entry.effects.all admitted = _root_.Bool.true) ∨
     (op.entry.effectGuards.all Option.isNone = _root_.Bool.false ∧
      op.entry.effects.zipIdx.all (fun i => viewRead i.1) = _root_.Bool.true)) := by
  cases op <;> refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  all_goals with_unfolding_all first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩

/-- The credit-list reset and six views preserve the entire escrow tree,
spend epochs, balances, registered keys and public cells for all accounts. -/
theorem Intervening.preserves (op : Intervening) {ctx : EvalContext}
    {env out : EvalEnv} {state next : LedgerState}
    (run : op.entry.run ctx env state = .ok (out, next)) :
    escrowFrame next = escrowFrame state := by
  obtain ⟨_, legacy, v2, aligned, mode⟩ := shape op
  unfold Entrypoint.run at run
  cases disclosure : Disclosure.entrypoint op.entry with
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
    let installed := {ctx with pagedBindings := [], pagedBindingsV2 := []}
    rcases mode with ⟨plain, ok⟩ | ⟨guarded, ok⟩
    · rw [runEffectsWithGuardsAndEnv, aligned, plain] at effects
      simp only [ite_true] at effects
      apply plain_frame installed rfl rfl op.entry.effects (values ++ env) finalEnv
        (ConfidentialTokenBurn.initial state) finalState ok
      repeat' first | exact effects | mint_peel_success effects
    · have loop := entry_loop op.entry installed (values ++ env) finalEnv
        (ConfidentialTokenBurn.initial state) finalState aligned guarded effects
      have same := congrArg escrowFrame (view_loop op.entry installed _ _ _ ok loop)
      exact same

end OpenZeppelinPort.ConfidentialTokenApprove
