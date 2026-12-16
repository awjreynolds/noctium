import proofs.ConfidentialTokenBurnFromFrame
import proofs.ConfidentialTokenBurnFromLedger

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceFrame

open Noctium ConfidentialTokenMintSupply MintTrace

structure Holds (state next : LedgerState) : Prop where
  initialized : next.cells.lookup "initialized" = state.cells.lookup "initialized"
  name : next.cells.lookup "name" = state.cells.lookup "name"
  symbol : next.cells.lookup "symbol" = state.cells.lookup "symbol"
  decimals : next.cells.lookup "decimals" = state.cells.lookup "decimals"
  encryptionKeys : next.trees.lookup "encryptionKeys" = state.trees.lookup "encryptionKeys"
  balances : next.trees.lookup "balances" = state.trees.lookup "balances"
  pending : next.trees.lookup "pending" = state.trees.lookup "pending"
  memos : next.trees.lookup "memos" = state.trees.lookup "memos"
  creditEpochs : next.trees.lookup "creditEpochs" = state.trees.lookup "creditEpochs"

private def keepsCell (query : String) : Effect → _root_.Bool
  | .readCell .. | .memberPath .. | .readCompositePath .. | .require .. |
      .counterRead .. | .emptyMapPath .. | .counterReset .. | .counterAdjust .. |
      .writeCompositePath .. => _root_.Bool.true
  | .writeCell name .. => name != query
  | _ => _root_.Bool.false

private theorem other_cell (entries : List (String × Value)) (payload : Value)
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

private theorem reset_cells (state next : LedgerState) (name : String) (keys : List Value)
    (run : (mint_semantics_helper% resetMapAt) state name keys = .ok next) :
    next.cells = state.cells := by
  mint_unfold_semantics resetMapAt
  repeat' first | contradiction | (cases run; rfl) | split at run

private abbrev Frame := EvalEnv × LedgerState

set_option maxHeartbeats 1800000 in
private theorem active_cell (ctx : EvalContext) (query : String) (frame after : Frame)
    (effect : Effect) (ok : keepsCell query effect = _root_.Bool.true)
    (active : (mint_semantics_helper% runGuardedActiveEffect) ctx frame.1 frame.2 effect =
      .ok after) : after.2.cells.lookup query = frame.2.cells.lookup query := by
  mint_unfold_semantics runGuardedActiveEffect
  cases effect <;> simp only [keepsCell, _root_.Bool.false_eq_true] at ok
  all_goals
    dsimp only at active
    repeat' first
      | (cases active; rfl)
      | (cases active; exact other_cell _ _ ok)
      | (cases active; exact congrArg (fun cells => cells.lookup query)
          (reset_cells _ _ _ _ (by assumption)))
      | mint_peel_success active
      | split at active

private theorem step_cell (ctx : EvalContext) (query : String) (frame after : Frame)
    (effect : Effect) (guard : Option (Expr .bool)) (ok : keepsCell query effect = _root_.Bool.true)
    (supported : supportedGuard effect guard = _root_.Bool.true)
    (run : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2 effect guard =
      .ok after) : after.2.cells.lookup query = frame.2.cells.lookup query := by
  cases guard with
  | none =>
    rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at run
    exact active_cell ctx query frame after effect ok run
  | some condition =>
    cases effect <;> simp [supportedGuard] at supported
    all_goals
      mint_unfold_semantics runGuardedEffectStep
      dsimp only at run
      repeat' first
        | (cases run; rfl)
        | (apply active_cell ctx query frame _ _ ok; assumption)
        | contradiction
        | mint_peel_success run
        | split at run

private theorem loop_cell (ctx : EvalContext) (query : String)
    (items : List (Effect × Nat)) (start finish : Frame)
    (ok : items.all (fun i => keepsCell query i.1 &&
      supportedGuard i.1 (callerGuard burnFromEntry i.2)) = _root_.Bool.true)
    (run : forIn items start (callerStep burnFromEntry ctx) = .ok finish) :
    finish.2.cells.lookup query = start.2.cells.lookup query := by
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
      (step_cell ctx query start (env, next) _ _ ok.1.1 ok.1.2 action)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem preserved {ctx : EvalContext} {env outputs : EvalEnv} {state next : LedgerState}
    (run : burnFromEntry.run ctx env state = .ok (outputs,next)) : Holds state next := by
  obtain ⟨values,circuit⟩ := circuit_success run
  obtain ⟨finalEnv,effects⟩ := burnFrom_effects ctx env values outputs state next circuit run
  obtain ⟨_,_,_,aligned,guarded,_⟩ := burnFrom_operations
  have loop := entry_loop _ _ _ _ _ _ aligned guarded effects
  exact ⟨loop_cell _ "initialized" _ _ _ (by with_unfolding_all rfl) loop,
    loop_cell _ "name" _ _ _ (by with_unfolding_all rfl) loop,
    loop_cell _ "symbol" _ _ _ (by with_unfolding_all rfl) loop,
    loop_cell _ "decimals" _ _ _ (by with_unfolding_all rfl) loop,
    loop_keeps_tree _ _ "encryptionKeys" _ _ _ (by with_unfolding_all rfl) loop,
    loop_keeps_tree _ _ "balances" _ _ _ (by with_unfolding_all rfl) loop,
    loop_keeps_tree _ _ "pending" _ _ _ (by with_unfolding_all rfl) loop,
    loop_keeps_tree _ _ "memos" _ _ _ (by with_unfolding_all rfl) loop,
    loop_keeps_tree _ _ "creditEpochs" _ _ _ (by with_unfolding_all rfl) loop⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceFrame
