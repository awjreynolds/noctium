import proofs.ConfidentialTokenBurnSupply

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace

def burnFromEntry : Entrypoint :=
  OpenZeppelinPort.ConfidentialToken.entrypoints[15]'(by decide)

private abbrev Frame := EvalEnv × LedgerState
private abbrev Item := Effect × Nat

private def beforeSupply := burnFromEntry.effects.zipIdx.take 33

private def readSupply : Effect := .readCell "totalSupply" "currentSupply" (.uint uint128Max)

private def newSupply : Expr (.uint uint128Max) :=
  .disclose ⟨"examples/openzeppelin/ConfidentialToken.lean", 1008, 26⟩
    (.usub (.ref "currentSupply" : Expr (.uint uint128Max)) (.ref "value" : Expr (.uint uint128Max)))

private def writeSupply : Effect := .writeCell "totalSupply" (.uint uint128Max) newSupply

private def guardAt (index : Nat) := burnFromEntry.effectGuards[index]?.getD none

theorem burnFrom_operations :
    burnFromEntry.name = "burnFrom" ∧ burnFromEntry.pagedBindings = [] ∧
    burnFromEntry.pagedBindingsV2 = [] ∧
    (burnFromEntry.effectGuards.isEmpty ||
      burnFromEntry.effectGuards.length == burnFromEntry.effects.length) = _root_.Bool.true ∧
    burnFromEntry.effectGuards.all Option.isNone = _root_.Bool.false ∧
    burnFromEntry.effects.zipIdx = beforeSupply ++ [(readSupply, 33), (writeSupply, 34)] ∧
    guardAt 33 = none ∧ guardAt 34 = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  with_unfolding_all rfl

/-- The prefix has two guarded initializers for the nested spend epoch.
Reads append records or bind a fresh name. All writes affect trees or maps. -/
private def allowed : Effect → _root_.Bool
  | .readCell _ dst _ | .memberPath _ dst _ | .counterRead _ dst _ => dst != "value"
  | .require .. | .readCompositePath .. | .emptyMapPath .. | .counterReset .. |
      .counterAdjust .. | .writeCompositePath .. => _root_.Bool.true
  | _ => _root_.Bool.false

private def guardAllowed (effect : Effect) (guard : Option (Expr .bool)) : _root_.Bool :=
  match effect with
  | .emptyMapPath .. | .counterReset .. => _root_.Bool.true
  | _ => guard.isNone

private theorem prefix_shape :
    beforeSupply.all (fun item => allowed item.1 && guardAllowed item.1 (guardAt item.2)) =
      _root_.Bool.true := by
  with_unfolding_all rfl

private def holds (state : LedgerState) (value : Nat) (frame : Frame) : Prop :=
  frame.2.cells = state.cells ∧ frame.1.lookup "value" = some (.uint uint128Max value)

private theorem reset_cells (state next : LedgerState) (name : String) (keys : List Value)
    (result : (mint_semantics_helper% resetMapAt) state name keys = .ok next) :
    next.cells = state.cells := by
  mint_unfold_semantics resetMapAt
  repeat' first | (cases result; rfl) | mint_peel_success result | split at result

set_option maxHeartbeats 1800000 in
private theorem active_holds (ctx : EvalContext) (state : LedgerState) (value : Nat)
    (frame after : Frame) (effect : Effect)
    (admitted : allowed effect = _root_.Bool.true) (kept : holds state value frame)
    (active : (mint_semantics_helper% runGuardedActiveEffect) ctx frame.1 frame.2 effect =
      .ok after) : holds state value after := by
  mint_unfold_semantics runGuardedActiveEffect
  cases effect <;> simp only [allowed, _root_.Bool.false_eq_true] at admitted
  all_goals
    dsimp only at active
    repeat' first
      | exact kept
      | (cases active; exact ⟨kept.1, kept.2⟩)
      | mint_peel_success active
      | split at active
  all_goals
    first
    | refine ⟨kept.1, ?_⟩
      dsimp only
      first
      | rw [List.lookup_cons, beq_false_of_ne (bne_iff_ne.mp admitted).symm]; exact kept.2
      | rw [List.lookup_append, kept.2]; rfl
    | exact ⟨(reset_cells _ _ _ _ (by assumption)).trans kept.1, kept.2⟩

private theorem step_holds (ctx : EvalContext) (state : LedgerState) (value : Nat)
    (frame after : Frame) (effect : Effect) (guard : Option (Expr .bool))
    (admitted : allowed effect = _root_.Bool.true)
    (supported : guardAllowed effect guard = _root_.Bool.true)
    (kept : holds state value frame)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2 effect guard =
      .ok after) : holds state value after := by
  cases guard with
  | none =>
    rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
    exact active_holds ctx state value frame after effect admitted kept success
  | some condition =>
    cases effect <;> simp [guardAllowed] at supported
    all_goals
      mint_unfold_semantics runGuardedEffectStep
      dsimp only at success
      repeat' first
        | exact kept
        | (apply active_holds ctx state value frame _ _ admitted kept; assumption)
        | contradiction
        | mint_peel_success success
        | split at success

private def step (ctx : EvalContext) (i : Item) (frame : Frame) :
    Except String (ForInStep Frame) := do
  let (env, next) ← (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2 i.1
      (guardAt i.2)
  pure (.yield (env, next))

private theorem prefix_result (ctx : EvalContext) (state : LedgerState) (value : Nat)
    (items rest : List Item) (frame final : Frame)
    (admitted : items.all (fun item => allowed item.1 && guardAllowed item.1 (guardAt item.2)) =
      _root_.Bool.true)
    (kept : holds state value frame)
    (run : forIn (items ++ rest) frame (step ctx) = .ok final) :
    ∃ middle, holds state value middle ∧ forIn rest middle (step ctx) = .ok final := by
  induction items generalizing frame with
  | nil => exact ⟨_, kept, run⟩
  | cons head tail ih =>
    rw [List.all_cons, _root_.Bool.and_eq_true, _root_.Bool.and_eq_true] at admitted
    rw [List.cons_append, List.forIn_cons] at run
    obtain ⟨progress, stepping, remaining⟩ := bind_ok run
    unfold step at stepping
    obtain ⟨⟨env, next⟩, active, yielded⟩ := bind_ok stepping
    cases yielded
    exact ih _ admitted.2 (step_holds ctx state value frame (env, next) head.1 _
      admitted.1.1 admitted.1.2 kept active) remaining

theorem burnFrom_subtract (ctx : EvalContext) (env : EvalEnv) (supply value : Nat)
    (modulus : ctx.modulus = Field.modulus)
    (supplyInput : env.lookup "currentSupply" = some (.uint uint128Max supply))
    (amount : env.lookup "value" = some (.uint uint128Max value))
    (supplyBound : supply ≤ uint128Max) (valueBound : value ≤ uint128Max) :
    newSupply.eval ctx env =
      if supply < value then .error "unsigned subtraction underflow" else .ok (supply - value) := by
  have smallSupply := Nat.lt_of_le_of_lt supplyBound uint128_model_bounds.2.2
  have smallValue := Nat.lt_of_le_of_lt valueBound uint128_model_bounds.2.2
  have fits := Nat.le_trans (Nat.sub_le supply value) supplyBound
  have small := Nat.lt_of_le_of_lt fits uint128_model_bounds.2.2
  have policy := uint128_model_bounds.1
  by_cases tooMuch : supply < value
  all_goals
    simp [newSupply, Expr.eval, supplyInput, amount, Value.as, canonical_eq, modulus,
      supplyBound, valueBound, policy, smallSupply, smallValue, tooMuch] <;>
      unfold_semantics_scalar_helpers
  all_goals simp_all <;> rfl

private theorem supply_suffix (ctx : EvalContext) (env env' : EvalEnv)
    (state next : LedgerState) (supply value : Nat)
    (legacy : ctx.pagedBindings = []) (v2 : ctx.pagedBindingsV2 = [])
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (amount : env.lookup "value" = some (.uint uint128Max value))
    (supplyBound : supply ≤ uint128Max) (valueBound : value ≤ uint128Max)
    (success : forIn [(readSupply, 33), (writeSupply, 34)] (env, state) (step ctx) =
      .ok (env', next)) :
    value ≤ supply ∧ next.cells = updateAssoc "totalSupply"
      (.uint uint128Max (supply - value)) state.cells := by
  obtain ⟨_, _, _, _, _, _, noReadGuard, noWriteGuard⟩ := burnFrom_operations
  have smallSupply := Nat.lt_of_le_of_lt supplyBound uint128_model_bounds.2.2
  let readEnv : EvalEnv := ("currentSupply", .uint uint128Max supply) :: env
  have readOk : runEffectWithEnv ctx readSupply env state = .ok (readEnv, state) := by
    simp [runEffectWithEnv, readSupply, legacy, v2, supplyCell, Value.as,
      canonical_eq, modulus, supplyBound, uint128_model_bounds.1, smallSupply, readEnv]
    rfl
  rw [List.forIn_cons] at success
  obtain ⟨readResult, readStep, rest⟩ := bind_ok success
  simp only [step, noReadGuard, readSupply] at readStep
  rw [runGuardedEffectStep_unguarded_readCell] at readStep
  change (runEffectsWithEnv ctx [readSupply] env state >>= _) = _ at readStep
  rw [runEffectsWithEnv_singleton_no_writeTarget _ readSupply _ _ rfl, readOk] at readStep
  cases readStep
  dsimp only at rest
  rw [List.forIn_cons] at rest
  obtain ⟨writeResult, writeStep, doneRun⟩ := bind_ok rest
  simp only [step, noWriteGuard, writeSupply] at writeStep
  rw [runGuardedEffectStep_unguarded_writeCell] at writeStep
  change (runEffectsWithEnv ctx [writeSupply] readEnv state >>= _) = _ at writeStep
  rw [runEffectsWithEnv_singleton_unbound_writeTarget _ writeSupply _ _ "totalSupply" rfl
      (by simp [legacy]) (by simp [v2])] at writeStep
  have arithmetic := burnFrom_subtract ctx readEnv supply value modulus rfl
    (by simpa [readEnv, List.lookup_cons] using amount) supplyBound valueBound
  by_cases tooMuch : supply < value
  · rw [ite_eq_left tooMuch] at arithmetic
    simp [runEffectWithEnv, writeSupply, legacy, supplyCell, Value.as, arithmetic,
      Bind.bind, Except.bind] at writeStep
  · rw [ite_eq_right tooMuch] at arithmetic
    have writeOk : runEffectWithEnv ctx writeSupply readEnv state =
        .ok (readEnv, supplyUpdatedState state (supply - value)) := by
      simp [runEffectWithEnv, writeSupply, legacy, supplyCell, Value.as, arithmetic,
        supplyUpdatedState]
      rfl
    rw [writeOk] at writeStep
    cases writeStep
    cases doneRun
    exact ⟨Nat.le_of_not_lt tooMuch, rfl⟩

private theorem effects_success (ctx : EvalContext) (env env' : EvalEnv)
    (state next : LedgerState) (supply value : Nat)
    (legacy : ctx.pagedBindings = []) (v2 : ctx.pagedBindingsV2 = [])
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (amount : env.lookup "value" = some (.uint uint128Max value))
    (supplyBound : supply ≤ uint128Max) (valueBound : value ≤ uint128Max)
    (success : runEffectsWithGuardsAndEnv ctx burnFromEntry.effects burnFromEntry.effectGuards
      env state = .ok (env', next)) :
    value ≤ supply ∧ next.cells = updateAssoc "totalSupply"
      (.uint uint128Max (supply - value)) state.cells := by
  obtain ⟨_, _, _, aligned, guarded, shape, _, _⟩ := burnFrom_operations
  rw [runEffectsWithGuardsAndEnv, aligned, guarded] at success
  simp only [ite_true] at success
  mint_peel_success success
  change ((forIn burnFromEntry.effects.zipIdx (env, state) (step ctx)) >>= fun
      (frame : Frame) => (pure (frame.1, frame.2) : Except String Frame)) = _ at success
  have project : (fun (frame : Frame) =>
      (pure (frame.1, frame.2) : Except String Frame)) =
      (pure : Frame → Except String Frame) := by
    funext frame
    cases frame
    rfl
  rw [project, bind_pure, shape] at success
  obtain ⟨⟨preEnv, preState⟩, ⟨cells, kept⟩, tail⟩ :=
    prefix_result ctx state value beforeSupply _ (env, state) _ prefix_shape ⟨rfl, amount⟩ success
  change preState.cells = state.cells at cells
  have result := supply_suffix ctx preEnv env' preState next supply value legacy v2 modulus
    (by rw [cells]; exact supplyCell) kept supplyBound valueBound tail
  rw [cells] at result
  exact result

/-- The actual delegated burn decrements only the public supply cell.
The guarded spend-epoch writes and the escrow update precede this cell
transition. This statement concerns the cells, not the escrow plaintext. -/
theorem burnFrom_decreases_supply (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState) (supply value : Nat)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (amount : env.lookup "value" = some (.uint uint128Max value))
    (supplyBound : supply ≤ uint128Max) (valueBound : value ≤ uint128Max)
    (success : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    value ≤ supply ∧
    next.cells.lookup "totalSupply" = some (.uint uint128Max (supply - value)) ∧
    next.cells = updateAssoc "totalSupply" (.uint uint128Max (supply - value)) state.cells := by
  unfold Entrypoint.run at success
  cases disclosure : Disclosure.entrypoint burnFromEntry with
  | error diagnostic => rw [disclosure] at success; contradiction
  | ok accepted =>
    cases accepted
    rw [disclosure] at success
    simp only [Bind.bind, Except.bind] at success
    obtain ⟨values, circuit, remaining⟩ := bind_ok success
    obtain ⟨⟨finalEnv, finalState⟩, effects, returned⟩ := bind_ok remaining
    obtain ⟨results, _, doneRun⟩ := bind_ok returned
    cases doneRun
    have kept := ConfidentialTokenOutputFrame.input_unshadowed ctx burnFromEntry.circuit env values
      "value" circuit (by simp [amount])
    obtain ⟨enough, cells⟩ := effects_success
      {ctx with
        pagedBindings := burnFromEntry.pagedBindings
        pagedBindingsV2 := burnFromEntry.pagedBindingsV2}
      (values ++ env) finalEnv (ConfidentialTokenBurn.initial state) finalState supply value
      burnFrom_operations.2.1 burnFrom_operations.2.2.1 modulus supplyCell
      (kept.trans amount) supplyBound valueBound effects
    exact ⟨enough, by rw [cells]; simp [updateAssoc], cells⟩

theorem burnFrom_underflow_no_successor (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (supply value : Nat) (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (amount : env.lookup "value" = some (.uint uint128Max value))
    (supplyBound : supply ≤ uint128Max) (valueBound : value ≤ uint128Max)
    (insufficient : supply < value) :
    ¬ ∃ outputs next, burnFromEntry.run ctx env state = .ok (outputs, next) := by
  rintro ⟨outputs, next, success⟩
  exact Nat.not_le_of_lt insufficient (burnFrom_decreases_supply ctx env outputs state next
    supply value modulus supplyCell amount supplyBound valueBound success).1

end OpenZeppelinPort.ConfidentialTokenBurnFrom
