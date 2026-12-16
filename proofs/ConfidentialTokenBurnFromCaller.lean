import proofs.ConfidentialTokenBurnFromSupply

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace

private abbrev CallerFrame := EvalEnv × LedgerState

/-- Scalar reads must avoid the existing name. Record reads append their
fields after the environment, so an earlier binding always wins. -/
private def keepsBinding (name : String) : Effect → _root_.Bool
  | .readCell _ dst _ | .memberPath _ dst _ | .counterRead _ dst _ => dst != name
  | .require .. | .readCompositePath .. | .emptyMapPath .. | .counterReset .. |
      .counterAdjust .. | .writeCompositePath .. | .writeCell .. => _root_.Bool.true
  | _ => _root_.Bool.false

private def supportedGuard (effect : Effect) (guard : Option (Expr .bool)) : _root_.Bool :=
  match effect with
  | .emptyMapPath .. | .counterReset .. => _root_.Bool.true
  | _ => guard.isNone

set_option maxHeartbeats 1800000 in
private theorem active_keeps (ctx : EvalContext) (name : String) (value : Value)
    (frame after : CallerFrame) (effect : Effect)
    (admitted : keepsBinding name effect = _root_.Bool.true)
    (kept : frame.1.lookup name = some value)
    (active : (mint_semantics_helper% runGuardedActiveEffect) ctx frame.1 frame.2 effect =
      .ok after) : after.1.lookup name = some value := by
  mint_unfold_semantics runGuardedActiveEffect
  cases effect <;> simp only [keepsBinding, _root_.Bool.false_eq_true] at admitted
  all_goals
    dsimp only at active
    repeat' first
      | exact kept
      | (cases active; exact kept)
      | mint_peel_success active
      | split at active
  all_goals
    dsimp only
    first
    | rw [List.lookup_cons, beq_false_of_ne (bne_iff_ne.mp admitted).symm]; exact kept
    | rw [List.lookup_append, kept]; rfl

private theorem step_keeps (ctx : EvalContext) (name : String) (value : Value)
    (frame after : CallerFrame) (effect : Effect) (guard : Option (Expr .bool))
    (admitted : keepsBinding name effect = _root_.Bool.true)
    (supported : supportedGuard effect guard = _root_.Bool.true)
    (kept : frame.1.lookup name = some value)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2 effect guard =
      .ok after) : after.1.lookup name = some value := by
  cases guard with
  | none =>
    rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
    exact active_keeps ctx name value frame after effect admitted kept success
  | some condition =>
    cases effect <;> simp [supportedGuard] at supported
    all_goals
      mint_unfold_semantics runGuardedEffectStep
      dsimp only at success
      repeat' first
        | exact kept
        | (apply active_keeps ctx name value frame _ _ admitted kept; assumption)
        | contradiction
        | mint_peel_success success
        | split at success

private def callerGuard (index : Nat) := burnFromEntry.effectGuards[index]?.getD none

private def callerStep (ctx : EvalContext) (i : Effect × Nat) (frame : CallerFrame) :
    Except String (ForInStep CallerFrame) := do
  let (env, next) ← (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2 i.1
      (callerGuard i.2)
  pure (.yield (env, next))

private theorem loop_keeps (ctx : EvalContext) (name : String) (value : Value)
    (items : List (Effect × Nat)) (frame final : CallerFrame)
    (admitted : items.all (fun i => keepsBinding name i.1 && supportedGuard i.1 (callerGuard i.2)) =
      _root_.Bool.true)
    (kept : frame.1.lookup name = some value)
    (run : forIn items frame (callerStep ctx) = .ok final) :
    final.1.lookup name = some value := by
  induction items generalizing frame with
  | nil => cases run; exact kept
  | cons head tail ih =>
    rw [List.all_cons, _root_.Bool.and_eq_true, _root_.Bool.and_eq_true] at admitted
    rw [List.forIn_cons] at run
    obtain ⟨progress, stepping, remaining⟩ := bind_ok run
    unfold callerStep at stepping
    obtain ⟨⟨env, next⟩, active, yielded⟩ := bind_ok stepping
    cases yielded
    exact ih _ admitted.2 (step_keeps ctx name value frame (env, next) head.1 _
      admitted.1.1 admitted.1.2 kept active) remaining

private theorem effects_keep_spender (ctx : EvalContext) (env env' : EvalEnv)
    (state next : LedgerState) (spender : List Nat)
    (input : env.lookup "spenderId" = some (.bytes 32 spender))
    (success : runEffectsWithGuardsAndEnv ctx burnFromEntry.effects burnFromEntry.effectGuards
      env state = .ok (env', next)) :
    env'.lookup "spenderId" = some (.bytes 32 spender) := by
  obtain ⟨_, _, _, aligned, guarded, _, _, _⟩ := burnFrom_operations
  rw [runEffectsWithGuardsAndEnv, aligned, guarded] at success
  simp only [ite_true] at success
  mint_peel_success success
  change ((forIn burnFromEntry.effects.zipIdx (env, state) (callerStep ctx)) >>= fun
      (frame : CallerFrame) => (pure (frame.1, frame.2) : Except String CallerFrame)) = _ at success
  have project : (fun (frame : CallerFrame) =>
      (pure (frame.1, frame.2) : Except String CallerFrame)) =
      (pure : CallerFrame → Except String CallerFrame) := by
    funext frame
    cases frame
    rfl
  rw [project, bind_pure] at success
  exact loop_keeps ctx "spenderId" (.bytes 32 spender) _ (env, state) (env', next)
    (by with_unfolding_all rfl) input success

private theorem returned_caller (ctx : EvalContext) (env outputs : EvalEnv) (spender : List Nat)
    (input : env.lookup "spenderId" = some (.bytes 32 spender))
    (success : Entrypoint.evalReturns ctx burnFromEntry env = .ok outputs) :
    outputs.lookup "caller" = some (.bytes 32 spender) := by
  have shape : burnFromEntry.returns = [{
      name := "caller"
      ty := .bytes 32
      value := .ref "spenderId"
      span := ⟨"examples/openzeppelin/ConfidentialToken.lean", 1009, 5⟩ }] := by
    with_unfolding_all rfl
  unfold Entrypoint.evalReturns at success
  rw [shape, List.mapM_cons] at success
  obtain ⟨binding, bound, rest⟩ := bind_ok success
  obtain ⟨value, readRef, packed⟩ := bind_ok bound
  change Except.ok [binding] = Except.ok outputs at rest
  cases rest
  simp only [Expr.eval, input, Value.as] at readRef
  split at readRef <;> try contradiction
  rename_i found equal
  split at equal <;> try contradiction
  cases equal
  repeat' first | contradiction | split at readRef | mint_peel_success readRef | split at packed
  cases packed
  rfl

/-- A successful delegated burn returns the spender supplied to the entry.
Neither circuit outputs nor ledger reads shadow the returned identity. -/
theorem burnFrom_returns_spender (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState) (spender : List Nat)
    (spenderInput : env.lookup "spenderId" = some (.bytes 32 spender))
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    outputs.lookup "caller" = some (.bytes 32 spender) := by
  unfold Entrypoint.run at run
  cases disclosure : Disclosure.entrypoint burnFromEntry with
  | error diagnostic => rw [disclosure] at run; contradiction
  | ok accepted =>
    cases accepted
    rw [disclosure] at run
    simp only [Bind.bind, Except.bind] at run
    obtain ⟨values, circuit, remaining⟩ := bind_ok run
    obtain ⟨⟨finalEnv, finalState⟩, effects, returned⟩ := bind_ok remaining
    obtain ⟨results, evaluated, doneRun⟩ := bind_ok returned
    cases doneRun
    have kept := ConfidentialTokenOutputFrame.input_unshadowed ctx burnFromEntry.circuit env values
      "spenderId" circuit (by simp [spenderInput])
    have still := effects_keep_spender _ (values ++ env) finalEnv
      (ConfidentialTokenBurn.initial state) finalState spender (kept.trans spenderInput) effects
    have names := ConfidentialTokenOutputFrame.output_names ctx env values _ (outputs_ok circuit)
    have unused : values.lookup "caller" = none := by
      refine List.lookup_eq_none_iff.mpr ?_
      intro pair belongs
      apply bne_iff_ne.mpr
      intro same
      have mem : "caller" ∈ burnFromEntry.circuit.outputs.map Output.name := by
        rw [← names]
        exact List.mem_map.mpr ⟨pair, belongs, same.symm⟩
      exact (by decide +kernel : "caller" ∉ burnFromEntry.circuit.outputs.map Output.name) mem
    rw [List.lookup_append, unused]
    exact returned_caller _ finalEnv results spender still evaluated

end OpenZeppelinPort.ConfidentialTokenBurnFrom
