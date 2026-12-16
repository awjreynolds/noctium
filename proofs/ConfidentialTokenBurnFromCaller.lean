import proofs.ConfidentialTokenBurnFromSupply

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace

private abbrev CallerFrame := EvalEnv × LedgerState

/-- Scalar reads must avoid the existing name. Record reads append their
fields after the environment, so an earlier binding always wins. -/
def keepsBinding (name : String) : Effect → _root_.Bool
  | .readCell _ dst _ | .memberPath _ dst _ | .counterRead _ dst _ => dst != name
  | .require .. | .readCompositePath .. | .emptyMapPath .. | .counterReset .. |
      .counterAdjust .. | .writeCompositePath .. | .writeCell .. | .removePath .. => _root_.Bool.true
  | _ => _root_.Bool.false

def supportedGuard (effect : Effect) (guard : Option (Expr .bool)) : _root_.Bool :=
  match effect with
  | .emptyMapPath .. | .counterReset .. | .readCompositePath .. => _root_.Bool.true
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
        | (cases success; dsimp only; rw [List.lookup_append, kept]; rfl)
        | (apply active_keeps ctx name value frame _ _ admitted kept; assumption)
        | contradiction
        | mint_peel_success success
        | split at success

def callerGuard (ep : Entrypoint) (index : Nat) := ep.effectGuards[index]?.getD none

def callerStep (ep : Entrypoint) (ctx : EvalContext) (i : Effect × Nat) (frame : CallerFrame) :
    Except String (ForInStep CallerFrame) := do
  let (env, next) ← (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2 i.1
      (callerGuard ep i.2)
  pure (.yield (env, next))

theorem loop_keeps (ep : Entrypoint) (ctx : EvalContext) (name : String) (value : Value)
    (items : List (Effect × Nat)) (frame final : CallerFrame)
    (admitted : items.all (fun i => keepsBinding name i.1 && supportedGuard i.1 (callerGuard ep i.2)) =
      _root_.Bool.true)
    (kept : frame.1.lookup name = some value)
    (run : forIn items frame (callerStep ep ctx) = .ok final) :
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

theorem entry_loop (ep : Entrypoint) (ctx : EvalContext) (env env' : EvalEnv)
    (state next : LedgerState)
    (aligned : (ep.effectGuards.isEmpty ||
      ep.effectGuards.length == ep.effects.length) = _root_.Bool.true)
    (guarded : ep.effectGuards.all Option.isNone = _root_.Bool.false)
    (success : runEffectsWithGuardsAndEnv ctx ep.effects ep.effectGuards
      env state = .ok (env', next)) :
    forIn ep.effects.zipIdx (env, state) (callerStep ep ctx) = .ok (env', next) := by
  rw [runEffectsWithGuardsAndEnv, aligned, guarded] at success
  simp only [ite_true] at success
  mint_peel_success success
  change ((forIn ep.effects.zipIdx (env, state) (callerStep ep ctx)) >>= fun
      (frame : CallerFrame) => (pure (frame.1, frame.2) : Except String CallerFrame)) = _ at success
  have project : (fun (frame : CallerFrame) =>
      (pure (frame.1, frame.2) : Except String CallerFrame)) =
      (pure : CallerFrame → Except String CallerFrame) := by
    funext frame
    cases frame
    rfl
  rw [project, bind_pure] at success
  exact success

private theorem effects_loop (ctx : EvalContext) (env env' : EvalEnv)
    (state next : LedgerState)
    (success : runEffectsWithGuardsAndEnv ctx burnFromEntry.effects burnFromEntry.effectGuards
      env state = .ok (env', next)) :
    forIn burnFromEntry.effects.zipIdx (env, state) (callerStep burnFromEntry ctx) = .ok (env', next) := by
  obtain ⟨_, _, _, aligned, guarded, _, _, _⟩ := burnFrom_operations
  exact entry_loop _ ctx env env' state next aligned guarded success

private theorem effects_keep_spender (ctx : EvalContext) (env env' : EvalEnv)
    (state next : LedgerState) (spender : List Nat)
    (input : env.lookup "spenderId" = some (.bytes 32 spender))
    (success : runEffectsWithGuardsAndEnv ctx burnFromEntry.effects burnFromEntry.effectGuards
      env state = .ok (env', next)) :
    env'.lookup "spenderId" = some (.bytes 32 spender) := by
  exact loop_keeps burnFromEntry ctx "spenderId" (.bytes 32 spender) _ (env, state) (env', next)
    (by with_unfolding_all rfl) input (effects_loop ctx env env' state next success)

theorem cut_loop (ep : Entrypoint) (ctx : EvalContext) (items rest : List (Effect × Nat))
    (start finish : CallerFrame)
    (run : forIn (items ++ rest) start (callerStep ep ctx) = .ok finish) :
    ∃ middle, forIn items start (callerStep ep ctx) = .ok middle ∧
      forIn rest middle (callerStep ep ctx) = .ok finish := by
  induction items generalizing start with
  | nil => exact ⟨_, rfl, run⟩
  | cons head tail ih =>
    rw [List.cons_append, List.forIn_cons] at run
    obtain ⟨progress, stepping, remaining⟩ := bind_ok run
    have doesYield : ∃ frame, progress = .yield frame := by
      unfold callerStep at stepping
      obtain ⟨⟨env, next⟩, _, yielded⟩ := bind_ok stepping
      cases yielded
      exact ⟨_, rfl⟩
    obtain ⟨frame, rfl⟩ := doesYield
    obtain ⟨middle, first, last⟩ := ih frame remaining
    refine ⟨_, ?_, last⟩
    rw [List.forIn_cons, stepping]
    exact first

private def cellOnly : Effect → _root_.Bool
  | .readCell .. | .writeCell .. => _root_.Bool.true
  | _ => _root_.Bool.false

private theorem cell_keeps_trees (ctx : EvalContext) (frame after : CallerFrame)
    (effect : Effect) (kind : cellOnly effect = _root_.Bool.true)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2 effect none =
      .ok after) : after.2.trees = frame.2.trees := by
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
  mint_unfold_semantics runGuardedActiveEffect
  cases effect <;> simp only [cellOnly, _root_.Bool.false_eq_true] at kind
  all_goals
    dsimp only at success
    repeat' first | (cases success; rfl) | mint_peel_success success | split at success

private theorem cells_keep_trees (ctx : EvalContext) (items : List (Effect × Nat))
    (start finish : CallerFrame)
    (supported : items.all (fun i => cellOnly i.1 && (callerGuard burnFromEntry i.2).isNone) =
      _root_.Bool.true)
    (run : forIn items start (callerStep burnFromEntry ctx) = .ok finish) :
    finish.2.trees = start.2.trees := by
  induction items generalizing start with
  | nil => cases run; rfl
  | cons head tail ih =>
    rw [List.all_cons, _root_.Bool.and_eq_true, _root_.Bool.and_eq_true,
      Option.isNone_iff_eq_none] at supported
    rw [List.forIn_cons] at run
    obtain ⟨progress, stepping, remaining⟩ := bind_ok run
    unfold callerStep at stepping
    rw [supported.1.2] at stepping
    obtain ⟨⟨env, next⟩, active, yielded⟩ := bind_ok stepping
    cases yielded
    exact (ih (env, next) supported.2 remaining).trans
      (cell_keeps_trees ctx start (env, next) _ supported.1.1 active)

def escrowWriteNames := ["fromAddress", "spenderId", "result.nextSpenderC1X",
  "result.nextSpenderC1Y", "result.nextSpenderC2X", "result.nextSpenderC2Y",
  "result.nextOwnerC1X", "result.nextOwnerC1Y", "result.nextOwnerC2X", "result.nextOwnerC2Y",
  "result.ownerMemoEphemeralX", "result.ownerMemoEphemeralY", "result.ownerMemoAmount"]

private def beforeWrite := burnFromEntry.effects.zipIdx.take 32
private def afterWrite := burnFromEntry.effects.zipIdx.drop 33

private theorem kept_names : escrowWriteNames.all (fun name =>
    beforeWrite.all (fun i => keepsBinding name i.1 && supportedGuard i.1 (callerGuard burnFromEntry i.2))) =
    _root_.Bool.true := by
  with_unfolding_all rfl

/-- The escrow update uses the original keys and circuit outputs even after
both guarded epoch initializers. The two supply effects preserve its trees. -/
theorem burnFrom_write_frame (ctx : EvalContext) (env env' : EvalEnv)
    (state next : LedgerState) (operation : Effect)
    (located : burnFromEntry.effects[32]? = some operation)
    (success : runEffectsWithGuardsAndEnv ctx burnFromEntry.effects burnFromEntry.effectGuards
      env state = .ok (env', next)) :
    ∃ (before : EvalEnv) (input : LedgerState) (after : EvalEnv) (updated : LedgerState),
      (∀ name ∈ escrowWriteNames, ∀ value, env.lookup name = some value →
        before.lookup name = some value) ∧
      (mint_semantics_helper% runGuardedEffectStep) ctx before input operation none =
        .ok (after, updated) ∧ next.trees = updated.trees := by
  have loop := effects_loop ctx env env' state next success
  have splitAt : burnFromEntry.effects.zipIdx =
      beforeWrite ++ (operation, 32) :: afterWrite := by
    have eq : burnFromEntry.effects[32]? =
        some (burnFromEntry.effects[32]'(by decide)) := by with_unfolding_all rfl
    cases Option.some.inj (located.symm.trans eq)
    with_unfolding_all rfl
  rw [splitAt] at loop
  obtain ⟨⟨before, input⟩, first, rest⟩ := cut_loop burnFromEntry ctx beforeWrite _ _ _ loop
  rw [List.forIn_cons] at rest
  obtain ⟨progress, stepping, remaining⟩ := bind_ok rest
  unfold callerStep at stepping
  obtain ⟨⟨after, updated⟩, active, yielded⟩ := bind_ok stepping
  cases yielded
  refine ⟨before, input, after, updated, ?_, active,
    cells_keep_trees ctx afterWrite (after, updated) (env', next)
      (by with_unfolding_all rfl) remaining⟩
  intro name belongs value old
  exact loop_keeps burnFromEntry ctx name value _ (env, state) (before, input)
    (List.all_eq_true.mp kept_names _ belongs) old first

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
