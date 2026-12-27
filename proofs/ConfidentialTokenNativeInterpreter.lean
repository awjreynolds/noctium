import proofs.ConfidentialTokenNativeWalk

/-! The source entrypoint evaluator runs its circuit and then the observed effects. -/
namespace OpenZeppelinPort.ConfidentialTokenNative

open Noctium

/-- A call starts without recorded unshielded transfers. -/
abbrev entering (state : LedgerState) : LedgerState :=
  { state with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := [] }

variable {ctx : EvalContext}

/-- The interpreter's loop is the observed run without its events. -/
private theorem loop_observe {effects : List Effect} {before guards : List (Option (Expr .bool))}
    (aligned : guards.length = effects.length) (env : EvalEnv) (state : LedgerState) :
    (forIn (effects.zipIdx before.length) (env, state) fun item (frame : EvalEnv × LedgerState) =>
      do
        let next ← advance ctx frame.1 frame.2 item.1 ((before ++ guards)[item.2]?.getD none)
        pure (.yield next)) =
      (observe ctx (effects.zip guards) env state).map fun run => (run.1, run.2.1) := by
  induction effects generalizing before guards env state with
  | nil => rfl
  | cons effect effects ih =>
    cases guards with
    | nil => cases aligned
    | cons guard guards =>
      rw [List.zipIdx_cons, List.forIn_cons, List.zip_cons_cons]
      have here : (before ++ guard :: guards)[before.length]?.getD none = guard := by simp
      have next := ih (before := before ++ [guard]) (guards := guards) (by simpa using aligned)
      rw [List.length_append, List.length_singleton, List.append_assoc] at next
      simp only [here, observe, Bind.bind, Except.bind]
      cases advance ctx env state effect guard with
      | error _ => rfl
      | ok frame =>
        refine (next frame.1 frame.2).trans ?_
        dsimp only
        cases observe ctx (effects.zip guards) frame.1 frame.2 <;> rfl

/-- Both effect evaluators give an active effect the same result. -/
private theorem act_direct (env : EvalEnv) (state : LedgerState) (effect : Effect) :
    act ctx env state effect = runEffectWithEnv ctx effect env state := by
  have single : runEffectsWithEnv ctx [effect] env state >>= pure =
      runEffectWithEnv ctx effect env state := by
    simp only [runEffectsWithEnv, List.foldlM_cons, List.foldlM_nil, Bind.bind, Except.bind]
    cases runEffectWithEnv ctx effect env state <;> rfl
  unfold act
  mint_unfold_semantics runGuardedActiveEffect
  cases effect <;> first | rfl | exact single

/-- The evaluator for entrypoints without activity guards is the observed run. -/
private theorem unguarded_observe
    {effects : List Effect} {guards : List (Option (Expr .bool))}
    (aligned : guards.length = effects.length) (none_ : guards.all Option.isNone = Bool.true)
    (env : EvalEnv) (state : LedgerState) : runEffectsWithEnv ctx effects env state =
      (observe ctx (effects.zip guards) env state).map fun run => (run.1, run.2.1) := by
  induction effects generalizing guards env state with
  | nil => rfl
  | cons effect effects ih =>
    cases guards with
    | nil => cases aligned
    | cons guard guards =>
      simp only [List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none] at none_
      obtain ⟨rfl, none_⟩ := none_
      have next := ih (by simpa using aligned) none_
      have first : runEffectsWithEnv ctx (effect :: effects) env state =
          (runEffectWithEnv ctx effect env state >>= fun frame =>
            runEffectsWithEnv ctx effects frame.1 frame.2) := by
        simp only [runEffectsWithEnv, List.foldlM_cons, Bind.bind, Except.bind]
      rw [first, List.zip_cons_cons]
      simp only [observe, advance_active, act_direct, Bind.bind, Except.bind]
      cases runEffectWithEnv ctx effect env state with
      | error _ => rfl
      | ok frame =>
        refine (next frame.1 frame.2).trans ?_
        dsimp only
        cases observe ctx (effects.zip guards) frame.1 frame.2 <;> rfl

/-- Running effects with aligned guards is observing them. -/
theorem effects_observe {effects : List Effect} {guards : List (Option (Expr .bool))}
    (aligned : guards.length = effects.length)
    (env : EvalEnv) (state : LedgerState) :
    runEffectsWithGuardsAndEnv ctx effects guards env state =
      (observe ctx (effects.zip guards) env state).map fun run => (run.1, run.2.1) := by
  cases mixed : guards.all Option.isNone
  case «true» =>
    unfold runEffectsWithGuardsAndEnv
    simp only [aligned, beq_self_eq_true, Bool.or_true, ite_true, mixed]
    exact unguarded_observe aligned mixed env state
  have loop := loop_observe (ctx := ctx) (before := []) aligned env state
  unfold runEffectsWithGuardsAndEnv
  simp only [aligned, beq_self_eq_true, Bool.or_true, ite_true, mixed, Bool.false_eq_true,
    ite_false]
  have again : (forIn effects.zipIdx (env, state) fun item (frame : EvalEnv × LedgerState) => do
      let (after, next) ← advance ctx frame.1 frame.2 item.1 (guards[item.2]?.getD none)
      pure (ForInStep.yield (after, next))) =
        (observe ctx (effects.zip guards) env state).map fun run => (run.1, run.2.1) := loop
  have last : (((observe ctx (effects.zip guards) env state).map fun run => (run.1, run.2.1)) >>=
      fun frame => pure (frame.1, frame.2)) =
        (observe ctx (effects.zip guards) env state).map fun run => (run.1, run.2.1) := by
    cases observe ctx (effects.zip guards) env state <;> rfl
  exact (congrArg (· >>= fun frame => pure (frame.1, frame.2)) again).trans last

/-- The facts about an entrypoint that let its effects be observed. -/
def observable (call : Entrypoint) : _root_.Bool :=
  call.effectGuards.length = call.effects.length &&
    (Disclosure.entrypoint call).toOption.isSome

/-- A source call runs the circuit, observes the effects and evaluates the returns. -/
theorem run_iff {call : Entrypoint} (ok : observable call = Bool.true) {env outputs : EvalEnv}
    {state next : LedgerState} : call.run ctx env state = .ok (outputs, next) ↔
      ∃ made last log returned, call.circuit.run ctx env = .ok made ∧
        observe ctx (call.effects.zip call.effectGuards) (made ++ env)
          (entering state) = .ok (last, next, log) ∧
        call.evalReturns ctx last = .ok returned ∧ outputs = made ++ returned := by
  simp only [observable, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at ok
  obtain ⟨aligned, disclosed⟩ := ok
  have effects := effects_observe (ctx := ctx) aligned
  unfold Entrypoint.run
  cases accepted : Disclosure.entrypoint call with
  | error _ => rw [accepted] at disclosed; cases disclosed
  | ok _ =>
    simp only [effects, Bind.bind, Except.bind, pure, Except.pure]
    constructor
    · intro ran
      cases one : call.circuit.run ctx env with
      | error _ => simp [one] at ran
      | ok made =>
        rw [one] at ran
        dsimp only at ran
        cases two : observe ctx (call.effects.zip call.effectGuards) (made ++ env)
            (entering state) with
        | error _ => simp [two, Except.map] at ran
        | ok run =>
          rw [two] at ran
          simp only [Except.map] at ran
          cases three : call.evalReturns ctx run.1 with
          | error _ => simp [three] at ran
          | ok returned =>
            rw [three] at ran
            cases ran
            exact ⟨made, run.1, run.2.2, returned, rfl, two, three, rfl⟩
    · rintro ⟨made, last, log, returned, one, two, three, rfl⟩
      simp only [one, two, three, Except.map]

end OpenZeppelinPort.ConfidentialTokenNative
