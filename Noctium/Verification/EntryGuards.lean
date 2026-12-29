import Noctium.Verification.EntryRun

namespace Noctium.Verification.Entry

variable {ctx : EvalContext} {env next : EvalEnv} {state after : LedgerState}

private theorem decided {condition : Expr .bool}
    {run active : Except String (EvalEnv × LedgerState)} {idle : EvalEnv × LedgerState}
    (failed : ∀ message, condition.eval ctx env = .error message → run = .error message)
    (on : condition.eval ctx env = .ok true → run = active)
    (off : condition.eval ctx env = .ok false → run = .ok idle)
    (ran : run = .ok (next, after)) :
    ∃ chosen, condition.eval ctx env = .ok chosen ∧ (chosen = true → active = .ok (next, after)) ∧
      (chosen = false → idle.1 = next ∧ idle.2 = after) := by
  cases held : condition.eval ctx env with
  | error message => rw [failed _ held] at ran; cases ran
  | ok chosen =>
    cases chosen with
    | false =>
      rw [off held] at ran
      cases ran
      exact ⟨false, rfl, nofun, fun _ => ⟨rfl, rfl⟩⟩
    | true => exact ⟨true, rfl, fun _ => (on held).symm.trans ran, nofun⟩

@[entry_rule] theorem guard_require {condition required : Expr .bool}
    (ran : runEffectsWithGuardsAndEnv ctx [.require required] [some condition] env state =
      .ok (next, after)) :
    ∃ chosen, condition.eval ctx env = .ok chosen ∧
      (chosen = true →
        runEffectWithEnv ctx (.require required) env state = .ok (next, after)) ∧
      (chosen = false → env = next ∧ state = after) :=
  decided (idle := (env, state))
    (fun _ => runEffectsWithGuardsAndEnv_singleton_guard_error_require _ _ _ _ _ _)
    (runEffectsWithGuardsAndEnv_singleton_active_require _ _ _ _ _)
    (runEffectsWithGuardsAndEnv_singleton_inactive_require _ _ _ _ _) ran

@[entry_rule] theorem guard_writeCell {condition : Expr .bool} {name : String} {ty : Ty}
    {written : Expr ty}
    (ran : runEffectsWithGuardsAndEnv ctx [.writeCell name ty written] [some condition] env
      state = .ok (next, after)) :
    ∃ chosen, condition.eval ctx env = .ok chosen ∧
      (chosen = true →
        runEffectWithEnv ctx (.writeCell name ty written) env state = .ok (next, after)) ∧
      (chosen = false → env = next ∧ state = after) :=
  decided (idle := (env, state))
    (fun _ => runEffectsWithGuardsAndEnv_singleton_guard_error_writeCell _ _ _ _ _ _ _ _)
    (runEffectsWithGuardsAndEnv_singleton_active_writeCell _ _ _ _ _ _ _)
    (runEffectsWithGuardsAndEnv_singleton_inactive_writeCell _ _ _ _ _ _ _) ran

@[entry_rule] theorem guard_writeMap {condition : Expr .bool} {name : String} {keyTy ty : Ty}
    {key : Expr keyTy} {written : Expr ty}
    (ran : runEffectsWithGuardsAndEnv ctx [.writeMap name keyTy ty key written] [some condition]
      env state = .ok (next, after)) :
    ∃ chosen, condition.eval ctx env = .ok chosen ∧
      (chosen = true → runEffectWithEnv ctx (.writeMap name keyTy ty key written) env state =
        .ok (next, after)) ∧
      (chosen = false → env = next ∧ state = after) :=
  decided (idle := (env, state))
    (fun _ => runEffectsWithGuardsAndEnv_singleton_guard_error_writeMap _ _ _ _ _ _ _ _ _ _)
    (runEffectsWithGuardsAndEnv_singleton_active_writeMap _ _ _ _ _ _ _ _ _)
    (runEffectsWithGuardsAndEnv_singleton_inactive_writeMap _ _ _ _ _ _ _ _ _) ran

@[entry_rule] theorem guard_readCell {condition : Expr .bool} {name destination : String} {ty : Ty}
    (small : defaultValue ty = .ok (Value.pack ty (defaultDenote ty)))
    (ran : runEffectsWithGuardsAndEnv ctx [.readCell name destination ty] [some condition] env
      state = .ok (next, after)) :
    ∃ chosen, condition.eval ctx env = .ok chosen ∧
      (chosen = true →
        runEffectWithEnv ctx (.readCell name destination ty) env state = .ok (next, after)) ∧
      (chosen = false → (destination, Value.pack ty (defaultDenote ty)) :: env = next ∧
        state = after) :=
  decided (idle := ((destination, Value.pack ty (defaultDenote ty)) :: env, state))
    (fun _ => runEffectsWithGuardsAndEnv_singleton_guard_error_readCell _ _ _ _ _ _ _ _)
    (runEffectsWithGuardsAndEnv_singleton_active_readCell _ _ _ _ _ _ _)
    (fun off => runEffectsWithGuardsAndEnv_singleton_inactive_readCell _ _ _ _ _ _ _ off small)
    ran

@[entry_rule] theorem guard_readMap {condition : Expr .bool} {name destination : String}
    {keyTy ty : Ty} {key : Expr keyTy}
    (small : defaultValue ty = .ok (Value.pack ty (defaultDenote ty)))
    (ran : runEffectsWithGuardsAndEnv ctx [.readMap name destination keyTy ty key]
      [some condition] env state = .ok (next, after)) :
    ∃ chosen, condition.eval ctx env = .ok chosen ∧
      (chosen = true → runEffectWithEnv ctx (.readMap name destination keyTy ty key) env state =
        .ok (next, after)) ∧
      (chosen = false → (destination, Value.pack ty (defaultDenote ty)) :: env = next ∧
        state = after) :=
  decided (idle := ((destination, Value.pack ty (defaultDenote ty)) :: env, state))
    (fun _ => runEffectsWithGuardsAndEnv_singleton_guard_error_readMap _ _ _ _ _ _ _ _ _ _)
    (runEffectsWithGuardsAndEnv_singleton_active_readMap _ _ _ _ _ _ _ _ _)
    (fun off => runEffectsWithGuardsAndEnv_singleton_inactive_readMap _ _ _ _ _ _ _ _ _ off small)
    ran

theorem either (value : Bool) : value = false ∨ value = true := by
  cases value <;> simp

theorem either_readCell {name destination : String} {ty : Ty} {chosen : Bool}
    (on : chosen = true →
      runEffectWithEnv ctx (.readCell name destination ty) env state = .ok (next, after))
    (off : chosen = false → (destination, Value.pack ty (defaultDenote ty)) :: env = next ∧
      state = after) :
    ∃ value, (destination, Value.pack ty value) :: env = next ∧ state = after ∧
      (chosen = true → state.cells.lookup name = some (Value.pack ty value)) ∧
      (chosen = true → Fits ctx ty value) ∧ (chosen = false → value = defaultDenote ty) := by
  cases chosen with
  | false => exact ⟨_, (off rfl).1, (off rfl).2, nofun, nofun, fun _ => rfl⟩
  | true =>
    obtain ⟨value, made, same, stored, fits⟩ := effect_readCell (on rfl)
    exact ⟨value, made, same, fun _ => stored, fun _ => fits, nofun⟩

theorem either_readMap {name destination : String} {keyTy ty : Ty} {key : Expr keyTy}
    {chosen : Bool} {place : keyTy.Denote} {entries : List (Value × Value)}
    (known : key.eval ctx env = .ok place) (stored : state.maps.lookup name = some entries)
    (on : chosen = true →
      runEffectWithEnv ctx (.readMap name destination keyTy ty key) env state = .ok (next, after))
    (off : chosen = false → (destination, Value.pack ty (defaultDenote ty)) :: env = next ∧
      state = after) :
    ∃ value, (destination, Value.pack ty value) :: env = next ∧ state = after ∧
      (chosen = true → entries.lookup (Value.pack keyTy place) = some (Value.pack ty value)) ∧
      (chosen = true → Fits ctx ty value) ∧ (chosen = false → value = defaultDenote ty) := by
  cases chosen with
  | false => exact ⟨_, (off rfl).1, (off rfl).2, nofun, nofun, fun _ => rfl⟩
  | true =>
    obtain ⟨value, made, same, other, evaluated, _, held, found, fits⟩ := effect_readMap (on rfl)
    cases Except.ok.inj (known.symm.trans evaluated)
    cases Option.some.inj (stored.symm.trans held)
    exact ⟨value, made, same, fun _ => found, fun _ => fits, nofun⟩

end Noctium.Verification.Entry
