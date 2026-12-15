import Noctium.Verification.SourceEffects

namespace Noctium.Verification.GuardedWriteSourceStep

/-- An active guarded Cell write follows the ordinary production source step,
including the same evaluation and state errors. -/
theorem run_active_writeCell (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) (name : String) {ty : Ty} (value : Expr ty)
    (unbound : ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages)
    (v2Unbound : ∀ binding ∈ ctx.pagedBindingsV2,
      binding.names.contains name = false)
    (guard : Expr .bool) (active : guard.eval ctx env = .ok true) :
    runEffectsWithGuardsAndEnv ctx [.writeCell name ty value] [some guard] env state =
      SourceEffects.step ctx (.writeCell name ty value) (env, state) := by
  rw [runEffectsWithGuardsAndEnv_singleton_active_writeCell
    ctx env state name ty value guard unbound v2Unbound active]
  rw [SourceEffects.step]
  rw [runEffectsWithEnv_singleton_unbound_writeTarget ctx
    (.writeCell name ty value) env state name rfl unbound v2Unbound]

/-- An inactive guarded Cell write leaves the source frame untouched. The
write value is not evaluated, and the target cell need not exist. -/
theorem run_inactive_writeCell (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) (name : String) {ty : Ty} (value : Expr ty)
    (notPagedMap : (ctx.pagedBindings.any fun binding => binding.pages == name) = false)
    (guard : Expr .bool) (inactive : guard.eval ctx env = .ok false) :
    runEffectsWithGuardsAndEnv ctx [.writeCell name ty value] [some guard] env state =
      .ok (env, state) := by
  exact runEffectsWithGuardsAndEnv_singleton_inactive_writeCell
    ctx env state name ty value guard notPagedMap inactive

/-- An active guarded Map write follows the ordinary production source step,
including failures while evaluating either operand or accessing the map. -/
theorem run_active_writeMap (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) (name : String) {keyTy valueTy : Ty}
    (key : Expr keyTy) (value : Expr valueTy)
    (unbound : ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages)
    (v2Unbound : ∀ binding ∈ ctx.pagedBindingsV2,
      binding.names.contains name = false)
    (guard : Expr .bool)
    (active : guard.eval ctx env = .ok true) :
    runEffectsWithGuardsAndEnv ctx
        [.writeMap name keyTy valueTy key value] [some guard] env state =
      SourceEffects.step ctx (.writeMap name keyTy valueTy key value) (env, state) := by
  rw [runEffectsWithGuardsAndEnv_singleton_active_writeMap
    ctx env state name keyTy valueTy key value guard unbound v2Unbound active]
  rw [SourceEffects.step]
  rw [runEffectsWithEnv_singleton_unbound_writeTarget ctx
    (.writeMap name keyTy valueTy key value) env state name rfl unbound v2Unbound]

/-- An inactive guarded Map write leaves the source frame untouched. Neither
the key nor the value is evaluated, and the target map need not exist. -/
theorem run_inactive_writeMap (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) (name : String) {keyTy valueTy : Ty}
    (key : Expr keyTy) (value : Expr valueTy) (guard : Expr .bool)
    (notPagedMap : (ctx.pagedBindings.any fun binding => binding.pages == name) = false)
    (inactive : guard.eval ctx env = .ok false) :
    runEffectsWithGuardsAndEnv ctx
        [.writeMap name keyTy valueTy key value] [some guard] env state =
      .ok (env, state) := by
  exact runEffectsWithGuardsAndEnv_singleton_inactive_writeMap
    ctx env state name keyTy valueTy key value guard notPagedMap inactive

end Noctium.Verification.GuardedWriteSourceStep
