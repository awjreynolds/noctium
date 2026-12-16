import Noctium.Verification.GuardedRequireActivity

namespace Noctium.Verification.GenericStateGuardSoundness
open Backend ScalarNormalization GenericStateCheckedReadTrace

/-- The selected guarded requirement either succeeds when active or skips its
source condition when inactive. The emitted assertion uses totalization. -/
theorem accepted_requires_sound (state : List StateDecl)
    (entry : Entrypoint) (plan : Impact.Plan) (ctx : EvalContext) (env : EvalEnv)
    (ledger : LedgerState) (condition gate : Expr .bool) (index : Nat)
    (lowered : Impact.lower state entry = .ok plan)
    (scope : GuardedScalarReadEffects entry.effectGuards entry.effects.zipIdx)
    (noPagedMapWrites : MapWriteItemsDisjoint entry.pagedBindings entry.effects.zipIdx)
    (occurrence : (Effect.require condition, index) ∈ entry.effects.zipIdx)
    (selected : entry.effectGuards[index]?.getD none = some gate)
    (admitted : ScalarExpression condition)
    (modulus : ctx.modulus = Field.modulus)
    (asserts : ∀ assertion ∈ plan.guards, assertion.eval ctx env = .ok true) :
    runEffectsWithGuardsAndEnv ctx [.require condition] [some gate] env ledger =
      .ok (env, ledger) :=
  GuardedRequireActivity.lower_guarded_require_step_of_assertions state entry plan
    ctx env ledger condition gate index lowered scope noPagedMapWrites occurrence selected admitted
    modulus asserts

/-- When the selected gate is active, successful totalized assertions force the
original required condition to evaluate true. -/
theorem active_requires_true (state : List StateDecl)
    (entry : Entrypoint) (plan : Impact.Plan) (ctx : EvalContext) (env : EvalEnv)
    (ledger : LedgerState) (condition gate : Expr .bool) (index : Nat)
    (lowered : Impact.lower state entry = .ok plan)
    (scope : GuardedScalarReadEffects entry.effectGuards entry.effects.zipIdx)
    (noPagedMapWrites : MapWriteItemsDisjoint entry.pagedBindings entry.effects.zipIdx)
    (occurrence : (Effect.require condition, index) ∈ entry.effects.zipIdx)
    (selected : entry.effectGuards[index]?.getD none = some gate)
    (admitted : ScalarExpression condition)
    (modulus : ctx.modulus = Field.modulus)
    (asserts : ∀ assertion ∈ plan.guards, assertion.eval ctx env = .ok true)
    (active : gate.eval ctx env = .ok true) :
    condition.eval ctx env = .ok true := by
  have checked := accepted_requires_sound state entry plan ctx env ledger condition gate
    index lowered scope noPagedMapWrites occurrence selected admitted modulus asserts
  rw [GuardedRequireSemantics.run_guarded_require ctx env ledger gate condition true active]
    at checked
  change runEffectsWithEnv ctx [.require condition] env ledger = .ok (env, ledger) at checked
  rw [runEffectsWithEnv_singleton_no_writeTarget ctx (.require condition) env ledger rfl] at checked
  cases evaluated : condition.eval ctx env with
  | error message => simp [runEffectWithEnv, evaluated, Bind.bind, Except.bind] at checked
  | ok value =>
    cases value with
    | false => simp [runEffectWithEnv, evaluated, Bind.bind, Except.bind] at checked
    | true => rfl

end Noctium.Verification.GenericStateGuardSoundness
