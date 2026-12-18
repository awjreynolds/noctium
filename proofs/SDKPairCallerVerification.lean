import proofs.SDKPairCallerPolicy

namespace Noctium.SDKPairCallerVerification

open SDKPairComposition

theorem evaluation (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (f : Forward) (route : List Nat) (ok : Address route) :
    evaluate ctx f route = claim ctx route operation f.fields := by
  unfold evaluate
  rw [caller_run ctx modulus f]
  change (runEffectWithEnv ctx caller.effects[0] f.env (routeState route) >>= _) = _
  rw [route_read ctx f route ok]
  exact inspect_caller ctx modulus f route ok

theorem accepted (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (f : Forward) (route : List Nat) (ok : Address route) (target op : List Nat) (digest : Nat) :
    evaluate ctx f route = .ok (target, op, digest) ↔
      target = route ∧ op = operation ∧ ctx.transientHash f.fields = .ok digest ∧
      digest < Field.modulus := by
  rw [evaluation ctx modulus f route ok]
  unfold claim
  cases ctx.transientHash f.fields with
  | error _ => simp [Bind.bind, Except.bind]
  | ok value =>
    by_cases h : value < Field.modulus
    · simp [Bind.bind, Except.bind, Pure.pure, Except.pure, modulus, Nat.not_le_of_lt h,
        eq_comm]
      intro _ _
      rintro rfl
      exact h
    · simp [Bind.bind, Except.bind, Pure.pure, Except.pure, modulus, Nat.le_of_not_lt h]
      rintro _ _ rfl
      exact Nat.le_of_not_lt h

theorem dispatch_rejected (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (f : Forward) (route : List Nat) (ok : Address route) :
    caller.run ctx f.env (routeState route) =
      .error "reference evaluator does not execute cross-contract claims" := by
  have disclosed : Disclosure.entrypoint caller = .ok () := by with_unfolding_all rfl
  unfold Entrypoint.run
  rw [disclosed, caller_run ctx modulus f]
  let boundCtx := {ctx with pagedBindings := caller.pagedBindings, pagedBindingsV2 := caller.pagedBindingsV2}
  change ((runEffectWithEnv boundCtx caller.effects[0] f.env (routeState route) >>= _) >>= _) = _
  rw [route_read boundCtx f route ok]
  rfl

theorem functional : Functional := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro ctx modulus f route ok
  exact ⟨evaluation ctx modulus f route ok, accepted ctx modulus f route ok,
    dispatch_rejected ctx modulus f route ok⟩

theorem privacy : Privacy := by
  rintro ctx modulus route ok left right ⟨target, op, x⟩ ⟨other, selector, y⟩ first second
  obtain ⟨rfl, rfl, hashed, _⟩ := (accepted ctx modulus left route ok target op x).mp first
  obtain ⟨rfl, rfl, hashed', _⟩ := (accepted ctx modulus right target ok other selector y).mp second
  simp [release, hashed, hashed', Except.toOption]

end Noctium.SDKPairCallerVerification
