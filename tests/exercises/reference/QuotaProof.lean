import Quota

namespace QuotaProof
open Noctium Terms Verification

def take : Entrypoint := Quota.entrypoints[0]'(by decide)

def state (left : Nat) : LedgerState := { cells := [("left", .uint most left)] }

theorem takes_twelve : calleeStep testContext take ⟨[], 5, 12⟩ (state 42) = some (state 30) := by
  with_unfolding_all rfl

private theorem disclosed : Disclosure.entrypoint take = .ok () := by with_unfolding_all rfl

private theorem width {ctx : EvalContext} (admitted : Admitted ctx) {value : Nat}
    (bound : value ≤ most) : ¬ 4294967295 < value ∧ ¬ ctx.modulus ≤ value := by
  have field : 4294967295 < ctx.modulus := by rw [admitted.modulus]; decide
  have bound : value ≤ 4294967295 := bound
  omega

private theorem circuit_ok {ctx : EvalContext} (admitted : Admitted ctx) {count : Nat}
    (bound : count ≤ most) :
    take.circuit.run ctx [("count", .uint most count)] = .ok [] := by
  have validated : take.circuit.validate (evaluationCapabilities ctx) = .ok () := by
    unfold evaluationCapabilities
    rw [admitted.modulus]
    with_unfolding_all rfl
  unfold Circuit.run
  rw [validated]
  simp! [take, Quota, takeInputs, uniqueNames, Value.as, canonical_eq, width admitted bound,
    show ¬ ScalarPolicy.maxUint < 4294967295 by decide, runConstraints,
    show ["count"].eraseDups.length = 1 by decide, Except.pure, Except.bind, Bind.bind, Pure.pure]

private theorem effects_result {ctx : EvalContext} (admitted : Admitted ctx) {count left : Nat}
    (countOk : count ≤ most) (leftOk : left ≤ most) :
    (runEffectsWithGuardsAndEnv ctx take.effects take.effectGuards
      [("count", .uint most count)] (state left)).map Prod.snd =
      if left < count then .error "unsigned subtraction underflow"
      else .ok (state (left - count)) := by
  have unguarded : ∀ env ledger,
      runEffectsWithGuardsAndEnv ctx take.effects take.effectGuards env ledger =
        runEffectsWithEnv ctx take.effects env ledger := by intros; rfl
  rw [unguarded]
  have done : ∀ env state, runEffectsWithEnv ctx [] env state = .ok (env, state) := by
    intros; rfl
  have countWidth := width admitted countOk
  have leftWidth := width admitted leftOk
  have restWidth := width admitted (Nat.le_trans (Nat.sub_le left count) leftOk)
  by_cases short : left < count <;>
    simp! [take, Quota, state, SourceEffects.runEffectsWithEnv_cons_unpaged ctx admitted.legacy
        admitted.v2, done, runEffectWithEnv, Expr.eval, Value.as, Value.pack, canonical_eq,
      countWidth, leftWidth, restWidth, Nat.not_le.mp restWidth.2,
      show ¬ ScalarPolicy.maxUint < 4294967295 by decide,
      show 4294967295 ≤ ScalarPolicy.maxUint by decide,
      updateAssoc, admitted.legacy, admitted.v2, Except.pure, Except.bind, Bind.bind, Pure.pure,
      Except.map, short]
  · rfl
  · rw [ite_eq_left (by omega : left ≤ 4294967295 + count)]
    rfl

theorem sound (ctx : EvalContext) (call : Call) (left : Nat) (after : LedgerState)
    (admitted : Admitted ctx) (canonical : Canonical call) (leftOk : left ≤ most)
    (ran : calleeStep ctx take call (state left) = some after) :
    call.count ≤ left ∧ after = state (left - call.count) := by
  let bound := {ctx with
    pagedBindings := take.pagedBindings
    pagedBindingsV2 := take.pagedBindingsV2}
  have effects := effects_result (ctx := bound) ⟨admitted.modulus, rfl, rfl⟩ canonical.count leftOk
  unfold calleeStep Entrypoint.run at ran
  rw [disclosed, circuit_ok admitted canonical.count] at ran
  change ((do
      let (_, next) ← runEffectsWithGuardsAndEnv bound take.effects take.effectGuards
        [("count", .uint most call.count)] (state left)
      pure ([], next)) : Except String (EvalEnv × LedgerState)).toOption.map Prod.snd =
    some after at ran
  cases frame : runEffectsWithGuardsAndEnv bound take.effects take.effectGuards
      [("count", .uint most call.count)] (state left) with
  | error message =>
    simp [frame, Bind.bind, Except.bind, Except.toOption] at ran
  | ok result =>
    rw [frame] at effects
    by_cases short : left < call.count
    · simp [short, Except.map] at effects
    · simp [short, Except.map] at effects
      simp [frame, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.toOption] at ran
      exact ⟨Nat.not_lt.mp short, ran.symm.trans effects⟩

def certified : CertifiedCallee := ⟨take, state, sound⟩

end QuotaProof
