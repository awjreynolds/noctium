import tests.GuardedWitness

namespace Noctium.GuardedWitnessSource

def claim : Entrypoint := GuardedWitness.entrypoints[0]'(by decide)

/-- Slot order is the flag, yes amount and tail, then no amount and tail.
The inactive branch uses two canonical zeros. -/
def inputs (x : Nat) (choice : _root_.Bool) : EvalEnv :=
  let yes := if choice then x else 0
  let no := if choice then 0 else x
  [("expected", .native x), ("$helper1", .bool choice),
   ("$helper4", .native yes), ("$helper9", .native yes),
   ("$helper12", .native no), ("$helper16", .native no)]

def state (total : Nat) : LedgerState := { cells := [("total", .native total)] }

private theorem circuit_run (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (x : Nat) (choice : _root_.Bool) (canonical : x < Field.modulus) :
    guardedWitnessValues.run ctx (inputs x choice) = .ok [("result", .native x)] := by
  have valid : guardedWitnessValues.validate (evaluationCapabilities ctx) = .ok () := by
    unfold evaluationCapabilities
    rw [modulus]
    with_unfolding_all rfl
  have zero : 0 < Field.modulus := by decide
  unfold Circuit.run
  rw [valid]
  cases choice <;>
    simp! [guardedWitnessValues, inputs, uniqueNames, Value.as, Value.pack, Expr.eval, canonical_eq,
      modulus, canonical, zero, Nat.ne_of_gt zero, Nat.not_le.mpr canonical,
      sameValue_native_eq, runConstraints, Except.pure, Except.bind, Bind.bind, Pure.pure,
      show ["expected", "$helper1", "$helper4", "$helper9", "$helper12", "$helper16"].eraseDups.length
        = 6 by decide]

/-- Both choices return the expected value and overwrite the public total.
The host's private journal is outside this source entrypoint evaluator. -/
theorem claim_run (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (x total : Nat) (choice : _root_.Bool) (canonical : x < Field.modulus) :
    claim.run ctx (inputs x choice) (state total) =
      .ok ([("result", .native x), ("observed", .native x)], state x) := by
  have disclosed : Disclosure.entrypoint claim = .ok () := by with_unfolding_all rfl
  have success : claim.circuit.run ctx (inputs x choice) = .ok [("result", .native x)] :=
    circuit_run ctx modulus x choice canonical
  have effect : runEffectsWithGuardsAndEnv
      {ctx with pagedBindings := claim.pagedBindings, pagedBindingsV2 := claim.pagedBindingsV2}
      claim.effects claim.effectGuards (("result", .native x) :: inputs x choice) (state total) =
      .ok (("result", .native x) :: inputs x choice, state x) := by
    simp! [claim, GuardedWitness, state, runEffectsWithGuardsAndEnv, runEffectsWithEnv,
      runEffectWithEnv, Expr.eval, Value.as, Value.pack, canonical_eq, modulus, canonical,
      Nat.not_le.mpr canonical, Except.pure, Except.bind, Bind.bind, Pure.pure]
    rfl
  unfold Entrypoint.run
  rw [disclosed, success]
  simp only [Except.pure, Except.bind, Bind.bind, Pure.pure, List.cons_append, List.nil_append]
  simp only [state] at effect ⊢
  rw [effect]
  simp! [claim, GuardedWitness, Entrypoint.evalReturns, Expr.eval, Value.as, Value.pack,
    canonical_eq, modulus, canonical, Nat.not_le.mpr canonical, Except.pure, Except.bind,
    Bind.bind, Pure.pure]

end Noctium.GuardedWitnessSource
