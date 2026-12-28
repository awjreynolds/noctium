import Noctium.Backend.Impact.GuardedEffects

namespace Noctium.Backend.Impact

/-- Lower ordered effects while keeping optional activity guards aligned with
each emitted opcode group, and record the exclusive operation end after each
source effect. -/
def appendEffectsGuardedWithBoundaries (state : List StateDecl) (effects : List Effect)
    (guards : List (Option (Expr .bool))) (initial : Plan) :
    Except String (Plan × List Nat) := do
  unless guards.isEmpty || guards.length == effects.length do
    throw "effect guard metadata length mismatch"
  let mut plan := initial
  let mut boundaries := []
  for (effect, index) in effects.zipIdx do
    plan ← appendEffectWithActivity state effect (guards[index]?.getD none) plan
    boundaries := plan.operations.length :: boundaries
  pure (plan, boundaries.reverse)

/-- Every accepted source effect extends the preceding plan under its actual
activity guard and records the resulting exclusive operation offset. -/
inductive GuardedEffectTrace (state : List StateDecl) (guards : List (Option (Expr .bool))) :
    List (Effect × Nat) → Plan → Plan → List Nat → Prop where
  | nil (plan) : GuardedEffectTrace state guards [] plan plan []
  | cons {item rest before next result offsets}
      (step : appendEffectWithActivity state item.1 (guards[item.2]?.getD none) before = .ok next)
      (tail : GuardedEffectTrace state guards rest next result offsets) :
      GuardedEffectTrace state guards (item :: rest) before result
        (next.operations.length :: offsets)

private theorem guardedLoop_trace (state : List StateDecl)
    (guards : List (Option (Expr .bool))) (items : List (Effect × Nat))
    (initial result : Plan) (before after : List Nat)
    (accepted : forIn items (initial, before)
      (fun (item : Effect × Nat) (current : Plan × List Nat) => do
        let next ← appendEffectWithActivity state item.1
          (guards[item.2]?.getD none) current.1
        pure (ForInStep.yield (next, next.operations.length :: current.2))) =
          .ok (result, after)) :
    ∃ offsets, after = offsets.reverse ++ before ∧
      GuardedEffectTrace state guards items initial result offsets := by
  induction items generalizing initial result before after with
  | nil =>
    simp only [List.forIn_nil] at accepted
    cases Except.ok.inj accepted
    exact ⟨[], by simp, .nil _⟩
  | cons item rest ih =>
    rw [List.forIn_cons] at accepted
    simp only [bind, Except.bind] at accepted
    cases first : appendEffectWithActivity state item.1
        (guards[item.2]?.getD none) initial with
    | error message => simp [first] at accepted
    | ok next =>
      simp only [first] at accepted
      obtain ⟨offsets, afterEq, tail⟩ := ih next result
        (next.operations.length :: before) after accepted
      exact ⟨next.operations.length :: offsets,
        by simpa [List.reverse_cons, List.append_assoc] using afterEq,
        .cons first tail⟩

/-- Successful production lowering preserves the exact ordered source effects,
guards, intermediate plans and offsets of the guarded append loop. -/
theorem appendEffectsGuardedWithBoundaries_trace (state : List StateDecl)
    (effects : List Effect) (guards : List (Option (Expr .bool)))
    (initial result : Plan) (boundaries : List Nat)
    (accepted : appendEffectsGuardedWithBoundaries state effects guards initial =
      .ok (result, boundaries)) :
    GuardedEffectTrace state guards effects.zipIdx initial result boundaries := by
  unfold appendEffectsGuardedWithBoundaries at accepted
  split at accepted
  · let step := fun (item : Effect × Nat) (current : Plan × List Nat) => do
      let next ← appendEffectWithActivity state item.1
        (guards[item.2]?.getD none) current.1
      pure (ForInStep.yield (next, next.operations.length :: current.2))
    change (forIn effects.zipIdx (initial, []) step).map
      (fun current => (current.1, current.2.reverse)) = .ok (result, boundaries) at accepted
    cases loop : forIn effects.zipIdx (initial, []) step with
    | error message => simp [loop, Except.map] at accepted
    | ok current =>
      have mapped : (Except.ok (current.1, current.2.reverse) :
          Except String (Plan × List Nat)) = .ok (result, boundaries) := by
        simpa [loop, Except.map] using accepted
      have outputEq := Except.ok.inj mapped
      obtain ⟨offsets, afterEq, trace⟩ := guardedLoop_trace state guards effects.zipIdx
        initial current.1 [] current.2 loop
      rw [← (Prod.mk.inj outputEq).1, ← (Prod.mk.inj outputEq).2, afterEq]
      simpa using trace
  · simp [bind, Except.bind] at accepted

private theorem GuardedEffectTrace.count
    (trace : GuardedEffectTrace state guards items initial result offsets) :
    offsets.length = items.length := by
  induction trace with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem GuardedEffectTrace.lastOffset
    (trace : GuardedEffectTrace state guards items initial result offsets)
    (nonempty : items ≠ []) : offsets.reverse.head? = some result.operations.length := by
  induction trace with
  | nil => contradiction
  | @cons item rest before next result offsets _ tail ih =>
    cases rest with
    | nil => cases tail; rfl
    | cons head rest =>
      have endMatches := ih (by simp)
      simp [List.reverse_cons, List.head?_append, endMatches]

/-- Successful guarded lowering records exactly one exclusive end offset for
each source effect, including effects that emit no operations. -/
theorem appendEffectsGuardedWithBoundaries_count (state : List StateDecl)
    (effects : List Effect) (guards : List (Option (Expr .bool)))
    (initial result : Plan) (boundaries : List Nat)
    (accepted : appendEffectsGuardedWithBoundaries state effects guards
      initial = .ok (result, boundaries)) :
    boundaries.length = effects.length := by
  simpa using (appendEffectsGuardedWithBoundaries_trace state effects guards
    initial result boundaries accepted).count

/-- The last returned offset is the operation length after the final source
effect. Equal offsets are valid when an effect emits no operations. -/
theorem appendEffectsGuardedWithBoundaries_lastOffset (state : List StateDecl)
    (effects : List Effect) (guards : List (Option (Expr .bool)))
    (initial result : Plan) (boundaries : List Nat)
    (accepted : appendEffectsGuardedWithBoundaries state effects guards
      initial = .ok (result, boundaries)) (nonempty : effects ≠ []) :
    boundaries.reverse.head? = some result.operations.length :=
  (appendEffectsGuardedWithBoundaries_trace state effects guards initial result boundaries
    accepted).lastOffset (by cases effects <;> simp_all)

/-- Lower ordered effects while keeping optional activity guards aligned with
each emitted opcode group. -/
def appendEffectsGuarded (state : List StateDecl) (effects : List Effect)
    (guards : List (Option (Expr .bool))) (initial : Plan) : Except String Plan :=
  (appendEffectsGuardedWithBoundaries state effects guards initial).map Prod.fst

end Noctium.Backend.Impact
