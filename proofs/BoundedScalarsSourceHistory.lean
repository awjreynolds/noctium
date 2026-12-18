import proofs.BoundedScalarsVerification

/-! A sequence of canonical calls through the registered source entrypoint.
A refusal records the source error and retains the last successful state.
This is a source evaluator result. -/
namespace Noctium.BoundedScalarsSourceHistory

open BoundedScalarsVerification

structure Call where
  input : Inputs
  expected : input.expected ≤ 510
  left : input.left ≤ 255
  right : input.right ≤ 255

/-- The source evaluator supplies each decision and the next state. An
acceptance records the requested public amount, whose exact write is
established by `apply_success_iff` below. -/
def replay : List Call → LedgerState → List (Except String Nat) × LedgerState
  | [], before => ([], before)
  | call :: calls, before =>
    match applyEntry.run context (inputEnvironment call.input) before with
    | .error reason =>
      let (rest, final) := replay calls before
      (.error reason :: rest, final)
    | .ok (_, after) =>
      let (rest, final) := replay calls after
      (.ok call.input.expected :: rest, final)

def writes (results : List (Except String Nat)) : List Nat :=
  results.filterMap Except.toOption

/-- A positive total is absorbing. A history from zero accepts any number of
zero writes followed by at most one positive write. The terminal source
state is exactly the last accepted total. -/
def Shape (total : Nat) (results : List Nat) (final : LedgerState) : Prop :=
  if total = 0 then
    (∃ count, results = List.replicate count 0 ∧ final = state 0) ∨
    (∃ count amount, 0 < amount ∧ amount ≤ 510 ∧
      results = List.replicate count 0 ++ [amount] ∧ final = state amount)
  else results = [] ∧ final = state total

theorem history (calls : List Call) (total : Nat) (bounded : total ≤ 510) :
    Shape total (writes (replay calls (state total)).1) (replay calls (state total)).2 := by
  induction calls generalizing total with
  | nil =>
    by_cases zero : total = 0
    · subst total
      exact Or.inl ⟨0, rfl, rfl⟩
    · simp [Shape, replay, writes, zero]
  | cons call rest ih =>
    cases result : applyEntry.run context (inputEnvironment call.input) (state total) with
    | error reason =>
      simpa only [replay, result, writes, List.filterMap_cons, Except.toOption] using ih total bounded
    | ok pair =>
      obtain ⟨outputs, after⟩ := pair
      obtain ⟨_, zero, _, successor⟩ :=
        (apply_success_iff call.input total outputs after bounded call.expected call.left call.right).mp result
      subst total after
      simp only [replay, result, Shape, writes, List.filterMap_cons, Except.toOption]
      by_cases zero : call.input.expected = 0
      · have tail := ih call.input.expected call.expected
        simp only [Shape, zero, writes] at tail ⊢
        rcases tail with ⟨count, values, stateEq⟩ | ⟨count, value, positive, bound, values, stateEq⟩
        · exact Or.inl ⟨count + 1, by rw [values, List.replicate_succ], stateEq⟩
        · exact Or.inr ⟨count + 1, value, positive, bound,
            by rw [values, List.replicate_succ, List.cons_append], stateEq⟩
      · have tail := ih call.input.expected call.expected
        simp only [Shape, zero, ite_false, writes] at tail
        exact Or.inr ⟨0, call.input.expected, Nat.pos_of_ne_zero zero, call.expected,
          by rw [tail.1]; rfl, tail.2⟩

/-- Every later call refuses once the source state contains a positive total. -/
theorem freezes_after_positive (calls : List Call) (prior : Nat)
    (positive : 0 < prior) (bounded : prior ≤ 510) :
    (replay calls (state prior)).2 = state prior ∧
    ∀ outcome ∈ (replay calls (state prior)).1, ∃ reason, outcome = .error reason := by
  have stopped := history calls prior bounded
  simp only [Shape, Nat.ne_of_gt positive, ite_false] at stopped
  refine ⟨stopped.2, ?_⟩
  intro outcome inTrace
  cases outcome with
  | error reason => exact ⟨reason, rfl⟩
  | ok amount =>
    have found : amount ∈ writes (replay calls (state prior)).1 := by
      apply List.mem_filterMap.mpr
      exact ⟨.ok amount, inTrace, rfl⟩
    rw [stopped.1] at found
    contradiction

private def sample (expected left right : Nat)
    (he : expected ≤ 510 := by decide) (hl : left ≤ 255 := by decide) (hr : right ≤ 255 := by decide) :
    Call := ⟨⟨expected, left, right⟩, he, hl, hr⟩

example :
    let result := replay [sample 0 0 0, sample 2 1 0, sample 0 0 0, sample 3 1 2, sample 0 0 0] (state 0)
    writes result.1 = [0, 0, 3] ∧ result.2 = state 3 ∧
      result.1.getLast? = some (.error "state transition guard failed") := by
  exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

#print axioms history
#print axioms freezes_after_positive

end Noctium.BoundedScalarsSourceHistory
