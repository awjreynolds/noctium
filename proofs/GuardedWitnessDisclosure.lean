import proofs.GuardedWitnessControl

namespace Noctium.GuardedWitnessDisclosure

open Lean Verification NativeRelation GuardedWitnessControl

inductive Phase where
  | amountRejected | tailRejected | completed
  deriving DecidableEq

structure Attempt where
  choice : _root_.Bool
  expected : Scalar
  amount : Scalar
  tail : Scalar

def phase (a : Attempt) : Phase :=
  if a.amount = a.expected then
    if a.tail = a.expected then .completed else .tailRejected
  else .amountRejected

/-- The observer receives names and the terminal success bit, excluding
reply values, return data, timing and protocol identifiers. -/
def callbacks (r : Result) := (r.1.map Prod.fst, r.2.isSome)

/-- This observer also sees the pending write at each callback. -/
def staged (r : Result) := (r.1, r.2.isSome)

def observe {α : Type} (projection : Result → α) (control : Json) (a : Attempt) :=
  (run control a.choice a.expected a.amount a.tail).map projection

private def trace (choice : _root_.Bool) (p : Phase) (x : Scalar) :=
  (if p = .amountRejected then early choice else full choice x, decide (p = .completed))

private theorem staged_eq (control : Json) (ok : checked control = Bool.true) (a : Attempt) :
    observe staged control a = some (trace a.choice (phase a) a.expected) := by
  unfold observe
  rw [schedule control ok]
  by_cases h : a.amount = a.expected <;> by_cases t : a.tail = a.expected <;>
    simp [staged, phase, trace, h, t]

private theorem callbacks_eq (control : Json) (ok : checked control = Bool.true) (a : Attempt) :
    observe callbacks control a =
      some ((trace a.choice (phase a) a.expected).1.map Prod.fst,
        (trace a.choice (phase a) a.expected).2) := by
  have eq := congrArg (Option.map fun r => (r.1.map Prod.fst, r.2)) (staged_eq control ok a)
  simpa [observe, callbacks, staged, Function.comp_def] using eq

theorem callbacks_iff (control : Json) (ok : checked control = Bool.true) (a b : Attempt) :
    observe callbacks control a = observe callbacks control b ↔
      a.choice = b.choice ∧ phase a = phase b := by
  rw [callbacks_eq control ok, callbacks_eq control ok]
  generalize phase a = p
  generalize phase b = q
  cases p <;> cases q <;> cases a.choice <;> cases b.choice <;>
    simp [trace, early, full]

theorem staged_iff (control : Json) (ok : checked control = Bool.true) (a b : Attempt) :
    observe staged control a = observe staged control b ↔
      a.choice = b.choice ∧ phase a = phase b ∧
        (phase a = .amountRejected ∨ a.expected = b.expected) := by
  rw [staged_eq control ok, staged_eq control ok]
  generalize phase a = p
  generalize phase b = q
  cases p <;> cases q <;> cases a.choice <;> cases b.choice <;>
    simp [trace, early, full]

/-- The local verifier uses zero binding and a fixed opening. No injectivity
assumption about the return commitment is needed: group one contains x. -/
def statement (commit : Scalar → Scalar) (x : Scalar) (groups : List (List Scalar)) :=
  zero :: commit x :: groups.flatten

def published (control call : Json) (hash : Hash) (commit : Scalar → Scalar)
    (a : Attempt) (fields : List Scalar) : Prop :=
  ∃ events value inputs program w groups,
    run control a.choice a.expected a.amount a.tail = some (events, some (value, inputs)) ∧
    GuardedWitnessRelation.decode call = .ok program ∧
    CircuitSatisfies hash program ⟨[a.expected], inputs⟩ w groups ∧
    fields = statement commit value groups

theorem published_iff (control call : Json) (ok : checked control = Bool.true)
    (relation : GuardedWitnessRelation.checked call = Bool.true)
    (hash : Hash) (commit : Scalar → Scalar) (a : Attempt) (fields : List Scalar) :
    published control call hash commit a fields ↔ phase a = .completed ∧
      fields = statement commit a.expected (GuardedWitnessRelation.groups a.expected) := by
  constructor
  · rintro ⟨events, value, inputs, program, w, groups, done, decoded, sat, rfl⟩
    obtain ⟨amount, tail, _, valueEq, _⟩ :=
      (completion_iff control ok a.choice a.expected a.amount a.tail value events inputs).mp done
    have same := ((GuardedWitnessRelation.decoded_iff call relation hash a.expected inputs groups).mp
      ⟨program, w, decoded, sat⟩).2
    simp [phase, amount, tail, valueEq, same]
  · rintro ⟨h, rfl⟩
    have good : a.amount = a.expected ∧ a.tail = a.expected := by
      unfold phase at h
      split at h
      · split at h
        · exact ⟨by assumption, by assumption⟩
        · contradiction
      · contradiction
    obtain ⟨program, w, decoded, sat⟩ :=
      (GuardedWitnessRelation.decoded_iff call relation hash a.expected
        (GuardedWitnessRelation.slots a.expected a.choice)
        (GuardedWitnessRelation.groups a.expected)).mpr ⟨⟨a.choice, rfl⟩, rfl⟩
    exact ⟨full a.choice a.expected, a.expected, _, program, w, _,
      (completion_iff control ok _ _ _ _ _ _ _).mpr ⟨good.1, good.2, rfl, rfl, rfl⟩,
      decoded, sat, rfl⟩

theorem same_statement_iff (control call : Json) (ok : checked control = Bool.true)
    (relation : GuardedWitnessRelation.checked call = Bool.true)
    (hash : Hash) (commit : Scalar → Scalar) (a b : Attempt) :
    (∃ fields, published control call hash commit a fields ∧
      published control call hash commit b fields) ↔
    phase a = .completed ∧ phase b = .completed ∧ a.expected = b.expected := by
  simp only [published_iff control call ok relation]
  constructor
  · rintro ⟨_, ⟨ha, rfl⟩, hb, eq⟩
    refine ⟨ha, hb, ?_⟩
    simp [statement, GuardedWitnessRelation.groups] at eq
    exact eq.2
  · rintro ⟨ha, hb, same⟩
    exact ⟨_, ⟨ha, rfl⟩, hb, by rw [same]⟩

end Noctium.GuardedWitnessDisclosure
