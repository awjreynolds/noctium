import tests.MapCounter

/-! Source semantics only. The SDK must supply the declared frame and commit
the successful state once. No claim about native encoding or finality. -/
namespace Noctium.SDKMapCounter

def advance := NoctiumExamples.PrivateStateCounter.entrypoints[0]

abbrev Entries := List (Value × Value)

def mark (expected : Nat) (entries : Entries) : Entries :=
  updateAssoc (.native expected) (.bool Bool.true) entries

theorem lookup_mark (expected probe : Nat) (entries : Entries) :
    (mark expected entries).lookup (.native probe) =
      if probe = expected then some (.bool Bool.true) else entries.lookup (.native probe) := by
  have eq (i j : Nat) : (Value.native i == Value.native j) = (i == j) := by rfl
  unfold mark updateAssoc
  rw [List.lookup_cons, eq]
  by_cases same : probe = expected
  · simp [same]
  simp only [beq_eq_false_iff_ne.mpr same, ite_eq_right same]
  induction entries with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨key, value⟩
    simp only [List.filter_cons]
    split
    · simp only [List.lookup_cons, ih]
    · rename_i h
      have skip : (Value.native probe == key) = Bool.false := by
        cases key <;> try rfl
        simp [eq] at h ⊢
        exact h.symm ▸ same
      simp only [List.lookup_cons, skip, ih]

theorem two_marks (a b probe : Nat) (entries : Entries) :
    (mark b (mark a entries)).lookup (.native probe) =
      if probe = b ∨ probe = a then some (.bool Bool.true) else entries.lookup (.native probe) := by
  rw [lookup_mark, lookup_mark]
  split <;> simp_all

def ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

def frame (old expected reply : Nat) : EvalEnv :=
  [("expected", .uint 255 expected), ("$helper1", .uint 255 old), ("$helper4", .uint 255 reply)]

def ledger (n : Nat) (entries : Entries) : LedgerState :=
  {cells := [("count", .uint 255 n)], maps := [("spent", entries)]}

def run (old expected : Nat) (state : LedgerState) :=
  advance.run ctx (frame old expected expected) state

def seed : Entries := [(.native 9, .bool Bool.false)]

def key : Expr .native := .cast .native (.ref (ty := .uint 255) "expected")

/-- For any successful execution of the fixture's insert, assume the cast
evaluated to the supplied key. The evaluator checks existing entry types. -/
theorem write_result (env out : EvalEnv) (before after : LedgerState)
    (expected : Nat) (entries : Entries)
    (found : before.maps.lookup "spent" = some entries)
    (evaluated : key.eval ctx env = .ok expected)
    (ran : runEffectWithEnv ctx advance.effects[2] env before = .ok (out, after)) :
    after.maps.lookup "spent" = some (mark expected entries) := by
  change runEffectWithEnv ctx (.writeMap "spent" .native .bool key (.bool Bool.true)) env before = _ at ran
  have literal : (Expr.bool Bool.true).eval ctx env = .ok Bool.true := by rw [Expr.eval]
  simp only [runEffectWithEnv, evaluated, literal, found, Bind.bind, Except.bind] at ran
  rw [show ctx.pagedBindings = [] from rfl] at ran
  simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte] at ran
  split at ran <;> cases ran
  rfl

def inputs (old expected : Nat) : EvalEnv :=
  ("current", .uint 255 old) :: ("nextCount", .uint 255 expected) :: frame old expected expected

def insertStep (old expected : Nat) (state : LedgerState) :=
  runEffectWithEnv ctx advance.effects[2] (inputs old expected) state

/-- Two successful insert steps, starting with arbitrary prior entries.
The count write between steps must leave maps unchanged. -/
theorem two_inserts (before first second after : LedgerState) (out₁ out₂ : EvalEnv)
    (entries : Entries) (found : before.maps.lookup "spent" = some entries)
    (one : insertStep 0 1 before = .ok (out₁, first))
    (preserved : second.maps = first.maps)
    (two : insertStep 1 2 second = .ok (out₂, after)) (probe : Nat) :
    (after.maps.lookup "spent").bind (fun xs => xs.lookup (.native probe)) =
      if probe = 2 ∨ probe = 1 then some (.bool Bool.true) else entries.lookup (.native probe) := by
  have k₁ : key.eval ctx (inputs 0 1) = .ok 1 := by
    unfold key
    rw [Expr.eval, Expr.eval]
    with_unfolding_all rfl
  have k₂ : key.eval ctx (inputs 1 2) = .ok 2 := by
    unfold key
    rw [Expr.eval, Expr.eval]
    with_unfolding_all rfl
  have h₁ := write_result _ _ _ _ _ _ found k₁ one
  rw [← preserved] at h₁
  rw [write_result _ _ _ _ _ _ h₁ k₂ two]
  exact two_marks 1 2 probe entries

/-- The last effect changes only the counter. -/
theorem count_write (state : LedgerState) (count : state.cells.lookup "count" = some (.uint 255 0)) :
    runEffectWithEnv ctx advance.effects[3] (inputs 0 1) state =
      .ok (inputs 0 1, {state with cells := updateAssoc "count" (.uint 255 1) state.cells}) := by
  change runEffectWithEnv ctx (.writeCell "count" (.uint 255) (.ref "nextCount")) _ _ = _
  rw [runEffectWithEnv, Expr.eval, count]
  with_unfolding_all rfl

/-- Replaying expected = 1 with current = 1 fails before the map write. -/
theorem retry_guard (state : LedgerState) :
    runEffectWithEnv ctx advance.effects[1] (inputs 1 1) state =
      .error "state transition guard failed" := by
  change runEffectWithEnv ctx (.require (.eq
    (.uadd (.ref (ty := .uint 255) "current") (.uint 1 1))
    (.cast (.uint 256) (.ref (ty := .uint 255) "expected")))) _ _ = _
  rw [runEffectWithEnv, Expr.eval, Expr.eval, Expr.eval, Expr.eval, Expr.eval, Expr.eval]
  with_unfolding_all rfl

end Noctium.SDKMapCounter
