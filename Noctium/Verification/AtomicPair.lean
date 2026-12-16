import Init

/-! A two-call projection. The host authenticates the ordered calls, the
intent identifier and the final acceptance decision against one snapshot.
The transition below specifies atomicity. Agreement with a particular
ledger implementation is a separate obligation. -/
namespace Noctium.Verification.AtomicPair

structure Snapshot (A B : Type) where
  caller : A
  callee : B
  spent : List (List Nat)

variable {A B : Type}

abbrev IntentId := List Nat

/-- A successful pair must use both entering states. Neither side sees a
partially committed result. The caller supplies one claim to the callee. -/
structure Pair (A B Claim : Type) where
  first : A → Option (Claim × A)
  second : Claim → B → Option B

variable {Claim : Type} (p : Pair A B Claim)

def commit (id : IntentId) (accepted : Bool) (s : Snapshot A B) : Option (Snapshot A B) := do
  guard (accepted && !s.spent.contains id)
  let (claim, a) ← p.first s.caller
  let b ← p.second claim s.callee
  return ⟨a, b, id :: s.spent⟩

def settle (id : IntentId) (accepted : Bool) (s : Snapshot A B) : Snapshot A B :=
  (commit p id accepted s).getD s

variable {id : IntentId} {accepted : Bool} {s t : Snapshot A B}

theorem committed :
    commit p id accepted s = some t ↔
      accepted = true ∧ id ∉ s.spent ∧ t.spent = id :: s.spent ∧
      ∃ claim, p.first s.caller = some (claim, t.caller) ∧
        p.second claim s.callee = some t.callee := by
  cases t
  cases accepted <;> by_cases h : id ∈ s.spent <;>
    simp [commit, h, guard, Option.bind_eq_some_iff]
  cases h₁ : p.first s.caller with
  | none => simp
  | some pair =>
    rcases pair with ⟨claim, a⟩
    cases h₂ : p.second claim s.callee <;> simp <;> grind

theorem replay (h : commit p id accepted s = some t) (decision : Bool) :
    settle p id decision t = t := by
  have spent := ((committed p).mp h).2.2.1
  simp [settle, commit, spent, guard]
  rfl

theorem unchanged (h : commit p id accepted s = none) : settle p id accepted s = s := by
  simp [settle, h]

theorem rejected : settle p id false s = s := by
  rfl

theorem callee_failure {claim : Claim} {a : A}
    (first : p.first s.caller = some (claim, a)) (failed : p.second claim s.callee = none) :
    settle p id accepted s = s := by
  apply unchanged
  cases h : commit p id accepted s with
  | none => rfl
  | some t =>
    obtain ⟨_, _, _, c, f, g⟩ := (committed p).mp h
    rw [first] at f
    cases f
    rw [failed] at g
    contradiction

end Noctium.Verification.AtomicPair
