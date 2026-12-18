import Std

/-! Revision decisions for one decoded attempt entry, separate from private CAS.
The host serializes each decision with its write. The admission flag summarizes
host checks for legal phases, immutable body, capacity, and any required CAS
receipt. We assume the digest binds the exact record bytes and the stored entry
has a positive UInt64 revision. Natural arithmetic makes exhaustion explicit.
This model does not establish refinement of DirectoryJournal or IndexedDB. -/
namespace Noctium.SDKPersistence

abbrev Bytes := List UInt8
abbrev maxRevision : Nat := 2^64 - 1

structure Entry where
  revision : Nat
  bytes : Bytes
  deriving DecidableEq

inductive Decision where
  | refused
  | retained (revision : Nat)
  | written (entry : Entry)
  deriving DecidableEq

/-- The first write and its retry carry no revision. Later writes use a positive number. -/
def predecessor (r : Nat) : Option Nat :=
  if r = 1 then none else some (r - 1)

def persist (admitted : Bool) (stored : Option Entry) (expected : Option Nat)
    (bytes : Bytes) : Decision :=
  if admitted then
    match stored with
    | none => if expected = none then .written ⟨1, bytes⟩ else .refused
    | some old =>
      if bytes = old.bytes ∧ (expected = some old.revision ∨ expected = predecessor old.revision)
      then .retained old.revision
      else if expected = some old.revision ∧ old.revision < maxRevision then
        .written ⟨old.revision + 1, bytes⟩
      else .refused
  else .refused

theorem first_write_iff (admitted : Bool) (expected : Option Nat) (bytes : Bytes) :
    persist admitted none expected bytes = .written ⟨1, bytes⟩ ↔
      admitted = true ∧ expected = none := by
  cases admitted <;> simp [persist]

theorem predecessor_iff (r : Nat) (positive : 0 < r) (expected : Option Nat) :
    expected = predecessor r ↔
      (r = 1 ∧ expected = none) ∨
      ∃ n : Nat, 0 < n ∧ expected = some n ∧ n + 1 = r := by
  cases expected with
  | none => simp [predecessor]
  | some n =>
    simp [predecessor]
    constructor
    · intro h
      exact ⟨n, by omega, rfl, by omega⟩
    · rintro ⟨k, hk, rfl, h⟩
      omega

/-- The current revision or its unique predecessor permits an identical retry.
In particular only revision one has a missing predecessor token. -/
theorem retry_iff (admitted : Bool) (old : Entry) (positive : 0 < old.revision)
    (expected : Option Nat) (bytes : Bytes) :
    persist admitted (some old) expected bytes = .retained old.revision ↔
      admitted = true ∧ bytes = old.bytes ∧
      (expected = some old.revision ∨ (old.revision = 1 ∧ expected = none) ∨
        ∃ n : Nat, 0 < n ∧ expected = some n ∧ n + 1 = old.revision) := by
  rw [← predecessor_iff _ positive]
  by_cases current : expected = some old.revision
  · cases admitted <;> simp [persist, current] <;> split <;> simp
  · cases admitted <;> simp [persist, current]

theorem first_retry (bytes : Bytes) :
    persist true (some ⟨1, bytes⟩) none bytes = .retained 1 := by
  simp [persist, predecessor]

theorem zero_refused (stored : Option Entry)
    (positive : ∀ old ∈ stored, 0 < old.revision) (bytes : Bytes) :
    persist true stored (some 0) bytes = .refused := by
  cases stored with
  | none => rfl
  | some old =>
    have pos := positive old rfl
    have ne : 0 ≠ old.revision := by omega
    have prev : some 0 ≠ predecessor old.revision := by
      rw [Ne, predecessor_iff _ pos]
      simp
      omega
    simp [persist, ne, prev]

theorem stale_changed_refused (old : Entry) (expected : Option Nat) (bytes : Bytes)
    (stale : expected ≠ some old.revision) (changed : bytes ≠ old.bytes) :
    persist true (some old) expected bytes = .refused := by
  simp [persist, changed, stale]

theorem advance_iff (admitted : Bool) (old : Entry) (expected : Option Nat) (bytes : Bytes) :
    persist admitted (some old) expected bytes = .written ⟨old.revision + 1, bytes⟩ ↔
      admitted = true ∧ bytes ≠ old.bytes ∧ expected = some old.revision ∧
        old.revision < maxRevision := by
  by_cases current : expected = some old.revision
  · cases admitted <;> by_cases same : bytes = old.bytes <;> simp [persist, current, same]
  · cases admitted <;> simp [persist, current] <;> split <;> simp

/-- Losing an acknowledgement after any successful write does not advance
the revision again. A replay still needs fresh admission from the host. -/
theorem lost_ack_retry (stored : Option Entry)
    (positive : ∀ old ∈ stored, 0 < old.revision) (expected : Option Nat)
    (bytes : Bytes) (next : Entry)
    (wrote : persist true stored expected bytes = .written next) :
    persist true (some next) expected bytes = .retained next.revision := by
  cases stored with
  | none =>
    cases expected <;> simp [persist] at wrote
    subst next
    exact first_retry bytes
  | some old =>
    have pos := positive old rfl
    simp only [persist, ↓reduceIte] at wrote
    split at wrote
    · contradiction
    split at wrote
    · rename_i h
      cases wrote
      simp [persist, h.1, predecessor, Nat.ne_of_gt pos]
    · contradiction

theorem written_in_range (stored : Option Entry) (expected : Option Nat)
    (bytes : Bytes) (next : Entry)
    (wrote : persist true stored expected bytes = .written next) :
    0 < next.revision ∧ next.revision ≤ maxRevision := by
  cases stored <;> simp only [persist, ↓reduceIte] at wrote
  · split at wrote
    · cases wrote
      change 0 < 1 ∧ 1 ≤ maxRevision
      decide
    · contradiction
  · split at wrote
    · contradiction
    split at wrote
    · cases wrote
      simp only
      omega
    · contradiction

theorem exhausted_refused (old : Entry) (full : old.revision = maxRevision)
    (expected : Option Nat) (bytes : Bytes) (changed : bytes ≠ old.bytes) :
    persist true (some old) expected bytes = .refused := by
  simp [persist, changed, full]

/-- The pre-broadcast phase requires a current revision even for identical bytes.
An acknowledgement at the prior revision would let a second writer dispatch. -/
def persistSubmitted (admitted : Bool) (old : Entry) (expected : Option Nat)
    (bytes : Bytes) : Decision :=
  persist (admitted && decide (expected = some old.revision)) (some old) expected bytes

/-- Serialize two writers with the same snapshot. Only the first advances.
A later acknowledgement using the updated token keeps the stored revision. -/
theorem submitted_race (old : Entry) (bytes : Bytes) (changed : bytes ≠ old.bytes)
    (room : old.revision < maxRevision) :
    let next : Entry := ⟨old.revision + 1, bytes⟩
    persistSubmitted true old (some old.revision) bytes = .written next ∧
    persistSubmitted true next (some old.revision) bytes = .refused ∧
    persistSubmitted true next (some next.revision) bytes = .retained next.revision := by
  simp [persistSubmitted, persist, changed, room]

end Noctium.SDKPersistence
