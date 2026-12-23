import proofs.PrivateClaimVerification

namespace ClaimProperty
open Noctium Verification PrivateClaimProofs
open PrivateClaimVerification (initial invariant precondition enabled)

def spentAt (state : LedgerState) (nullifier : Nat) : Option Value :=
  ((state.maps.lookup "spent").getD []).lookup (.native nullifier)

/-- Every recorded nullifier stays recorded. The root and campaign stay put. -/
def postcondition (_ctx : EvalContext) (_inputs : EvalEnv) (before : LedgerState)
    (_outputs : EvalEnv) (after : LedgerState) : Prop :=
  after.cells = before.cells ∧
  ∀ nullifier value, spentAt before nullifier = some value → spentAt after nullifier = some value

def specification : Specification := { initial, invariant, precondition, enabled, postcondition }

def policy : AuditPolicy := {
  subject := { contract := PrivateClaim, entrypoint := ⟨0, by decide⟩, specification }
  privacy := { releases := .none, scope := .successfulOnly }
  functionalGuarantee := "The clauses of postcondition."
  privacyGuarantee := "Not part of this exercise."
}

theorem rejects_lost_nullifier :
    ¬ postcondition fixtureContext fixtureInputs (state 0 0 [(5, Bool.true)])
      [("nullifier", .native 0)] (state 0 0 [(0, Bool.true)]) := by
  intro kept
  have five := kept.2 5 (.bool Bool.true) rfl
  exact absurd five (by decide)

theorem rejects_new_campaign :
    ¬ postcondition fixtureContext fixtureInputs (state 0 0 [])
      [("nullifier", .native 0)] (state 0 1 [(0, Bool.true)]) := by
  intro kept
  exact absurd kept.1 (by decide)

theorem allows_any_order :
    postcondition fixtureContext fixtureInputs (state 0 0 [(5, Bool.true)])
      [("nullifier", .native 0)] (state 0 0 [(5, Bool.true), (0, Bool.true)]) := by
  refine ⟨rfl, fun nullifier value found => ?_⟩
  change (typedEntries [(5, Bool.true)]).lookup (.native nullifier) = some value at found
  change (typedEntries [(5, Bool.true), (0, Bool.true)]).lookup (.native nullifier) = some value
  simp only [typedEntries, List.map, List.lookup_cons, List.lookup_nil] at found ⊢
  split at found
  · exact found
  · contradiction

private theorem lookup_filter (nullifier other : Nat) (different : other ≠ nullifier)
    (values : List (Nat × _root_.Bool)) :
    (typedEntries (values.filter (fun item => item.1 != nullifier))).lookup (.native other) =
      (typedEntries values).lookup (.native other) := by
  have miss : (other == nullifier) = Bool.false := beq_eq_false_iff_ne.mpr different
  induction values with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨key, value⟩ := item
    by_cases same : key = nullifier
    · subst key
      simp [typedEntries, List.lookup_cons, miss] at ih ⊢
      exact ih
    · simp [typedEntries, List.lookup_cons, same] at ih ⊢
      rw [ih]

/-- Recording an unused nullifier leaves every other lookup unchanged. -/
private theorem lookup_recorded (nullifier other : Nat) (values : List (Nat × _root_.Bool))
    (value : Value) (unused : (typedEntries values).lookup (.native nullifier) = none)
    (found : (typedEntries values).lookup (.native other) = some value) :
    (typedEntries (recordValues nullifier values)).lookup (.native other) = some value := by
  have different : other ≠ nullifier := by
    rintro rfl
    rw [unused] at found
    contradiction
  rw [← found, ← lookup_filter nullifier other different values]
  have miss : (other == nullifier) = Bool.false := beq_eq_false_iff_ne.mpr different
  simp [typedEntries, recordValues, List.lookup_cons, miss]

theorem functional : FunctionalObligation policy := by
  have base := PrivateClaimVerification.functional
  refine ⟨base.initialization, ?_, base.progress, base.nonvacuity⟩
  intro ctx inputs before outputs after inv pre run
  obtain ⟨post, kept⟩ := base.preservation ctx inputs before outputs after inv pre run
  obtain ⟨input, values, _, rfl, unused, _, _, _, rfl, _⟩ := post
  exact ⟨⟨rfl, fun other value found => lookup_recorded _ other _ value unused found⟩, kept⟩

/-- The same policy as the claim, except that `enabled` no longer asks for an unused nullifier. -/
def eagerPolicy : AuditPolicy := {
  policy with subject := { policy.subject with specification := {
    PrivateClaimVerification.specification with
    enabled := fun ctx inputs before => ∃ input leaf node values,
      inputs = inputEnvironment input ∧ CanonicalInputs ctx input ∧
      before = state input.root input.campaign values ∧ HashTrace ctx input leaf node } } }

theorem eager_refuted : ¬ FunctionalObligation eagerPolicy := by
  intro proposed
  have inv : PrivateClaimVerification.invariant (state 0 0 [(0, Bool.true)]) :=
    ⟨0, 0, [(0, Bool.true)], rfl, by decide, by decide,
      ⟨by decide, by simp [fixtureContext, Field.modulus], by simp⟩⟩
  obtain ⟨outputs, after, run⟩ := proposed.progress fixtureContext fixtureInputs
    (state 0 0 [(0, Bool.true)]) inv
    ⟨rfl, fixtureValues, fixture_environment.symm, fixture_canonical⟩
    ⟨fixtureValues, 0, 0, [(0, Bool.true)], fixture_environment.symm, fixture_canonical, rfl,
      fixture_hash_trace⟩
  have unused := (PrivateClaimVerification.accepted_authorized fixtureContext fixtureValues
    fixture_canonical 0 0 [(0, Bool.true)] (by decide) (by decide) outputs after run).2.2
  exact absurd unused (by decide)

end ClaimProperty
