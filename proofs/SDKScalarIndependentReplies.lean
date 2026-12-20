import proofs.SDKScalarHostInputs
import proofs.SDKScalarRegistration
import proofs.SDKScalarFinality

/-! Classify five supplied host replies against the bound claim. Both lookup
sites use the same seed, but their results vary independently. This models
a complete host trace, without assuming execution of a particular provider. -/
namespace Noctium.SDKScalarIndependentReplies

open SDKScalarVerification (Request)
open SDKScalarHostInputs (Invocation Conforms project decode_iff)
open SDKScalarABI (decode)
open SDKScalarControl
open SDKScalarFinality (handoff failure_refused frozen expectedBatch)

/-- Classify by the first wrong lookup. Two wrong results belong to the first case. -/
def FirstMismatch (r : Request) : Prop := r.firstLookup ≠ r.expected

def SecondMismatch (r : Request) : Prop :=
  r.firstLookup = r.expected ∧ r.secondLookup ≠ r.expected

theorem disjoint (r : Request) : ¬ (FirstMismatch r ∧ SecondMismatch r) :=
  fun both => both.1 both.2.1

def ReadsMatch (r : Request) : Prop :=
  r.staged = 1 ∧ r.firstRead = 1 ∧ r.secondRead = 1

theorem failed_iff (control : Lean.Json) (ok : checked control = Bool.true) (r : Request) :
    run control r = some (.failed (providerTrace r.seed)) ↔
      ReadsMatch r ∧ (FirstMismatch r ∨ SecondMismatch r) := by
  by_cases staged : r.staged = 1
  · by_cases first : r.firstRead = 1
    · by_cases second : r.secondRead = 1
      · by_cases a : r.firstLookup = r.expected
        · by_cases b : r.secondLookup = r.expected
          · have done := successful_observation control ok r ⟨staged, first, second, a, b⟩
            simp [done, FirstMismatch, SecondMismatch, a, b]
          · exact ⟨fun _ => ⟨⟨staged, first, second⟩, .inr ⟨a, b⟩⟩,
              fun _ => lookup_assertion_failure_drops_stage control ok r staged first second (.inr b)⟩
        · exact ⟨fun _ => ⟨⟨staged, first, second⟩, .inl a⟩,
            fun _ => lookup_assertion_failure_drops_stage control ok r staged first second (.inl a)⟩
      · simp [run, ok, third_read_rejected_keeps_stage r staged first second, ReadsMatch, second]
    · simp [run, ok, second_read_rejected_keeps_stage r staged first, ReadsMatch, first]
  · simp [run, ok, first_read_rejected_keeps_stage r staged, ReadsMatch, staged]

theorem registered (gate : SDKScalarRegistration.checked = Bool.true) :
    ∃ c linked, Witness.compile TypedWitness.scalarProgram "scalar" "TypedWitness.scalarRelation" "" = .ok c ∧
      SDKScalarRegistration.bindClaim c = .ok linked ∧ checked linked.plan = Bool.true ∧
      ∀ (h : Invocation) (r : Request),
        ((project h >>= decode) = some r ∧
          run linked.plan r = some (.completed (providerTrace r.seed) (finalWrites r) r.expected) ∧
          frozen linked.plan r = some (expectedBatch r) ↔
          Conforms h r ∧ ReadsMatch r ∧ r.firstLookup = r.expected ∧ r.secondLookup = r.expected) ∧
        ((project h >>= decode) = some r ∧
          run linked.plan r = some (.failed (providerTrace r.seed)) ∧
          (run linked.plan r).map Outcome.invocationWrites = some [] ∧
          (∀ candidate store, handoff linked.plan r candidate store = ⟨store, none, Bool.false⟩) ↔
          Conforms h r ∧ ReadsMatch r ∧ (FirstMismatch r ∨ SecondMismatch r)) := by
  obtain ⟨prog, _, _, c, _, linked, compiled, _, bound, ok, _⟩ :=
    SDKScalarRegistration.preservation.mp gate
  rw [prog] at compiled
  refine ⟨c, linked, compiled, bound, ok, ?_⟩
  intro h r
  rw [decode_iff, SDKScalarFinality.frozen_iff]
  constructor
  · constructor
    · rintro ⟨host, _, _, ⟨staged, first, second, a, b⟩, _⟩
      exact ⟨host, ⟨staged, first, second⟩, a, b⟩
    · rintro ⟨host, ⟨staged, first, second⟩, a, b⟩
      have valid : r.valid := ⟨staged, first, second, a, b⟩
      exact ⟨host, successful_observation _ ok r valid, ok, valid, rfl⟩
  · constructor
    · rintro ⟨host, failed, _⟩
      exact ⟨host, (failed_iff _ ok r).mp failed⟩
    · rintro ⟨host, mismatch⟩
      have failed := (failed_iff _ ok r).mpr mismatch
      exact ⟨host, failed, by rw [failed]; rfl, fun c s => failure_refused _ _ c s failed⟩

end Noctium.SDKScalarIndependentReplies
