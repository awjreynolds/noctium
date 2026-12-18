import proofs.SDKScalarElaboration
import proofs.SDKScalarControl

/-! Join the extracted ScalarWitness schedule to its checked control model.
Both sides use the same five typed replies. The source projection observes
successful stages in order. The control observer sees pending requests and
a journal containing only the latest value for each key. A pending mismatch
does not determine the eventual reply. Provider errors, the recording
evaluator, protocol bytes and durable private commits are outside this join. -/
namespace Noctium.SDKScalarControlElaboration

open SDKScalarVerification SDKScalarControl
open SDKScalarElaboration (Step Writes writes)

/-- Project calls in the fixed schedule. The cache provider receives the
private key from its signature. Lookup arguments come from the source. -/
def projectCall (r : Request) : Step → Option ProviderCall
  | .ask _ site name [] => do
    let signature ← TypedWitness.scalarProgram.witnesses.find? (·.name == name)
    return (site, name, .key (← signature.privateKey))
  | .ask _ site name [arg] => some (site, name, .seed (arg.value r))
  | _ => none

def calls (r : Request) : List ProviderCall :=
  SDKScalarElaboration.schedule.1.filterMap (projectCall r)

theorem calls_exact (r : Request) :
    (SDKScalarElaboration.extract TypedWitness.scalarProgram).map
      (fun s => s.1.filterMap (projectCall r)) = some (providerTrace r.seed) ∧
    (SDKScalarElaboration.extract (Witness.eraseProgram TypedWitness.scalarProgram)).map
      (fun s => s.1.filterMap (projectCall r)) = some (providerTrace r.seed) ∧
    calls r = providerTrace r.seed := by
  rw [SDKScalarElaboration.expanded, SDKScalarElaboration.erased]
  exact ⟨rfl, rfl, rfl⟩

/-- Both source writes target the same private capability in this operation.
The invocation journal deduplicates by key, including equal repeated writes. -/
def compact (xs : Writes) : Journal :=
  xs.foldl (fun acc x => (x.2.1, x.2.2) :: acc.filter (·.1 != x.2.1)) []

theorem compact_writes (n : Fin 256) :
    compact ((writes n).take 1) = afterFirstStage ∧
    compact (writes n) = [("cache/last", n)] := by
  exact ⟨rfl, rfl⟩

variable (control : Lean.Json) (ok : checked control = Bool.true) (r : Request)

include ok

/-- Quantify arbitrary returned values, calls and writes. The checked
control completes exactly for the result of the source projection. -/
theorem completed_iff (n : Fin 256) (trace : List ProviderCall) (journal : Journal) :
    run control r = some (.completed trace journal n) ↔
      SDKScalarElaboration.run TypedWitness.scalarProgram r = some (n, writes n) ∧
        trace = calls r ∧ journal = compact (writes n) := by
  rw [SDKScalarElaboration.source_iff, (calls_exact r).2.2, (compact_writes n).2]
  constructor
  · intro done
    have accepted : successful control r = Bool.true := by
      unfold successful
      rw [done]
      rfl
    have valid := (success_iff control ok r).mp accepted
    rw [successful_observation control ok r valid, successful_journal_is_latest_stage r valid] at done
    cases done
    exact ⟨⟨valid, rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨⟨valid, rfl, _⟩, rfl, rfl⟩
    rw [successful_observation control ok r valid, successful_journal_is_latest_stage r valid]

/-- Prefix lengths include the pending read. An invalid first lookup
does not preempt a later pending cache read. Both assertions run last. -/
abbrev Pending (x : Request) (trace : List ProviderCall) (site : String) : Prop :=
  (x.staged ≠ 1 ∧ trace = (calls x).take 1 ∧ site = "read-after-stage") ∨
  (x.staged = 1 ∧ x.firstRead ≠ 1 ∧ trace = (calls x).take 2 ∧ site = "read-cache") ∨
  (x.staged = 1 ∧ x.firstRead = 1 ∧ x.secondRead ≠ 1 ∧
    trace = (calls x).take 4 ∧ site = "read-cache")

abbrev AssertionFailure (x : Request) : Prop :=
  x.staged = 1 ∧ x.firstRead = 1 ∧ x.secondRead = 1 ∧
    (x.firstLookup ≠ x.expected ∨ x.secondLookup ≠ x.expected)

private theorem cases_control :
    (run control r = some (.waiting ((calls r).take 1) afterFirstStage "read-after-stage") ∧
      r.staged ≠ 1) ∨
    (run control r = some (.waiting ((calls r).take 2) afterFirstStage "read-cache") ∧
      r.staged = 1 ∧ r.firstRead ≠ 1) ∨
    (run control r = some (.waiting ((calls r).take 4) afterFirstStage "read-cache") ∧
      r.staged = 1 ∧ r.firstRead = 1 ∧ r.secondRead ≠ 1) ∨
    (run control r = some (.failed (calls r)) ∧ AssertionFailure r) ∨
    (run control r = some (.completed (calls r) (finalWrites r) r.expected) ∧ r.valid) := by
  rw [(calls_exact r).2.2]
  by_cases a : r.staged = 1
  · by_cases b : r.firstRead = 1
    · by_cases c : r.secondRead = 1
      · by_cases d : r.firstLookup = r.expected ∧ r.secondLookup = r.expected
        · have valid : r.valid := ⟨a, b, c, d⟩
          exact .inr (.inr (.inr (.inr ⟨successful_observation control ok r valid, valid⟩)))
        · have wrong : r.firstLookup ≠ r.expected ∨ r.secondLookup ≠ r.expected := by grind
          exact .inr (.inr (.inr (.inl
            ⟨lookup_assertion_failure_drops_stage control ok r a b c wrong, a, b, c, wrong⟩)))
      · refine .inr (.inr (.inl ⟨?_, a, b, c⟩))
        rw [run, ite_eq_left ok, third_read_rejected_keeps_stage r a b c]
        rfl
    · refine .inr (.inl ⟨?_, a, b⟩)
      rw [run, ite_eq_left ok, second_read_rejected_keeps_stage r a b]
      rfl
  · refine .inl ⟨?_, a⟩
    rw [run, ite_eq_left ok, first_read_rejected_keeps_stage r a]
    rfl

theorem waiting_iff (trace : List ProviderCall) (journal : Journal) (site : String) :
    run control r = some (.waiting trace journal site) ↔
      Pending r trace site ∧ journal = compact ((writes r.expected).take 1) := by
  rw [(compact_writes r.expected).1]
  unfold Pending
  have cases := cases_control control ok r
  unfold AssertionFailure Request.valid at cases
  rcases cases with h | h | h | h | h <;> grind

theorem failed_iff (trace : List ProviderCall) :
    run control r = some (.failed trace) ↔
      AssertionFailure r ∧ trace = calls r := by
  constructor
  · intro failed
    rcases cases_control control ok r with h | h | h | h | h <;> grind
  · rintro ⟨⟨a, b, c, wrong⟩, rfl⟩
    rw [(calls_exact r).2.2]
    exact lookup_assertion_failure_drops_stage control ok r a b c wrong

/-- The successful-only projection loses the distinction between an
unresolved read and a terminal assertion failure. No other checked control
outcome maps to absence of a result. -/
theorem refused_iff :
    SDKScalarElaboration.run TypedWitness.scalarProgram r = none ↔
      (∃ trace site, run control r = some (.waiting trace afterFirstStage site)) ∨
      (run control r = some (.failed (calls r)) ∧
        (run control r).map Outcome.invocationWrites = some []) := by
  have cases := cases_control control ok r
  constructor
  · intro refused
    rcases cases with h | h | h | h | ⟨done, valid⟩
    · exact .inl ⟨_, _, h.1⟩
    · exact .inl ⟨_, _, h.1⟩
    · exact .inl ⟨_, _, h.1⟩
    · right
      rw [h.1]
      exact ⟨rfl, rfl⟩
    · have source := (SDKScalarElaboration.source_iff r r.expected (writes r.expected)).mpr
        ⟨valid, rfl, rfl⟩
      rw [refused] at source
      contradiction
  · intro stopped
    cases h : SDKScalarElaboration.run TypedWitness.scalarProgram r with
    | none => rfl
    | some pair =>
      obtain ⟨n, journal⟩ := pair
      have valid := ((SDKScalarElaboration.source_iff r n journal).mp h).1
      rw [successful_observation control ok r valid] at stopped
      simp at stopped

theorem erased_iff (n : Fin 256) (journal : Writes) :
    SDKScalarElaboration.run (Witness.eraseProgram TypedWitness.scalarProgram) r =
      some (n, journal) ↔
    run control r = some (.completed (calls r) (compact (writes n)) n) ∧ journal = [] := by
  rw [SDKScalarElaboration.erased_iff, completed_iff control ok]
  simp

end Noctium.SDKScalarControlElaboration
