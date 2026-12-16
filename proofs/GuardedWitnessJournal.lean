import proofs.GuardedWitnessDisclosure
import proofs.JournalLifecycle

namespace Noctium.GuardedWitnessJournal

open Lean Verification.NativeRelation GuardedWitnessDisclosure
open Witness.HostCasCorrelation (canonicalHash)
open Witness.JournalLifecycle

def journalEntry (x : Scalar) : String × String := ("guarded/last", toString x.val)

/-- Only the tail sees a staged value in the checked control. A failed
tail therefore contributes a stage event before execution failure. -/
def handoff (r : GuardedWitnessControl.Result) (digest : String) : List Event :=
  let pending := r.1.filterMap Prod.snd
  pending.map (fun x => Event.stage (journalEntry x).1 (journalEntry x).2) ++
    [if r.2.isSome then .executionSucceeded digest else .executionFailed]

def process (control : Json) (context : Context) (digest : String) (a : Attempt) :=
  (GuardedWitnessControl.run control a.choice a.expected a.amount a.tail).bind fun r =>
    runFrom context (handoff r digest)

def frozen (context : Context) (digest : String) (x : Scalar) : State :=
  {failedState context with
    phase := .prepared
    frozenWrites := some [journalEntry x]
    journalDigest := some digest, successfulExecution := Bool.true}

variable {control : Json} {context : Context} {digest : String}

private theorem freeze (x : Scalar) (valid : context.valid = Bool.true)
    (allowed : context.mayStage "guarded/last" = Bool.true)
    (hashed : canonicalHash digest = Bool.true) :
    runFrom context [.stage "guarded/last" (toString x.val), .executionSucceeded digest] =
      some (frozen context digest x, .none) := by
  simp [runFrom, initial, valid, run, apply, allowed, hashed, frozen, failedState, journalEntry]
  <;> rfl

theorem outcome (ok : GuardedWitnessControl.checked control = Bool.true)
    (valid : context.valid = Bool.true) (allowed : context.mayStage "guarded/last" = Bool.true)
    (hashed : canonicalHash digest = Bool.true) (a : Attempt) :
    process control context digest a =
      if phase a = .completed then some (frozen context digest a.expected, Effect.none)
      else some (failedState context, Effect.dropJournal) := by
  have early := failure_drops_writes context [] valid (by simp [AuthorizedWrites])
  have late := failure_drops_writes context [journalEntry a.expected] valid
    (by simpa [AuthorizedWrites, journalEntry] using allowed)
  simp [journalEntry] at early late
  have good := freeze a.expected valid allowed hashed
  simp at good
  unfold process
  rw [GuardedWitnessControl.schedule control ok]
  by_cases amount : a.amount = a.expected <;> by_cases tail : a.tail = a.expected <;>
    cases a.choice <;>
    simp [phase, amount, tail, handoff, GuardedWitnessControl.early,
      GuardedWitnessControl.full, journalEntry, early, late, good]

theorem failure_suffix (ok : GuardedWitnessControl.checked control = Bool.true)
    (valid : context.valid = Bool.true) (allowed : context.mayStage "guarded/last" = Bool.true)
    (hashed : canonicalHash digest = Bool.true) (a : Attempt) (failed : phase a ≠ .completed)
    (events : List Event) :
    (process control context digest a).bind (fun r => run r.1 events) =
      if ∀ event ∈ events, event = .executionFailed then some (failedState context, Effect.none)
      else none := by
  rw [outcome ok valid allowed hashed, ite_eq_right failed]
  exact failed_suffix context events

theorem issued_requires_completion (ok : GuardedWitnessControl.checked control = Bool.true)
    (valid : context.valid = Bool.true) (allowed : context.mayStage "guarded/last" = Bool.true)
    (hashed : canonicalHash digest = Bool.true) (a : Attempt) (events : List Event)
    (final : State) (effect : Witness.JournalLifecycle.Effect) (requestId : Nat) (issued : IssuedCas)
    (ran : (process control context digest a).bind (fun r => run r.1 events) = some (final, effect))
    (sent : final.issuedCas requestId = some issued) :
    phase a = .completed ∧ issued.journal.writes = [journalEntry a.expected] ∧
      issued.journal.journalDigest = digest := by
  by_cases completed : phase a = .completed
  · rw [outcome ok valid allowed hashed, ite_eq_left completed] at ran
    exact ⟨completed, issued_after_freeze (frozen context digest a.expected) _ _ events final
      effect requestId issued rfl rfl rfl ran sent⟩
  · rw [failure_suffix ok valid allowed hashed a completed events] at ran
    split at ran
    · cases ran
      contradiction
    · contradiction

/-- A concrete path to issuance for any validated and permitted context.
Notices model host reports, without claiming a transaction was submitted. -/
def accepted (context : Context) (tx : String) : List Event :=
  [.bind tx context.attemptId, .persisted tx context.attemptId,
   .submitted tx context.attemptId, .accepted tx context.attemptId]

theorem can_issue (ok : GuardedWitnessControl.checked control = Bool.true)
    (valid : context.valid = Bool.true) (allowed : context.mayStage "guarded/last" = Bool.true)
    (hashed : canonicalHash digest = Bool.true) (a : Attempt) (tx : String)
    (canonical : canonicalHash tx = Bool.true) (requestId : Nat) (completed : phase a = .completed) :
    ∃ final issued, (process control context digest a).bind (fun r => run r.1 (accepted context tx)) =
      some (final, Effect.requestCas) ∧ final.issuedCas requestId = some issued := by
  rw [outcome ok valid allowed hashed, ite_eq_left completed]
  exact prepared_can_issue context [journalEntry a.expected] digest tx requestId valid canonical

/-- Compare existence in the two models. This does not infer a real receipt
or an installed verifier from an offline proof. -/
theorem issuance_possible_iff (ok : GuardedWitnessControl.checked control = Bool.true)
    (valid : context.valid = Bool.true) (allowed : context.mayStage "guarded/last" = Bool.true)
    (hashed : canonicalHash digest = Bool.true) (a : Attempt) (tx : String)
    (canonical : canonicalHash tx = Bool.true) (requestId : Nat)
    (call : Json) (relation : GuardedWitnessRelation.checked call = Bool.true)
    (hash : Hash) (commit : Scalar → Scalar) :
    (∃ events final effect issued,
      (process control context digest a).bind (fun r => run r.1 events) = some (final, effect) ∧
      final.issuedCas requestId = some issued) ↔
    ∃ fields, published control call hash commit a fields := by
  constructor
  · rintro ⟨events, final, effect, issued, ran, sent⟩
    have done := (issued_requires_completion ok valid allowed hashed a events final effect
      requestId issued ran sent).1
    exact ⟨_, (published_iff control call ok relation hash commit a _).mpr ⟨done, rfl⟩⟩
  · rintro ⟨fields, admitted⟩
    have done := ((published_iff control call ok relation hash commit a fields).mp admitted).1
    obtain ⟨final, issued, ran, sent⟩ :=
      can_issue ok valid allowed hashed a tx canonical requestId done
    exact ⟨accepted context tx, final, _, issued, ran, sent⟩

end Noctium.GuardedWitnessJournal
