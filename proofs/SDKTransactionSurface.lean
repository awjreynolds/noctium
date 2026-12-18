import proofs.SDKPersistenceObserver
import proofs.SDKReceiptIdentity
import proofs.SDKCompetingAttempts

/-! Caller decisions for selected paths through transaction.ts. Start after a
valid prepare, at restore, or at a checked observation. Native statuses are
decoded and correlated unless marked otherwise. The journal service and the
caller see different projections. A requested chain handoff says nothing
about delivery. No callback establishes a durable write or authenticates a
receipt. The reload result below requires separate retained-store evidence. -/
namespace Noctium.SDKTransactionSurface

open SDKPersistence.Driver

inductive Outcome where
  | cancelled | providerFailed | uncertain | conflicted | rejected
  | success (receipt : SDKRecovery.Reply)

def hasAttemptId : Outcome → _root_.Bool
  | .cancelled | .providerFailed => Bool.false
  | _ => Bool.true

inductive Signal where
  | clear | aborted | failed
  deriving DecidableEq

def action : Signal → Action
  | .clear => .submit
  | _ => .cancel

/-- The Prepared callback or checkpoint triggers cancellation on failure.
Only a confirmed cancellation preserves an abort. The caller enters the
uncertain region before issuing submit. None means the chain request is next. -/
def before (why : Signal) (first repeated submitted : Reply) : Option Outcome :=
  let trace := run (action why) first repeated submitted
  match why with
  | .clear => if trace.stop = .handoff then none else some .uncertain
  | .aborted => if trace.stop = .cancelled then some .cancelled else some .providerFailed
  | .failed => some .providerFailed

theorem request_iff (why : Signal) (first repeated submitted : Reply) :
    before why first repeated submitted = none ↔
      why = .clear ∧ (first = .ok ∨ first = .missing ∧ repeated = .ok) ∧ submitted = .ok := by
  cases why <;> simp [before, action, handoff_iff] <;> grind

theorem cancelled_iff (why : Signal) (first repeated submitted : Reply) :
    before why first repeated submitted = some .cancelled ↔
      why = .aborted ∧ (first = .ok ∨ repeated = .ok) := by
  cases why <;> simp [before, action, cancellation_iff] <;> grind

/-- The same persistence observer release suffices for two different public
errors. The SDK needs the reason for cancelling as well as the trace. -/
theorem cancellation_pair (x y z u v w : Reply)
    (same : disclosure (action .aborted) x y z = disclosure (action .failed) u v w)
    (confirmed : u = .ok ∨ v = .ok) :
    run (action .aborted) x y z = run (action .failed) u v w ∧
    before .aborted x y z = some .cancelled ∧
    before .failed u v w = some .providerFailed := by
  have trace := (two_run_iff _ _ _ _ _ _ _ _).mpr same
  refine ⟨trace, (cancelled_iff _ _ _ _).mpr ⟨rfl, ?_⟩, rfl⟩
  apply (cancellation_iff x y z).mp
  change run .cancel x y z = run .cancel u v w at trace
  rw [trace]
  exact (cancellation_iff u v w).mpr confirmed

/-- A failed persistence barrier and loss after a chain request both expose
an attempt ID and uncertainty. The public error does not imply handoff. -/
theorem uncertain_pair :
    (run .submit .ok .ok .missing).stop = .submittedError ∧
    before .clear .ok .ok .missing = some .uncertain ∧
    (run .submit .ok .ok .ok).stop = .handoff ∧
    before .clear .ok .ok .ok = none ∧
    (before .clear .ok .ok .missing).getD .uncertain =
      (before .clear .ok .ok .ok).getD .uncertain ∧
    hasAttemptId .uncertain = Bool.true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

inductive Phase where
  | submitted | uncertain | awaitingCas | committed | conflicted | rejected | prepared | cancelled
  deriving DecidableEq

inductive Check where
  | ok | undurable | crossed | error
  deriving DecidableEq

/-- Restore checks correlation, step completion and durable acknowledgement.
Only the four active phases continue to observation. -/
def restore (phase : Phase) (check : Check) : Option Outcome :=
  if check ≠ .ok then some .uncertain else
    match phase with
    | .conflicted => some .conflicted
    | .rejected => some .rejected
    | .prepared | .cancelled => some .uncertain
    | _ => none

theorem restore_iff (p : Phase) (k : Check) :
    (restore p k = some .conflicted ↔ k = .ok ∧ p = .conflicted) ∧
    (restore p k = some .rejected ↔ k = .ok ∧ p = .rejected) ∧
    (restore p k = none ↔ k = .ok ∧
      (p = .submitted ∨ p = .uncertain ∨ p = .awaitingCas ∨ p = .committed)) := by
  cases p <;> cases k <;> simp [restore]

/-- A durable conflict ends the SDK call at restore. This caller decision
does not supply the missing re-observation for a native receipt reload. -/
theorem conflict_without_observation (a : SDKCommitRecovery.Attempt) (s : SDKJournal.Store) :
    restore .conflicted .ok = some .conflicted ∧
    restore .conflicted .undurable = some .uncertain ∧
    SDKCompetingAttempts.reload a .conflicted s none = none := by
  refine ⟨rfl, rfl, ?_⟩
  cases h : SDKCompetingAttempts.reload a .conflicted s none with
  | none => rfl
  | some r => exact absurd ((SDKCompetingAttempts.reload_iff _ _ _ _ _).mp h).2.1 (by simp)

inductive Timing where
  | clear | beforeProgress | callbackAbort | callbackFailure
  deriving DecidableEq

structure Result where
  outcome : Outcome
  commitRequested : _root_.Bool
  committedProgress : _root_.Bool

/-- Commit without a usable receipt. The step applies the same terminal
checks as restore. A prior Accepted callback fault prevents the command. -/
def refused (accepted : Signal) (p : Phase) (k : Check) : Result :=
  if accepted ≠ .clear then ⟨.uncertain, Bool.false, Bool.false⟩
  else ⟨(restore p k).getD .uncertain, Bool.true, Bool.false⟩

theorem refused_iff (accepted : Signal) (p : Phase) (k : Check) :
    ((refused accepted p k).outcome = .conflicted ↔
      accepted = .clear ∧ k = .ok ∧ p = .conflicted) ∧
    ((refused accepted p k).outcome = .rejected ↔
      accepted = .clear ∧ k = .ok ∧ p = .rejected) ∧
    ((refused accepted p k).commitRequested = Bool.true ↔ accepted = .clear) ∧
    (refused accepted p k).committedProgress = Bool.false := by
  have checks := restore_iff p k
  cases accepted <;> cases h : restore p k <;> simp [refused, h] <;> grind

/-- A native publication is the input to the Committed callback. An abort
during the step prevents progress. An abort or throw inside the callback
still exposes progress. Neither returns the receipt to the caller. -/
def finish (target : SDKRecovery.Target) (o c : SDKReceiptIdentity.Native)
    (accepted : Signal) (timing : Timing) : Result :=
  if accepted ≠ .clear then ⟨.uncertain, Bool.false, Bool.false⟩ else
    match SDKReceiptIdentity.published target o c with
    | none => ⟨.uncertain, Bool.true, Bool.false⟩
    | some r =>
      ⟨if timing = .clear then .success r else .uncertain, Bool.true,
        decide (timing ≠ .beforeProgress)⟩

theorem success_iff (target : SDKRecovery.Target) (o c : SDKReceiptIdentity.Native)
    (accepted : Signal) (timing : Timing) (r : SDKRecovery.Reply) :
    (finish target o c accepted timing).outcome = .success r ↔
      accepted = .clear ∧ timing = .clear ∧ SDKReceiptIdentity.observed target o ∧
        SDKFinality.commitAccepted target o.status c.status ∧
        SDKReceiptIdentity.consistent c ∧ c.head = o.head ∧ c.status.receipt = r := by
  rw [← SDKReceiptIdentity.published_iff]
  cases h : SDKReceiptIdentity.published target o c <;>
    cases accepted <;> cases timing <;> simp [finish, h]

theorem progress_iff (target : SDKRecovery.Target) (o c : SDKReceiptIdentity.Native)
    (accepted : Signal) (timing : Timing) :
    ((finish target o c accepted timing).commitRequested = Bool.true ↔ accepted = .clear) ∧
    ((finish target o c accepted timing).committedProgress = Bool.true ↔
      accepted = .clear ∧ timing ≠ .beforeProgress ∧
        (SDKReceiptIdentity.published target o c).isSome = Bool.true) := by
  cases h : SDKReceiptIdentity.published target o c <;>
    cases accepted <;> simp [finish, h]

/-- The same validated native reply permits all four caller histories.
For the same attempt, a later authorized reload with its saved receipt and
retained cache entry performs no new private exchange. Equality of inclusion
snapshots across invocations and availability of a retry are not assumed. -/
theorem late_abort_reload (a : SDKCommitRecovery.Attempt) (o c : SDKReceiptIdentity.Native)
    (r : SDKRecovery.Reply) (issued : SDKReceiptIdentity.published a.target o c = some r)
    (later : SDKFinality.Candidate) (s : SDKJournal.Store) (q : SDKJournal.Receipt)
    (encode : SDKJournal.Receipt → SDKPersistence.Bytes)
    (ready : SDKCommitRecovery.ready a a.stored later)
    (saved : a.cas = some q) (seen : SDKCommitRecovery.retained a s q) :
    finish a.target o c .clear .clear = ⟨.success r, Bool.true, Bool.true⟩ ∧
    finish a.target o c .clear .beforeProgress = ⟨.uncertain, Bool.true, Bool.false⟩ ∧
    finish a.target o c .clear .callbackAbort = ⟨.uncertain, Bool.true, Bool.true⟩ ∧
    finish a.target o c .clear .callbackFailure = ⟨.uncertain, Bool.true, Bool.true⟩ ∧
    q.identity.attempt = r.target.attempt ∧ q.identity.transaction = r.target.transaction ∧
    SDKCommitRecovery.resume a a.stored later s encode Bool.true Bool.true =
      ⟨a, s, Bool.false, Bool.false, some q⟩ := by
  have reload := (SDKCommitRecovery.committed_reload a later s q encode ready saved seen).2
  have target := (SDKReceiptIdentity.published_identity a.target o c r issued).1
  have matchesRequest := ready.2.2.2.1.2.2
  obtain ⟨sameTarget, sameIdentity, _⟩ := ready.2.2.2.2.2
  rw [sameTarget] at matchesRequest
  simp [finish, issued, reload, seen.1, ← sameIdentity, target, matchesRequest.1, matchesRequest.2.1]

end Noctium.SDKTransactionSurface
