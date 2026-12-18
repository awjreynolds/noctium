import proofs.SDKTransactionSurface

/-! One call to interruptible with an installed abort listener. A delivery
denotes a reaction reaching the Promise race, not a request to abort. A
callback fulfills with clear or rejects with failed. The listener delivers
aborted. We assume the winning reaction and the subsequent finally cleanup
actually run. Nothing here bounds scheduling or proves event delivery.

The cleanup obligation tracks the SDK's explicit removeEventListener call.
A once listener may already have detached when dispatching an abort. Only
the cleanup step releases a decision to the existing transaction model. -/
namespace Noctium.SDKPendingProgress

open SDKTransactionSurface

inductive Gate where
  | waiting
  | selected (winner : Signal)
  | cleaned (winner : Signal)
  deriving DecidableEq

inductive Event where
  | deliver (reaction : Signal)
  | cleanup

def step : Gate → Event → Gate × List Signal
  | .waiting, .deliver s => (.selected s, [])
  | .selected s, .cleanup => (.cleaned s, [s])
  | gate, _ => (gate, [])

def run : Gate → List Event → Gate × List Signal
  | gate, [] => (gate, [])
  | gate, event :: rest =>
    let (next, released) := step gate event
    let (last, later) := run next rest
    (last, released ++ later)

theorem no_delivery (events : List Event) (h : ∀ e ∈ events, e = .cleanup) :
    run .waiting events = (.waiting, []) := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨rfl, tail⟩ := List.forall_mem_cons.mp h
    simp [run, step, ih tail]

theorem after_cleanup (winner : Signal) (events : List Event) :
    run (.cleaned winner) events = (.cleaned winner, []) := by
  induction events with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [run, step, ih]

theorem awaiting_cleanup (winner : Signal) (later : List Signal) :
    run .waiting ((winner :: later).map Event.deliver) = (.selected winner, []) := by
  induction later with
  | nil => rfl
  | cons head rest ih => simpa [run, step] using ih

/-- Any later reactions before cleanup leave the winner unchanged. After
cleanup even repeated notifications and cleanups cannot resume the caller. -/
theorem released_once (winner : Signal) (lag : List Signal) (tail : List Event) :
    run .waiting ((winner :: lag).map Event.deliver ++ .cleanup :: tail) =
      (.cleaned winner, [winner]) := by
  induction lag with
  | nil => simp [run, step, after_cleanup]
  | cons head rest ih => simpa [run, step] using ih

def interrupted (lag : List Signal) (tail : List Event) :=
  run .waiting ((Signal.aborted :: lag).map Event.deliver ++ .cleanup :: tail)

def atPrepared (first repeated : SDKPersistence.Driver.Reply) (signals : List Signal) :=
  signals.map fun s => before s first repeated .ok

def atAccepted (target : SDKRecovery.Target) (o c : SDKReceiptIdentity.Native)
    (signals : List Signal) :=
  signals.map fun s => finish target o c s .clear

def atCommitted (target : SDKRecovery.Target) (o c : SDKReceiptIdentity.Native)
    (signals : List Signal) :=
  signals.map fun s => finish target o c .clear (match s with
    | .clear => .clear
    | .failed => .callbackFailure
    | .aborted => .callbackAbort)

/-- A confirmed cancellation depends on the journal acknowledgement, never
on whether the interrupted progress callback subsequently returned. -/
theorem prepared_effect (lag : List Signal) (tail : List Event)
    (first repeated : SDKPersistence.Driver.Reply) :
    let trace := SDKPersistence.Driver.run .cancel first repeated .ok
    let result := atPrepared first repeated (interrupted lag tail).2
    (result = [some .cancelled] ↔ trace.stop = .cancelled) ∧
    (trace.stop ≠ .cancelled → result = [some .providerFailed]) := by
  rw [interrupted, released_once]
  by_cases h : (SDKPersistence.Driver.run .cancel first repeated .ok).stop = .cancelled <;>
    simp [atPrepared, before, action, h]

theorem accepted_effect (lag : List Signal) (tail : List Event)
    (target : SDKRecovery.Target) (o c : SDKReceiptIdentity.Native) :
    atAccepted target o c (interrupted lag tail).2 =
      [⟨.uncertain, Bool.false, Bool.false⟩] := by
  rw [interrupted, released_once]
  rfl

/-- The Committed callback is reachable only after a checked publication.
Reusing the durable receipt needs the separate reload and store premises. -/
theorem committed_effect (lag : List Signal) (tail : List Event)
    (a : SDKCommitRecovery.Attempt) (o c : SDKReceiptIdentity.Native)
    (r : SDKRecovery.Reply) (issued : SDKReceiptIdentity.published a.target o c = some r)
    (later : SDKFinality.Candidate) (s : SDKJournal.Store) (q : SDKJournal.Receipt)
    (encode : SDKJournal.Receipt → SDKPersistence.Bytes)
    (ready : SDKCommitRecovery.ready a a.stored later)
    (saved : a.cas = some q) (seen : SDKCommitRecovery.retained a s q) :
    atCommitted a.target o c (interrupted lag tail).2 = [⟨.uncertain, Bool.true, Bool.true⟩] ∧
    q.identity.attempt = r.target.attempt ∧ q.identity.transaction = r.target.transaction ∧
    SDKCommitRecovery.resume a a.stored later s encode Bool.true Bool.true =
      ⟨a, s, Bool.false, Bool.false, some q⟩ := by
  have checked := late_abort_reload a o c r issued later s q encode ready saved seen
  rw [interrupted, released_once]
  exact ⟨congrArg (fun x => [x]) checked.2.2.1, checked.2.2.2.2⟩

end Noctium.SDKPendingProgress
