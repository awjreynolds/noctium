import proofs.SDKPersistenceDriver

/-! The local driver observer sees the retry kind and stopping status. The
input columns of the replay describe test stimuli, not extra observations.
The journal service sees the request bytes separately. No statement here
covers timings, diagnostic text, record contents or later chain results. -/
namespace Noctium.SDKPersistence.Driver

/-- Release the command, retry kind and whether each reached stage succeeded.
Unused responses and the particular cause of a refused write are omitted. -/
def disclosure (action : Action) (first repeated submitted : Reply) :
    Action × Retry × Bool × Option Bool :=
  let retry := retryFor action first
  let last := if retry = .none then first else repeated
  (action, retry, decide (last = .ok),
    if action = .submit ∧ last = .ok then some (decide (submitted = .ok)) else none)

/-- Equality of the observed traces is equivalent to agreement on exactly
the released decisions, even across different actions and host replies. -/
theorem two_run_iff (a b : Action) (x y z u v w : Reply) :
    run a x y z = run b u v w ↔ disclosure a x y z = disclosure b u v w := by
  unfold run disclosure
  generalize retryFor a x = r
  generalize retryFor b u = s
  generalize (if r = Retry.none then x else y) = left
  generalize (if s = Retry.none then u else v) = right
  cases a <;> cases b <;> simp only [Trace.mk.injEq, Prod.mk.injEq] <;> grind

/-- A successful retry still exposes the earlier missing acknowledgement. -/
theorem retry_visible :
    (run .submit .ok .ok .ok).stop = .handoff ∧
    (run .submit .missing .ok .ok).stop = .handoff ∧
    run .submit .ok .ok .ok ≠ run .submit .missing .ok .ok := by decide

/-- At the Submitted write, a stale revision and a wrong digest have the
same visible outcome. Neither trace requests a broadcast. -/
theorem submitted_faults :
    run .submit .ok .ok .stale = run .submit .ok .ok .digest ∧
    (run .submit .ok .ok .stale).stop = .submittedError := by decide

end Noctium.SDKPersistence.Driver
