import proofs.SDKPersistence

/-! The observer starts after signing and stops at the first chain request or
terminal driver status. Each response describes a host outcome, independently
of whether the store already wrote the bytes. A late response to the previous
request is excluded by the driver's request ID check, tested separately.
The model assumes a fresh attempt, serial admission and binding digests. -/
namespace Noctium.SDKPersistence.Driver

inductive Action where
  | submit | cancel
  deriving DecidableEq

inductive Reply where
  | ok | missing | crossed | digest | zero | future | stale
  deriving DecidableEq

inductive Retry where
  | none | automatic | explicitCancel
  deriving DecidableEq

inductive Stop where
  | preparedError | submittedError | handoff | cancelledError | cancelled
  deriving DecidableEq

structure Trace where
  retry : Retry
  stop : Stop
  deriving DecidableEq

/-- Only a failed first persist in a submit command automatically reissues
the request. A failed cancellation instead needs a second cancel command. -/
def retryFor (action : Action) (first : Reply) : Retry :=
  match action, first with
  | .submit, .missing => .automatic
  | .cancel, .ok => .none
  | .cancel, _ => .explicitCancel
  | _, _ => .none

def run (action : Action) (first repeated submitted : Reply) : Trace :=
  let retry := retryFor action first
  let last := if retry = .none then first else repeated
  let stop := match action with
    | .cancel => if last = .ok then .cancelled else .cancelledError
    | .submit =>
      if last ≠ .ok then .preparedError
      else if submitted = .ok then .handoff else .submittedError
  ⟨retry, stop⟩

theorem handoff_iff (action : Action) (first repeated submitted : Reply) :
    (run action first repeated submitted).stop = .handoff ↔
      action = .submit ∧ (first = .ok ∨ first = .missing ∧ repeated = .ok) ∧
        submitted = .ok := by
  cases action <;> cases first <;> by_cases h : repeated = .ok <;> simp [run, retryFor, h]

theorem cancellation_iff (first repeated submitted : Reply) :
    (run .cancel first repeated submitted).stop = .cancelled ↔ first = .ok ∨ repeated = .ok := by
  cases first <;> simp [run, retryFor]

theorem cancellation_retry_iff (first repeated submitted : Reply) :
    (run .cancel first repeated submitted).retry = .explicitCancel ↔ first ≠ .ok := by
  cases first <;> simp [run, retryFor]

theorem automatic_iff (action : Action) (first repeated submitted : Reply) :
    (run action first repeated submitted).retry = .automatic ↔
      action = .submit ∧ first = .missing := by
  cases action <;> cases first <;> simp [run, retryFor]

/-- When the host did write the initial record, a retry with the same bytes
and absent token retains revision 1. The pre-broadcast record changes phase
and therefore bytes, so its first successful write must advance to 2. -/
theorem store_sequence (initial submitted : Bytes) (changed : submitted ≠ initial) :
    persist true none none initial = .written ⟨1, initial⟩ ∧
    persist true (some ⟨1, initial⟩) none initial = .retained 1 ∧
    persist true (some ⟨1, initial⟩) (some 1) submitted = .written ⟨2, submitted⟩ := by
  refine ⟨rfl, first_retry initial, ?_⟩
  exact (advance_iff true ⟨1, initial⟩ (some 1) submitted).mpr ⟨rfl, changed, rfl, by change 1 < maxRevision; decide⟩

end Noctium.SDKPersistence.Driver
