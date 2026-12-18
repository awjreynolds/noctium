import proofs.SDKRecovery

/-! Two overlapping recovery calls on one transport. Both start before either
promise fulfills. At each fulfillment we observe the caller's outcome and
which finalized snapshot authorizes a read immediately afterwards. The
snapshot denotes the authorization held by the transport, not the contents
of a cell returned to a caller.

Use the decoded, authenticated receipt model of SDKRecovery. Cancellation
is sampled after dispatch at fulfillment. Pre-aborted calls, rejected
promises, malformed encodings, reentrant getters and readCell failures lie
outside this model. A stale caller receives uncertain even when the newer
call has already enabled reads. -/
namespace Noctium.SDKRecoveryCallbacks
open SDKRecovery

structure Callback where
  cancelled : Bool
  reply : Reply

inductive Order where
  | oldFirst
  | newFirst
  deriving DecidableEq

structure Observation where
  outcome : Outcome
  authorized : Option Finality
  deriving DecidableEq

abbrev Trace := Observation × Observation

private def observe (result : Session × Outcome) : Observation :=
  ⟨result.2, readPin result.1⟩

private def settle (target : Target) (s : Session) (token : Nat) (cb : Callback) :=
  finish target s token cb.cancelled cb.reply

/-- Chronological observations paired with the final transport state. The
two tokens come from the start order, independent of callback order. -/
def run (target : Target) (s : Session) (old new : Callback) (order : Order) : Trace × Session :=
  let first := start s
  let both := start first
  match order with
  | .oldFirst =>
    let a := settle target both first.latest old
    let b := settle target a.1 both.latest new
    ((observe a, observe b), b.1)
  | .newFirst =>
    let a := settle target both both.latest new
    let b := settle target a.1 first.latest old
    ((observe a, observe b), b.1)

def expected (order : Order) (result : Outcome) (authorization : Option Finality) : Trace :=
  match order with
  | .oldFirst => (⟨.uncertain, none⟩, ⟨result, authorization⟩)
  | .newFirst => (⟨result, authorization⟩, ⟨.uncertain, authorization⟩)

def current (target : Target) (s : Session) (new : Callback) :=
  let both := start (start s)
  settle target both both.latest new

theorem both_starts_revoke (s : Session) :
    readPin (start s) = none ∧ readPin (start (start s)) = none ∧
    (start (start s)).pinned = s.pinned :=
  ⟨start_revokes s, start_revokes (start s), rfl⟩

/-- Only the newest callback decides the final session. Earlier fulfillment
observes revoked reads. Later fulfillment observes the newest decision. -/
theorem ordered (target : Target) (s : Session) (old new : Callback) (order : Order) :
    run target s old new order =
      (expected order (current target s new).2 (readPin (current target s new).1),
       (current target s new).1) := by
  have before : (start s).latest ≠ (start (start s)).latest := Nat.ne_of_lt (Nat.lt_succ_self _)
  have preserved : (current target s new).1.latest = (start (start s)).latest := by
    simp [current, settle, finish]
    repeat' split
    all_goals rfl
  have after : (start s).latest ≠ (current target s new).1.latest := by rwa [preserved]
  cases order with
  | oldFirst =>
    simp only [run, settle, stale_unchanged target _ _ old.cancelled old.reply before]
    rfl
  | newFirst =>
    change ((observe (current target s new),
      observe (finish target (current target s new).1 (start s).latest old.cancelled old.reply)),
      (finish target (current target s new).1 (start s).latest old.cancelled old.reply).1) = _
    rw [stale_unchanged _ _ _ _ _ after]
    rfl

theorem old_independent (target : Target) (s : Session) (a b new : Callback) (order : Order) :
    run target s a new order = run target s b new order := by
  rw [ordered, ordered]

theorem cancellation_first (target : Target) (s : Session) (old new : Callback) (order : Order)
    (cancelled : new.cancelled = true) :
    run target s old new order = (expected order .uncertain none, start (start s)) := by
  rw [ordered]
  simp [current, settle, finish, cancelled, start, readPin]

theorem invalid_current (target : Target) (s : Session) (old new : Callback) (order : Order)
    (active : new.cancelled = false)
    (crossed : new.reply.target ≠ target ∨
      (s.pinned ≠ none ∧ s.pinned ≠ some new.reply.snapshot)) :
    run target s old new order = (expected order .invalid none, start (start s)) := by
  rw [ordered]
  simp [current, settle, finish, active, start, crossed, readPin]

theorem ready_current (target : Target) (s : Session) (old new : Callback) (order : Order)
    (active : new.cancelled = false) (matched : new.reply.target = target)
    (compatible : s.pinned = none ∨ s.pinned = some new.reply.snapshot) :
    run target s old new order =
      (expected order .ready (some new.reply.snapshot),
       {start (start s) with pinned := some new.reply.snapshot, readable := true}) := by
  rw [ordered]
  rcases compatible with fresh | pinned <;>
    simp [current, settle, finish, start, *, readPin]

/-- Same public order and a crossed current target in both runs. Neither
initial pin, stale reply nor supplied finality changes these observations. -/
theorem crossed_two_run (target : Target) (s t : Session) (a b x y : Callback) (order : Order)
    (activeX : x.cancelled = false) (activeY : y.cancelled = false)
    (crossedX : x.reply.target ≠ target) (crossedY : y.reply.target ≠ target) :
    (run target s a x order).1 = (run target t b y order).1 ∧
    (run target s a x order).1 = expected order .invalid none := by
  rw [invalid_current _ _ _ _ _ activeX (.inl crossedX),
      invalid_current _ _ _ _ _ activeY (.inl crossedY)]
  exact ⟨rfl, rfl⟩

end Noctium.SDKRecoveryCallbacks
