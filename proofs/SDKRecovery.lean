import Std

/-! Read authorization for one SDK transport. The host authenticates a finalized
receipt and Rust checks each cell against its plan and state digests. We model
identified, decoded receipts after those checks. Tokens represent fresh JS
symbols. A callback settles at most once, as for a Promise. -/
namespace Noctium.SDKRecovery

structure Target where
  attempt : String
  transaction : String
  address : String
  deriving DecidableEq

structure Finality where
  height : UInt64
  blockHash : String
  stateHash : String
  deriving DecidableEq

structure Reply where
  target : Target
  snapshot : Finality

structure Session where
  latest : Nat
  pinned : Option Finality
  readable : Bool

inductive Outcome where
  | uncertain
  | invalid
  | ready
  deriving DecidableEq

def start (s : Session) : Session :=
  {s with latest := s.latest + 1, readable := false}

def finish (expected : Target) (s : Session) (token : Nat)
    (cancelled : Bool) (reply : Reply) : Session × Outcome :=
  if token ≠ s.latest then (s, .uncertain)
  else if cancelled then ({s with readable := false}, .uncertain)
  else if reply.target ≠ expected ∨ (s.pinned ≠ none ∧ s.pinned ≠ some reply.snapshot) then
    ({s with readable := false}, .invalid)
  else ({s with pinned := some reply.snapshot, readable := true}, .ready)

def readPin (s : Session) := if s.readable then s.pinned else none

theorem start_revokes (s : Session) : readPin (start s) = none := by
  rfl

theorem stale_unchanged (target : Target) (s : Session) (token : Nat)
    (cancelled : Bool) (reply : Reply) (stale : token ≠ s.latest) :
    finish target s token cancelled reply = (s, .uncertain) := by
  simp [finish, stale]

theorem ready_iff (target : Target) (s : Session) (token : Nat)
    (cancelled : Bool) (reply : Reply) :
    (finish target s token cancelled reply).2 = .ready ↔
      token = s.latest ∧ cancelled = false ∧ reply.target = target ∧
      (s.pinned = none ∨ s.pinned = some reply.snapshot) := by
  unfold finish
  cases cancelled <;> (repeat' split) <;> simp_all <;> grind

theorem immutable_pin (target : Target) (s : Session) (token : Nat)
    (cancelled : Bool) (reply : Reply) (pin : Finality) (known : s.pinned = some pin) :
    (finish target s token cancelled reply).1.pinned = some pin := by
  unfold finish
  (repeat' split) <;> simp_all <;> grind

theorem refused_latest (target : Target) (s : Session) (cancelled : Bool) (reply : Reply)
    (failed : (finish target s s.latest cancelled reply).2 ≠ .ready) :
    readPin (finish target s s.latest cancelled reply).1 = none := by
  unfold finish at *
  (repeat' split) <;> simp_all [readPin]

/-- Any number of older replies, including matches, leaves the latest
decision intact. A failed retry cannot re-enable a previously pinned read. -/
def deliver (target : Target) (s : Session) (callbacks : List (Nat × Bool × Reply)) :=
  callbacks.foldl (fun state cb => (finish target state cb.1 cb.2.1 cb.2.2).1) s

theorem late_sequence (target : Target) (s : Session) (callbacks : List (Nat × Bool × Reply))
    (old : ∀ cb ∈ callbacks, cb.1 < s.latest) : deliver target s callbacks = s := by
  induction callbacks with
  | nil => rfl
  | cons cb rest ih =>
    have lt := old cb (by simp)
    have eq := stale_unchanged target s cb.1 cb.2.1 cb.2.2 (Nat.ne_of_lt lt)
    change deliver target (finish target s cb.1 cb.2.1 cb.2.2).1 rest = s
    rw [eq]
    exact ih (fun c h => old c (by simp [h]))

/-- The local caller sees the outcome and whether reads are enabled.
After a crossed target the old pin and supplied snapshot are both hidden. -/
def failureView (target : Target) (s : Session) (reply : Reply) :=
  let result := finish target (start s) (start s).latest false reply
  (result.2, (readPin result.1).isSome)

theorem crossed_two_run (target : Target) (s t : Session) (a b : Reply)
    (ha : a.target ≠ target) (hb : b.target ≠ target) :
    failureView target s a = failureView target t b ∧
    failureView target s a = (.invalid, false) := by
  simp [failureView, finish, ha, hb, readPin]

end Noctium.SDKRecovery
