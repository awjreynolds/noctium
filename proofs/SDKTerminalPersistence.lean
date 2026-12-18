import proofs.SDKPersistence

/-! Same-driver terminal persistence after a validated successful private CAS.
The record, attempt identity and original chain receipt stay fixed. Bytes stand
for a digest bound to the exact record. The store supplies acknowledgements
from serialized persistence decisions. The model issues only attempt writes.
It excludes fresh CAS, conflict, reload and finality authentication. -/
namespace Noctium.SDKTerminalPersistence

open SDKPersistence

structure Terminal where
  identity : Nat
  bytes : Bytes
  receipt : Nat

structure Ack where
  identity : Nat
  bytes : Bytes
  revision : Nat

structure State where
  stored : Entry
  acknowledged : Entry
  pending : Option Nat
  runtimeAcknowledged : Bool
  observedReceipt : Option Nat

def issue (s : State) (id : Nat) : State := {s with pending := some id}

/-- A write changes the journal even if the caller never receives its reply. -/
def service (t : Terminal) (s : State) : State × Decision :=
  let decision := persist true (some s.stored) (some s.acknowledged.revision) t.bytes
  match decision with
  | .written entry => ({s with stored := entry}, decision)
  | _ => (s, decision)

def reply (t : Terminal) : Decision → Option Ack
  | .refused => none
  | .retained revision => some ⟨t.identity, t.bytes, revision⟩
  | .written entry => some ⟨t.identity, entry.bytes, entry.revision⟩

/-- An old request ID cannot consume the active retry. A malformed reply to
the active request ends that step without acknowledging the record. -/
def complete (t : Terminal) (s : State) (id : Nat) (ack : Option Ack)
    (runtimeAck : Bool) : State :=
  if s.pending = some id then
    let idle := {s with pending := none}
    match ack with
    | none => idle
    | some a =>
      let revision := if s.acknowledged.bytes = t.bytes then s.acknowledged.revision
        else s.acknowledged.revision + 1
      if a.identity = t.identity ∧ a.bytes = t.bytes ∧ a.revision = revision ∧
          revision ≤ maxRevision then
        { idle with
          acknowledged := ⟨a.revision, a.bytes⟩
          runtimeAcknowledged := s.runtimeAcknowledged || runtimeAck }
      else idle
  else s

/-- The terminal commit step succeeds after both acknowledgements. Only the
already authenticated inclusion is released through this projection. Its
observation remains available before the terminal commit succeeds. -/
def detachable (t : Terminal) (s : State) : Bool :=
  s.pending.isNone && (s.acknowledged.bytes == t.bytes) && s.runtimeAcknowledged

def publish (t : Terminal) (s : State) : Option Nat :=
  if detachable t s then s.observedReceipt else none

theorem late_reply_preserves (t : Terminal) (s : State) (active old : Nat)
    (different : active ≠ old) (ack : Option Ack) (runtimeAck : Bool) :
    complete t (issue s active) old ack runtimeAck = issue s active := by
  simp [complete, issue, different]

inductive Fault where
  | beforeWrite | afterWrite | wrongDigest | staleRevision

def Fault.writes : Fault → Bool
  | .beforeWrite => false
  | _ => true

def Fault.response : Fault → Option Ack → Option Ack
  | .beforeWrite, _ | .afterWrite, _ => none
  | .wrongDigest, ack => ack.map fun a => {a with bytes := 0 :: a.bytes}
  | .staleRevision, ack => ack.map fun a => {a with revision := a.revision - 1}

structure Trace where
  failed : State
  retry : State
  afterLate : State
  decision : Decision
  done : State

def run (t : Terminal) (accepted : Entry) (fault : Fault) (first second : Nat)
    (runtimeAck : Bool) : Trace :=
  let request := issue ⟨accepted, accepted, none, false, some t.receipt⟩ first
  let (stored, decision) := if fault.writes then service t request else (request, .refused)
  let ack := reply t decision
  let failed := complete t stored first (fault.response ack) true
  let retry := issue failed second
  let afterLate := complete t retry first ack true
  let (retried, finalDecision) := service t afterLate
  ⟨failed, retry, afterLate, finalDecision,
    complete t retried second (reply t finalDecision) runtimeAck⟩

/-- The retry writes exactly once or retains the same durable entry. Until
the correlated terminal reply and runtime acknowledgement arrive, an
in-memory committed receipt alone grants neither detachment nor publication. -/
theorem terminal_retry (t : Terminal) (accepted : Entry) (fault : Fault)
    (first second : Nat) (different : second ≠ first) (runtimeAck : Bool)
    (positive : 0 < accepted.revision) (room : accepted.revision < maxRevision)
    (changed : t.bytes ≠ accepted.bytes) :
    let next : Entry := ⟨accepted.revision + 1, t.bytes⟩
    let trace := run t accepted fault first second runtimeAck
    trace.failed = ⟨if fault.writes then next else accepted, accepted, none, false, some t.receipt⟩ ∧
      detachable t trace.failed = false ∧ publish t trace.failed = none ∧
      trace.afterLate = trace.retry ∧ detachable t trace.afterLate = false ∧
      trace.decision = (if fault.writes then .retained next.revision else .written next) ∧
      trace.done = ⟨next, next, none, runtimeAck, some t.receipt⟩ ∧
      detachable t trace.done = runtimeAck ∧ publish t trace.done =
        (if runtimeAck then some t.receipt else none) := by
  have wrote := (advance_iff true accepted (some accepted.revision) t.bytes).mpr
    ⟨rfl, changed, rfl, room⟩
  have retained := lost_ack_retry (some accepted) (by simp [positive])
    (some accepted.revision) t.bytes _ wrote
  have bounded := Nat.succ_le_of_lt room
  have oldBytes : accepted.bytes ≠ t.bytes := Ne.symm changed
  have digest : 0 :: t.bytes ≠ t.bytes := by
    intro equal
    have lengths := congrArg List.length equal
    simp at lengths
  cases fault <;> simp [run, issue, service, reply, complete, Fault.writes,
    Fault.response, detachable, publish, wrote, retained, bounded, different,
    oldBytes, digest]

/-- Retry after the terminal journal acknowledgement was accepted but the
runtime acknowledgement was refused. The current revision anchors the retry. -/
def retryRuntime (t : Terminal) (s : State) (id : Nat) (runtimeAck : Bool) : Decision × State :=
  let (stored, decision) := service t (issue s id)
  (decision, complete t stored id (reply t decision) runtimeAck)

theorem retry_runtime_retains (t : Terminal) (revision : Nat) (bounded : revision ≤ maxRevision)
    (id : Nat) (runtimeAck : Bool) :
    let terminal : Entry := ⟨revision, t.bytes⟩
    let retry := retryRuntime t ⟨terminal, terminal, none, false, some t.receipt⟩ id runtimeAck
    retry.1 = .retained revision ∧
      retry.2 = ⟨terminal, terminal, none, runtimeAck, some t.receipt⟩ ∧
      publish t retry.2 = (if runtimeAck then some t.receipt else none) := by
  simp [retryRuntime, service, issue, persist, complete, reply, publish, detachable, bounded]

end Noctium.SDKTerminalPersistence
