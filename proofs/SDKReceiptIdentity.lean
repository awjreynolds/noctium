import proofs.SDKFinality

/-! Decoded receipts in the TypeScript transaction driver. The SDKRecovery
snapshot holds the transaction's inclusion height, block hash and contract
state digest. The native status also carries the finalized head at observation.
Rust authenticates ancestry, event, transaction and state. The host checks
canonical decimal heights and digest encoding before this model starts.
The structural checks below do not prove ancestry or validate a chain. -/
namespace Noctium.SDKReceiptIdentity

open SDKFinality SDKRecovery

structure Head where
  height : UInt64
  blockHash : String
  deriving DecidableEq

structure Native where
  status : Status
  head : Head

/-- The inclusion height is positive and no later than the finalized head.
The two hashes coincide exactly when the heights coincide. -/
abbrev consistent (n : Native) : Prop :=
  0 < n.status.receipt.snapshot.height ∧ n.status.receipt.snapshot.height ≤ n.head.height ∧
    (n.status.receipt.snapshot.height = n.head.height ↔
      n.status.receipt.snapshot.blockHash = n.head.blockHash)

abbrev observed (target : Target) (n : Native) : Prop :=
  observationAccepted target n.status ∧ consistent n

/-- The SDK checks the committed status and inclusion, then the extra
native head fields before returning the inclusion to application code. -/
def checkCommit (o c : Native) : InternalResult :=
  match postCommitResult o.status c.status with
  | .accepted =>
    if consistent c ∧ c.head = o.head then .accepted else .invalidReply
  | other => other

theorem accepted_iff (target : Target) (o c : Native) (ok : observed target o) :
    checkCommit o c = .accepted ↔
      commitAccepted target o.status c.status ∧ consistent c ∧ c.head = o.head := by
  rw [← post_commit_iff target o.status c.status ok.1]
  unfold checkCommit
  cases postCommitResult o.status c.status <;> simp [consistent, and_assoc]

theorem changed_head_invalid (target : Target) (o c : Native)
    (core : commitAccepted target o.status c.status) (changed : c.head ≠ o.head) :
    checkCommit o c = .invalidReply ∧
      transactSurface true (checkCommit o c) = .uncertain := by
  rw [checkCommit, (post_commit_iff target _ _ core.1).mpr core]
  simp [changed, transactSurface]

/-- Each invocation authenticates its own head. A later invocation may
observe another head. Its returned target and inclusion must still match
the current pin for the recovery provider to authorize a read. -/
def published (target : Target) (o c : Native) : Option Reply :=
  if observed target o ∧ checkCommit o c = .accepted then some c.status.receipt else none

theorem published_iff (target : Target) (o c : Native) (r : Reply) :
    published target o c = some r ↔
      observed target o ∧ commitAccepted target o.status c.status ∧
      consistent c ∧ c.head = o.head ∧ c.status.receipt = r := by
  by_cases ok : observed target o
  · simp [published, ok, accepted_iff target o c ok, and_assoc]
  · simp [published, ok]

theorem published_identity (target : Target) (o c : Native) (r : Reply)
    (issued : published target o c = some r) :
    r.target = target ∧ r.snapshot = o.status.receipt.snapshot := by
  obtain ⟨_, accepted, _, _, rfl⟩ := (published_iff target o c r).mp issued
  exact ⟨accepted.2.2.2.2.1, commit_reply_preserves_finality target _ _ accepted⟩

theorem pinned_recovery_iff (target : Target) (s : Session) (old : Finality)
    (pin : s.pinned = some old) (r : Reply) :
    recoveryAccepted target s r ↔ r.target = target ∧ r.snapshot = old := by
  constructor
  · intro accepted
    have ready := (ready_iff target (start s) (start s).latest false r).mp accepted.1
    simpa [start, pin, eq_comm (a := old)] using ready.2.2
  · rintro ⟨same, value⟩
    simp [recoveryAccepted, recoveryResult, finish, start, readPin, pin, same, value]

/-- No equality of heads across invocations is needed. Equal observed
inclusions suffice even when the second finalized head has advanced. -/
theorem recovery_iff (target : Target) (a b c d : Native) (first later : Reply)
    (initial : published target a b = some first)
    (retry : published target c d = some later)
    (s : Session) (pin : s.pinned = some first.snapshot) :
    recoveryAccepted target s later ↔
      c.status.receipt.snapshot = a.status.receipt.snapshot := by
  have orig := published_identity target a b first initial
  have next := published_identity target c d later retry
  rw [pinned_recovery_iff target s _ pin, orig.2, next.1, next.2]
  simp

theorem changed_snapshot_refused (target : Target) (s : Session) (old : Finality)
    (pin : s.pinned = some old) (r : Reply) (changed : r.snapshot ≠ old) :
    (recoveryResult target s r).2 = .invalid ∧
      readPin (recoveryResult target s r).1 = none ∧
      (recoveryResult target s r).1.pinned = some old := by
  simp [recoveryResult, finish, start, readPin, pin, Ne.symm changed]

end Noctium.SDKReceiptIdentity
