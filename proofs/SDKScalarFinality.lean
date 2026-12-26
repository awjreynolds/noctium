import proofs.SDKScalarControl
import proofs.SDKFinality

/-! Connect the checked ScalarWitness.claim invocation to the authenticated
private batch presented to the SDK store. The store view projects each
UIntRange<256> write to its key and decimal value. A completed invocation
hands off its actual staged journal, never a manufactured successful reply.

The host binds the contract, entrypoint, namespace, base revision and typed
journal to the authenticated attempt and digest. It verifies the finalized
transaction and state against the operation. This model compares the
projected batch under those assumptions. It does not authenticate bytes,
prove collision resistance or establish that Rust or IndexedDB implements
the model. Atomicity and receipt retention follow SDKJournal. -/
namespace Noctium.SDKScalarFinality

open Lean (Json)
open SDKScalarVerification (Request embed)
open SDKFinality (Candidate precommitAuthorized authorizedOrRefused)
open SDKJournal (Store Step token)

abbrev Batch := List (String × String)

def project (writes : SDKScalarControl.Journal) : Batch :=
  writes.map fun (key, value) => (key, toString value.val)

/-- Pending reads still have an overlay, but only completion freezes a batch. -/
def frozen (control : Json) (r : Request) : Option Batch :=
  match SDKScalarControl.run control r with
  | some (.completed _ writes _) => some (project writes)
  | _ => none

def expectedBatch (r : Request) : Batch := [("cache/last", toString r.expected.val)]

/-- Admission requires the independently supplied store request to match
the operation's frozen writes. The request's own acceptance flag, identity,
namespace, digest and revision pass unchanged to the finality and store checks. -/
def handoff (control : Json) (r : Request) (c : Candidate) (store : Store) : Step :=
  if frozen control r = some c.request.writes then authorizedOrRefused c store
  else ⟨store, none, Bool.false⟩

theorem frozen_iff (control : Json) (r : Request) (writes : Batch) :
    frozen control r = some writes ↔
      SDKScalarControl.checked control = Bool.true ∧ r.valid ∧ writes = expectedBatch r := by
  constructor
  · intro h
    have checked : SDKScalarControl.checked control = Bool.true := by
      cases ok : SDKScalarControl.checked control
      · simp [frozen, SDKScalarControl.run, ok] at h
      · rfl
    have done : SDKScalarControl.successful control r = Bool.true := by
      unfold frozen at h
      unfold SDKScalarControl.successful
      cases eq : SDKScalarControl.run control r with
      | none => simp [eq] at h
      | some outcome => cases outcome <;> first | rfl | simp [eq] at h
    have valid := (SDKScalarControl.success_iff control checked r).mp done
    refine ⟨checked, valid, ?_⟩
    rw [frozen, SDKScalarControl.successful_observation control checked r valid,
      SDKScalarControl.successful_journal_is_latest_stage r valid] at h
    exact (Option.some.inj h).symm
  · rintro ⟨checked, valid, rfl⟩
    rw [frozen, SDKScalarControl.successful_observation control checked r valid,
      SDKScalarControl.successful_journal_is_latest_stage r valid]
    rfl

theorem waiting_refused (control : Json) (r : Request) (c : Candidate) (store : Store)
    {calls writes site}
    (waiting : SDKScalarControl.run control r = some (.waiting calls writes site)) :
    handoff control r c store = ⟨store, none, Bool.false⟩ := by
  simp [handoff, frozen, waiting]

theorem failure_refused (control : Json) (r : Request) (c : Candidate) (store : Store)
    {calls} (failed : SDKScalarControl.run control r = some (.failed calls)) :
    handoff control r c store = ⟨store, none, Bool.false⟩ := by
  simp [handoff, frozen, failed]

theorem changed_batch_refused (control : Json) (r : Request) (c : Candidate) (store : Store)
    (changed : c.request.writes ≠ expectedBatch r) :
    handoff control r c store = ⟨store, none, Bool.false⟩ := by
  simp [handoff, frozen_iff, changed]

theorem unauthorized_refused (control : Json) (r : Request) (c : Candidate) (store : Store)
    (denied : ¬ precommitAuthorized c) :
    handoff control r c store = ⟨store, none, Bool.false⟩ := by
  simp [handoff, authorizedOrRefused, denied]

/-- Readiness, a correlated precommit observation and freshness are independently
necessary. In particular a pending overlay cannot authorize an empty CAS. -/
theorem applied_iff (control : Json) (r : Request) (c : Candidate) (store : Store) :
    (handoff control r c store).appliedNow = Bool.true ↔
      (SDKScalarControl.checked control = Bool.true ∧ r.valid ∧
        c.request.writes = expectedBatch r) ∧
      precommitAuthorized c ∧ store.cache c.request.identity.attempt = none ∧
      c.request.identity.base = token (store.revision c.request.space) ∧
      store.revision c.request.space < 2^64 - 1 := by
  rw [← frozen_iff, ← SDKFinality.applied_iff]
  by_cases matchBatch : frozen control r = some c.request.writes <;> simp [handoff, matchBatch]

/-- A competing private writer wins before CAS. The operation's retained
conflict survives even if the private revision advances again. -/
theorem stale_base_conflict (control : Json) (r : Request) (c : Candidate) (store : Store)
    (later : List SDKJournal.Request)
    (batch : frozen control r = some c.request.writes)
    (authorized : precommitAuthorized c)
    (fresh : store.cache c.request.identity.attempt = none)
    (stale : c.request.identity.base ≠ token (store.revision c.request.space)) :
    let first := handoff control r c store
    let delayed := SDKJournal.run first.store later
    first.appliedNow = Bool.false ∧ first.store.revision = store.revision ∧
      first.store.applied = store.applied ∧
      handoff control r c delayed =
        ⟨delayed, some ⟨c.request.identity, store.revision c.request.space, Bool.false⟩,
          Bool.false⟩ := by
  have conflict := SDKFinality.stale_store_revision_conflicts_without_writing
    c authorized store later fresh stale
  simp only [handoff, ite_eq_left batch]
  refine ⟨conflict.1, conflict.2.1, conflict.2.2.1, ?_⟩
  rw [SDKFinality.authorized_transition_uses_request _ _ authorized]
  exact conflict.2.2.2

open Verification NativeRelation SDKScalarImpact

/-- Acceptance of the decoded relation and Impact model fixes the successful
invocation and the value of the final write. Even after an intervening history
the lost acknowledgement can only be recovered from the original receipt. -/
theorem native_commit_once (control plan call : Json)
    (ok : SDKScalarControl.checked control = Bool.true)
    (matched : Matches plan) (relation : SDKScalarRelation.checked call = Bool.true)
    (hash : Hash) (r : Request) (old : Fin 256) (given proposed : Scalar)
    (after : NativeState.Machine)
    (accepted : Accepted plan call hash (embed r.expected) (embed old) given proposed
      r.privateFields after)
    (c : Candidate) (store : Store) (later : List SDKJournal.Request)
    (correlated : c.request.writes = project (SDKScalarControl.interpret r).invocationWrites)
    (authorized : precommitAuthorized c)
    (fresh : store.cache c.request.identity.attempt = none)
    (base : c.request.identity.base = token (store.revision c.request.space))
    (room : store.revision c.request.space < 2^64 - 1) :
    let first := handoff control r c store
    let lost := SDKFinality.dropAcknowledgement first
    let delayed := SDKJournal.run lost.store later
    given = embed r.expected ∧ proposed = embed r.expected ∧ after = successor (embed r.expected) ∧
      lost.reply = none ∧ lost.appliedNow = Bool.true ∧
      lost.store.applied =
        (c.journalNamespace, [("cache/last", toString proposed.val)]) :: store.applied ∧
      lost.store.revision c.request.space = store.revision c.request.space + 1 ∧
      handoff control r c delayed =
        ⟨delayed, some ⟨c.request.identity, store.revision c.request.space + 1, Bool.true⟩,
          Bool.false⟩ := by
  obtain ⟨done, givenEq, proposedEq, successorEq⟩ :=
    (SDKScalarControl.native_completion control plan call ok matched relation hash
      r old given proposed after).mp accepted
  have valid := (SDKScalarControl.success_iff control ok r).mp done
  have writes : c.request.writes = expectedBatch r := by
    rw [correlated, (SDKScalarControl.interpret_completed_iff r).mpr valid,
      SDKScalarControl.successful_journal_is_latest_stage r valid]
    rfl
  have batch := (frozen_iff control r c.request.writes).mpr ⟨ok, valid, writes⟩
  have once := SDKFinality.authorized_commit_retries_once c authorized store later fresh base room
  have namespaceEq := authorized.2.2.2.2.1
  simp only [handoff, ite_eq_left batch, SDKFinality.dropAcknowledgement]
  refine ⟨givenEq, proposedEq, successorEq, trivial, once.1, ?_, once.2.2.1, ?_⟩
  · rw [once.2.1, writes, namespaceEq, proposedEq]
    rfl
  · rw [SDKFinality.authorized_transition_uses_request _ _ authorized]
    exact once.2.2.2

end Noctium.SDKScalarFinality
