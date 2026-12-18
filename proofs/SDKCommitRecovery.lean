import proofs.SDKPersistence
import proofs.SDKScalarFinality

/-! Recovery of an applied private CAS whose reply never reached the client.

This projection covers decoded Accepted and Committed attempts. A refusal
means no successful commit evidence here. Conflicted attempts use the
separate SDKFinality conflict branch. The attempt entry and the private store
have independent revisions. We assume authenticated re-observation on each
load, preflight of the runtime identity, canonical encoding binding the decoded
record to its bytes, serialized attempt persistence and the atomic, retained
receipt cache of SDKJournal. The Accepted entry carries no full inclusion
snapshot. Equality of observations across cold starts requires external
evidence. The theorem concerns the private request and its receipt. -/
namespace Noctium.SDKCommitRecovery

open SDKFinality SDKJournal SDKPersistence

structure Attempt where
  stored : Entry
  target : SDKRecovery.Target
  identity : Identity
  space : String
  writes : List (String × String)
  cas : Option Receipt
  deriving DecidableEq

def awaiting (e : Entry) (c : Candidate) : Attempt :=
  ⟨e, c.target, c.request.identity, c.request.space, c.request.writes, none⟩

def committed (a : Attempt) (r : Receipt) (bytes : SDKPersistence.Bytes) : Attempt :=
  {a with stored := ⟨a.stored.revision + 1, bytes⟩, cas := some r}

/-- The cache key alone omits the batch and namespace. Compare both against
the decoded attempt, and recheck the current entry before calling the store. -/
abbrev ready (a : Attempt) (current : Entry) (c : Candidate) : Prop :=
  current = a.stored ∧ 0 < current.revision ∧ current.revision ≤ maxRevision ∧
    precommitAuthorized c ∧
    c.observed.phase = (if a.cas.isSome then Phase.committed else Phase.awaitingCas) ∧
    c.target = a.target ∧ c.request.identity = a.identity ∧
    c.request.space = a.space ∧ c.request.writes = a.writes

structure Result where
  attempt : Attempt
  store : Store
  called : _root_.Bool
  appliedNow : _root_.Bool
  acknowledged : Option Receipt

def unchanged (a : Attempt) (s : Store) : Result := ⟨a, s, Bool.false, Bool.false, none⟩

abbrev retained (a : Attempt) (s : Store) (r : Receipt) : Prop :=
  r.identity = a.identity ∧ r.committed = Bool.true ∧ s.cache a.identity.attempt = some r

/-- Persist the exact retained receipt before acknowledging the runtime.
The bytes argument represents the host encoding of the new record. -/
def finishCommit (a : Attempt) (step : Step) (encode : Receipt → SDKPersistence.Bytes)
    (runtimeAck : _root_.Bool) : Result :=
  let unconfirmed : Result := ⟨a, step.store, Bool.true, step.appliedNow, none⟩
  match step.reply with
  | none => unconfirmed
  | some r =>
    if retained a step.store r then
      match persist Bool.true (some a.stored) (some a.stored.revision) (encode r) with
      | .written next =>
        ⟨{a with stored := next, cas := some r}, step.store, Bool.true, step.appliedNow,
          if runtimeAck then some r else none⟩
      | _ => unconfirmed
    else unconfirmed

def resume (a : Attempt) (current : Entry) (c : Candidate) (s : Store)
    (encode : Receipt → SDKPersistence.Bytes) (deliver runtimeAck : _root_.Bool) : Result :=
  if ready a current c then
    match a.cas with
    | some r =>
      if retained a s r ∧ runtimeAck = Bool.true then ⟨a, s, Bool.false, Bool.false, some r⟩
      else unchanged a s
    | none =>
      let step := authorizedOrRefused c s
      finishCommit a (if deliver then step else dropAcknowledgement step) encode runtimeAck
  else unchanged a s

theorem changed_batch_refused (a : Attempt) (current : Entry) (c : Candidate)
    (s : Store) (encode : Receipt → SDKPersistence.Bytes) (deliver ack : _root_.Bool)
    (changed : c.request.writes ≠ a.writes) :
    resume a current c s encode deliver ack = unchanged a s := by
  simp [resume, ready, changed]

/-- The host must bind the decoded journal body to the authenticated attempt.
Exchange alone would return the original receipt even for different writes. -/
theorem cache_hit_with_changed_batch (a : Attempt) (c : Candidate) (s : Store)
    (r : Receipt) (encode : Receipt → SDKPersistence.Bytes) (seen : retained a s r)
    (same : c.request.identity = a.identity) (changed : c.request.writes ≠ a.writes) :
    exchange s c.request = ⟨s, some r, Bool.false⟩ ∧
      resume a a.stored c s encode Bool.true Bool.true = unchanged a s := by
  refine ⟨?_, changed_batch_refused _ _ _ _ _ _ _ changed⟩
  simp [exchange, same, seen.2.2, seen.1]

theorem unauthorized_refused (a : Attempt) (current : Entry) (c : Candidate)
    (s : Store) (encode : Receipt → SDKPersistence.Bytes) (deliver ack : _root_.Bool)
    (denied : ¬ precommitAuthorized c) :
    resume a current c s encode deliver ack = unchanged a s := by
  simp [resume, ready, denied]

theorem unretained_refused (a : Attempt) (s : Store) (r : Receipt)
    (applied ack : _root_.Bool) (encode : Receipt → SDKPersistence.Bytes) (invalid : ¬ retained a s r) :
    finishCommit a ⟨s, some r, applied⟩ encode ack = ⟨a, s, Bool.true, applied, none⟩ := by
  simp [finishCommit, invalid]

/-- An exact replay of a committed attempt refreshes the runtime without a
second exchange or a second increment to either revision. -/
theorem committed_reload (a : Attempt) (c : Candidate) (s : Store) (r : Receipt)
    (encode : Receipt → SDKPersistence.Bytes) (ok : ready a a.stored c)
    (saved : a.cas = some r) (seen : retained a s r) :
    persist Bool.true (some a.stored) (some a.stored.revision) a.stored.bytes =
      .retained a.stored.revision ∧
    resume a a.stored c s encode Bool.true Bool.true = ⟨a, s, Bool.false, Bool.false, some r⟩ := by
  refine ⟨(retry_iff _ _ ok.2.1 _ _).mpr ⟨rfl, rfl, .inl rfl⟩, ?_⟩
  rw [resume, ite_eq_left ok, saved]
  simp only [and_true, ite_eq_left seen]

/-- The second observation is supplied after reload. Only the private store
may see intervening requests. The stable Accepted entry, distinct encoding
of Committed, and available attempt revision are explicit hypotheses.
Even failure of the later runtime acknowledgement leaves Committed durable. -/
theorem lost_then_retry (control : Lean.Json) (request : SDKScalarVerification.Request)
    (c : Candidate) (e : Entry) (s : Store) (later : List Request)
    (again : Status) (encode : Receipt → SDKPersistence.Bytes)
    (earlyAck runtimeAck : _root_.Bool)
    (applied : (SDKScalarFinality.handoff control request c s).appliedNow = Bool.true)
    (pending : c.observed.phase = .awaitingCas)
    (observed : precommitAuthorized {c with observed := again})
    (pendingAgain : again.phase = .awaitingCas)
    (positive : 0 < e.revision) (room : e.revision < maxRevision)
    (distinct : encode ⟨c.request.identity, s.revision c.request.space + 1, Bool.true⟩ ≠ e.bytes) :
    let a := awaiting e c
    let r : Receipt := ⟨c.request.identity, s.revision c.request.space + 1, Bool.true⟩
    let lost := resume a e c s encode Bool.false earlyAck
    let delayed := SDKJournal.run lost.store later
    let retry := resume lost.attempt e {c with observed := again} delayed encode Bool.true runtimeAck
    lost.attempt = a ∧ lost.called = Bool.true ∧ lost.appliedNow = Bool.true ∧
      lost.acknowledged = none ∧
      lost.store.applied = (c.request.space, SDKScalarFinality.expectedBatch request) :: s.applied ∧
      lost.store.revision c.request.space = r.revision ∧
      lost.store.cache a.identity.attempt = some r ∧
      delayed.cache a.identity.attempt = some r ∧
      retry = ⟨committed a r (encode r), delayed, Bool.true, Bool.false,
        if runtimeAck then some r else none⟩ := by
  obtain ⟨⟨_, _, writes⟩, auth, fresh, base, privateRoom⟩ :=
    (SDKScalarFinality.applied_iff control request c s).mp applied
  have once := authorized_commit_retries_once c auth s later fresh base privateRoom
  let a := awaiting e c
  let r : Receipt := ⟨c.request.identity, s.revision c.request.space + 1, Bool.true⟩
  let first := authorizedOrRefused c s
  let delayed := SDKJournal.run first.store later
  have readyFirst : ready a e c :=
    ⟨rfl, positive, Nat.le_of_lt room, auth, pending, rfl, rfl, rfl, rfl⟩
  have readyAgain : ready a e {c with observed := again} :=
    ⟨rfl, positive, Nat.le_of_lt room, observed, pendingAgain, rfl, rfl, rfl, rfl⟩
  have loss : resume a e c s encode Bool.false earlyAck =
      ⟨a, first.store, Bool.true, first.appliedNow, none⟩ := by
    rw [resume, ite_eq_left readyFirst]
    rfl
  have saved : first.store.cache a.identity.attempt = some r := by
    simp [first, authorized_transition_uses_request c s auth, exchange, fresh, auth.2.1,
      base, privateRoom, record, a, awaiting, r]
  have cached : delayed.cache a.identity.attempt = some r := retain_all saved later
  have hit : authorizedOrRefused {c with observed := again} delayed =
      ⟨delayed, some r, Bool.false⟩ := by
    rw [authorized_transition_uses_request _ _ observed]
    exact once.2.2.2
  have durable := (advance_iff Bool.true a.stored (some a.stored.revision) (encode r)).mpr
    ⟨rfl, distinct, rfl, room⟩
  have matchesReceipt : retained a delayed r := ⟨rfl, rfl, cached⟩
  dsimp only
  rw [loss]
  refine ⟨rfl, rfl, once.1, rfl, ?_, once.2.2.1, saved, cached, ?_⟩
  · rw [← writes]
    exact once.2.1
  · change resume a e {c with observed := again} delayed encode Bool.true runtimeAck = _
    rw [resume, ite_eq_left readyAgain]
    change finishCommit a (authorizedOrRefused {c with observed := again} delayed)
      encode runtimeAck = _
    rw [hit]
    simp only [finishCommit, ite_eq_left matchesReceipt, durable]
    rfl

end Noctium.SDKCommitRecovery
