import proofs.SDKJournal
import proofs.SDKRecovery

/-! Finality-gated private commits for the portable SDK.

The model starts with Rust or the recovery provider returning decoded receipt
fields. Hash canonicality, cryptographic authentication, durable journal CAS,
and atomic persistence remain host obligations. The observation phase provides
precommit authorization. The native commit acknowledgement and a recovery read
are later reports. The journal's accepted flag and digest are inputs and remain
unchanged by the transition. `space` models the private-state namespace in the
authenticated execution context. The TypeScript journal provider itself is
keyed by `attemptId`; `contractAddress` belongs to the decoded receipt. The
model checks the namespace supplied to the journal request but assumes the host
bound it to the authenticated context. It does not derive or equate that
namespace with a contract address. -/
namespace Noctium.SDKFinality

open SDKJournal SDKRecovery

inductive Phase where
  | submitted
  | uncertain
  | awaitingCas
  | committed
  | rejected
  deriving DecidableEq, Repr

/-- Correlated status returned by the trusted native step. `receipt` contains
fields already decoded and checked for canonical form by the runtime. -/
structure Status where
  target : SDKRecovery.Target
  phase : Phase
  receipt : SDKRecovery.Reply
  receiptPresent : Bool
  durableAcknowledged : Bool
  privateCommitted : Bool
  privateAcknowledged : Bool

abbrev observationAccepted (target : SDKRecovery.Target) (status : Status) : Prop :=
  status.target = target ∧ status.receiptPresent = true ∧ status.receipt.target = target ∧
    (status.phase = .awaitingCas ∨ status.phase = .committed) ∧
    status.durableAcknowledged = true

def recoveryResult (target : SDKRecovery.Target) (session : SDKRecovery.Session)
    (reply : SDKRecovery.Reply) : SDKRecovery.Session × SDKRecovery.Outcome :=
  let started := SDKRecovery.start session
  SDKRecovery.finish target started started.latest false reply

abbrev recoveryAccepted (target : SDKRecovery.Target) (session : SDKRecovery.Session)
    (reply : SDKRecovery.Reply) : Prop :=
  (recoveryResult target session reply).2 = .ready ∧
    SDKRecovery.readPin (recoveryResult target session reply).1 = some reply.snapshot

abbrev commitAccepted (target : SDKRecovery.Target) (observed committed : Status) : Prop :=
  observationAccepted target observed ∧ committed.target = target ∧
    committed.phase = .committed ∧ committed.receiptPresent = true ∧
    committed.receipt.target = target ∧
    committed.receipt.snapshot = observed.receipt.snapshot ∧
    committed.durableAcknowledged = true ∧ committed.privateCommitted = true ∧
    committed.privateAcknowledged = true

theorem commit_requires_accepted_observation (target : SDKRecovery.Target)
    (observed committed : Status)
    (accepted : commitAccepted target observed committed) :
    observationAccepted target observed := accepted.1

theorem commit_reply_preserves_finality (target : SDKRecovery.Target)
    (observed committed : Status)
    (accepted : commitAccepted target observed committed) :
    committed.receipt.snapshot = observed.receipt.snapshot := accepted.2.2.2.2.2.1

theorem submitted_status_is_not_accepted (target : SDKRecovery.Target) (status : Status)
    (submitted : status.phase = .submitted) :
    ¬ observationAccepted target status := by
  intro accepted
  have phase := accepted.2.2.2.1
  rw [submitted] at phase
  rcases phase with impossible | impossible <;> cases impossible

abbrev requestMatches (target : SDKRecovery.Target) (journalNamespace requestDigest : String)
    (request : SDKJournal.Request) : Prop :=
  request.identity.attempt = target.attempt ∧
    request.identity.transaction = target.transaction ∧
    request.space = journalNamespace ∧ request.identity.digest = requestDigest

/-- An operation has separate observation, commit, and recovery replies. The
private namespace belongs to the authenticated context and is distinct from
the contract address in the receipt. -/
structure Candidate where
  target : SDKRecovery.Target
  journalNamespace : String
  session : SDKRecovery.Session
  observed : Status
  committed : Status
  recoveryReply : SDKRecovery.Reply
  request : SDKJournal.Request
  requestDigest : String

/-- The first verified observation authorizes the durable journal attempt.
`request.accepted` is an input authenticated by the host and is never rewritten. -/
abbrev precommitAuthorized (candidate : Candidate) : Prop :=
  observationAccepted candidate.target candidate.observed ∧
    candidate.request.accepted = true ∧
    requestMatches candidate.target candidate.journalNamespace candidate.requestDigest candidate.request

abbrev completed (candidate : Candidate) : Prop :=
  precommitAuthorized candidate ∧
    commitAccepted candidate.target candidate.observed candidate.committed ∧
    recoveryAccepted candidate.target candidate.session candidate.recoveryReply ∧
    candidate.recoveryReply = candidate.committed.receipt

theorem commit_requires_precommit_observation (candidate : Candidate)
    (finished : completed candidate) :
    precommitAuthorized candidate ∧
      observationAccepted candidate.target candidate.observed :=
  ⟨finished.1, finished.1.1⟩

theorem completed_recovery_matches_commit (candidate : Candidate)
    (finished : completed candidate) :
    candidate.recoveryReply = candidate.committed.receipt := finished.2.2.2

def authorizedOrRefused (candidate : Candidate) (store : SDKJournal.Store)
    : SDKJournal.Step :=
  if _evidence : precommitAuthorized candidate then
    SDKJournal.exchange store candidate.request
  else ⟨store, none, false⟩

theorem authorized_transition_uses_request (candidate : Candidate)
    (store : SDKJournal.Store) (authorized : precommitAuthorized candidate) :
    authorizedOrRefused candidate store =
      SDKJournal.exchange store candidate.request := by
  simp [authorizedOrRefused, authorized]

/-- A fresh application requires a verified observation before any later
commit acknowledgement, plus the store's original freshness conditions. -/
theorem applied_iff (c : Candidate) (store : SDKJournal.Store) :
    (authorizedOrRefused c store).appliedNow = true ↔
      precommitAuthorized c ∧ store.cache c.request.identity.attempt = none ∧
      c.request.identity.base = SDKJournal.token (store.revision c.request.space) ∧
      store.revision c.request.space < 2^64 - 1 := by
  by_cases h : precommitAuthorized c
  · rw [authorized_transition_uses_request c store h, SDKJournal.fresh_write_iff]
    exact ⟨fun a => ⟨h, a.1, a.2.2⟩, fun a => ⟨a.2.1, h.2.1, a.2.2⟩⟩
  · simp [authorizedOrRefused, h]

/-- The transaction driver checks the receipt at `observe`, checks the commit
reply against the same finalized height, block hash and state hash, then
returns. A post-commit mismatch reports an invalid reply after the native
commit flags have been observed. It says nothing about rollback. -/
inductive InternalResult where
  | accepted
  | invalidReply
  | uncertain
  deriving DecidableEq, Repr

inductive CallerResult where
  | accepted
  | invalidReply
  | uncertain
  | providerFailed
  deriving DecidableEq, Repr

/-- Apply the post-commit checks to statuses returned by `step`. Rejected and
conflicted phases throw from `step` before this check runs. -/
def postCommitResult (observed committed : Status) : InternalResult :=
  if committed.phase != .committed ||
      committed.durableAcknowledged != true || committed.privateCommitted != true ||
      committed.privateAcknowledged != true then .uncertain
  else if committed.receiptPresent != true then .invalidReply
  else if committed.target != observed.target ||
      committed.receipt.target != observed.receipt.target ||
      committed.receipt.snapshot != observed.receipt.snapshot then .invalidReply
  else .accepted

theorem post_commit_iff (target : SDKRecovery.Target) (observed committed : Status)
    (valid : observationAccepted target observed) :
    postCommitResult observed committed = .accepted ↔ commitAccepted target observed committed := by
  simp [postCommitResult, commitAccepted, valid]
  grind

/-- `transact` catches `invalid_reply` after its transaction ID is exposed and
returns `uncertain`, while the internal commit check still records invalidity. -/
def transactSurface (exposed : Bool) (result : InternalResult) : CallerResult :=
  if exposed then
    match result with
    | .accepted => .accepted
    | .invalidReply | .uncertain => .uncertain
  else
    match result with
    | .accepted => .accepted
    | .invalidReply => .invalidReply
    | .uncertain => .providerFailed

theorem crossed_recovery_is_refused (target : SDKRecovery.Target)
    (session : SDKRecovery.Session) (reply : SDKRecovery.Reply)
    (crossed : reply.target ≠ target) :
    (SDKRecovery.finish target (SDKRecovery.start session)
      (SDKRecovery.start session).latest false reply).2 = .invalid ∧
    SDKRecovery.readPin
      (SDKRecovery.finish target (SDKRecovery.start session)
        (SDKRecovery.start session).latest false reply).1 = none := by
  simp [SDKRecovery.finish, crossed, SDKRecovery.readPin]

theorem stale_recovery_reply_is_ignored (target : SDKRecovery.Target)
    (session : SDKRecovery.Session) (token : Nat) (cancelled : Bool)
    (reply : SDKRecovery.Reply)
    (stale : token ≠ (SDKRecovery.start session).latest) :
    SDKRecovery.finish target (SDKRecovery.start session) token cancelled reply =
      (SDKRecovery.start session, .uncertain) ∧
    SDKRecovery.readPin (SDKRecovery.start session) = none := by
  exact ⟨SDKRecovery.stale_unchanged target (SDKRecovery.start session)
    token cancelled reply stale, SDKRecovery.start_revokes session⟩

theorem crossed_observation_is_not_authorized (candidate : Candidate)
    (crossed : candidate.observed.receipt.target ≠ candidate.target) :
    ¬ precommitAuthorized candidate := by
  intro evidence
  exact crossed evidence.1.2.2.1

theorem crossed_commit_is_not_authorized (candidate : Candidate)
    (crossed : candidate.committed.receipt.snapshot ≠ candidate.observed.receipt.snapshot) :
    ¬ completed candidate := by
  intro evidence
  exact crossed (commit_reply_preserves_finality candidate.target candidate.observed
    candidate.committed evidence.2.1)

theorem crossed_observation_refuses_transition (candidate : Candidate)
    (crossed : candidate.observed.receipt.target ≠ candidate.target)
    (store : SDKJournal.Store) :
    authorizedOrRefused candidate store = ⟨store, none, false⟩ := by
  unfold authorizedOrRefused
  split
  · rename_i evidence
    exact False.elim ((crossed_observation_is_not_authorized candidate crossed) evidence)
  · rfl

theorem unaccepted_request_refuses_transition (candidate : Candidate)
    (unaccepted : candidate.request.accepted = false)
    (store : SDKJournal.Store) :
    authorizedOrRefused candidate store = ⟨store, none, false⟩ := by
  unfold authorizedOrRefused
  split
  · rename_i evidence
    exact False.elim (Bool.noConfusion (evidence.2.1.symm.trans unaccepted))
  · rfl

theorem finality_mismatch_reports_invalid_after_private_commit
    (observed committed : Status)
    (committedPhase : committed.phase = .committed)
    (present : committed.receiptPresent = true)
    (durable : committed.durableAcknowledged = true)
    (privateCommit : committed.privateCommitted = true)
    (privateAck : committed.privateAcknowledged = true)
    (sameTarget : committed.target = observed.target)
    (sameReplyTarget : committed.receipt.target = observed.receipt.target)
    (differentFinality : committed.receipt.snapshot ≠ observed.receipt.snapshot) :
    postCommitResult observed committed = .invalidReply ∧
      committed.privateCommitted = true ∧
      transactSurface true (postCommitResult observed committed) = .uncertain := by
  simp [postCommitResult, committedPhase, present, durable, privateCommit,
    privateAck, sameTarget, sameReplyTarget, differentFinality, transactSurface]

theorem missing_commit_receipt_reports_invalid_after_private_commit
    (observed committed : Status)
    (committedPhase : committed.phase = .committed)
    (missing : committed.receiptPresent = false)
    (durable : committed.durableAcknowledged = true)
    (privateCommit : committed.privateCommitted = true)
    (privateAck : committed.privateAcknowledged = true) :
    postCommitResult observed committed = .invalidReply ∧
      committed.privateCommitted = true ∧
      transactSurface true (postCommitResult observed committed) = .uncertain := by
  simp [postCommitResult, committedPhase, missing, durable, privateCommit,
    privateAck, transactSurface]

theorem matching_finality_after_private_commit_returns
    (observed committed : Status)
    (committedPhase : committed.phase = .committed)
    (present : committed.receiptPresent = true)
    (durable : committed.durableAcknowledged = true)
    (privateCommit : committed.privateCommitted = true)
    (privateAck : committed.privateAcknowledged = true)
    (sameTarget : committed.target = observed.target)
    (sameReplyTarget : committed.receipt.target = observed.receipt.target)
    (sameFinality : committed.receipt.snapshot = observed.receipt.snapshot) :
    postCommitResult observed committed = .accepted := by
  simp [postCommitResult, committedPhase, present, durable, privateCommit,
    privateAck, sameTarget, sameReplyTarget, sameFinality]

/-- The platform may lose only the reply after an atomic store write. -/
def dropAcknowledgement (step : SDKJournal.Step) : SDKJournal.Step :=
  {step with reply := none}

/-- An authorized precommit observation branches into a store exchange. The
same accepted request is replayable after a lost acknowledgement. `later`
allows unrelated requests between the write and retry. -/
theorem authorized_commit_retries_once (candidate : Candidate)
    (authorized : precommitAuthorized candidate)
    (store : SDKJournal.Store) (later : List SDKJournal.Request)
    (fresh : store.cache candidate.request.identity.attempt = none)
    (base : candidate.request.identity.base =
      SDKJournal.token (store.revision candidate.request.space))
    (room : store.revision candidate.request.space < 2^64 - 1) :
    let first := authorizedOrRefused candidate store
    first.appliedNow = true ∧
      first.store.applied = (candidate.request.space, candidate.request.writes) :: store.applied ∧
      first.store.revision candidate.request.space =
        store.revision candidate.request.space + 1 ∧
      SDKJournal.exchange (SDKJournal.run first.store later) candidate.request =
        ⟨SDKJournal.run first.store later,
          some ⟨candidate.request.identity,
            store.revision candidate.request.space + 1, true⟩, false⟩ := by
  have requestAccepted := authorized.2.1
  have firstApplied :
      (SDKJournal.exchange store candidate.request).appliedNow = true := by
    rw [SDKJournal.fresh_write_iff]
    exact ⟨fresh, requestAccepted, base, room⟩
  have once := SDKJournal.applied_once store candidate.request firstApplied later
  have transition := authorized_transition_uses_request candidate store authorized
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [transition]
    exact firstApplied
  · simpa [transition] using once.1
  · simpa [transition] using once.2.1
  · simpa [transition] using once.2.2

theorem dropped_ack_then_retry (candidate : Candidate)
    (authorized : precommitAuthorized candidate)
    (store : SDKJournal.Store)
    (fresh : store.cache candidate.request.identity.attempt = none)
    (base : candidate.request.identity.base =
      SDKJournal.token (store.revision candidate.request.space))
    (room : store.revision candidate.request.space < 2^64 - 1) :
    let first := authorizedOrRefused candidate store
    let dropped := dropAcknowledgement first
    first.reply = some ⟨candidate.request.identity,
        store.revision candidate.request.space + 1, true⟩ ∧
      dropped.reply = none ∧ dropped.appliedNow = true ∧
      dropped.store.applied = (candidate.request.space, candidate.request.writes) :: store.applied ∧
      SDKJournal.exchange dropped.store candidate.request =
        ⟨dropped.store,
          some ⟨candidate.request.identity,
            store.revision candidate.request.space + 1, true⟩, false⟩ := by
  have requestAccepted := authorized.2.1
  have firstApplied :
      (SDKJournal.exchange store candidate.request).appliedNow = true := by
    rw [SDKJournal.fresh_write_iff]
    exact ⟨fresh, requestAccepted, base, room⟩
  have once := SDKJournal.applied_once store candidate.request firstApplied []
  have transition := authorized_transition_uses_request candidate store authorized
  have firstReply : (SDKJournal.exchange store candidate.request).reply =
      some ⟨candidate.request.identity,
        store.revision candidate.request.space + 1, true⟩ := by
    simp [SDKJournal.exchange, fresh, requestAccepted, base, room, SDKJournal.record]
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · simpa [transition] using firstReply
  · simpa [dropAcknowledgement, transition] using firstApplied
  · simpa [dropAcknowledgement, transition] using once.1
  · simpa [dropAcknowledgement, transition, SDKJournal.run] using once.2.2

theorem stale_store_revision_conflicts_without_writing (candidate : Candidate)
    (authorized : precommitAuthorized candidate)
    (store : SDKJournal.Store) (later : List SDKJournal.Request)
    (fresh : store.cache candidate.request.identity.attempt = none)
    (stale : candidate.request.identity.base ≠
      SDKJournal.token (store.revision candidate.request.space)) :
    let next := (authorizedOrRefused candidate store).store
    (authorizedOrRefused candidate store).appliedNow = false ∧
      next.revision = store.revision ∧ next.applied = store.applied ∧
      SDKJournal.exchange (SDKJournal.run next later) candidate.request =
        ⟨SDKJournal.run next later,
          some ⟨candidate.request.identity, store.revision candidate.request.space, false⟩,
          false⟩ := by
  have requestAccepted := authorized.2.1
  have conflict := SDKJournal.stale_conflict store candidate.request fresh requestAccepted stale later
  have transition := authorized_transition_uses_request candidate store authorized
  have noApply : (SDKJournal.exchange store candidate.request).appliedNow = false := by
    cases h : (SDKJournal.exchange store candidate.request).appliedNow with
    | false => rfl
    | true =>
      have conditions := (SDKJournal.fresh_write_iff store candidate.request).mp h
      exact False.elim (stale conditions.2.2.1)
  rcases conflict with ⟨revision, applied, retry⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [transition]
    exact noApply
  · simpa [transition] using revision
  · simpa [transition] using applied
  · simpa [transition] using retry

theorem crossed_cached_request_is_not_applied (store : SDKJournal.Store)
    (request : SDKJournal.Request) (cached : SDKJournal.Receipt)
    (present : store.cache request.identity.attempt = some cached)
    (crossed : cached.identity ≠ request.identity) :
    SDKJournal.exchange store request = ⟨store, none, false⟩ :=
  SDKJournal.crossed_rejected store request cached present crossed

private def sampleTarget : SDKRecovery.Target :=
  ⟨"attempt-1", "transaction-1", "contract-1"⟩

private def sampleSnapshot : SDKRecovery.Finality :=
  ⟨8, "block-hash", "state-hash"⟩

private def sampleReply : SDKRecovery.Reply :=
  ⟨sampleTarget, sampleSnapshot⟩

private def sampleObserved : Status :=
  ⟨sampleTarget, .awaitingCas, sampleReply, true, true, false, false⟩

private def sampleCommitted : Status :=
  ⟨sampleTarget, .committed, sampleReply, true, true, true, true⟩

private def sampleCandidate : Candidate := {
  target := sampleTarget
  journalNamespace := "noctium"
  session := ⟨0, none, false⟩
  observed := sampleObserved
  committed := sampleCommitted
  recoveryReply := sampleReply
  request := ⟨⟨sampleTarget.attempt, sampleTarget.transaction, SDKJournal.token 0, "request-digest"⟩,
    "noctium", true, [("vault/total", "next-value")]⟩
  requestDigest := "request-digest"
}

/- This witness instantiates the precommit receipt and authenticated journal
request. The later sample completion separately checks commit and recovery. -/
private theorem samplePrecommit : precommitAuthorized sampleCandidate := by
  simp [precommitAuthorized, observationAccepted, requestMatches,
    sampleCandidate, sampleObserved, sampleTarget, sampleReply]

private theorem sampleCompleted : completed sampleCandidate := by
  refine ⟨samplePrecommit, ?_, ?_, rfl⟩
  · simp [commitAccepted, observationAccepted, sampleCandidate,
      sampleObserved, sampleCommitted, sampleTarget, sampleReply, sampleSnapshot]
  · simp [recoveryAccepted, recoveryResult, sampleCandidate, sampleTarget,
      sampleReply, sampleSnapshot, SDKRecovery.finish, SDKRecovery.start,
      SDKRecovery.readPin]

example : ¬ observationAccepted sampleTarget {sampleObserved with phase := .submitted} := by
  apply submitted_status_is_not_accepted
  rfl

private def sampleStore : SDKJournal.Store :=
  ⟨fun _ => 0, fun _ => none, []⟩

example :
    let first := authorizedOrRefused sampleCandidate sampleStore
    first.appliedNow = true ∧
      first.store.applied = (sampleCandidate.request.space, sampleCandidate.request.writes) :: sampleStore.applied ∧
      first.store.revision sampleCandidate.request.space = 1 ∧
      SDKJournal.exchange first.store sampleCandidate.request =
        ⟨first.store, some ⟨sampleCandidate.request.identity, 1, true⟩, false⟩ := by
  have result := authorized_commit_retries_once sampleCandidate samplePrecommit sampleStore []
    (by simp [sampleStore, sampleCandidate])
    (by simp [sampleStore, sampleCandidate, SDKJournal.token])
    (by simp [sampleStore, sampleCandidate])
  simpa [sampleStore, SDKJournal.run] using result

example :
    let first := authorizedOrRefused sampleCandidate sampleStore
    let lost := dropAcknowledgement first
    first.reply = some ⟨sampleCandidate.request.identity, 1, true⟩ ∧
      lost.reply = none ∧ lost.appliedNow = true ∧
      lost.store.applied = (sampleCandidate.request.space, sampleCandidate.request.writes) :: sampleStore.applied ∧
      SDKJournal.exchange lost.store sampleCandidate.request =
        ⟨lost.store, some ⟨sampleCandidate.request.identity, 1, true⟩, false⟩ := by
  have result := dropped_ack_then_retry sampleCandidate samplePrecommit sampleStore
    (by simp [sampleStore, sampleCandidate])
    (by simp [sampleStore, sampleCandidate, SDKJournal.token])
    (by simp [sampleStore, sampleCandidate])
  simpa [sampleStore] using result

example :
    authorizedOrRefused {sampleCandidate with request :=
      {sampleCandidate.request with accepted := false}} sampleStore =
        ⟨sampleStore, none, false⟩ := by
  apply unaccepted_request_refuses_transition
  · rfl

private def otherTarget : SDKRecovery.Target :=
  ⟨"other-attempt", "other-transaction", "other-contract"⟩

private def crossedCandidate : Candidate :=
  {sampleCandidate with observed :=
    {sampleObserved with receipt := ⟨otherTarget, sampleSnapshot⟩}}

example :
    authorizedOrRefused crossedCandidate sampleStore =
      ⟨sampleStore, none, false⟩ := by
  apply crossed_observation_refuses_transition
  simp [crossedCandidate, sampleObserved, sampleCandidate, sampleReply,
    sampleTarget, otherTarget]

private def crossedRecoveryCandidate : Candidate :=
  {sampleCandidate with recoveryReply := ⟨sampleTarget,
    {sampleSnapshot with stateHash := "crossed-state"}⟩}

/-- With no prior pin, recovery alone accepts a correctly targeted reply. The
completed transaction still rejects it because it differs from the committed
receipt, even though recovery has no earlier pin to compare. -/
example :
    recoveryAccepted crossedRecoveryCandidate.target crossedRecoveryCandidate.session
        crossedRecoveryCandidate.recoveryReply ∧
      ¬ completed crossedRecoveryCandidate := by
  refine ⟨?_, ?_⟩
  · simp [recoveryAccepted, recoveryResult, crossedRecoveryCandidate,
      sampleCandidate, sampleTarget, sampleReply, sampleSnapshot,
      SDKRecovery.finish, SDKRecovery.start, SDKRecovery.readPin]
  · intro finished
    have same := completed_recovery_matches_commit crossedRecoveryCandidate finished
    simp [crossedRecoveryCandidate, sampleCandidate, sampleReply,
      sampleSnapshot, sampleTarget, sampleCommitted] at same

/-- A mismatched finalized state is refused even when the native commit has
already reported success. The report does not undo that completed side effect. -/
example :
    let crossed := {sampleCommitted with receipt := ⟨sampleTarget,
      {sampleSnapshot with stateHash := "other-state"}⟩}
    postCommitResult sampleObserved crossed = .invalidReply ∧
      crossed.privateCommitted = true := by
  decide

example :
    let missing := {sampleCommitted with receiptPresent := false}
    postCommitResult sampleObserved missing = .invalidReply ∧
      missing.privateCommitted = true ∧
      transactSurface true (postCommitResult sampleObserved missing) = .uncertain := by
  decide

private def staleRequest : SDKJournal.Request :=
  ⟨⟨"stale-attempt", "transaction-2", "old-revision", "digest-2"⟩,
    "vault", true, [("vault/total", "unapplied-value")]⟩

example :
    let result := SDKJournal.exchange sampleStore staleRequest
    result.appliedNow = false ∧ result.store.revision "vault" = 0 ∧
      result.store.applied = [] ∧ SDKJournal.observe result = some (false, 0) := by
  decide

private def crossedRequest : SDKJournal.Request :=
  {staleRequest with identity := {staleRequest.identity with digest := "other-digest"}}

private def crossedStore : SDKJournal.Store :=
  {sampleStore with cache := fun _ => some ⟨staleRequest.identity, 4, true⟩}

example : SDKJournal.exchange crossedStore crossedRequest = ⟨crossedStore, none, false⟩ := by
  apply crossed_cached_request_is_not_applied crossedStore crossedRequest
    ⟨staleRequest.identity, 4, true⟩
  · simp [crossedStore, sampleStore, crossedRequest]
  · simp [crossedRequest, staleRequest]

end Noctium.SDKFinality
