import proofs.SDKScalarContinuation
import proofs.SDKDelayedAcceptance
import proofs.SDKPendingProgress

/-! Stop after the second observed call has persisted Accepted, before private
CAS. Re-open the authenticated entry and require a new full observation. The
attempt revision and private namespace revision are independent. The host
binds the contract, execution, journal and decoded bytes, authenticates each
observation, and serializes the modeled steps. Assume no intervening writer or
receipt eviction. The result does not establish delivery or equality of
inclusion snapshots across reloads. The Accepted bytes alone supply no full receipt. -/
namespace Noctium.SDKScalarSecondRecovery

open Lean (Json)
open SDKScalarContinuation (claim Prepared)
open SDKFinality (Candidate Status precommitAuthorized)
open SDKPersistence (Entry Decision maxRevision)
open SDKJournal (Store Step Receipt exchange record)
open SDKCommitRecovery (Attempt Result awaiting ready unchanged finishCommit committed resume)
open SDKDelayedAcceptance (Slot accept install)
open SDKTransactionSurface (Signal)
open SDKPendingProgress (Event interrupted)

abbrev Encoder := Receipt → SDKPersistence.Bytes

structure Pause where
  decision : Decision
  saved : Slot
  exchangeRequested : Option Step
  store : Store

/-- Start with the durable Submitted record of the second call. Only a
successful Accepted callback permits a subsequent commit command. -/
def pause (s : Store) (submitted : Entry) (bytes : SDKPersistence.Bytes) (b : Candidate)
    (released : List Signal) : Pause :=
  let old : Slot := ⟨.submitted, submitted⟩
  let ack := if precommitAuthorized b ∧ b.observed.phase = .awaitingCas then
      accept old submitted.revision bytes else .refused
  let saved := install old .awaitingCas ack
  let step := if released = [Signal.clear] then SDKDelayedAcceptance.handoff ack saved bytes b s
              else none
  ⟨ack, saved, step, (step.map (·.store)).getD s⟩

/-- The restored attempt provides the original request. Re-observation
provides independent evidence. Re-persist Accepted on observation and
require the second retained acknowledgement immediately before the CAS. -/
def reopen (a : Attempt) (saved : Slot) (fresh : Option Candidate) (s : Store)
    (encode : Encoder) : Result :=
  match fresh with
  | none => unchanged a s
  | some c =>
    if saved.phase = .awaitingCas ∧ a.cas = none ∧ ready a saved.stored c then
      let ack := accept saved saved.stored.revision a.stored.bytes
      match SDKDelayedAcceptance.handoff ack saved a.stored.bytes c s with
      | none => unchanged a s
      | some step => finishCommit a step encode Bool.true
    else unchanged a s

theorem refused (a : Attempt) (saved : Slot) (fresh : Option Candidate) (s : Store)
    (encode : Encoder)
    (denied : ∀ c, fresh = some c →
      ¬ (saved.phase = .awaitingCas ∧ a.cas = none ∧ ready a saved.stored c)) :
    reopen a saved fresh s encode = unchanged a s := by
  cases fresh with
  | none => rfl
  | some c => simp only [reopen, ite_eq_right (denied c rfl)]

theorem barriers (a : Attempt) (e : Entry) (c : Candidate) (s : Store)
    (encode : Encoder) (pending : a.cas = none) (ok : ready a e c) :
    let slot : Slot := ⟨.awaitingCas, e⟩
    let ack := accept slot e.revision a.stored.bytes
    ack = .retained e.revision ∧
    SDKDelayedAcceptance.handoff ack slot a.stored.bytes c s = some (exchange s c.request) ∧
    reopen a slot (some c) s encode = finishCommit a (exchange s c.request) encode Bool.true := by
  have keep : accept ⟨.awaitingCas, e⟩ e.revision a.stored.bytes = .retained e.revision := by
    apply (SDKPersistence.retry_iff _ e ok.2.1 _ _).mpr
    exact ⟨by simp [SDKDelayedAcceptance.allowsAcceptance, ok.2.1], by rw [ok.1], .inl rfl⟩
  have phase := ok.2.2.2.2.1
  rw [pending] at phase
  have step := (SDKDelayedAcceptance.handoff_iff (accept ⟨.awaitingCas, e⟩ e.revision a.stored.bytes)
    ⟨.awaitingCas, e⟩ a.stored.bytes c s (exchange s c.request)).mpr
    ⟨e.revision, by rw [keep]; rfl, keep, ok.2.2.2.1, phase, rfl⟩
  refine ⟨keep, step, ?_⟩
  have allowed : (⟨.awaitingCas, e⟩ : Slot).phase = .awaitingCas ∧
      a.cas = none ∧ ready a e c := ⟨rfl, pending, ok⟩
  rw [reopen, ite_eq_left allowed]
  simp only [step]

private theorem shaped (s : Store) (ns : String) (n : Nat) (x seed : Fin 256)
    (c : Candidate) (p : Prepared s ns n (claim x seed) c) :
    c.request.space = ns ∧ c.request.writes = [("cache/last", toString x.val)] := by
  refine ⟨p.authorized.2.2.2.2.1.trans p.namespaceEq, ?_⟩
  have valid : (claim x seed).valid := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [p.bound, (SDKScalarControl.interpret_completed_iff _).mpr valid,
    SDKScalarControl.successful_journal_is_latest_stage _ valid]
  rfl

/-- No CAS occurs at the interrupted callback. The first call's store is
the input to recovery. A new observation of the second call commits 18
once. A subsequent re-observation of Committed does not call the store. -/
theorem interrupted_second (control : Json) (checked : SDKScalarControl.checked control = Bool.true)
    (s : Store) (ns : String) (a b : Candidate) (x y : Fin 256)
    (first : Prepared s ns (s.revision ns) (claim 14 x) a)
    (second : Prepared s ns (s.revision ns + 1) (claim 18 y) b)
    (different : a.request.identity.attempt ≠ b.request.identity.attempt)
    (spaceRoom : s.revision ns + 1 < maxRevision)
    (submitted : Entry) (bytes : SDKPersistence.Bytes) (encode : Encoder)
    (positive : 0 < submitted.revision) (room : submitted.revision + 1 < maxRevision)
    (changed : bytes ≠ submitted.bytes)
    (distinct : encode ⟨b.request.identity, s.revision ns + 2, Bool.true⟩ ≠ bytes)
    (pending : b.observed.phase = .awaitingCas)
    (again done : Status)
    (observed : precommitAuthorized {b with observed := again})
    (againPhase : again.phase = .awaitingCas)
    (rechecked : precommitAuthorized {b with observed := done})
    (donePhase : done.phase = .committed)
    (lag : List Signal) (tail : List Event) :
    let one := SDKScalarFinality.handoff control (claim 14 x) a s
    let stop := pause one.store submitted bytes b (interrupted lag tail).2
    let attempt := awaiting stop.saved.stored b
    let receipt : Receipt := ⟨b.request.identity, s.revision ns + 2, Bool.true⟩
    let fresh := {b with observed := again}
    let next := reopen attempt stop.saved (some fresh) stop.store encode
    let retry := resume next.attempt next.attempt.stored {b with observed := done}
      next.store encode Bool.true Bool.true
    one.appliedNow = Bool.true ∧
    one.store.applied = (ns, [("cache/last", "14")]) :: s.applied ∧
    one.store.revision ns = s.revision ns + 1 ∧
    stop.decision = .written ⟨submitted.revision + 1, bytes⟩ ∧
    stop.saved = ⟨.awaitingCas, submitted.revision + 1, bytes⟩ ∧
    stop.exchangeRequested = none ∧ stop.store = one.store ∧
    stop.store.cache b.request.identity.attempt = none ∧
    reopen attempt stop.saved none stop.store encode = unchanged attempt stop.store ∧
    next.store = (SDKScalarFinality.handoff control (claim 18 y) fresh stop.store).store ∧
    next.called = Bool.true ∧ next.appliedNow = Bool.true ∧
    next.acknowledged = some receipt ∧ next.attempt = committed attempt receipt (encode receipt) ∧
    next.store.applied = (ns, [("cache/last", "18")]) :: one.store.applied ∧
    next.store.revision ns = s.revision ns + 2 ∧
    next.store.cache a.request.identity.attempt = one.reply ∧
    next.store.cache b.request.identity.attempt = some receipt ∧
    retry = ⟨next.attempt, next.store, Bool.false, Bool.false, some receipt⟩ := by
  obtain ⟨spaceA, writesA⟩ := shaped _ _ _ _ _ _ first
  obtain ⟨spaceB, writesB⟩ := shaped _ _ _ _ _ _ second
  have validA : (claim 14 x).valid := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have validB : (claim 18 y).valid := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have frozen := (SDKScalarFinality.frozen_iff control (claim 14 x) a.request.writes).mpr
    ⟨checked, validA, writesA⟩
  have roomA : s.revision ns < maxRevision := Nat.lt_trans (Nat.lt_succ_self _) spaceRoom
  have stepA : SDKScalarFinality.handoff control (claim 14 x) a s = record s a.request Bool.true := by
    rw [SDKScalarFinality.handoff, ite_eq_left frozen,
      SDKFinality.authorized_transition_uses_request _ _ first.authorized]
    unfold maxRevision at roomA
    simp [exchange, first.fresh, first.authorized.2.1, first.based, spaceA, roomA]
  let mid := (record s a.request Bool.true).store
  have midRev : mid.revision ns = s.revision ns + 1 := by simp [mid, record, spaceA]
  have midFresh : mid.cache b.request.identity.attempt = none := by
    simp [mid, record, Ne.symm different, second.fresh]
  let e : Entry := ⟨submitted.revision + 1, bytes⟩
  let slot : Slot := ⟨.awaitingCas, e⟩
  let a2 := awaiting e b
  let fresh := {b with observed := again}
  let receipt : Receipt := ⟨b.request.identity, s.revision ns + 2, Bool.true⟩
  have wrote : accept ⟨.submitted, submitted⟩ submitted.revision bytes = .written e := by
    apply (SDKPersistence.advance_iff _ submitted _ _).mpr
    exact ⟨by simp [SDKDelayedAcceptance.allowsAcceptance, positive], changed, rfl, by omega⟩
  have stopped : pause mid submitted bytes b (interrupted lag tail).2 =
      ⟨.written e, slot, none, mid⟩ := by
    rw [interrupted, SDKPendingProgress.released_once]
    simp only [pause, ite_eq_left (And.intro second.authorized pending), wrote, install]
    rfl
  have ok : ready a2 e fresh :=
    ⟨rfl, Nat.zero_lt_succ _, Nat.le_of_lt room, observed, againPhase, rfl, rfl, rfl, rfl⟩
  have readyBatch := (SDKScalarFinality.frozen_iff control (claim 18 y) fresh.request.writes).mpr
    ⟨checked, validB, writesB⟩
  have applied : exchange mid fresh.request = record mid b.request Bool.true := by
    change exchange mid b.request = _
    unfold maxRevision at spaceRoom
    simp [exchange, midFresh, second.authorized.2.1, second.based, spaceB, midRev, spaceRoom]
  have typed : SDKScalarFinality.handoff control (claim 18 y) fresh mid = record mid b.request Bool.true := by
    rw [SDKScalarFinality.handoff, ite_eq_left readyBatch,
      SDKFinality.authorized_transition_uses_request fresh mid observed, applied]
  let last := (record mid b.request Bool.true).store
  have keep : SDKCommitRecovery.retained a2 last receipt := by
    refine ⟨rfl, rfl, ?_⟩
    change last.cache b.request.identity.attempt = _
    simp [last, record, spaceB, midRev, receipt]
  have terminal := (SDKPersistence.advance_iff Bool.true e (some e.revision) (encode receipt)).mpr
    ⟨rfl, distinct, rfl, room⟩
  have confirmed : reopen a2 slot (some fresh) mid encode =
      ⟨committed a2 receipt (encode receipt), last, Bool.true, Bool.true, some receipt⟩ := by
    rw [(barriers a2 e fresh mid encode rfl ok).2.2, applied]
    have reply : (record mid b.request Bool.true).reply = some receipt := by
      simp [record, spaceB, midRev, receipt]
    unfold finishCommit
    rw [reply]
    change (if SDKCommitRecovery.retained a2 last receipt then _ else _) = _
    rw [ite_eq_left keep]
    change (match SDKPersistence.persist Bool.true (some e) (some e.revision) (encode receipt) with
      | .written next => _
      | _ => _) = _
    rw [terminal]
    rfl
  let saved := committed a2 receipt (encode receipt)
  have reloaded : ready saved saved.stored {b with observed := done} :=
    ⟨rfl, Nat.zero_lt_succ _, room, rechecked, donePhase, rfl, rfl, rfl, rfl⟩
  have retried := (SDKCommitRecovery.committed_reload saved _ last receipt encode reloaded rfl keep).2
  have batchA : a.request.writes = [("cache/last", "14")] := by
    rw [writesA]; change [("cache/last", toString (14 : Nat))] = _; decide
  have batchB : b.request.writes = [("cache/last", "18")] := by
    rw [writesB]; change [("cache/last", toString (18 : Nat))] = _; decide
  dsimp only
  rw [stepA]
  dsimp only [mid, slot, e, a2, fresh, last, receipt, saved] at stopped confirmed retried typed
  simp only [stopped, confirmed, retried, typed]
  simp only [reopen]
  simp [record, spaceA, spaceB, batchA, batchB, different, Ne.symm different, second.fresh]

end Noctium.SDKScalarSecondRecovery
