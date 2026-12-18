import proofs.SDKTransactionSurface

/-! Two observers of the same immutable attempt, starting after submission.

We distinguish a legal transition with a stale revision from an illegal
transition out of a terminal phase. The stored Accepted phase appears as
AwaitingCas in the driver. An Accepted write also runs before a private CAS.
We model both persistence barriers, with an intervening writer allowed
between them. The host authenticates the immutable body and serialized
bytes, verifies full finality, and serializes each individual store operation.
We assume no digest collisions, permission changes or receipt eviction.
This model does not prove host implementation refinement or delivery. -/
namespace Noctium.SDKDelayedAcceptance

open SDKJournal SDKPersistence SDKCommitRecovery SDKCompetingAttempts
open SDKTransactionSurface (Phase)

structure Slot where
  phase : Phase
  stored : Entry
  deriving DecidableEq

/-- The shared transition rule restricted to writes of Accepted. Other
operations, including the transition to a terminal outcome, are separate. -/
def allowsAcceptance : Phase → _root_.Bool
  | .submitted | .uncertain | .awaitingCas => Bool.true
  | _ => Bool.false

def accept (now : Slot) (expected : Nat) (bytes : SDKPersistence.Bytes) : Decision :=
  persist (allowsAcceptance now.phase && decide (0 < now.stored.revision))
    (some now.stored) (some expected) bytes

def install (old : Slot) (phase : Phase) : Decision → Slot
  | .written next => ⟨phase, next⟩
  | .retained _ | .refused => old

/-- Revision acknowledged by a successful observation. A failure has no token. -/
def acknowledged : Decision → Option Nat
  | .written next => some next.revision
  | .retained n => some n
  | .refused => none

/-- Project the private exchange requested by a successful observation.
The second persist must acknowledge exactly the already stored Accepted
bytes at the same revision. No exchange follows a failed barrier. -/
def handoff (first : Decision) (now : Slot) (bytes : SDKPersistence.Bytes)
    (c : SDKFinality.Candidate) (s : Store) : Option Step := do
  let n ← acknowledged first
  guard (accept now n bytes = .retained n ∧ SDKFinality.precommitAuthorized c ∧
    c.observed.phase = .awaitingCas)
  return exchange s c.request

theorem handoff_iff (first : Decision) (now : Slot) (bytes : SDKPersistence.Bytes)
    (c : SDKFinality.Candidate) (s : Store) (step : Step) :
    handoff first now bytes c s = some step ↔
    ∃ n, acknowledged first = some n ∧ accept now n bytes = .retained n ∧
      SDKFinality.precommitAuthorized c ∧ c.observed.phase = .awaitingCas ∧
      exchange s c.request = step := by
  cases ack : acknowledged first with
  | none => simp [handoff, ack]
  | some n =>
    simp [handoff, ack, guard]
    split <;> simp [failure] <;> grind

/-- A dropped submit acknowledgement writes Uncertain at revision n+1.
Accepted from a worker holding Submitted@n is legal in both phases, but
its bytes differ from Uncertain. An identical predecessor retry of the
Uncertain bytes would succeed. The stale observer cannot reach private CAS. -/
theorem delayed (n : Nat) (submitted uncertain accepted : SDKPersistence.Bytes) (c : SDKFinality.Candidate) (s : Store)
    (positive : 0 < n) (room : n < maxRevision) (advanced : uncertain ≠ submitted)
    (changed : accepted ≠ uncertain) :
    let original : Slot := ⟨.submitted, n, submitted⟩
    let drop := persist Bool.true (some original.stored) (some n) uncertain
    let now := install original .uncertain drop
    let late := accept now n accepted
    drop = .written ⟨n + 1, uncertain⟩ ∧ now = ⟨.uncertain, n + 1, uncertain⟩ ∧
    allowsAcceptance original.phase = Bool.true ∧ allowsAcceptance now.phase = Bool.true ∧
    persist Bool.true (some now.stored) (some n) uncertain = .retained (n + 1) ∧
    late = .refused ∧ install now .awaitingCas late = now ∧
    handoff late now accepted c s = none := by
  have wrote := (advance_iff Bool.true ⟨n, submitted⟩ (some n) uncertain).mpr
    ⟨rfl, advanced, rfl, room⟩
  have retry := lost_ack_retry (some ⟨n, submitted⟩) (by simp [positive])
    (some n) uncertain _ wrote
  dsimp only
  rw [wrote]
  simp only [install, accept, allowsAcceptance, Nat.zero_lt_succ, decide_true, Bool.and_self,
    stale_changed_refused ⟨n + 1, uncertain⟩ (some n) accepted (by simp) changed]
  exact ⟨trivial, trivial, trivial, trivial, retry, trivial, trivial, rfl⟩

/-- Filter any finite sequence of delayed Accepted writes through the same slot. -/
def arrivals (now : Slot) (requests : List (Nat × SDKPersistence.Bytes)) : Slot :=
  requests.foldl (fun old item => install old .awaitingCas (accept old item.1 item.2)) now

/-- Once Conflicted is durable, even the current revision cannot reopen the
attempt. This also blocks a worker whose first barrier already succeeded. -/
theorem terminal_absorbs (saved : Entry) (n : Nat) (bytes : SDKPersistence.Bytes)
    (first : Decision) (c : SDKFinality.Candidate) (s : Store)
    (requests : List (Nat × SDKPersistence.Bytes)) :
    let old : Slot := ⟨.conflicted, saved⟩
    allowsAcceptance old.phase = Bool.false ∧ accept old n bytes = .refused ∧
    handoff first old bytes c s = none ∧ arrivals old requests = old := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · cases ack : acknowledged first <;> simp [handoff, ack, accept, allowsAcceptance, persist, guard]
  · induction requests with
    | nil => rfl
    | cons head tail ih => exact ih

/-- A worker reloaded from Uncertain advances the attempt once. A second
observer with the same starting token and identical Accepted bytes receives
the new revision too. Both pass the pre-CAS barrier if nothing intervenes. -/
theorem refreshed (n : Nat) (uncertain accepted : SDKPersistence.Bytes)
    (c : SDKFinality.Candidate) (s : Store) (positive : 0 < n) (room : n < maxRevision)
    (changed : accepted ≠ uncertain) (auth : SDKFinality.precommitAuthorized c)
    (pending : c.observed.phase = .awaitingCas) :
    let old : Slot := ⟨.uncertain, n, uncertain⟩
    let first := accept old n accepted
    let now := install old .awaitingCas first
    let other := accept now n accepted
    first = .written ⟨n + 1, accepted⟩ ∧ now = ⟨.awaitingCas, n + 1, accepted⟩ ∧
    other = .retained (n + 1) ∧ install now .awaitingCas other = now ∧
    accept now (n + 1) accepted = .retained (n + 1) ∧
    handoff first now accepted c s = some (exchange s c.request) ∧
    handoff other now accepted c s = some (exchange s c.request) := by
  have wrote : accept ⟨.uncertain, n, uncertain⟩ n accepted = .written ⟨n + 1, accepted⟩ := by
    apply (advance_iff _ ⟨n, uncertain⟩ _ _).mpr
    exact ⟨by simp [allowsAcceptance, positive], changed, rfl, room⟩
  have prev : accept ⟨.awaitingCas, n + 1, accepted⟩ n accepted = .retained (n + 1) := by
    apply (retry_iff _ ⟨n + 1, accepted⟩ (Nat.zero_lt_succ _) _ _).mpr
    exact ⟨rfl, rfl, .inr (.inr ⟨n, positive, rfl, rfl⟩)⟩
  have curr : accept ⟨.awaitingCas, n + 1, accepted⟩ (n + 1) accepted = .retained (n + 1) := by
    apply (retry_iff _ ⟨n + 1, accepted⟩ (Nat.zero_lt_succ _) _ _).mpr
    exact ⟨rfl, rfl, .inl rfl⟩
  dsimp only
  rw [wrote, install, prev]
  exact ⟨rfl, rfl, rfl, rfl, curr,
    (handoff_iff ..).mpr ⟨_, rfl, curr, auth, pending, rfl⟩,
    (handoff_iff ..).mpr ⟨_, rfl, curr, auth, pending, rfl⟩⟩

/-- After a fresh reload, a stale *private* base produces a retained
negative receipt. This advances only the attempt entry, through Accepted
to Conflicted. No other attempt writer intervenes during this recovery. -/
theorem restored_conflict (n : Nat) (uncertain accepted : SDKPersistence.Bytes)
    (c : SDKFinality.Candidate) (s : Store) (encode : Receipt → SDKPersistence.Bytes)
    (positive : 0 < n) (room : n + 1 < maxRevision) (changed : accepted ≠ uncertain)
    (auth : SDKFinality.precommitAuthorized c) (pending : c.observed.phase = .awaitingCas)
    (fresh : s.cache c.request.identity.attempt = none)
    (stale : c.request.identity.base ≠ token (s.revision c.request.space))
    (distinct : encode ⟨c.request.identity, s.revision c.request.space, Bool.false⟩ ≠ accepted) :
    let old : Slot := ⟨.uncertain, n, uncertain⟩
    let first := accept old n accepted
    let now := install old .awaitingCas first
    let step := exchange s c.request
    let r : Receipt := ⟨c.request.identity, s.revision c.request.space, Bool.false⟩
    let last := terminal (awaiting now.stored c) step.store .conflicted r encode
    now = ⟨.awaitingCas, n + 1, accepted⟩ ∧
    handoff first now accepted c s = some step ∧
    step.reply = some r ∧ step.appliedNow = Bool.false ∧
    step.store.revision = s.revision ∧ step.store.applied = s.applied ∧
    step.store.cache r.identity.attempt = some r ∧
    last = .written ⟨n + 2, encode r⟩ ∧
    install now .conflicted last = ⟨.conflicted, n + 2, encode r⟩ := by
  obtain ⟨_, saved, _, _, _, go, _⟩ :=
    refreshed n uncertain accepted c s positive (by omega) changed auth pending
  have negative : exchange s c.request = record s c.request Bool.false := by
    simp [exchange, fresh, auth.2.1, stale]
  let r : Receipt := ⟨c.request.identity, s.revision c.request.space, Bool.false⟩
  have hit : (exchange s c.request).store.cache r.identity.attempt = some r := by
    simp [negative, record, r]
  have ended := (terminal_iff (awaiting ⟨n + 1, accepted⟩ c) (exchange s c.request).store
    .conflicted r encode (s.revision c.request.space) Bool.false hit).mpr
    ⟨rfl, Nat.zero_lt_succ _, rfl, rfl, distinct, room⟩
  refine ⟨saved, go, ?_, ?_, ?_, ?_, hit, ?_, ?_⟩
  · rw [negative]
    rfl
  · rw [negative]
    rfl
  · rw [negative]
    rfl
  · rw [negative]
    rfl
  · rw [saved]
    exact ended
  · rw [saved]
    dsimp only at ended ⊢
    rw [ended]
    rfl

end Noctium.SDKDelayedAcceptance
