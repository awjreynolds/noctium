import proofs.SDKCommitRecovery

/-! Two independently Accepted attempts compete for one private revision.

The first parameter wins the store's serialization order. Either attempt may
occupy this position. SDKJournal models atomic writes and retained receipts,
not the scheduling of host connections or the crash safety of a database.
We assume authenticated decoded entries, canonical encodings, runtime identity
preflight and fresh authorization on reload. No submission or runtime
acknowledgement is modeled here. -/
namespace Noctium.SDKCompetingAttempts

open SDKFinality SDKJournal SDKPersistence SDKCommitRecovery

/-- A dropped reply leaves the Accepted entry unchanged in either branch.
The terminal encoder and runtime acknowledgement are unreachable here. -/
def lose (a : Attempt) (c : Candidate) (s : Store) : Result :=
  resume a a.stored c s (fun _ => []) Bool.false Bool.false

private theorem lost_step (a : Attempt) (c : Candidate) (s : Store)
    (ok : ready a a.stored c) (pending : a.cas = none) :
    let step := exchange s c.request
    lose a c s = ⟨a, step.store, Bool.true, step.appliedNow, none⟩ := by
  rw [lose, resume, ite_eq_left ok, pending, authorized_transition_uses_request _ _ ok.2.2.2.1]
  rfl

/-- Revalidation after cold reload uses the original Accepted entry. The
refreshed candidate has to match its target, identity, namespace and writes. -/
def retry (a : Attempt) (current : Entry) (c : Candidate) (s : Store) : Step :=
  if a.cas = none ∧ ready a current c then authorizedOrRefused c s else ⟨s, none, Bool.false⟩

/-- Serialize two retries and retain both complete results in call order. -/
def replay (a b : Attempt) (c d : Candidate) (s : Store) : Step × Step :=
  let first := retry a a.stored c s
  (first, retry b b.stored d first.store)

/-- The two durable receipts include every original identity field. -/
structure Retained (a b : Attempt) (s : Store) (revision : Nat) : Prop where
  winner : s.cache a.identity.attempt = some ⟨a.identity, revision, Bool.true⟩
  conflict : s.cache b.identity.attempt = some ⟨b.identity, revision, Bool.false⟩

private theorem token_changes (n : Nat) : token n ≠ token (n + 1) := by
  intro h
  have eq := Nat.repr_injective ((String.append_right_inj "r").mp h)
  exact Nat.ne_of_lt (Nat.lt_succ_self n) eq

/-- No transaction, digest or batch inequality is needed beyond distinct
attempt IDs. Both requests start fresh at the same namespace and base.
Exactly one batch applies, both replies disappear, both entries stay Accepted,
and both outcomes survive. The namespace revision advances once. -/
theorem both_lost (s : Store) (a b : Attempt) (c d : Candidate)
    (left : ready a a.stored c) (right : ready b b.stored d)
    (pendingA : a.cas = none) (pendingB : b.cas = none)
    (different : a.identity.attempt ≠ b.identity.attempt) (space : b.space = a.space)
    (freshA : s.cache a.identity.attempt = none) (freshB : s.cache b.identity.attempt = none)
    (base : a.identity.base = token (s.revision a.space))
    (same : b.identity.base = a.identity.base) (room : s.revision a.space < maxRevision) :
    let x := lose a c s
    let y := lose b d x.store
    let rev := s.revision a.space + 1
    x = ⟨a, x.store, Bool.true, Bool.true, none⟩ ∧
    y = ⟨b, y.store, Bool.true, Bool.false, none⟩ ∧
    y.store.applied = (a.space, a.writes) :: s.applied ∧
    y.store.revision = (fun k => if k = a.space then rev else s.revision k) ∧
    Retained a b y.store rev := by
  have firstLoss := lost_step a c s left pendingA
  have secondLoss := fun t => lost_step b d t right pendingB
  obtain ⟨_, _, _, authA, _, _, idA, spaceA, writesA⟩ := left
  obtain ⟨_, _, _, authB, _, _, idB, spaceB, _⟩ := right
  have first : exchange s c.request = record s c.request Bool.true := by
    simp [exchange, idA, spaceA, freshA, authA.2.1, base, room]
  let mid := (record s c.request Bool.true).store
  have fresh : mid.cache d.request.identity.attempt = none := by
    simp [mid, record, idA, idB, Ne.symm different, freshB]
  have stale : d.request.identity.base ≠ token (mid.revision d.request.space) := by
    simp [mid, record, spaceB, spaceA, space, idB, same, base, token_changes]
  have second : exchange mid d.request = record mid d.request Bool.false := by
    simp [exchange, fresh, authB.2.1, stale]
  dsimp only
  rw [firstLoss, first]
  change _ ∧ lose b d mid = _ ∧ _
  rw [secondLoss mid, second]
  refine ⟨rfl, rfl, ?_, ?_, ⟨?_, ?_⟩⟩ <;>
    simp [mid, record, idA, idB, spaceA, spaceB, space, writesA, different]

private theorem retry_hit (a : Attempt) (s : Store) (c : Candidate)
    (rev : Nat) (committed : _root_.Bool) (ok : ready a a.stored c) (pending : a.cas = none)
    (cached : s.cache a.identity.attempt = some ⟨a.identity, rev, committed⟩) :
    retry a a.stored c s = ⟨s, some ⟨a.identity, rev, committed⟩, Bool.false⟩ := by
  rw [retry, ite_eq_left (And.intro pending ok), authorized_transition_uses_request _ _ ok.2.2.2.1]
  simp [exchange, ok.2.2.2.2.2.2.1, cached]

/-- After reopening the two Accepted entries, both retry orders yield the
original receipts and leave the entire private store untouched. The result
allows arbitrary intervening exchanges, even newer successful writes. -/
theorem replay_both_orders (a b : Attempt) (s : Store) (rev : Nat)
    (retained : Retained a b s rev) (later : List Request) (c d : Candidate)
    (left : ready a a.stored c) (right : ready b b.stored d)
    (pendingA : a.cas = none) (pendingB : b.cas = none) :
    let t := SDKJournal.run s later
    let win : Step := ⟨t, some ⟨a.identity, rev, Bool.true⟩, Bool.false⟩
    let conflict : Step := ⟨t, some ⟨b.identity, rev, Bool.false⟩, Bool.false⟩
    replay a b c d t = (win, conflict) ∧ replay b a d c t = (conflict, win) := by
  have win := retry_hit a _ c rev Bool.true left pendingA (retain_all retained.winner later)
  have conflict := retry_hit b _ d rev Bool.false right pendingB (retain_all retained.conflict later)
  simp only [replay, win, conflict, and_self]

inductive TerminalPhase where
  | committed
  | conflicted
  deriving DecidableEq

def phaseOf (r : Receipt) : TerminalPhase :=
  if r.committed then .committed else .conflicted

/-- The terminal phase must agree with the receipt bit. As in SDKPersistence,
the host supplies the canonical encoding of the same authenticated body and
serializes this check with the attempt write. -/
def terminal (a : Attempt) (s : Store) (phase : TerminalPhase) (r : Receipt)
    (encode : Receipt → SDKPersistence.Bytes) : Decision :=
  let admitted := decide (a.cas = none ∧ 0 < a.stored.revision ∧ phase = phaseOf r ∧
    r.identity = a.identity ∧ s.cache a.identity.attempt = some r)
  persist admitted (some a.stored) (some a.stored.revision) (encode r)

/-- A cached receipt fixes the whole result, including the conflict bit.
The separate attempt revision advances once only for the matching receipt. -/
theorem terminal_iff (a : Attempt) (s : Store) (phase : TerminalPhase) (r : Receipt)
    (encode : Receipt → SDKPersistence.Bytes) (rev : Nat) (committed : _root_.Bool)
    (cached : s.cache a.identity.attempt = some ⟨a.identity, rev, committed⟩) :
    terminal a s phase r encode = .written ⟨a.stored.revision + 1, encode r⟩ ↔
    a.cas = none ∧ 0 < a.stored.revision ∧ phase = phaseOf r ∧
      r = ⟨a.identity, rev, committed⟩ ∧ encode r ≠ a.stored.bytes ∧
      a.stored.revision < maxRevision := by
  rw [terminal, advance_iff]
  simp only [decide_eq_true_eq, cached, Option.some.injEq, and_assoc, true_and]
  constructor
  · rintro ⟨pending, positive, matching, _, eq, changed, room⟩
    exact ⟨pending, positive, matching, eq.symm, changed, room⟩
  · rintro ⟨pending, positive, matching, rfl, changed, room⟩
    exact ⟨pending, positive, matching, rfl, rfl, changed, room⟩

/-- Reload of a terminal record requires a new authenticated full observation.
Both phases revalidate the retained receipt and persist the same bytes. This
returns the durable receipt before the runtime acknowledgement and performs
no private exchange. Only the target of the fresh observation is modeled. -/
def reload (a : Attempt) (phase : TerminalPhase) (s : Store)
    (observed : Option SDKRecovery.Reply) : Option Receipt := do
  let r ← a.cas
  guard (observed.map (·.target) = some a.target ∧ phase = phaseOf r ∧
    r.identity = a.identity ∧ s.cache a.identity.attempt = some r ∧
    0 < a.stored.revision ∧ a.stored.revision ≤ maxRevision)
  guard (persist Bool.true (some a.stored) (some a.stored.revision) a.stored.bytes =
    .retained a.stored.revision)
  return r

theorem reload_iff (a : Attempt) (phase : TerminalPhase) (s : Store)
    (observed : Option SDKRecovery.Reply) (r : Receipt) :
    reload a phase s observed = some r ↔
    a.cas = some r ∧ observed.map (·.target) = some a.target ∧ phase = phaseOf r ∧
      r.identity = a.identity ∧ s.cache a.identity.attempt = some r ∧
      0 < a.stored.revision ∧ a.stored.revision ≤ maxRevision := by
  cases saved : a.cas with
  | none => simp [reload, saved]
  | some old =>
    simp [reload, saved, persist, guard]
    split <;> simp [failure] <;> grind

end Noctium.SDKCompetingAttempts
