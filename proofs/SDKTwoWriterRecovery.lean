import proofs.SDKJournal

/-! Two accepted requests share a journal, with independent namespace revisions.
Losing the first acknowledgement means keeping only the store and resending
the same decoded request. We assume atomic single-request exchange and durable
receipts as in SDKJournal. No host recovery or joint commit protocol is modeled. -/
namespace Noctium.SDKTwoWriterRecovery

open SDKJournal

/-- A matching second base needs revision headroom. A stale base produces a
durable conflict even at the revision limit. -/
theorem independent_recovery (s : Store) (a b : Request)
    (spaces : b.space ≠ a.space) (keys : b.identity.attempt ≠ a.identity.attempt)
    (freshA : s.cache a.identity.attempt = none) (freshB : s.cache b.identity.attempt = none)
    (okA : a.accepted = true) (okB : b.accepted = true)
    (baseA : a.identity.base = token (s.revision a.space))
    (roomA : s.revision a.space < 2^64 - 1)
    (roomB : b.identity.base = token (s.revision b.space) → s.revision b.space < 2^64 - 1)
    (later : List Request) :
    let first := exchange s a
    let retry := exchange first.store a
    let second := exchange retry.store b
    let commit := decide (b.identity.base = token (s.revision b.space))
    let revA := s.revision a.space + 1
    let revB := s.revision b.space + if commit then 1 else 0
    let after := run second.store later
    first = record s a true ∧
    retry = ⟨first.store, some ⟨a.identity, revA, true⟩, false⟩ ∧
    second = record first.store b commit ∧
    second.store.revision a.space = revA ∧ second.store.revision b.space = revB ∧
    second.store.applied = (if commit then [(b.space, b.writes)] else []) ++
      (a.space, a.writes) :: s.applied ∧
    exchange after a = ⟨after, some ⟨a.identity, revA, true⟩, false⟩ ∧
    exchange after b = ⟨after, some ⟨b.identity, revB, commit⟩, false⟩ := by
  have first : exchange s a = record s a true := by
    simp [exchange, freshA, okA, baseA, roomA]
  let t := (record s a true).store
  have seenA : t.cache a.identity.attempt = some ⟨a.identity, s.revision a.space + 1, true⟩ := by
    simp [t, record]
  have retry : exchange t a = ⟨t, some ⟨a.identity, s.revision a.space + 1, true⟩, false⟩ := by
    simp [exchange, seenA]
  have fresh : t.cache b.identity.attempt = none := by simp [t, record, keys, freshB]
  have rev : t.revision b.space = s.revision b.space := by simp [t, record, spaces]
  let c := decide (b.identity.base = token (s.revision b.space))
  have second : exchange t b = record t b c := by
    by_cases h : b.identity.base = token (s.revision b.space)
    · simp [exchange, fresh, okB, rev, h, roomB h, c]
    · simp [exchange, fresh, okB, rev, h, c]
  have seenB : (record t b c).store.cache b.identity.attempt =
      some ⟨b.identity, s.revision b.space + (if c then 1 else 0), c⟩ := by simp [record, rev]
  dsimp only
  rw [first, retry, second]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · cases h : c <;> simp [t, record, spaces.symm]
  · cases h : decide (b.identity.base = token (s.revision b.space)) <;> simp [t, c, h, record, spaces]
  · cases h : decide (b.identity.base = token (s.revision b.space)) <;> simp [t, c, h, record]
  · have kept := retain seenA b
    rw [second] at kept
    simpa using delayed_retry a kept later
  · simpa [c] using delayed_retry b seenB later

/-- A concrete mixed outcome refutes all-or-nothing writes for sequential CAS.
Both attempts start fresh and accepted. Only the first batch survives retries. -/
theorem mixed_reachable :
    ∃ (s : Store) (a b : Request),
      a.space ≠ b.space ∧ a.identity.attempt ≠ b.identity.attempt ∧
      a.identity.transaction = b.identity.transaction ∧
      a.accepted = true ∧ b.accepted = true ∧
      s.cache a.identity.attempt = none ∧ s.cache b.identity.attempt = none ∧
      b.identity.base ≠ token (s.revision b.space) ∧
      observations s [a, a, b, a, b] =
        [some (true, 1), some (true, 1), some (false, 3), some (true, 1), some (false, 3)] ∧
      (run s [a, a, b, a, b]).applied = [(a.space, a.writes)] := by
  refine ⟨⟨fun k => if k = "right" then 3 else 0, fun _ => none, []⟩,
    ⟨⟨"a", "shared", "r0", "da"⟩, "left", true, [("key", "a")]⟩,
    ⟨⟨"b", "shared", "r2", "db"⟩, "right", true, [("key", "b")]⟩, ?_⟩
  decide

end Noctium.SDKTwoWriterRecovery
