import proofs.SDKCompetingAttempts

/-! A caller sees refusal, committed or conflicted on each retry. The release
includes the outcome of the readiness checks and, for admitted retries, which
attempt won. It excludes identifiers, values, timing and diagnostic text. -/
namespace Noctium.SDKRetryObserver

open SDKFinality SDKJournal SDKPersistence SDKCommitRecovery SDKCompetingAttempts

structure Probe where
  winner : _root_.Bool
  current : Entry
  candidate : Candidate

def selected (a b : Attempt) (p : Probe) := if p.winner then a else b

def allowed (a b : Attempt) (p : Probe) : Option _root_.Bool :=
  if ready (selected a b p) p.current p.candidate then some p.winner else none

def observe (a b : Attempt) (s : Store) : List Probe → Store × List (Option _root_.Bool)
  | [] => (s, [])
  | p :: ps =>
    let step := retry (selected a b p) p.current p.candidate s
    let rest := observe a b step.store ps
    (rest.1, step.reply.map (·.committed) :: rest.2)

private theorem one (a : Attempt) (s : Store) (rev : Nat) (won : _root_.Bool)
    (pending : a.cas = none)
    (cached : s.cache a.identity.attempt = some ⟨a.identity, rev, won⟩)
    (current : Entry) (c : Candidate) :
    retry a current c s =
      if ready a current c then ⟨s, some ⟨a.identity, rev, won⟩, Bool.false⟩
      else ⟨s, none, Bool.false⟩ := by
  by_cases ok : ready a current c
  · rw [retry, ite_eq_left ⟨pending, ok⟩, ite_eq_left ok,
      authorized_transition_uses_request _ _ ok.2.2.2.1]
    simp [exchange, ok.2.2.2.2.2.2.1, cached]
  · simp [retry, ok]

structure PendingPair (a b : Attempt) (s : Store) (rev : Nat) : Prop where
  receipts : Retained a b s rev
  left : a.cas = none
  right : b.cas = none

theorem exact_trace {a b : Attempt} {s : Store} {rev : Nat}
    (h : PendingPair a b s rev) (ps : List Probe) :
    observe a b s ps = (s, ps.map (allowed a b)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases pick : p.winner
    · simp only [observe, List.map_cons, allowed, selected, pick, Bool.false_eq_true,
        ite_false, one b s rev Bool.false h.right h.receipts.conflict]
      split <;> simp [ih]
    · simp only [observe, List.map_cons, allowed, selected, pick, ite_true,
        one a s rev Bool.true h.left h.receipts.winner]
      split <;> simp [ih]

theorem after_writes {a b : Attempt} {s : Store} {rev : Nat}
    (h : PendingPair a b s rev) (later : List SDKJournal.Request) :
    PendingPair a b (SDKJournal.run s later) rev :=
  ⟨⟨retain_all h.receipts.winner later, retain_all h.receipts.conflict later⟩, h.left, h.right⟩

theorem two_run {a b x y : Attempt} {s t : Store} {n m : Nat}
    (left : PendingPair a b s n) (right : PendingPair x y t m)
    (ps qs : List Probe) (same : ps.map (allowed a b) = qs.map (allowed x y)) :
    (observe a b s ps).2 = (observe x y t qs).2 := by
  rw [exact_trace left, exact_trace right]
  exact same

end Noctium.SDKRetryObserver
