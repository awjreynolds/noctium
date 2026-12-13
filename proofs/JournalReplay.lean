import Noctium.Witness.HostCasCorrelation

/-! A host store observation of compare-and-swap retries. Every transition
uses the existing compareExchange model. Authentication of request data,
the binding of a digest to a journal and durable receipt retention belong
to the host. This proof concerns receipt identity and write multiplicity. -/
namespace Noctium.Witness.HostCasCorrelation

structure Request where
  pending : PendingCas
  journal : Journal
  nextRevision : String

def Request.apply (r : Request) (s : Store) : StoreStep :=
  compareExchange r.pending r.journal s r.nextRevision

variable {s : Store} {id : String} {receipt : Receipt}

theorem retained (seen : findReceipt id s.receipts = some receipt) (r : Request) :
    findReceipt id (r.apply s).store.receipts = some receipt := by
  unfold Request.apply compareExchange
  split
  · split <;> exact seen
  · rename_i missing
    have distinct : r.journal.attemptId ≠ id := by
      intro equal
      rw [equal, seen] at missing
      contradiction
    split
    · simp [findReceipt, distinct, seen]
    · exact seen

def runRequests (s : Store) (rs : List Request) : Store :=
  rs.foldl (fun state r => (r.apply state).store) s

theorem retained_after (seen : findReceipt id s.receipts = some receipt) (rs : List Request) :
    findReceipt id (runRequests s rs).receipts = some receipt := by
  induction rs generalizing s with
  | nil => exact seen
  | cons r rest ih => exact ih (retained seen r)

theorem applied_iff (r : Request) :
    (r.apply s).appliedNow = true ↔
      findReceipt r.journal.attemptId s.receipts = none ∧
      r.journal.baseRevision = s.revision := by
  unfold Request.apply compareExchange
  split <;> split <;> simp_all

/-- A fresh match appends one journal and records the first committed revision.
Arbitrary subsequent compares, including attempts with a crossed digest,
preserve that receipt. -/
theorem committed_once (r : Request) (fresh : (r.apply s).appliedNow = true)
    (others : List Request) :
    (r.apply s).store.appliedJournals = s.appliedJournals ++ [r.journal] ∧
    findReceipt r.journal.attemptId (runRequests (r.apply s).store others).receipts =
      some ⟨r.journal.attemptId, r.journal.transactionId, r.journal.journalDigest, r.nextRevision⟩ := by
  obtain ⟨missing, base⟩ := (applied_iff r).mp fresh
  refine ⟨?_, retained_after ?_ others⟩ <;>
    simp [Request.apply, compareExchange, missing, base, findReceipt]

theorem delayed_retry (r : Request) (fresh : (r.apply s).appliedNow = true)
    (others : List Request) (retry : Request)
    (same : retry.journal.attemptId = r.journal.attemptId) :
    let later := runRequests (r.apply s).store others
    let step := retry.apply later
    step.store = later ∧ step.appliedNow = false ∧
    step.reply.revision = r.nextRevision ∧
    (step.reply.outcome = "committed" ↔
      r.journal.transactionId = retry.journal.transactionId ∧
      r.journal.journalDigest = retry.journal.journalDigest) ∧
    (step.reply.outcome = "conflict" ↔
      r.journal.transactionId ≠ retry.journal.transactionId ∨
      r.journal.journalDigest ≠ retry.journal.journalDigest) := by
  have saved := (committed_once r fresh others).2
  generalize runRequests (r.apply s).store others = later at saved ⊢
  simp only [Request.apply, compareExchange, same, saved]
  split <;> simp_all [makeReply] <;> grind

/-- Even a new request number after a lost acknowledgment must refer to the
same attempt, transaction, journal digest and base revision. -/
theorem recovered_commit (r : Request) (fresh : (r.apply s).appliedNow = true)
    (others : List Request) (p : PendingCas) (host : HostState)
    (waiting : host.pending = some p) (kept : host.journalRetained = true)
    (authorized : host.evidence.authorizesCas)
    (matched : matchesJournal p r.journal)
    (version : p.protocolVersion = 1) (operation : p.operation = casOperation)
    (schema : p.schema = casSchema)
    (attempt : canonicalHash r.journal.attemptId = true)
    (transaction : canonicalHash r.journal.transactionId = true)
    (digest : canonicalHash r.journal.journalDigest = true)
    (base : validRevision r.journal.baseRevision = true)
    (revision : validRevision r.nextRevision = true)
    (different : r.nextRevision ≠ r.journal.baseRevision) (proposal : String) :
    let later := runRequests (r.apply s).store others
    let retry := compareExchange p r.journal later proposal
    let finished := finishCas host retry.reply
    retry.store = later ∧ retry.appliedNow = false ∧
    finished.state.completed = some ("committed", r.nextRevision) ∧
    finished.state.consumedReplies = host.consumedReplies + 1 ∧
    finished.effect = .dropJournal ∧
    ∀ duplicate, (finishCas finished.state duplicate).state = finished.state ∧
      (finishCas finished.state duplicate).result = .error .invalidState ∧
      (finishCas finished.state duplicate).effect = .none := by
  have saved := (committed_once r fresh others).2
  generalize runRequests (r.apply s).store others = later at saved ⊢
  have ok : validReply p (makeReply p r.journal "committed" r.nextRevision) = true := by
    obtain ⟨a, t, d, b⟩ := matched
    simp [validReply, replyCorrelates, replyOutcome, makeReply, version, operation, schema,
      a, t, d, b, attempt, transaction, digest, base, revision, different]
  simp [compareExchange, saved, finishCas, waiting, kept, authorized.1, ok, complete,
    show replyOutcome (makeReply p r.journal "committed" r.nextRevision) = some .committed
      from rfl, Outcome.abiValue, show (makeReply p r.journal "committed" r.nextRevision).revision =
      r.nextRevision from rfl]

end Noctium.Witness.HostCasCorrelation

#print axioms Noctium.Witness.HostCasCorrelation.applied_iff
#print axioms Noctium.Witness.HostCasCorrelation.delayed_retry
#print axioms Noctium.Witness.HostCasCorrelation.recovered_commit
