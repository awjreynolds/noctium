import proofs.SDKPairNativeJoin
import proofs.SDKPairPending
import proofs.SDKFinality

/-! Private CAS for PairCallArguments.claim. The host authenticates the
ordered call offer, binds the route bytes to the callee address, and supplies
the matching decoded full receipt, namespace and accepted journal identity.
The pin is independent of each candidate. No network authentication, durable
serialization or receipt retention is proved here. As in SDKJournal, CAS
is atomic and cached receipts persist. The snapshot comparison is a model
premise for replaying this observation, not a claim about later reloads. -/
namespace Noctium.SDKPairCalleeFinality

open Verification NativeRelation
open SDKPairNativeJoin (Frame check)
open SDKPairPending (Pending Response advance resume)
open SDKPairArgumentsVerification (Request committedFields embed subject ledger result)
open SDKFinality (Candidate precommitAuthorized authorizedOrRefused)
open SDKJournal (Store Step token)

structure Pin where
  identity : SDKJournal.Identity
  space : String
  route : List Nat
  receipt : SDKRecovery.Reply

abbrev Batch := List (String × String)

def freeze (p : Pending) (reply : Response) : Option Batch :=
  match advance (resume (.waiting p) reply).2 with
  | .completed _ writes => some (writes.map fun (k, x) => (k, toString x.val))
  | _ => none

def batch (p : Pending) : Batch := [("cache/last", toString p.expected.val)]

def claim (p : Pending) : Request := ⟨p.expected, p.request, p.expected, Bool.true⟩

/-- A failed assertion cannot pass by supplying an empty journal. -/
theorem freeze_iff (p : Pending) (reply : Response) (writes : Batch) :
    freeze p reply = some writes ↔
      SDKPairPending.admit p reply = some (.value (claim p).answer) ∧ writes = batch p := by
  unfold freeze
  cases accepted : SDKPairPending.admit p reply with
  | none => simp [resume, accepted, advance]
  | some a =>
    cases a with
    | providerFailed => simp [resume, accepted, advance]
    | value answer =>
      rcases answer with ⟨amount, flag⟩
      cases flag <;> by_cases eq : amount = p.expected <;>
        simp [resume, accepted, advance, claim, batch, eq, eq_comm]

structure Invocation where
  pin : Pin
  pending : Pending
  reply : Response
  frame : Frame

abbrev aligned (i : Invocation) (c : Candidate) : Prop :=
  i.pending.attemptId = i.pin.identity.attempt ∧
  c.request.identity = i.pin.identity ∧ c.request.space = i.pin.space ∧
  i.frame.target = i.pin.route ∧ c.target = i.pin.receipt.target ∧
  c.observed.receipt.snapshot = i.pin.receipt.snapshot ∧
  i.frame.header = committedFields (claim i.pending) ∧
  i.frame.supplied = embed i.pending.expected ∧
  freeze i.pending i.reply = some c.request.writes

def handoff (h g : Hash) (i : Invocation) (c : Candidate) (s : Store) : Step :=
  if check h g i.frame = Bool.true ∧ aligned i c then authorizedOrRefused c s
  else ⟨s, none, Bool.false⟩

variable (h g : Hash) (i : Invocation) (c : Candidate) (s : Store)

theorem refused (denied : ¬ (check h g i.frame = Bool.true ∧ aligned i c ∧ precommitAuthorized c)) :
    handoff h g i c s = ⟨s, none, Bool.false⟩ := by
  unfold handoff
  split
  · rename_i ready
    have no : ¬ precommitAuthorized c := fun auth => denied ⟨ready.1, ready.2, auth⟩
    simp [authorizedOrRefused, no]
  · rfl

theorem mismatch_refused (changed :
    i.pending.attemptId ≠ i.pin.identity.attempt ∨ c.request.identity ≠ i.pin.identity ∨
    c.request.space ≠ i.pin.space ∨ i.frame.target ≠ i.pin.route ∨
    c.target ≠ i.pin.receipt.target ∨ c.observed.receipt ≠ i.pin.receipt ∨
    i.frame.header ≠ committedFields (claim i.pending) ∨
    i.frame.supplied ≠ embed i.pending.expected ∨ c.request.writes ≠ batch i.pending ∨
    SDKPairPending.admit i.pending i.reply ≠ some (.value (claim i.pending).answer)) :
    handoff h g i c s = ⟨s, none, Bool.false⟩ := by
  apply refused
  rintro ⟨_, ⟨attempt, identity, space, route, target, snapshot, header, supplied, frozen⟩, auth⟩
  obtain ⟨answer, writes⟩ := (freeze_iff ..).mp frozen
  have same : c.observed.receipt = i.pin.receipt := by
    have addr := auth.1.2.2.1.trans target
    change SDKRecovery.Reply.mk _ _ = SDKRecovery.Reply.mk _ _
    rw [addr, snapshot]
  simp only [attempt, identity, space, route, target, same, header, supplied, writes, answer,
    ne_eq, not_true_eq_false, or_self] at changed

theorem applied_iff :
    (handoff h g i c s).appliedNow = Bool.true ↔
      (check h g i.frame = Bool.true ∧ aligned i c) ∧
      precommitAuthorized c ∧ s.cache c.request.identity.attempt = none ∧
      c.request.identity.base = token (s.revision c.request.space) ∧
      s.revision c.request.space < 2^64 - 1 := by
  rw [← SDKFinality.applied_iff]
  unfold handoff
  split
  · rename_i ok
    exact ⟨fun a => ⟨ok, a⟩, And.right⟩
  · rename_i no
    exact iff_of_false (by simp) (fun yes => no yes.1)

/-- Link the genuine resume and staged journal to the argument-bearing
source execution and the native frame's return and public write. -/
theorem commit_once (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (old : Fin 256) (later : List SDKJournal.Request)
    (joined : check h g i.frame = Bool.true) (bound : aligned i c)
    (auth : precommitAuthorized c) (fresh : s.cache c.request.identity.attempt = none)
    (base : c.request.identity.base = token (s.revision c.request.space))
    (room : s.revision c.request.space < 2^64 - 1) :
    let x := i.pending.expected
    let lost := SDKFinality.dropAcknowledgement (handoff h g i c s)
    let delayed := SDKJournal.run lost.store later
    advance (resume (.waiting i.pending) i.reply).2 =
      .completed (x, Bool.true) [("cache/last", x)] ∧
    i.frame.calleeTape = ⟨[embed x], [embed x, one]⟩ ∧
    subject.entry.run ctx (claim i.pending).env (ledger old) = .ok (result x, ledger x) ∧
    i.frame.returns = [embed x] ∧ i.frame.proposed = embed x ∧
    lost.reply = none ∧ lost.appliedNow = Bool.true ∧
    lost.store.applied = (i.pin.space, batch i.pending) :: s.applied ∧
    lost.store.revision c.request.space = s.revision c.request.space + 1 ∧
    handoff h g i c delayed =
      ⟨delayed, some ⟨i.pin.identity, s.revision c.request.space + 1, Bool.true⟩, Bool.false⟩ := by
  have ready := And.intro joined bound
  obtain ⟨_, identity, space, _, _, _, _, supplied, frozen⟩ := bound
  obtain ⟨answer, writes⟩ := (freeze_iff ..).mp frozen
  have once := SDKFinality.authorized_commit_retries_once c auth s later fresh base room
  have native : i.frame.calleeTape = ⟨[i.frame.supplied], [i.frame.supplied, one]⟩ ∧
      i.frame.returns = [i.frame.supplied] ∧ i.frame.proposed = i.frame.supplied := by
    obtain ⟨_, _, shape, _, _⟩ := SDKPairNativeJoin.reconstruct joined
    rw [shape]
    exact ⟨rfl, rfl, rfl⟩
  rw [supplied] at native
  simp only [handoff, ite_eq_left ready, SDKFinality.dropAcknowledgement]
  refine ⟨?_, native.1, ?_, native.2.1, native.2.2, trivial, once.1, ?_, once.2.2.1, ?_⟩
  · simp [resume, answer, claim, advance, SDKPairWitnessControl.fields]
  · exact (SDKPairArgumentsVerification.accepted ctx modulus _ old _ _).mpr
      ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  · rw [once.2.1, writes, space]
  · rw [SDKFinality.authorized_transition_uses_request _ _ auth, ← identity]
    exact once.2.2.2

end Noctium.SDKPairCalleeFinality
