import proofs.SDKScalarFinality
import proofs.SDKScalarVerification

/-! Two scalar calls on one private namespace, followed by a competing CAS.
The host supplies checked artifacts and binds each authenticated request to its
typed invocation, namespace, contract and base. SDKJournal assumes atomic CAS
and retained receipts. This proof covers decoded calls and the logical journal,
excluding runtime persistence, network finality, provider privacy and timing.
Each invocation stages one before reading. The second call starts from the
first public total, without reading the first call's durable private value. -/
namespace Noctium.SDKScalarContinuation

open Lean (Json)
open SDKScalarVerification (Request embed SourceOutcome)
open SDKScalarFinality (handoff project expectedBatch frozen_iff)
open SDKFinality (Candidate precommitAuthorized authorized_transition_uses_request)
open SDKJournal (Store Step exchange record token)
open Verification NativeRelation SDKScalarImpact

/-- Successful replies for a given public input, with an arbitrary private seed. -/
def claim (x seed : Fin 256) : Request := ⟨x, seed, 1, 1, x, 1, x⟩

private theorem valid (x seed : Fin 256) : (claim x seed).valid :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- These are inputs to the journal, checked against the original store.
Freshness at each subsequent exchange is proved below. -/
structure Prepared (s : Store) (ns : String) (base : Nat) (r : Request) (c : Candidate) : Prop where
  authorized : precommitAuthorized c
  namespaceEq : c.journalNamespace = ns
  fresh : s.cache c.request.identity.attempt = none
  based : c.request.identity.base = token base
  bound : c.request.writes = project (SDKScalarControl.interpret r).invocationWrites

private theorem Prepared.space {s ns n r c} (p : Prepared s ns n r c) :
    c.request.space = ns := p.authorized.2.2.2.2.1.trans p.namespaceEq

private theorem Prepared.batch {s ns n r c} (p : Prepared s ns n r c) (good : r.valid) :
    c.request.writes = expectedBatch r := by
  rw [p.bound, (SDKScalarControl.interpret_completed_iff r).mpr good,
    SDKScalarControl.successful_journal_is_latest_stage r good]
  rfl

private theorem Prepared.exchange_eq {s ns n r c} (p : Prepared s ns n r c)
    {control : Json} (ok : SDKScalarControl.checked control = Bool.true)
    (good : r.valid) (current : Store) :
    handoff control r c current = exchange current c.request := by
  have frozen := (frozen_iff control r c.request.writes).mpr ⟨ok, good, p.batch good⟩
  rw [handoff, ite_eq_left frozen, authorized_transition_uses_request _ _ p.authorized]

private theorem token_changes (n : Nat) : token n ≠ token (n + 1) := by
  intro h
  exact Nat.ne_of_lt (Nat.lt_succ_self n) (Nat.repr_injective ((String.append_right_inj "r").mp h))

structure Trace where
  first : Step
  second : Step
  rival : Step

def run (control : Json) (s : Store) (x y : Fin 256) (a b c : Candidate) (r : Request) : Trace :=
  let first := handoff control (claim 14 x) a s
  let second := handoff control (claim 18 y) b first.store
  let rival := handoff control r c second.store
  ⟨first, second, rival⟩

/-- Both accepted decoded operations have the stated result and total. Only the
ledger cell crosses the call boundary. Each invocation has a fresh transcript. -/
def Execution (plan call : Json) (hash : Hash) (old value : Fin 256) (r : Request) : Prop :=
  SourceOutcome context r old ∧
  Accepted plan call hash (embed r.expected) (embed old) (embed value) (embed value)
    r.privateFields (successor (embed value))

private theorem executes {plan call : Json} (matched : Matches plan)
    (relation : SDKScalarRelation.checked call = Bool.true)
    (hash : Hash) (old value seed : Fin 256) :
    Execution plan call hash old value (claim value seed) := by
  constructor
  · exact (SDKScalarVerification.accepted context rfl _ old _ _).mpr
      ⟨valid value seed, rfl, rfl⟩
  · exact (SDKScalarVerification.native_iff plan call matched relation hash _ old _ _ _).mpr
      ⟨valid value seed, rfl, rfl, rfl⟩

/-- A fresh competitor authorized against the same base as the second call
receives a conflict. Only the receipt cache changes in the last exchange. -/
theorem two_commits_then_conflict (control plan call : Json)
    (ok : SDKScalarControl.checked control = Bool.true)
    (matched : Matches plan) (relation : SDKScalarRelation.checked call = Bool.true)
    (hash : Hash) (old x y : Fin 256) (s : Store) (ns : String)
    (a b c : Candidate) (r : Request) (good : r.valid)
    (first : Prepared s ns (s.revision ns) (claim 14 x) a)
    (second : Prepared s ns (s.revision ns + 1) (claim 18 y) b)
    (rival : Prepared s ns (s.revision ns + 1) r c)
    (ab : a.request.identity.attempt ≠ b.request.identity.attempt)
    (ac : a.request.identity.attempt ≠ c.request.identity.attempt)
    (bc : b.request.identity.attempt ≠ c.request.identity.attempt)
    (room : s.revision ns + 1 < 2^64 - 1) :
    let t := run control s x y a b c r
    let n := s.revision ns
    Execution plan call hash old 14 (claim 14 x) ∧
    Execution plan call hash 14 18 (claim 18 y) ∧
    t.first.appliedNow = Bool.true ∧
    t.first.reply = some ⟨a.request.identity, n + 1, Bool.true⟩ ∧
    t.first.store.revision ns = n + 1 ∧
    t.first.store.applied = (ns, [("cache/last", "14")]) :: s.applied ∧
    t.second.appliedNow = Bool.true ∧
    t.second.reply = some ⟨b.request.identity, n + 2, Bool.true⟩ ∧
    t.second.store.revision ns = n + 2 ∧
    t.second.store.applied = (ns, [("cache/last", "18")]) :: t.first.store.applied ∧
    t.rival.appliedNow = Bool.false ∧
    t.rival.reply = some ⟨c.request.identity, n + 2, Bool.false⟩ ∧
    t.rival.store.revision = t.second.store.revision ∧
    t.rival.store.applied = t.second.store.applied ∧
    t.rival.store.cache a.request.identity.attempt = t.first.reply ∧
    t.rival.store.cache b.request.identity.attempt = t.second.reply ∧
    t.rival.store.cache c.request.identity.attempt = t.rival.reply := by
  have roomA : s.revision ns < 2^64 - 1 := Nat.lt_trans (Nat.lt_succ_self _) room
  have stepA : handoff control (claim 14 x) a s = record s a.request Bool.true := by
    rw [first.exchange_eq ok (valid 14 x)]
    simp [exchange, first.fresh, first.authorized.2.1, first.based, first.space, roomA]
  let mid := (record s a.request Bool.true).store
  have revA : mid.revision ns = s.revision ns + 1 := by simp [mid, record, first.space]
  have freshB : mid.cache b.request.identity.attempt = none := by
    simp [mid, record, Ne.symm ab, second.fresh]
  have stepB : handoff control (claim 18 y) b mid = record mid b.request Bool.true := by
    rw [second.exchange_eq ok (valid 18 y)]
    simp [exchange, freshB, second.authorized.2.1, second.based, second.space, revA, room]
  let last := (record mid b.request Bool.true).store
  have revB : last.revision ns = s.revision ns + 2 := by simp [last, record, second.space, revA]
  have freshC : last.cache c.request.identity.attempt = none := by
    simp [last, mid, record, Ne.symm ac, Ne.symm bc, rival.fresh]
  have stepC : handoff control r c last = record last c.request Bool.false := by
    rw [rival.exchange_eq ok good]
    simp [exchange, freshC, rival.authorized.2.1, rival.based, rival.space, revB,
      token_changes (s.revision ns + 1)]
  have writesA : a.request.writes = [("cache/last", "14")] := by
    rw [first.batch (valid 14 x)]
    change [("cache/last", toString (14 : Nat))] = _
    decide
  have writesB : b.request.writes = [("cache/last", "18")] := by
    rw [second.batch (valid 18 y)]
    change [("cache/last", toString (18 : Nat))] = _
    decide
  refine ⟨executes matched relation hash old 14 x, executes matched relation hash 14 18 y, ?_⟩
  dsimp only [last, mid] at stepB stepC
  simp only [run, stepA, stepB, stepC]
  simp [record, first.space, second.space, rival.space, writesA, writesB, ab, ac, bc]

end Noctium.SDKScalarContinuation
