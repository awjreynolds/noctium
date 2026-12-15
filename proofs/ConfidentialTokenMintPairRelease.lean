import proofs.ConfidentialTokenMintPairExamples

/-! A public observer of one reviewed two-call attempt sees whether the pair
committed and, on commit, the caller's target, mint selector and disclosed hash.
A separate preview evaluates the caller prefix even for a rejected intent.
Neither channel includes the full ledger (in particular supply), proof bytes,
host or provider traffic, failure diagnostics, timing, fees or private journals.
No hiding, collision resistance, fresh opening or host authenticity follows
from equality of these projections. -/
namespace OpenZeppelinPort.ConfidentialTokenMintPairRelease

open Noctium Noctium.Verification AtomicPair
open ConfidentialTokenMintCaller ConfidentialTokenMintPair
open ConfidentialTokenMintInputCompleteness (Inputs)
open ConfidentialTokenMintSupply (mintEntry)

structure Attempt where
  review : Review
  id : IntentId
  accepted : _root_.Bool
  ctx : EvalContext
  intent : Intent
  req : Request
  inputs : Inputs
  start : Snapshot LedgerState LedgerState

/-- The source has no conditional guard on the claim. A successful circuit
and route read reach claim evaluation before the counter update. -/
theorem source_scope :
    callerEntry.effects = [routeRead, claimEffect, incrementCount] ∧
    callerEntry.effectGuards = [none, none, none] ∧
    Disclosure.entrypoint callerEntry = .ok () := by
  exact ⟨actual_effects.2.1, actual_effects.2.2.1, by with_unfolding_all rfl⟩

/-- Evaluate the caller prefix independently, even if a prior host guard would stop the pair. Discard error text.
This projection makes no assertion about delivery over a network. -/
def preview (a : Attempt) : Option Claim :=
  (do
    let outputs ← callerEntry.circuit.run a.ctx a.req.env
    let (bindings, _) ← runEffectWithEnv (callerEffectContext a.ctx) routeRead
      (outputs ++ a.req.env)
      (initial a.start.caller)
    evaluateClaim (callerEffectContext a.ctx) bindings claimEffect : Except String Claim).toOption

theorem preview_of_valid {a : Attempt} {target : List Nat} {digest : Nat}
    (v : Valid a.ctx a.req target digest)
    (route : a.start.caller.cells.lookup "route" = some (.bytes 32 target)) :
    preview a = some ⟨target, mintSelector, digest⟩ := by
  have effectValid : Valid (callerEffectContext a.ctx) a.req target digest := by
    refine ⟨v.modulus, v.opening, v.recipient, v.value, v.destination, ?_, v.digestRange⟩
    exact v.hashed
  simp only [preview, circuit_ok v, List.nil_append,
    read_route v route, claim_prepared effectValid,
    Bind.bind, Except.bind]
  rfl

private theorem preview_of_run {a : Attempt} {c : Claim} {next : LedgerState}
    (ok : run a.ctx (fun _ => .ok ()) a.req a.start.caller = .ok (c, next)) :
    preview a = some c := by
  rw [run_steps] at ok
  obtain ⟨outputs, circuit, ok⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok ok
  obtain ⟨⟨bindings, state⟩, route, ok⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok ok
  obtain ⟨claim, evaluated, ok⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok ok
  obtain ⟨⟨⟩, _, ok⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok ok
  obtain ⟨⟨_, _⟩, _, ok⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok ok
  cases ok
  simp only [preview, circuit, route, evaluated, Bind.bind, Except.bind]
  rfl

def result (a : Attempt) : Option (Snapshot LedgerState LedgerState) :=
  commit (pair a.ctx a.intent a.req a.inputs) a.id
    (a.accepted && a.review.admits a.id a.intent) a.start

/-- Observe a change in the spent list, not membership of the identifier.
On replay an old identifier is still present, but no new pair commits. -/
def commitBit (a : Attempt) : _root_.Bool :=
  let next := applyReviewed a.review a.id a.accepted a.ctx a.intent a.req a.inputs a.start
  decide (a.start.spent.length < next.spent.length)

def observe (a : Attempt) : _root_.Bool × Option Claim :=
  (commitBit a, if commitBit a then preview a else none)

/-- The only permitted private derivation is the hash of the opening, high
byte, low 31 bytes and value. The destination comes from the independent
review. A refusal releases only the decision. -/
def digest (a : Attempt) : Option Nat :=
  (a.ctx.transientHash a.req.preimage).toOption

def allowed (a : Attempt) : _root_.Bool × Option Claim :=
  ((result a).isSome, if (result a).isSome then
    (digest a).map fun d => ⟨a.review.token.address, EntryPointHash.hash mintEntry.name, d⟩
    else none)

theorem commit_bit (a : Attempt) : commitBit a = (result a).isSome := by
  change decide (a.start.spent.length < ((result a).getD a.start).spent.length) = _
  cases h : result a with
  | none => simp
  | some next =>
    unfold result at h
    have changed := ((committed _).mp h).2.2.1
    simp [changed]

theorem committed_claim {a : Attempt} {next : Snapshot LedgerState LedgerState}
    (ok : result a = some next) :
    ∃ d, digest a = some d ∧
      preview a = some ⟨a.review.token.address, EntryPointHash.hash mintEntry.name, d⟩ := by
  unfold result at ok
  have admitted := ((committed _).mp ok).1
  simp only [Bool.and_eq_true, Review.admits, decide_eq_true_eq] at admitted
  obtain ⟨_, _, _, token, _⟩ := admitted
  obtain ⟨same, c, _, caller, matched, _⟩ := calls ok
  simp only [agrees, decide_eq_true_eq] at same
  obtain ⟨_, _, _, _, opening, recipient, amount⟩ := same
  simp only [matchesClaim, Bool.and_eq_true, beq_iff_eq] at matched
  obtain ⟨⟨destination, selector⟩, hashed⟩ := matched
  cases hh : a.ctx.transientHash
    [a.intent.opening, a.inputs.high, a.inputs.low, a.inputs.value] with
  | error _ => rw [hh] at hashed; contradiction
  | ok d =>
    rw [hh] at hashed
    have eq : c.commitment = d := eq_of_beq hashed
    refine ⟨d, ?_, ?_⟩
    · unfold digest Request.preimage
      rw [opening, recipient, amount]
      exact congrArg Except.toOption hh
    · rw [preview_of_run caller, ← selector_exact, ← token, ← destination, ← selector, ← eq]

theorem release_exact (a : Attempt) : observe a = allowed a := by
  rw [observe, commit_bit, allowed]
  cases h : result a with
  | none => rfl
  | some next =>
    obtain ⟨d, hash, claim⟩ := committed_claim h
    rw [hash, claim]
    rfl

/-- The runs need no common private inputs, oracle, history or failure reason.
The successful case compares the released hashes without recovering preimages. -/
theorem two_run {a b : Attempt}
    (decision : (result a).isSome = (result b).isSome)
    (release : (result a).isSome = Bool.true →
      a.review.token.address = b.review.token.address ∧ digest a = digest b) :
    observe a = observe b := by
  rw [release_exact, release_exact, allowed, allowed, ← decision]
  cases h : (result a).isSome with
  | «false» => rfl
  | «true» =>
    obtain ⟨address, hash⟩ := release h
    rw [address, hash]

/-- A composition peer with access to claim evaluation needs a different
policy. The evaluated route and digest determine its view, even when the
host later refuses the pair. -/
theorem preview_two_run {a b : Attempt} {ta tb : List Nat} {da db : Nat}
    (va : Valid a.ctx a.req ta da) (vb : Valid b.ctx b.req tb db)
    (ra : a.start.caller.cells.lookup "route" = some (.bytes 32 ta))
    (rb : b.start.caller.cells.lookup "route" = some (.bytes 32 tb)) :
    preview a = preview b ↔ ta = tb ∧ da = db := by
  rw [preview_of_valid va ra, preview_of_valid vb rb]
  simp

theorem refused {a : Attempt} (no : result a = none) :
    observe a = (Bool.false, none) := by
  rw [release_exact, allowed, no]
  rfl

/-- The observed bit corresponds to the actual count increment when the
entering caller has a count cell. Host acceptance alone cannot authorize it. -/
theorem count_signal (a : Attempt) (n : Nat)
    (stored : a.start.caller.trees.lookup "issuanceCount" = some (countCell n)) :
    (observe a).1 = Bool.true ↔
      (applyReviewed a.review a.id a.accepted a.ctx a.intent a.req a.inputs a.start).caller.trees.lookup
        "issuanceCount" = some (countCell (n + 1)) := by
  rw [observe, Prod.fst, commit_bit]
  unfold applyReviewed
  rw [increment_iff n stored]
  exact Option.isSome_iff_exists

section Controls
open ConfidentialTokenMintPairExamples

private def cap : Attempt :=
  ⟨reviewed, identifier, Bool.true, ctx, intent, request, inputs, before⟩

private def collision : Attempt := {cap with req := differentRecipient}
private def offRoute : Attempt := {cap with start := misrouted}

private theorem cap_preview : preview cap = some claim :=
  preview_of_run (a := cap) source_calls.2.2.1

theorem cap_release : observe cap = (Bool.true, some claim) := by
  have ok : result cap = some after := commit_at_cap
  rw [observe, commit_bit, ok, cap_preview]
  rfl

/-- The colliding private recipient preserves the entire claim and entering
public data. The agreement check still changes the decision. A policy
omitting this bit would not account for the observed difference. -/
theorem secret_dependent_failure :
    digest cap = digest collision ∧ preview cap = preview collision ∧
    observe collision = (Bool.false, none) ∧ observe cap ≠ observe collision := by
  have eq : preview collision = some claim := preview_of_run (a := collision) recipient_mismatch.1
  have no := refused (a := collision) recipient_mismatch.2.2.1
  exact ⟨rfl, cap_preview.trans eq.symm, no, by rw [cap_release, no]; simp⟩

/-- Both failures look identical to the committed observer. Publishing the
evaluated claim on failure would distinguish them and expose an unreviewed
destination. -/
theorem changed_guard :
    observe collision = observe offRoute ∧ preview collision ≠ preview offRoute ∧
    preview offRoute = some wrongClaim ∧ wrongClaim.target ≠ reviewed.token.address := by
  have left := preview_of_run (a := collision) recipient_mismatch.1
  have right := preview_of_run (a := offRoute) wrong_target.1
  have hidden := refused (a := offRoute) wrong_target.2.2.2.1
  exact ⟨secret_dependent_failure.2.2.1.trans hidden.symm,
    by rw [left, right]; decide, right, by decide⟩

theorem replay_hidden :
    observe {cap with start := after} = (Bool.false, none) :=
  refused replay_spent.1.1

end Controls

end OpenZeppelinPort.ConfidentialTokenMintPairRelease
