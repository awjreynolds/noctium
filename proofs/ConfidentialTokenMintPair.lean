import Noctium.Verification.AtomicPair
import proofs.ConfidentialTokenMintCaller
import proofs.ConfidentialTokenMintOperation

namespace OpenZeppelinPort.ConfidentialTokenMintPair
open Noctium Noctium.Verification AtomicPair
open ConfidentialTokenMintCaller ConfidentialTokenMintSupply
open ConfidentialTokenMintInputCompleteness (Inputs)

/-- Each identity denotes a reviewed deployment in one host-authenticated
snapshot. Equality here compares supplied data, without authenticating it. -/
structure Endpoint where
  address : List Nat
  verifierKeyDigest : List Nat
  profile : String
  operation : String
  deriving DecidableEq

structure Intent where
  caller : Endpoint
  token : Endpoint
  order : List Endpoint
  opening : Nat

/-- The caller and callee witnesses remain separate. Agreement of their
openings and arguments is an explicit private premise. No hash injectivity
assumption converts a public digest back to private data. -/
def agrees (intent : Intent) (req : Request) (i : Inputs) : _root_.Bool :=
  decide (intent.caller.address ≠ intent.token.address ∧
    intent.caller.operation = "claimMint" ∧ intent.token.operation = "mint" ∧
    intent.order = [intent.caller, intent.token] ∧
    req.opening = intent.opening ∧ req.recipient = i.recipient ∧ req.value = i.value)

def matchesClaim (ctx : EvalContext) (intent : Intent) (i : Inputs) (c : Claim) : _root_.Bool :=
  c.target == intent.token.address && c.selector == mintSelector &&
  match ctx.transientHash [intent.opening, i.high, i.low, i.value] with
  | .ok digest => c.commitment == digest
  | .error _ => Bool.false

def pair (ctx : EvalContext) (intent : Intent) (req : Request) (i : Inputs) :
    Pair LedgerState LedgerState Claim where
  first state := (run ctx (fun _ => .ok ()) req state).toOption
  second c state :=
    if agrees intent req i && matchesClaim ctx intent i c then
      ((mintEntry.run ctx i.source state).toOption.map Prod.snd)
    else none

variable {ctx : EvalContext} {intent : Intent} {req : Request} {i : Inputs}
    {id : IntentId} {accepted : _root_.Bool} {s t : Snapshot LedgerState LedgerState}

theorem calls (h : commit (pair ctx intent req i) id accepted s = some t) :
    agrees intent req i = Bool.true ∧
    ∃ c outputs, run ctx (fun _ => .ok ()) req s.caller = .ok (c, t.caller) ∧
      matchesClaim ctx intent i c = Bool.true ∧
      mintEntry.run ctx i.source s.callee = .ok (outputs, t.callee) := by
  obtain ⟨_, _, _, c, first, second⟩ := (committed _).mp h
  simp only [pair] at first second
  split at second
  · rename_i good
    simp only [Bool.and_eq_true] at good
    obtain ⟨a, m⟩ := good
    cases hr : run ctx (fun _ => .ok ()) req s.caller with
    | error => rw [hr] at first; contradiction
    | ok result =>
      rw [hr] at first
      cases first
      cases hm : mintEntry.run ctx i.source s.callee with
      | error => rw [hm] at second; contradiction
      | ok result =>
        rw [hm] at second
        have e : result.2 = t.callee := Option.some.inj second
        exact ⟨a, c, result.1, rfl, m, by rw [← e]⟩
  · contradiction

theorem mismatch (bad : agrees intent req i = Bool.false) :
    settle (pair ctx intent req i) id accepted s = s := by
  apply unchanged
  cases h : commit (pair ctx intent req i) id accepted s with
  | none => rfl
  | some t => exact absurd (calls h).1 (by simp [bad])

/-- Construct the pair from valid caller inputs and a successful callee.
No caller output or claim is assumed. -/
theorem compose {digest count : Nat} {outputs : EvalEnv} {next : LedgerState}
    (fresh : id ∉ s.spent)
    (valid : Valid ctx req intent.token.address digest)
    (same : agrees intent req i = Bool.true)
    (route : s.caller.cells.lookup "route" = some (.bytes 32 intent.token.address))
    (stored : s.caller.trees.lookup "issuanceCount" = some (countCell count))
    (room : count < 2 ^ 64 - 1)
    (minted : mintEntry.run ctx i.source s.callee = .ok (outputs, next)) :
    commit (pair ctx intent req i) id Bool.true s =
      some ⟨successor s.caller count, next, id :: s.spent⟩ := by
  have submitted := issued (submit := fun _ => .ok ()) valid route rfl stored room
  have align := same
  simp only [agrees, decide_eq_true_eq] at align
  obtain ⟨_, _, _, _, opening, recipient, amount⟩ := align
  have hash := valid.hashed
  unfold Request.preimage at hash
  rw [opening, recipient, amount] at hash
  have ok : matchesClaim ctx intent i ⟨intent.token.address, mintSelector, digest⟩ =
      Bool.true := by
    simp [matchesClaim, Inputs.high, Inputs.low, hash]
  apply (committed _).mpr
  refine ⟨rfl, fresh, rfl, ⟨intent.token.address, mintSelector, digest⟩, ?_, ?_⟩
  · simp only [pair, submitted]; rfl
  · simp only [pair, same, ok, Bool.and_self, ↓reduceIte, minted]; rfl

end OpenZeppelinPort.ConfidentialTokenMintPair
