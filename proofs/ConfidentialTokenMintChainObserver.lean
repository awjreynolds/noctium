import proofs.ConfidentialTokenMintPairRelease
import proofs.ConfidentialTokenMintObserver
import proofs.ConfidentialTokenMintRelease

/-! The chain-visible projection of one reviewed caller and token mint pair.
The two ordered state pairs stand for authenticated raw contract states, so
their contents, including ciphertext and memo bytes, are public opaque data.
The model does not authenticate a receipt or prove ledger finality. The host
must bind the transaction, intent, ordered calls, addresses, states and chain.
Payer, fees, timing, logs, proof bytes, provider traffic and private journals
are outside this projection. Hash hiding and ciphertext secrecy are separate
cryptographic assumptions, not consequences of these equalities. -/
namespace OpenZeppelinPort.ConfidentialTokenMintChainObserver

open Noctium Noctium.Verification AtomicPair
open ConfidentialTokenMintCaller ConfidentialTokenMintPair
open ConfidentialTokenMintInputCompleteness (Inputs)
open ConfidentialTokenMintSupply (uint128Max mintEntry MintJubjubModel
  MintEnteringRecords mintPendingAt mintPendingCiphertext)
open ConfidentialTokenMintPairRelease (Attempt result preview digest)

/-- Every field here is either directly public or a deterministic reading of
the two authenticated raw states. The ordering is caller, then token. -/
structure SuccessView where
  claim : Option Claim
  supply : Option Value × Option Value
  recoveredAmount : Option Nat
  membership : ConfidentialTokenMintRelease.Release
  callerStates : LedgerState × LedgerState
  tokenStates : LedgerState × LedgerState

def successView (a : Attempt) (next : Snapshot LedgerState LedgerState) : SuccessView :=
  { claim := preview a
    supply := ConfidentialTokenMintObserver.observe a.start.callee next.callee
    recoveredAmount := ConfidentialTokenMintObserver.recoverAmount
      (ConfidentialTokenMintObserver.observe a.start.callee next.callee)
    membership := ConfidentialTokenMintRelease.release a.start.callee a.inputs.recipient
    callerStates := (a.start.caller, next.caller)
    tokenStates := (a.start.callee, next.callee) }

/-- A refusal releases only the decision. A commit releases the ordered raw
state projections, with the named supply, amount and membership readings. -/
def observe (a : Attempt) : _root_.Bool × Option SuccessView :=
  match result a with
  | none => (Bool.false, none)
  | some next => (Bool.true, some (successView a next))

theorem committed {a : Attempt} {next : Snapshot LedgerState LedgerState}
    (ok : result a = some next) :
    observe a = (Bool.true, some (successView a next)) := by
  simp [observe, ok]

theorem refused {a : Attempt} (no : result a = none) :
    observe a = (Bool.false, none) ∧
    applyReviewed a.review a.id a.accepted a.ctx a.intent a.req a.inputs a.start = a.start := by
  constructor
  · simp [observe, no]
  · exact unchanged _ no

/-- The successful claim is precisely the reviewed destination, mint
selector and released hash. The same commit supplies both raw state pairs. -/
theorem committed_claim {a : Attempt} {next : Snapshot LedgerState LedgerState}
    (ok : result a = some next) :
    ∃ d, (successView a next).claim =
      some ⟨a.review.token.address, EntryPointHash.hash mintEntry.name, d⟩ ∧
      digest a = some d ∧
      (successView a next).callerStates = (a.start.caller, next.caller) ∧
      (successView a next).tokenStates = (a.start.callee, next.callee) := by
  obtain ⟨d, hashed, claim⟩ := ConfidentialTokenMintPairRelease.committed_claim ok
  exact ⟨d, claim, hashed, rfl, rfl⟩

/-- On one committed source pair, the public supply difference recovers the
private value input and the caller advances its count once. -/
theorem committed_amount_and_count {a : Attempt} {next : Snapshot LedgerState LedgerState}
    (modulus : a.ctx.modulus = Field.modulus)
    (supply : Nat)
    (supplyCell : a.start.callee.cells.lookup "totalSupply" =
      some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (amountBound : a.inputs.value ≤ uint128Max)
    (ok : result a = some next) :
    (successView a next).supply =
      (some (.uint uint128Max supply),
        some (.uint uint128Max (supply + a.inputs.value))) ∧
    (successView a next).recoveredAmount = some a.inputs.value ∧
    ∃ count, a.start.caller.trees.lookup "issuanceCount" = some (countCell count) ∧
      count < 2 ^ 64 - 1 ∧ next.caller = successor a.start.caller count ∧
      next.caller.trees.lookup "issuanceCount" = some (countCell (count + 1)) := by
  obtain ⟨_, _, outputs, caller, _, minted⟩ := calls ok
  have source : ConfidentialTokenMintObserver.SuccessfulMint
      a.start.callee next.callee supply a.inputs.value :=
    ⟨supplyCell, supplyBound, amountBound, a.ctx, a.inputs.source, outputs,
      modulus, rfl, minted⟩
  exact ⟨(ConfidentialTokenMintObserver.mint_observation source).1,
    ConfidentialTokenMintObserver.mint_amount_recovered source,
    (run_success caller).2⟩

/-- The membership bits identify the recipient read on the entering token
state. The checked Impact release exposes exactly its associated groups. -/
theorem membership_view {a : Attempt} {next : Snapshot LedgerState LedgerState}
    (ok : result a = some next) :
    (successView a next).membership =
      ConfidentialTokenMintRelease.release a.start.callee a.req.recipient := by
  have same := (calls ok).1
  simp only [agrees, decide_eq_true_eq] at same
  obtain ⟨_, _, _, _, _, recipient, _⟩ := same
  simp [successView, recipient]

theorem checked_membership {a : Attempt} {next : Snapshot LedgerState LedgerState}
    {groups : ConfidentialTokenMintImpactGroups.Groups}
    (ok : result a = some next)
    (admitted : ConfidentialTokenMintRelease.Admitted
      a.start.callee a.req.recipient groups) :
    ConfidentialTokenMintRelease.observe groups =
      ConfidentialTokenMintRelease.allowed (successView a next).membership := by
  rw [membership_view ok]
  exact (ConfidentialTokenMintRelease.exact_view admitted).1

/-- Under the stated key, prior ciphertext and recipient assumptions, the
same committed pair both raises public supply and credits the recipient's
pending ciphertext. The decoded value uses the model's decrypt operation. -/
theorem joint_credit {a : Attempt} {next : Snapshot LedgerState LedgerState}
    {G : Type} (model : MintJubjubModel a.ctx G)
    (supply oldAmount secret : Nat) (pk old1 old2 : Nat × Nat)
    (modulus : a.ctx.modulus = Field.modulus)
    (supplyCell : a.start.callee.cells.lookup "totalSupply" =
      some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (records : MintEnteringRecords a.start.callee a.req.recipient
      pk.1 pk.2 old1.1 old1.2 old2.1 old2.2)
    (key : model.point pk = model.encode secret)
    (prior : model.decrypt secret old1 old2 = model.encode oldAmount)
    (covered : oldAmount ≤ supply)
    (ok : result a = some next) :
    (successView a next).supply.2 =
      some (.uint uint128Max (supply + a.req.value)) ∧
    ∃ next1 next2 : Nat × Nat,
      mintPendingAt next.callee a.req.recipient =
        some (mintPendingCiphertext next1.1 next1.2 next2.1 next2.2) ∧
      model.decrypt secret next1 next2 = model.encode (oldAmount + a.req.value) := by
  obtain ⟨_, written, _, _, next1, next2, pending, decrypted, _, _⟩ :=
    ConfidentialTokenMintPair.committed_credit model supply oldAmount secret
      pk old1 old2 modulus supplyCell supplyBound records key prior covered ok
  exact ⟨written, next1, next2, pending, decrypted⟩

/-- The caller and token states used by the host must both match the one
committed pair. This predicate assumes the host has authenticated the report. -/
def matchesStates (a : Attempt) (caller token : LedgerState) : _root_.Bool :=
  match result a with
  | none => Bool.false
  | some next => (next.caller == caller) && (next.callee == token)

theorem changed_token_rejected {a : Attempt} {next : Snapshot LedgerState LedgerState}
    (ok : result a = some next) {reported : LedgerState}
    (changed : (next.callee == reported) = Bool.false) :
    matchesStates a next.caller reported = Bool.false := by
  simp [matchesStates, ok, changed]

theorem unreviewed_refused (a : Attempt)
    (bad : a.review.admits a.id a.intent = Bool.false) :
    observe a = (Bool.false, none) ∧
    applyReviewed a.review a.id a.accepted a.ctx a.intent a.req a.inputs a.start = a.start := by
  have no : result a = none := by
    change commit (pair a.ctx a.intent a.req a.inputs) a.id
      (a.accepted && a.review.admits a.id a.intent) a.start = none
    rw [bad]
    cases a.accepted <;> rfl
  exact refused no

section Controls
open ConfidentialTokenMintPairExamples

private def cap : Attempt :=
  ⟨reviewed, identifier, Bool.true, ctx, intent, request, inputs, before⟩

theorem checked_cap :
    observe cap = (Bool.true, some (successView cap after)) ∧
    (successView cap after).recoveredAmount = some 1 ∧
    (successView cap after).callerStates = (before.caller, after.caller) ∧
    (successView cap after).tokenStates = (before.callee, after.callee) := by
  have ok : result cap = some after := commit_at_cap
  exact ⟨committed ok, by
    exact (committed_amount_and_count (a := cap) (next := after)
      (by rfl) (uint128Max - 1) (by with_unfolding_all rfl)
      (Nat.sub_le _ _) (by decide) ok).2.1,
    rfl, rfl⟩

theorem swapped_roles_refused :
    observe {cap with intent := reversed} = (Bool.false, none) := by
  exact (unreviewed_refused _ (by decide)).1

theorem crossed_identifier_refused :
    observe {cap with id := []} = (Bool.false, none) := by
  exact (unreviewed_refused _ (by decide)).1

theorem overflow_refused_without_state_change :
    let attempt := {cap with start := fullSupply}
    observe attempt = (Bool.false, none) ∧
      applyReviewed attempt.review attempt.id attempt.accepted attempt.ctx attempt.intent
        attempt.req attempt.inputs attempt.start = attempt.start := by
  have no : result {cap with start := fullSupply} = none := callee_overflow.2.2.1
  exact refused no

end Controls

end OpenZeppelinPort.ConfidentialTokenMintChainObserver
