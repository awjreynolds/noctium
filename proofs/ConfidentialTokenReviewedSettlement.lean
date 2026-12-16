import proofs.ConfidentialTokenClaimObservation
import proofs.ConfidentialTokenMintAdmission

namespace OpenZeppelinPort.ConfidentialTokenReviewedSettlement

open Noctium Noctium.Verification NativeRelation AtomicPair
open ConfidentialTokenMintSupply (MintJubjubModel uint128Max mintPendingAt mintPendingCiphertext)
open ConfidentialTokenMintPair (Review Intent applyReviewed pair)
open ConfidentialTokenMintCaller (Request countCell)
open ConfidentialTokenClaimObservation (matchesMint)
open ConfidentialTokenClaimBinding (operands requestOf checked_pair mismatch_rolls_back)
open ConfidentialTokenMintProcessorScalar (ScalarState)
open ConfidentialTokenMintProcessorTyped (TypedState observe)
open ConfidentialTokenMintProcessorPair (recovered)
open ConfidentialTokenMintProcessorCredit (Accepted Account)
open ConfidentialTokenMintProcessorStatement (Preview)
open ConfidentialTokenMintNativeMeaning (ValidDigest)

abbrev State := Snapshot LedgerState LedgerState

/-- The host authenticates the review, call identities and final decision.
Only the public claim check is added to the existing reviewed settlement. -/
def result (r : Review) (id : IntentId) (decision : _root_.Bool) (ctx : EvalContext)
    (intent : Intent) (req : Request) (pub : List Scalar) (out : ScalarState)
    (digest : Scalar) (final : TypedState) (streams : InputStreams) (s : State) : State :=
  applyReviewed r id (decision && matchesMint pub out.groups intent.token.address digest)
    ctx intent req (recovered final streams) s

variable {G : Type} {ctx : EvalContext} {model : MintJubjubModel ctx G}
  {caller zkir impact : ArtifactBytes.Bytes} {pub priv active args tape : List Scalar}
  {req : Request} {digest : Scalar} {out : ScalarState}
  {p : ConfidentialTokenMintRelation.MintProgram} {initial final : TypedState}
  {streams : InputStreams} {intent : Intent} {r : Review} {id : IntentId}
  {s : State} {decision : _root_.Bool} {count oldAmount secret : Nat}
  {ms : Option (List (List Value))} {old : Option Nat}
  {before : ConfidentialTokenMintImpactMachine.Ledger}

def Authorized (r : Review) (id : IntentId) (decision : _root_.Bool)
    (intent : Intent) (pub : List Scalar) (out : ScalarState) (digest : Scalar)
    (args : List Scalar) (s : State) : Prop :=
  decision = Bool.true ∧ id ∉ s.spent ∧ id = r.identifier ∧
  intent.caller = r.caller ∧ intent.token = r.token ∧ intent.order = [r.caller, r.token] ∧
  matchesMint pub out.groups r.token.address digest = Bool.true ∧
  operands out = intent.opening :: args.map Fin.val

def Credited (model : MintJubjubModel ctx G) (req : Request) (final : TypedState)
    (count oldAmount secret : Nat) (id : IntentId) (s t : State) : Prop :=
  t.spent = id :: s.spent ∧
  t.caller.trees.lookup "issuanceCount" = some (countCell (count + 1)) ∧
  t.callee.cells.lookup "totalSupply" = some (.uint uint128Max
    (((observe final).native "%input_oldSupply").val + req.value)) ∧
  ∃ c1 c2 : Nat × Nat,
    mintPendingAt t.callee req.recipient = some (mintPendingCiphertext c1.1 c1.2 c2.1 c2.2) ∧
    model.decrypt secret c1 c2 = model.encode (oldAmount + req.value)

/-- With both processor runs and the entering account checked, a changed
snapshot is equivalent to exact reviewed identities, final acceptance,
the public claim and all four private operands. A failed comparison
preserves both entering states and the spent list. -/
theorem changed_iff (hash : Hash)
    (parsed : requestOf priv = some req)
    (ran : ConfidentialTokenClaimProcessor.replay caller pub priv active
      (req.preimage.map scalar) digest = some out)
    (mint : Accepted ctx zkir impact p initial final args streams tape)
    (account : Account model s.callee final ms old oldAmount secret before)
    (view : Preview intent final)
    (modulus : ctx.modulus = Field.modulus)
    (observed : hash (req.preimage.map scalar) = digest)
    (sourceHash : ctx.transientHash req.preimage = .ok digest.val)
    (distinct : r.caller.address ≠ r.token.address)
    (callerName : r.caller.operation = "claimMint")
    (tokenName : r.token.operation = "mint")
    (destination : ValidDigest r.token.address)
    (route : s.caller.cells.lookup "route" = some (.bytes 32 r.token.address))
    (stored : s.caller.trees.lookup "issuanceCount" = some (countCell count))
    (room : count < 2 ^ 64 - 1) :
    let t := result r id decision ctx intent req pub out digest final streams s
    (t ≠ s ↔ Authorized r id decision intent pub out digest args s) ∧
    (t ≠ s → Credited model req final count oldAmount secret id s t ∧
      ∀ d, result r id d ctx intent req pub out digest final streams t = t) := by
  let calls := pair ctx intent req (recovered final streams)
  let t := result r id decision ctx intent req pub out digest final streams s
  have necessary : t ≠ s → Authorized r id decision intent pub out digest args s := by
    intro changed
    unfold t result applyReviewed at changed
    have same : operands out = intent.opening :: args.map Fin.val := by
      apply Classical.byContradiction
      intro bad
      exact changed (mismatch_rolls_back hash modulus parsed ran mint bad s id _)
    have existsCommit : ∃ t, commit calls id
        ((decision && matchesMint pub out.groups intent.token.address digest) &&
          r.admits id intent) s = some t := by
      cases h : commit calls id
          ((decision && matchesMint pub out.groups intent.token.address digest) &&
            r.admits id intent) s with
      | none => exact False.elim (changed (unchanged calls h))
      | some t => exact ⟨t, rfl⟩
    obtain ⟨_, committedCall⟩ := existsCommit
    obtain ⟨yes, fresh, _⟩ := (committed calls).mp committedCall
    simp only [Bool.and_eq_true, Review.admits, decide_eq_true_eq] at yes
    obtain ⟨⟨accepted, matched⟩, identifier, callerEq, tokenEq, order⟩ := yes
    rw [tokenEq] at matched
    exact ⟨accepted, fresh, identifier, callerEq, tokenEq, order, matched, same⟩
  have sufficient : Authorized r id decision intent pub out digest args s →
      t ≠ s ∧ Credited model req final count oldAmount secret id s t ∧
      ∀ d, result r id d ctx intent req pub out digest final streams t = t := by
    rintro ⟨accepted, fresh, identifier, callerEq, tokenEq, order, matched, same⟩
    have admitted : r.admits id intent = Bool.true := by
      simp only [Review.admits, decide_eq_true_eq]
      exact ⟨identifier, callerEq, tokenEq, order⟩
    have run := checked_pair model hash parsed ran mint account view modulus observed sourceHash
      same (by rw [callerEq, tokenEq]; exact distinct) (by rw [callerEq]; exact callerName)
      (by rw [tokenEq]; exact tokenName) (by rw [callerEq, tokenEq]; exact order)
      (by rw [tokenEq]; exact destination) fresh (by rw [tokenEq]; exact route) stored room
    obtain ⟨_, _, _, _, next, c1, c2, _, _, _, _, _, _, _, supply, pending, credit,
      _, _, _, success, countEq, replay, _⟩ := run.2.2.2.2
    rw [← tokenEq] at matched
    have installed : t = ⟨ConfidentialTokenMintCaller.successor s.caller count, next,
        id :: s.spent⟩ := by
      unfold t
      rw [result, applyReviewed, accepted, admitted, matched]
      simp only [Bool.true_and, settle, success, Option.getD_some]
    rw [installed]
    refine ⟨?_, ⟨rfl, countEq, supply, c1, c2, pending, credit⟩, fun _ => replay _⟩
    intro eq
    exact fresh (by rw [← eq]; exact List.mem_cons_self)
  exact ⟨⟨necessary, fun a => (sufficient a).1⟩, fun h => (sufficient (necessary h)).2⟩

end OpenZeppelinPort.ConfidentialTokenReviewedSettlement
