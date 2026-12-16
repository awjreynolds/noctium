import proofs.ConfidentialTokenMintPairHistory
import proofs.ConfidentialTokenMintJointCredit

/-! Encrypted pending credit across serial reviewed source calls. The host and
deployment assumptions of MintPairHistory apply. Only the entering account
needs a known opening. Other recipients need no key or balance assumptions. -/
namespace OpenZeppelinPort.ConfidentialTokenMintPairCredits

open Noctium
open ConfidentialTokenMintPairHistory
open ConfidentialTokenMintPairRelease (result)
open ConfidentialTokenMintPair (agrees calls committed_credit)
open ConfidentialTokenMintSupply

/-- Matching committed values in execution order, including zero. Every
successful request advances the snapshot used to evaluate the tail. -/
def credits (ctx : EvalContext) (d : Deployment) (account : List Nat) :
    List Submission → State → List Nat
  | [], _ => []
  | q :: qs, s => match result (attempt ctx d q s) with
    | none => credits ctx d account qs s
    | some t =>
      let rest := credits ctx d account qs t
      if account = q.request.recipient then q.request.value :: rest else rest

private theorem carry_records {s t : LedgerState} {account recipient : List Nat}
    {total : Nat} {pk a b c e : Nat × Nat}
    (frame : MintAccountFrame recipient (supplyUpdatedState (mintInitial s) total) t)
    (records : MintEnteringRecords s account pk.1 pk.2 a.1 a.2 b.1 b.2)
    (pending : mintPendingAt t account = some (mintPendingCiphertext c.1 c.2 e.1 e.2)) :
    MintEnteringRecords t account pk.1 pk.2 c.1 c.2 e.1 e.2 := by
  constructor
  · obtain ⟨entries, root, key⟩ := records.registered
    exact ⟨entries, (frame.otherTrees "encryptionKeys" (by decide) (by decide)
      (by decide)).trans root, key⟩
  · unfold mintPendingAt at pending
    cases h : t.trees.lookup "pending" with
    | none => simp [h] at pending
    | some node =>
      cases node <;> simp [h] at pending
      exact ⟨_, rfl, pending⟩

variable {ctx : EvalContext} {G : Type} {d : Deployment} {s t : State} {q : Submission}

private theorem advance (model : MintJubjubModel ctx G) (account : List Nat)
    (supply amount secret : Nat) (pk a b : Nat × Nat)
    (modulus : ctx.modulus = Field.modulus)
    (stored : s.callee.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (bounded : supply ≤ uint128Max)
    (records : MintEnteringRecords s.callee account pk.1 pk.2 a.1 a.2 b.1 b.2)
    (key : model.point pk = model.encode secret)
    (prior : model.decrypt secret a b = model.encode amount)
    (covered : amount ≤ supply)
    (ok : result (attempt ctx d q s) = some t) :
    let updated := amount + (if account = q.request.recipient then q.request.value else 0)
    t.callee.cells.lookup "totalSupply" = some (.uint uint128Max (supply + q.request.value)) ∧
    supply + q.request.value ≤ uint128Max ∧ updated ≤ supply + q.request.value ∧
    ∃ c e : Nat × Nat, MintEnteringRecords t.callee account pk.1 pk.2 c.1 c.2 e.1 e.2 ∧
      model.decrypt secret c e = model.encode updated := by
  obtain ⟨same, _, outputs, _, _, minted⟩ := calls ok
  change agrees q.intent q.request q.inputs = _root_.Bool.true at same
  simp only [agrees, decide_eq_true_eq] at same
  obtain ⟨_, _, _, _, _, recipient, value⟩ := same
  obtain ⟨_, _, _, _, _, _, _, _, tr⟩ := mint_operation_success ctx q.inputs.source outputs
    s.callee t.callee q.request.recipient supply q.request.value modulus stored bounded
    (by rw [recipient]; rfl) (by rw [value]; rfl) minted
  refine ⟨tr.written, tr.fits, ?_⟩
  by_cases matchAccount : account = q.request.recipient
  · subst account
    simp only [ite_true]
    obtain ⟨_, _, enough, _, c, e, pending, opened, _⟩ := committed_credit model supply
      amount secret pk a b modulus stored bounded records key prior covered ok
    exact ⟨enough, c, e, carry_records tr.frame records pending, opened⟩
  · simp only [matchAccount, ite_false, Nat.add_zero]
    have pending : mintPendingAt t.callee account =
        some (mintPendingCiphertext a.1 a.2 b.1 b.2) := by
      have preserved : mintPendingAt t.callee account = mintPendingAt s.callee account :=
        tr.frame.otherAccounts "pending" account matchAccount
      obtain ⟨entries, root, found⟩ := records.pending
      rw [preserved, mintPendingAt, root]
      exact found
    exact ⟨Nat.le_trans covered (Nat.le_add_right ..), a, b,
      carry_records tr.frame records pending, prior⟩

/-- The final pending ciphertext under the original registered key opens
uniquely within UInt128 to the initial amount plus matching committed values.
Supply accounts for all committed values, including other recipients. -/
theorem recipient_credit (model : MintJubjubModel ctx G) (d : Deployment)
    (account : List Nat) (qs : List Submission) (s : State)
    (supply amount secret : Nat) (pk a b : Nat × Nat)
    (modulus : ctx.modulus = Field.modulus)
    (stored : s.callee.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (bounded : supply ≤ uint128Max)
    (records : MintEnteringRecords s.callee account pk.1 pk.2 a.1 a.2 b.1 b.2)
    (key : model.point pk = model.encode secret)
    (prior : model.decrypt secret a b = model.encode amount)
    (covered : amount ≤ supply) :
    let out := executeAll ctx d qs s
    let total := supply + (out.1.map Prod.snd).sum
    let balance := amount + (credits ctx d account qs s).sum
    out.2.callee.cells.lookup "totalSupply" = some (.uint uint128Max total) ∧
    total ≤ uint128Max ∧ balance ≤ total ∧
    ∃ c e : Nat × Nat, MintEnteringRecords out.2.callee account pk.1 pk.2 c.1 c.2 e.1 e.2 ∧
      model.decrypt secret c e = model.encode balance ∧
      ∀ candidate, candidate ≤ uint128Max →
        model.decrypt secret c e = model.encode candidate → candidate = balance := by
  induction qs generalizing s supply amount a b with
  | nil =>
    refine ⟨stored, bounded, covered, a, b, records, prior, ?_⟩
    intro candidate fits opened
    exact model.encode_injective (Nat.lt_of_le_of_lt fits uint128_below_jubjub_order)
      (Nat.lt_of_le_of_lt (Nat.le_trans covered bounded) uint128_below_jubjub_order)
      (opened.symm.trans prior)
  | cons q qs ih =>
    cases h : result (attempt ctx d q s) with
    | none =>
      rw [(refused h qs).2, credits, h]
      exact ih s supply amount a b stored bounded records prior covered
    | some next =>
      obtain ⟨written, fits, enough, c, e, kept, opened⟩ :=
        advance model account supply amount secret pk a b modulus stored bounded records
          key prior covered h
      have tail := ih next _ _ c e written fits kept opened enough
      rw [executeAll, h, credits, h]
      by_cases same : account = q.request.recipient <;>
        simpa only [same, ite_true, ite_false, List.map_cons, List.sum_cons, Nat.add_zero,
          Nat.add_assoc] using tail

section Controls
open ConfidentialTokenMintPairExamples

private def exampleContext := ConfidentialTokenMintPairExamples.ctx
private def deployment : Deployment := ⟨intent.caller, intent.token⟩
private def cap : Submission := ⟨identifier, identifier, Bool.true, intent, request, inputs⟩

/-- A colliding request, corrected retry and replay credit only the real
recipient, and only once. -/
theorem credits_at_cap :
    let qs := [{cap with request := differentRecipient}, cap, cap]
    credits exampleContext deployment request.recipient qs before = [1] ∧
      credits exampleContext deployment differentRecipient.recipient qs before = [] := by
  have other : result (attempt exampleContext deployment {cap with request := differentRecipient}
      before) = none := recipient_mismatch.2.2.1
  have success : result (attempt exampleContext deployment cap before) = some after := commit_at_cap
  have spent : result (attempt exampleContext deployment cap after) = none := replay_spent.1.1
  simp only [credits, other, success, spent]
  exact ⟨rfl, rfl⟩

end Controls

end OpenZeppelinPort.ConfidentialTokenMintPairCredits
