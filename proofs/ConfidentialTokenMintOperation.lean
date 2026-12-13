import proofs.ConfidentialTokenMintDecryption
import proofs.ConfidentialTokenMintRun
import proofs.ConfidentialTokenMintInputs
import proofs.ConfidentialTokenMintPending
import proofs.ConfidentialTokenMintAccountFrame

namespace OpenZeppelinPort.ConfidentialTokenMintSupply
open Noctium

/-- A successful whole call links the registered recipient, the old ciphertext,
the curve operations on the private value and the final public supply.
The frame includes the evaluator's clearing of transaction-local queues. -/
structure MintTransition (ctx : EvalContext) (outputs : EvalEnv)
    (state next : LedgerState) (recipient : List Nat) (supply value : Nat)
    (pk old1 old2 next1 next2 memo : Nat × Nat) (memoAmount balanceR : Nat) : Prop where
  entering : MintEnteringRecords state recipient pk.1 pk.2 old1.1 old1.2 old2.1 old2.2
  credit : MintCredit ctx value pk old1 old2 next1 next2 balanceR
  result : outputs = mintCircuitOutputs next1 next2 memo memoAmount
  stored : mintPendingAt next recipient =
    some (mintPendingCiphertext next1.1 next1.2 next2.1 next2.2)
  fits : supply + value ≤ uint128Max
  written : next.cells.lookup "totalSupply" = some (.uint uint128Max (supply + value))
  frame : MintAccountFrame recipient (supplyUpdatedState (mintInitial state) (supply + value)) next

private theorem frame_supply {recipient : List Nat} {a b : LedgerState}
    (h : MintAccountFrame recipient a b) (n : Nat) :
    MintAccountFrame recipient (supplyUpdatedState a n) (supplyUpdatedState b n) := by
  refine ⟨?_, h.otherTrees, h.otherAccounts⟩
  exact congrArg (fun s => supplyUpdatedState s n) h.outsideTrees

/-- The caller supplies only the original input bindings and entering supply.
In particular no circuit outputs, intermediate state, decryption or successful
sub-execution are assumed. The key and previous pending coordinates come from
the registered ledger entries checked by the mint itself. -/
theorem mint_operation_success (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState) (recipient : List Nat) (supply value : Nat)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (address : env.lookup "recipient" = some (.bytes 32 recipient))
    (amount : env.lookup "value" = some (.uint uint128Max value))
    (run : mintEntry.run ctx env state = .ok (outputs, next)) :
    ∃ pk old1 old2 next1 next2 memo memoAmount balanceR,
      MintTransition ctx outputs state next recipient supply value
        pk old1 old2 next1 next2 memo memoAmount balanceR := by
  obtain ⟨_, circuit, _⟩ := mint_run_steps ctx env state outputs next run
  obtain ⟨v, pk, old1, old2, next1, next2, memo, memoAmount, r, raw, key,
      ax, ay, bx, byCoord, result, credit⟩ := mint_circuit_success ctx env outputs circuit
  rw [amount] at raw
  cases raw
  obtain ⟨fits, written, prefEnv, prefState, pre, finalState⟩ :=
    mint_run_success ctx env state outputs next supply value modulus supplyCell amount
      supplyBound credit.1 run
  have recipientInput := (mint_output_fresh ctx env outputs circuit "recipient" (by decide)).trans address
  have inputs : MintInputBindings (outputs ++ env) recipient pk.1 pk.2 old1.1 old1.2 old2.1 old2.2 := by
    refine ⟨recipientInput, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [mint_output_fresh ctx env outputs circuit _ (by decide)]
    all_goals first | assumption | exact mint_input_fresh ctx env outputs circuit _ (by decide)
  have before := mint_prefix_inputs ctx _ _ _ _ _ _ _ _ _ _ _ inputs pre
  have frame := mint_prefix_account_frame ctx _ _ _ _ _ recipientInput pre
  refine ⟨pk, old1, old2, next1, next2, memo, memoAmount, r, ⟨before.registered, before.pending⟩, credit, result, ?_,
    fits, written, ?_⟩
  · rw [finalState]
    apply mint_prefix_pending_lookup ctx _ _ prefEnv prefState recipient _ _ _ _
      recipientInput _ _ _ _ pre
    all_goals rw [result]; rfl
  · rw [finalState]
    exact frame_supply frame _

private theorem same_records {state : LedgerState} {recipient : List Nat}
    {p q a b c d : Nat × Nat}
    (left : MintEnteringRecords state recipient p.1 p.2 a.1 a.2 b.1 b.2)
    (right : MintEnteringRecords state recipient q.1 q.2 c.1 c.2 d.1 d.2) :
    p = q ∧ a = c ∧ b = d := by
  obtain ⟨ks, root, key⟩ := left.registered
  obtain ⟨ks', root', key'⟩ := right.registered
  obtain ⟨ps, entries, pts⟩ := left.pending
  obtain ⟨ps', entries', pts'⟩ := right.pending
  rw [root] at root'
  rw [entries] at entries'
  cases root'
  cases entries'
  rw [key] at key'
  rw [pts] at pts'
  simp only [Option.some.injEq, LedgerValue.composite.injEq, List.cons.injEq,
    Value.native.injEq] at key' pts'
  exact ⟨Prod.ext key'.2.1 key'.2.2.1, Prod.ext pts'.2.1 pts'.2.2.1,
    Prod.ext pts'.2.2.2.1 pts'.2.2.2.2.1⟩

/-- A successful mint increases the recipient's encrypted pending amount and
total supply by the same natural number. The prior pending amount must be
covered by the entering supply. This derives the new balance bound from the
actual successful supply write, without assuming the post-state fits. -/
theorem mint_recipient_credit {G : Type} (ctx : EvalContext) (model : MintJubjubModel ctx G)
    (env outputs : EvalEnv) (state next : LedgerState) (recipient : List Nat)
    (supply value oldAmount secret : Nat) (pk old1 old2 : Nat × Nat)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (address : env.lookup "recipient" = some (.bytes 32 recipient))
    (amount : env.lookup "value" = some (.uint uint128Max value))
    (records : MintEnteringRecords state recipient pk.1 pk.2 old1.1 old1.2 old2.1 old2.2)
    (key : model.point pk = model.encode secret)
    (prior : model.decrypt secret old1 old2 = model.encode oldAmount)
    (covered : oldAmount ≤ supply)
    (run : mintEntry.run ctx env state = .ok (outputs, next)) :
    next.cells.lookup "totalSupply" = some (.uint uint128Max (supply + value)) ∧
    oldAmount + value ≤ supply + value ∧ supply + value ≤ uint128Max ∧
    ∃ next1 next2 : Nat × Nat,
      mintPendingAt next recipient =
        some (mintPendingCiphertext next1.1 next1.2 next2.1 next2.2) ∧
      model.decrypt secret next1 next2 = model.encode (oldAmount + value) ∧
      oldAmount + value < Jubjub.scalarOrder ∧
      ∀ candidate, candidate ≤ uint128Max →
        model.decrypt secret next1 next2 = model.encode candidate →
        candidate = oldAmount + value := by
  obtain ⟨q, a, b, next1, next2, memo, memoAmount, r, t⟩ :=
    mint_operation_success ctx env outputs state next recipient supply value
      modulus supplyCell supplyBound address amount run
  obtain ⟨rfl, rfl, rfl⟩ := same_records (p := pk) (q := q) (a := old1) (b := old2)
    (c := a) (d := b) records t.entering
  have bounded := Nat.add_le_add_right covered value
  exact ⟨t.written, bounded, t.fits, next1, next2, t.stored,
    mint_credit_decrypts model t.credit key prior (Nat.le_trans bounded t.fits)⟩

#print axioms mint_operation_success
#print axioms mint_recipient_credit
end OpenZeppelinPort.ConfidentialTokenMintSupply
