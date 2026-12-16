import proofs.ConfidentialTokenApproveMemoOpen
import proofs.ConfidentialTokenApproveReplacement
import proofs.ConfidentialTokenEscrowFrame

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply ConfidentialTokenTransferConservation
open ConfidentialTokenBurnFrom ConfidentialTokenEscrowMemo
open ConfidentialTokenMintOracles (Laws)

variable {ctx : EvalContext} {G : Type}

/-- A serial source history for a fixed account pair. A replacement resets
the allowance but does not reset cumulative supply debits. No transition
assumes a bound on a requested burn or a successful memo opening. -/
inductive EscrowHistory (ctx : EvalContext) (owner spender : List Nat)
    (start : LedgerState) (initialAmount : Nat) : LedgerState → Nat → Nat → Prop where
  | nil : EscrowHistory ctx owner spender start initialAmount start initialAmount 0
  | interleave {state next amount spent} {env out : EvalEnv} (op : Intervening)
      (prior : EscrowHistory ctx owner spender start initialAmount state amount spent)
      (success : op.entry.run ctx env state = .ok (out, next)) :
      EscrowHistory ctx owner spender start initialAmount next amount spent
  | burn {state next amount spent cost} {env out : EvalEnv}
      (prior : EscrowHistory ctx owner spender start initialAmount state amount spent)
      (fromId : env.lookup "fromAddress" = some (.bytes 32 owner))
      (caller : env.lookup "spenderId" = some (.bytes 32 spender))
      (costAt : env.lookup "value" = some (.uint uint128Max cost))
      (run : burnFromEntry.run ctx env state = .ok (out, next)) :
      EscrowHistory ctx owner spender start initialAmount next (amount - cost) (spent + cost)
  | replace {state next amount spent value} {env out : EvalEnv}
      (prior : EscrowHistory ctx owner spender start initialAmount state amount spent)
      (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
      (spenderAt : env.lookup "spender" = some (.bytes 32 spender))
      (requested : env.lookup "value" = some (.uint uint128Max value))
      (run : approveEntry.run ctx env state = .ok (out, next)) :
      EscrowHistory ctx owner spender start initialAmount next value spent

def MemoReads (ctx : EvalContext) (state : LedgerState) (owner spender : List Nat)
    (secret amount : Nat) : Prop :=
  ∃ p cipher, OwnerMemo state owner spender p cipher ∧ readMemo ctx secret p cipher = .ok amount

private theorem approval_record (model : TransferJubjubModel ctx G)
    (curve : MemoCurve model.base) (laws : Laws ctx)
    {state next : LedgerState} {owner spender : List Nat} {env out : EvalEnv}
    {amount supply : Nat}
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (bound : supply ≤ uint128Max)
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spender" = some (.bytes 32 spender))
    (requested : env.lookup "value" = some (.uint uint128Max amount))
    (run : approveEntry.run ctx env state = .ok (out, next)) :
    ∃ secret, OwnerRegistration ctx state owner secret ∧
      EscrowAgreement model.base next owner spender secret amount ∧
      MemoReads ctx next owner spender secret amount := by
  obtain ⟨_, _, _, secret, p, cipher, _, _, a, b, v, registered, small, memo, opened, _⟩ :=
    approve_memo_opens curve laws env out state next run
  cases Option.some.inj (ownerAt.symm.trans a)
  cases Option.some.inj (spenderAt.symm.trans b)
  cases Option.some.inj (requested.symm.trans v)
  obtain ⟨_, _, _, other, agreement⟩ :=
    approve_burn_history model laws.modulus supplyCell bound ownerAt spenderAt requested run (.nil _)
  have eq := registered_unique model.base (approve_frame ctx env out state next run).1
    registered agreement.1 small agreement.2.1
  subst other
  exact ⟨secret, registered, agreement, p, cipher, memo, opened⟩

private theorem burn_record (model : TransferJubjubModel ctx G)
    (curve : MemoCurve model.base) (laws : Laws ctx)
    {state next : LedgerState} {owner spender : List Nat} {env out : EvalEnv}
    {amount supply secret cost : Nat}
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (bound : supply ≤ uint128Max)
    (prior : EscrowAgreement model.base state owner spender secret amount)
    (fromId : env.lookup "fromAddress" = some (.bytes 32 owner))
    (caller : env.lookup "spenderId" = some (.bytes 32 spender))
    (costAt : env.lookup "value" = some (.uint uint128Max cost))
    (run : burnFromEntry.run ctx env state = .ok (out, next)) :
    cost ≤ amount ∧ cost ≤ supply ∧
    next.cells.lookup "totalSupply" = some (.uint uint128Max (supply - cost)) ∧
    EscrowAgreement model.base next owner spender secret (amount - cost) ∧
    MemoReads ctx next owner spender secret (amount - cost) := by
  obtain ⟨enough, available, wide, reduced, agreement⟩ :=
    EscrowAgreement.step model prior laws.modulus supplyCell bound fromId caller costAt run
  obtain ⟨_, _, _, _, pk, p, _, pad, _, a, b, v, witnessAt, _, limit, _, keys,
    selected, stored, observed, rfl⟩ :=
    burnFrom_memo model laws env out state next supply supplyCell bound run
  cases Option.some.inj (fromId.symm.trans a)
  cases Option.some.inj (caller.symm.trans b)
  cases Option.some.inj (costAt.symm.trans v)
  cases Option.some.inj (wide.symm.trans witnessAt)
  obtain ⟨_, ownerPk, table, key, generator⟩ := prior.1
  cases Option.some.inj (table.symm.trans keys)
  have eq := key_unique (p := ownerPk) (q := pk) key selected
  subst ownerPk
  exact ⟨enough, available, reduced, agreement, p, _, stored,
    readMemo_recovers curve laws.modulus prior.2.1 (model.base.generatorMul prior.2.1 generator)
      (Nat.le_trans (Nat.sub_le _ _) limit) observed⟩

/-- Choose the secret once at the first approval. The same scalar opens the
actual memo at every reachable prefix, across any number of replacements.
The supply debit counts every burn, even those before a replacement. -/
theorem escrow_history_memos (model : TransferJubjubModel ctx G)
    (curve : MemoCurve model.base) (laws : Laws ctx)
    {state approved : LedgerState} {owner spender : List Nat} {env out : EvalEnv}
    {initialAmount supply : Nat}
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (bound : supply ≤ uint128Max)
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spender" = some (.bytes 32 spender))
    (requested : env.lookup "value" = some (.uint uint128Max initialAmount))
    (run : approveEntry.run ctx env state = .ok (out, approved)) :
    ∃ secret, OwnerRegistration ctx state owner secret ∧ secret < Jubjub.scalarOrder ∧
      ∀ final amount spent, EscrowHistory ctx owner spender approved initialAmount final amount spent →
        spent ≤ supply ∧
        final.cells.lookup "totalSupply" = some (.uint uint128Max (supply - spent)) ∧
        EscrowAgreement model.base final owner spender secret amount ∧
        MemoReads ctx final owner spender secret amount := by
  obtain ⟨secret, registered, initial, memo⟩ :=
    approval_record model curve laws supplyCell bound ownerAt spenderAt requested run
  refine ⟨secret, registered, initial.2.1, ?_⟩
  intro final amount spent history
  induction history with
  | nil =>
    refine ⟨Nat.zero_le _, ?_, initial, memo⟩
    rw [(approve_frame ctx env out state approved run).2]
    exact supplyCell
  | interleave op _ success ih =>
    have kept := op.preserves success
    simp only [escrowFrame, Prod.mk.injEq] at kept
    obtain ⟨paid, current, prior, opened⟩ := ih
    refine ⟨paid, ?_, ?_, ?_⟩
    · rw [kept.1]
      exact current
    · simp only [EscrowAgreement, OwnerRegistration, OwnerEscrow, SpenderEscrow,
        kept.2.1, kept.2.2.2.1]
      exact prior
    · simp only [MemoReads, OwnerMemo, kept.2.2.2.1]
      exact opened
  | burn _ fromId caller costAt success ih =>
    obtain ⟨paid, current, prior, _⟩ := ih
    obtain ⟨_, available, reduced, agreement, opened⟩ :=
      burn_record model curve laws current (Nat.le_trans (Nat.sub_le _ _) bound)
        prior fromId caller costAt success
    rw [← Nat.sub_sub]
    exact ⟨by omega, reduced, agreement, opened⟩
  | replace _ a b v success ih =>
    obtain ⟨paid, current, prior, _⟩ := ih
    obtain ⟨other, key, agreement, opened⟩ :=
      approval_record model curve laws current (Nat.le_trans (Nat.sub_le _ _) bound)
        a b v success
    have same := registered_unique model.base rfl prior.1 key prior.2.1 agreement.2.1
    subst other
    refine ⟨paid, ?_, agreement, opened⟩
    rw [(approve_frame ctx _ _ _ _ success).2]
    exact current

/-- A single ledger path fixes all three memo fields. -/
theorem memo_unique {state : LedgerState} {owner spender : List Nat}
    {p q : Nat × Nat} {cipher other : Nat}
    (first : OwnerMemo state owner spender p cipher)
    (second : OwnerMemo state owner spender q other) :
    p = q ∧ cipher = other := by
  obtain ⟨_, _, front, root, child, selected, len⟩ := first
  obtain ⟨_, _, back, root', child', selected', len'⟩ := second
  cases Option.some.inj (root.symm.trans root')
  cases Option.some.inj (child.symm.trans child')
  have eq := (LedgerValue.composite.inj (Option.some.inj (selected.symm.trans selected'))).2
  have suffix := congrArg (List.drop 8) eq
  rw [List.drop_append_of_le_length (by omega : 8 ≤ front.length),
    List.drop_append_of_le_length (by omega : 8 ≤ back.length)] at suffix
  simp only [← len, List.drop_length, List.nil_append] at suffix
  simp only [len, ← len', List.drop_length, List.nil_append,
    List.cons.injEq, Value.native.injEq, and_true] at suffix
  exact ⟨Prod.ext suffix.1 suffix.2.1, suffix.2.2⟩

/-- A previously readable memo for a different amount cannot still occupy
the selected path. This does not distinguish two writes of equal value. -/
theorem changed_amount_excludes_old_memo {state : LedgerState} {owner spender : List Nat}
    {secret amount old cipher : Nat} {p : Nat × Nat}
    (current : MemoReads ctx state owner spender secret amount)
    (opened : readMemo ctx secret p cipher = .ok old) (changed : old ≠ amount) :
    ¬ OwnerMemo state owner spender p cipher := by
  intro stale
  obtain ⟨q, other, stored, actual⟩ := current
  obtain ⟨rfl, rfl⟩ := memo_unique stale stored
  exact changed (Except.ok.inj (opened.symm.trans actual))

end OpenZeppelinPort.ConfidentialTokenApprove
