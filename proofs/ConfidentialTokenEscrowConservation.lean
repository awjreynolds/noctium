import proofs.ConfidentialTokenEscrowHistory

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply ConfidentialTokenTransferConservation
open ConfidentialTokenBurnFrom ConfidentialTokenEscrowMemo ConfidentialTokenTransferLedger
open ConfidentialTokenMintOracles (Laws)

variable {ctx : EvalContext} {G : Type}

/-- The amount is the opening of the actual liquid ciphertext. -/
def LiquidAt (m : MintJubjubModel ctx G) (state : LedgerState)
    (owner : List Nat) (secret amount : Nat) : Prop :=
  ∃ a b : Nat × Nat, spendableAt state owner =
    some (spendableCiphertext a.1 a.2 b.1 b.2) ∧ m.encode amount = m.decrypt secret a b

private theorem replacement_step (model : TransferJubjubModel ctx G)
    (identity : model.base.point (0, 1) = model.base.group.zero)
    {owner spender : List Nat} {final next : LedgerState} {replacement result : EvalEnv}
    {secret liquid amount value : Nat}
    (agreement : EscrowAgreement model.base final owner spender secret amount)
    (old : LiquidAt model.base final owner secret liquid)
    (liquidBound : liquid < 2 ^ 248)
    (ownerAgain : replacement.lookup "accountId" = some (.bytes 32 owner))
    (spenderAgain : replacement.lookup "spender" = some (.bytes 32 spender))
    (newValue : replacement.lookup "value" = some (.uint uint128Max value))
    (success : approveEntry.run ctx replacement final = .ok (result, next)) :
    replacement.lookup "$helper20" = some (.uint (2 ^ 248 - 1) (liquid + amount)) ∧
    value ≤ liquid + amount ∧ LiquidAt model.base next owner secret (liquid + amount - value) := by
  obtain ⟨_, _, other, _, total, _, _, _, _, last⟩ :=
    approve_conserves model identity replacement result final next success
  cases Option.some.inj (ownerAgain.symm.trans last.ownerId)
  cases Option.some.inj (spenderAgain.symm.trans last.spenderId)
  cases Option.some.inj (newValue.symm.trans last.request)
  have same := registered_unique model.base rfl agreement.1 last.registered agreement.2.1 last.small
  subst other
  obtain ⟨_, _, limit, _, _, _, _, _, _, _, _, stored, _, opened, _⟩ := agreement
  have before := liquid_unchanged model.base rfl old last.before
  have refund := (unspent_refund model.base stored last.prior).trans opened
  obtain ⟨totalEq, enough, _⟩ := last.exact_amounts liquid amount liquidBound limit before refund
  subst total
  obtain ⟨p, q, written, decoded⟩ := last.after
  exact ⟨last.amountInput, enough, p, q, written, last.balance.symm.trans decoded⟩

/-- For every prefix, liquid funds plus the current allowance plus all
delegated burns equal the original refundable total. The initial total is
recovered from the successful approval, independently of public supply. -/
theorem escrow_history_conservation (model : TransferJubjubModel ctx G)
    (identity : model.base.point (0, 1) = model.base.group.zero)
    (curve : MemoCurve model.base) (laws : Laws ctx)
    {state approved : LedgerState} {owner spender : List Nat} {env out : EvalEnv}
    {initialAmount supply : Nat}
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (bound : supply ≤ uint128Max)
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spender" = some (.bytes 32 spender))
    (requested : env.lookup "value" = some (.uint uint128Max initialAmount))
    (run : approveEntry.run ctx env state = .ok (out, approved)) :
    ∃ original secret,
      env.lookup "$helper20" = some (.uint (2 ^ 248 - 1) original) ∧
      original < 2 ^ 248 ∧ OwnerRegistration ctx state owner secret ∧
      ∀ final amount spent, EscrowHistory ctx owner spender approved initialAmount final amount spent →
        spent ≤ supply ∧
        final.cells.lookup "totalSupply" = some (.uint uint128Max (supply - spent)) ∧
        EscrowAgreement model.base final owner spender secret amount ∧
        MemoReads ctx final owner spender secret amount ∧
        ∃ liquid, LiquidAt model.base final owner secret liquid ∧
          liquid + amount + spent = original := by
  obtain ⟨secret, registered, small, records⟩ :=
    escrow_history_memos model curve laws supplyCell bound ownerAt spenderAt requested run
  obtain ⟨_, _, other, _, original, _, _, _, _, first⟩ :=
    approve_conserves model identity env out state approved run
  cases Option.some.inj (ownerAt.symm.trans first.ownerId)
  cases Option.some.inj (spenderAt.symm.trans first.spenderId)
  cases Option.some.inj (requested.symm.trans first.request)
  have eq := registered_unique model.base rfl registered first.registered small first.small
  subst other
  refine ⟨original, secret, first.amountInput, first.bound, registered, ?_⟩
  intro final amount spent history
  obtain ⟨paid, reduced, agreement, memo⟩ := records _ _ _ history
  refine ⟨paid, reduced, agreement, memo, ?_⟩
  clear paid reduced agreement memo
  induction history with
  | nil =>
    refine ⟨original - initialAmount, ?_, Nat.sub_add_cancel first.enough⟩
    obtain ⟨a, b, stored, opened⟩ := first.after
    exact ⟨a, b, stored, first.balance.symm.trans opened⟩
  | interleave op _ success ih =>
    have kept := op.preserves success
    simp only [escrowFrame, Prod.mk.injEq] at kept
    simp only [LiquidAt, spendableAt, kept.2.2.1]
    exact ih
  | burn prior fromId caller costAt success ih =>
    obtain ⟨liquid, ⟨a, b, stored, opened⟩, sum⟩ := ih
    obtain ⟨_, current, old, _⟩ := records _ _ _ prior
    obtain ⟨enough, _⟩ := EscrowAgreement.step model old laws.modulus current
      (Nat.le_trans (Nat.sub_le _ _) bound) fromId caller costAt success
    refine ⟨liquid, ⟨a, b, ?_, opened⟩, by omega⟩
    unfold spendableAt
    rw [(burnFrom_frame ctx _ _ _ _ success).2]
    exact stored
  | replace prior a b v success ih =>
    obtain ⟨liquid, old, sum⟩ := ih
    obtain ⟨_, _, agreement, _⟩ := records _ _ _ prior
    have maxTotal := first.bound
    obtain ⟨_, enough, written⟩ :=
      replacement_step model identity agreement old (by omega) a b v success
    exact ⟨_, written, by omega⟩

/-- A replacement cannot reuse any burned funds, even after earlier
renewals. A stale available-total witness also fails for a smaller request. -/
theorem mixed_replacement_rejected (model : TransferJubjubModel ctx G)
    (identity : model.base.point (0, 1) = model.base.group.zero)
    (curve : MemoCurve model.base) (laws : Laws ctx)
    {state approved : LedgerState} {owner spender : List Nat} {env out : EvalEnv}
    {initialAmount supply : Nat}
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (bound : supply ≤ uint128Max)
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spender" = some (.bytes 32 spender))
    (requested : env.lookup "value" = some (.uint uint128Max initialAmount))
    (run : approveEntry.run ctx env state = .ok (out, approved))
    {original amount spent value : Nat} {final : LedgerState} {replacement : EvalEnv}
    (initialTotal : env.lookup "$helper20" = some (.uint (2 ^ 248 - 1) original))
    (history : EscrowHistory ctx owner spender approved initialAmount final amount spent)
    (ownerAgain : replacement.lookup "accountId" = some (.bytes 32 owner))
    (spenderAgain : replacement.lookup "spender" = some (.bytes 32 spender))
    (newValue : replacement.lookup "value" = some (.uint uint128Max value))
    (invalid : original < value + spent ∨
      replacement.lookup "$helper20" ≠ some (.uint (2 ^ 248 - 1) (original - spent))) :
    ¬ ∃ result next, approveEntry.run ctx replacement final = .ok (result, next) := by
  rintro ⟨result, next, success⟩
  obtain ⟨_, secret, totalAt, maxTotal, _, accounting⟩ := escrow_history_conservation model identity curve
    laws supplyCell bound ownerAt spenderAt requested run
  cases Option.some.inj (initialTotal.symm.trans totalAt)
  obtain ⟨_, _, agreement, _, liquid, old, sum⟩ := accounting _ _ _ history
  obtain ⟨claimed, enough, _⟩ := replacement_step model identity agreement old
    (by omega) ownerAgain spenderAgain newValue success
  rcases invalid with excessive | stale
  · omega
  · rw [show original - spent = liquid + amount by omega] at stale
    exact stale claimed

end OpenZeppelinPort.ConfidentialTokenApprove
