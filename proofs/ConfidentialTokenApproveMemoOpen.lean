import proofs.ConfidentialTokenApproveBurn
import proofs.ConfidentialTokenApproveMemo
import proofs.ConfidentialTokenBurnFromMemo
import proofs.ConfidentialTokenEscrowMemoOpen

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply
open ConfidentialTokenTransferConservation ConfidentialTokenBurnFrom
open ConfidentialTokenEscrowMemo
open ConfidentialTokenMintOracles (Laws)

variable {ctx : EvalContext} {G : Type}

/-- The stored owner memo and escrow ciphertext recover the same request,
including when an approval replaces an existing allowance. -/
theorem approve_memo_opens {model : MintJubjubModel ctx G}
    (curve : MemoCurve model) (laws : Laws ctx)
    (env outputs : EvalEnv) (state next : LedgerState)
    (run : approveEntry.run ctx env state = .ok (outputs, next)) :
    ∃ owner spender value secret p cipher o1 o2,
      env.lookup "accountId" = some (.bytes 32 owner) ∧
      env.lookup "spender" = some (.bytes 32 spender) ∧
      env.lookup "value" = some (.uint uint128Max value) ∧
      OwnerRegistration ctx state owner secret ∧ secret < Jubjub.scalarOrder ∧
      OwnerMemo next owner spender p cipher ∧ readMemo ctx secret p cipher = .ok value ∧
      OwnerEscrow next owner spender o1 o2 ∧ model.decrypt secret o1 o2 = model.encode value := by
  obtain ⟨owner, spender, value, secret, pk, p, pad, cipher, a, b, ownerAt, spenderAt, request,
    bound, registered, small, _, matching, memo, observed, rfl, escrow, opened⟩ :=
    approve_memo_agreement model laws env outputs state next run
  exact ⟨owner, spender, value, secret, p, _, a, b, ownerAt, spenderAt, request,
    registered, small, memo, readMemo_recovers curve laws.modulus small matching bound observed,
    escrow, opened⟩

/-- Use the same registered secret to read both consecutive ledger records.
No opening or amount for the burn memo is supplied by the caller. -/
theorem approve_burn_memos (model : TransferJubjubModel ctx G)
    (curve : MemoCurve model.base) (laws : Laws ctx)
    (env approvedEnv burnEnv outputs : EvalEnv) (state approved next : LedgerState)
    (supply : Nat) (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (approval : approveEntry.run ctx env state = .ok (approvedEnv, approved))
    (sameOwner : env.lookup "accountId" = burnEnv.lookup "fromAddress")
    (sameSpender : env.lookup "spender" = burnEnv.lookup "spenderId")
    (burn : burnFromEntry.run ctx burnEnv approved = .ok (outputs, next)) :
    ∃ owner spender allowance value secret p c q d,
      env.lookup "accountId" = some (.bytes 32 owner) ∧
      env.lookup "spender" = some (.bytes 32 spender) ∧
      env.lookup "value" = some (.uint uint128Max allowance) ∧
      burnEnv.lookup "value" = some (.uint uint128Max value) ∧
      value ≤ allowance ∧ value ≤ supply ∧ OwnerRegistration ctx state owner secret ∧
      OwnerMemo approved owner spender p c ∧ readMemo ctx secret p c = .ok allowance ∧
      OwnerMemo next owner spender q d ∧ readMemo ctx secret q d = .ok (allowance - value) ∧
      next.cells.lookup "totalSupply" = some (.uint uint128Max (supply - value)) := by
  obtain ⟨owner, spender, allowance, secret, p, c, _, _, ownerAt, spenderAt, request,
    registered, small, memo, opened, _⟩ :=
    approve_memo_opens curve laws env approvedEnv state approved approval
  obtain ⟨_, _, _, value, _, _, _, _, _, _, _, _, requested, burned, wide, _, enough, available,
    _, _, _, _, _, _, _, _, approvedCell, finalCell, _⟩ :=
    approve_then_burn model env approvedEnv burnEnv outputs state approved next supply laws.modulus
      supplyCell supplyBound approval sameOwner sameSpender burn
  cases Option.some.inj (request.symm.trans requested)
  obtain ⟨_, _, _, _, pk, q, d, pad, entries, fromAt, idAt, burnedAt, witnessAt, _, bound, _,
    keys, selected, stored, observed, rfl⟩ :=
    burnFrom_memo model laws burnEnv outputs approved next supply approvedCell supplyBound burn
  cases Option.some.inj (ownerAt.symm.trans (sameOwner.trans fromAt))
  cases Option.some.inj (spenderAt.symm.trans (sameSpender.trans idAt))
  cases Option.some.inj (burned.symm.trans burnedAt)
  cases Option.some.inj (wide.symm.trans witnessAt)
  refine ⟨owner, spender, allowance, value, secret, p, c, q, _, ownerAt, spenderAt, request,
    burned, enough, available, registered, memo, opened, stored, ?_, finalCell⟩
  obtain ⟨_, ownerPk, table, key, generator⟩ := registered
  have unchanged := (approve_frame ctx env approvedEnv state approved approval).1
  cases Option.some.inj (table.symm.trans (unchanged.symm.trans keys))
  have eq := key_unique (p := ownerPk) (q := pk) key selected
  subst ownerPk
  exact readMemo_recovers curve laws.modulus small (model.base.generatorMul small generator)
    (Nat.le_trans (Nat.sub_le _ _) bound) observed

end OpenZeppelinPort.ConfidentialTokenApprove
