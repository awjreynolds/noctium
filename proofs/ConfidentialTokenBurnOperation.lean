import proofs.ConfidentialTokenBurnDebit
import proofs.ConfidentialTokenBurnProjection
import proofs.ConfidentialTokenBurnLedger
import proofs.ConfidentialTokenBurnKey

namespace OpenZeppelinPort.ConfidentialTokenBurn

open Noctium ConfidentialTokenMintSupply ConfidentialTokenTransferConservation
open ConfidentialTokenTransferLedger

variable {G : Type} {ctx : EvalContext}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem same_steps : burnSteps = debitSteps := by
  unfold burnSteps debitSteps OpenZeppelinPort.debitBalance
  with_unfolding_all rfl

/-- A successful direct burn spends exactly the decrease in public supply.
The registered key and both ledger balances come from the source run.
Decryption denotes equality to a generator multiple under the stated model. -/
theorem burn_debit_matches_supply (model : TransferJubjubModel ctx G)
    (env outputs : EvalEnv) (state next : LedgerState) (account : List Nat)
    (supply value : Nat) (modulus : ctx.modulus = Field.modulus)
    (accountInput : env.lookup "accountId" = some (.bytes 32 account))
    (valueInput : env.lookup "value" = some (.uint uint128Max value))
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (run : burnEntry.run ctx env state = .ok (outputs, next)) :
    ∃ amount secret key old1 old2 next1 next2,
      env.lookup "$helper14" = some (.uint (2 ^ 248 - 1) amount) ∧
      amount < 2 ^ 248 ∧ value ≤ amount ∧ value ≤ supply ∧
      secret < Jubjub.scalarOrder ∧ ctx.jubjub.mulGenerator secret = .ok key ∧
      (∃ entries, state.trees.lookup "encryptionKeys" = some (.map entries) ∧
        entries.lookup (.bytes 32 account) = some (.composite
          (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
          [.native key.1, .native key.2])) ∧
      spendableAt state account = some (spendableCiphertext old1.1 old1.2 old2.1 old2.2) ∧
      spendableAt next account = some (spendableCiphertext next1.1 next1.2 next2.1 next2.2) ∧
      model.base.decrypt secret old1 old2 = model.base.encode amount ∧
      model.base.decrypt secret next1 next2 = model.base.encode (amount - value) ∧
      next.cells.lookup "totalSupply" = some (.uint uint128Max (supply - value)) ∧
      amount - (amount - value) = value ∧ supply - (supply - value) = value := by
  obtain ⟨values, _, circuit, _⟩ := run_steps ctx env outputs state next run
  obtain ⟨base, actual, amount, secret, key, old1, old2, next1, next2, steps, facts⟩ :=
    burn_circuit_debit model env values circuit
  have eq := (Value.uint.inj (Option.some.inj (facts.valueInput.symm.trans valueInput))).2
  subst actual
  rw [← same_steps] at steps
  obtain ⟨kx, ky, x1, y1, x2, y2⟩ :=
    burn_projections ctx env values base key next1 next2 circuit steps
      facts.keyStored facts.oneStored facts.twoStored
  obtain ⟨registered, prior⟩ :=
    burn_checked_records ctx env outputs values state next account key old1 old2
      accountInput circuit kx ky facts.x1 facts.y1 facts.x2 facts.y2 run
  have written := burn_written_ciphertext ctx env outputs values state next account
    next1.1 next1.2 next2.1 next2.2 accountInput circuit x1 y1 x2 y2 run
  obtain ⟨safe, supplyAfter, _⟩ := burn_decreases_supply ctx env outputs state next supply value
    modulus supplyCell valueInput supplyBound facts.valueBound run
  exact ⟨amount, secret, key, old1, old2, next1, next2, facts.amountInput, facts.amountBound,
    facts.enough, safe, facts.secretBound, facts.keyGen, registered, prior, written,
    facts.entering, facts.leaving, supplyAfter, Nat.sub_sub_self facts.enough, Nat.sub_sub_self safe⟩

/-- The burn circuit rejects overspending even when public supply would suffice. -/
theorem burn_overspend_no_successor (model : TransferJubjubModel ctx G)
    (env : EvalEnv) (state : LedgerState) (amount value : Nat)
    (plainInput : env.lookup "$helper14" = some (.uint (2 ^ 248 - 1) amount))
    (input : env.lookup "value" = some (.uint uint128Max value))
    (overspend : amount < value) :
    ¬ ∃ outputs next, burnEntry.run ctx env state = .ok (outputs, next) := by
  rintro ⟨outputs, next, run⟩
  obtain ⟨values, _, circuit, _⟩ := run_steps ctx env outputs state next run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, facts⟩ := burn_circuit_debit model env values circuit
  have amountEq := (Value.uint.inj (Option.some.inj (facts.amountInput.symm.trans plainInput))).2
  have valueEq := (Value.uint.inj (Option.some.inj (facts.valueInput.symm.trans input))).2
  exact Nat.not_le_of_lt overspend (by rw [← amountEq, ← valueEq]; exact facts.enough)

end OpenZeppelinPort.ConfidentialTokenBurn
