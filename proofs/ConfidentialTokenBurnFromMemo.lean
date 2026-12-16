import proofs.ConfidentialTokenBurnFromMemoLedger
import proofs.ConfidentialTokenBurnFromMemoOutputs

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply
open ConfidentialTokenTransferConservation (TransferJubjubModel)
open ConfidentialTokenApprove (OwnerMemo)
open ConfidentialTokenEscrowMemo (MemoWitness)

/-- A successful delegated burn stores the masked escrow remainder at the
original owner and spender path. The mask uses the registered owner key. -/
theorem burnFrom_memo {G : Type} {ctx : EvalContext} (model : TransferJubjubModel ctx G)
    (laws : ConfidentialTokenMintOracles.Laws ctx) (env outputs : EvalEnv)
    (state next : LedgerState) (supply : Nat)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    ∃ owner spender amount value pk p cipher pad entries,
      env.lookup "fromAddress" = some (.bytes 32 owner) ∧
      env.lookup "spenderId" = some (.bytes 32 spender) ∧
      env.lookup "value" = some (.uint uint128Max value) ∧
      env.lookup "$helper18" = some (.uint (2 ^ 248 - 1) amount) ∧
      value ≤ amount ∧ amount ≤ uint128Max ∧
      env.lookup "ownerPk" = some (.jubjubPoint pk.1 pk.2) ∧
      state.trees.lookup "encryptionKeys" = some (.map entries) ∧
      entries.lookup (.bytes 32 owner) = some (.composite
        (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
        [.native pk.1, .native pk.2]) ∧
      OwnerMemo next owner spender p cipher ∧ MemoWitness ctx pk p pad ∧
      cipher = (amount - value + pad) % ctx.modulus := by
  obtain ⟨owner, spender, amount, value, _, _, _, _, _, ownerAt, _, binding, request,
    witnessAt, enough, bound, _, _, _, _, _, _, _, _, _, debit⟩ :=
    burnFrom_escrow_debit_matches_supply model env outputs state next supply laws.modulus
      supplyCell supplyBound run
  obtain ⟨_, _, _, _, spenderAt, _⟩ := binding
  obtain ⟨pk, _, _, _, _, entries, pkAt, keys, registered, _⟩ := debit
  obtain ⟨values, circuit⟩ := circuit_success run
  obtain ⟨_, _, key, p, pad, wide, requested, input, x, y, masked, observed⟩ :=
    burnFrom_memo_outputs laws env values circuit
  cases Option.some.inj (witnessAt.symm.trans wide)
  cases Option.some.inj (request.symm.trans requested)
  have same : key = pk := by
    have pair := Value.jubjubPoint.inj (Option.some.inj (input.symm.trans pkAt))
    exact Prod.ext pair.1 pair.2
  subst key
  have stored := burnFrom_written_memo ctx env values outputs state next owner spender p _
    ownerAt spenderAt x y masked circuit run
  exact ⟨owner, spender, amount, value, pk, p, _, pad, entries, ownerAt, spenderAt, request,
    witnessAt, enough, bound, pkAt, keys, registered, stored, observed, rfl⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom
