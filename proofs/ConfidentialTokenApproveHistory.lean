import proofs.ConfidentialTokenApproveBurn
import proofs.ConfidentialTokenBurnFromFrame

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply ConfidentialTokenTransferConservation
open ConfidentialTokenBurnFrom

variable {G : Type} {ctx : EvalContext}

/-- Only successful source calls for this pair. The list records requested
amounts, never a claimed plaintext escrow or intermediate supply. -/
inductive Burns (ctx : EvalContext) (owner spender : List Nat) :
    LedgerState → List Nat → LedgerState → Prop where
  | nil (state) : Burns ctx owner spender state [] state
  | cons {state next final} {env outputs : EvalEnv} {value values}
      (fromId : env.lookup "fromAddress" = some (.bytes 32 owner))
      (caller : env.lookup "spenderId" = some (.bytes 32 spender))
      (cost : env.lookup "value" = some (.uint uint128Max value))
      (run : burnFromEntry.run ctx env state = .ok (outputs, next))
      (tail : Burns ctx owner spender next values final) :
      Burns ctx owner spender state (value :: values) final

/-- Both stored copies refer to the same amount under the registered keys. -/
def EscrowAgreement (m : MintJubjubModel ctx G) (state : LedgerState)
    (owner spender : List Nat) (secret amount : Nat) : Prop :=
  OwnerRegistration ctx state owner secret ∧ secret < Jubjub.scalarOrder ∧
  amount ≤ uint128Max ∧
  ∃ entries, ∃ pk a b c d : Nat × Nat,
    state.trees.lookup "encryptionKeys" = some (.map entries) ∧
    entries.lookup (.bytes 32 spender) = some (.composite
      (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
      [.native pk.1, .native pk.2]) ∧
    OwnerEscrow state owner spender a b ∧ SpenderEscrow state owner spender c d ∧
    m.decrypt secret a b = m.encode amount ∧
    ∀ k, k < Jubjub.scalarOrder → m.point pk = m.encode k →
      m.decrypt k c d = m.encode amount

theorem EscrowAgreement.step (model : TransferJubjubModel ctx G)
    {state next : LedgerState} {env outputs : EvalEnv} {owner spender : List Nat}
    {secret amount supply value : Nat}
    (prior : EscrowAgreement model.base state owner spender secret amount)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (bound : supply ≤ uint128Max)
    (fromId : env.lookup "fromAddress" = some (.bytes 32 owner))
    (caller : env.lookup "spenderId" = some (.bytes 32 spender))
    (cost : env.lookup "value" = some (.uint uint128Max value))
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    value ≤ amount ∧ value ≤ supply ∧
    env.lookup "$helper18" = some (.uint (2 ^ 248 - 1) amount) ∧
    next.cells.lookup "totalSupply" = some (.uint uint128Max (supply - value)) ∧
    EscrowAgreement model.base next owner spender secret (amount - value) := by
  obtain ⟨⟨entries, ownerPk, root, registered, ownerGen⟩, small, limit, table, spenderPk,
    a, b, c, d, keys, selected, oldOwner, oldSpender, opened, decrypts⟩ := prior
  cases Option.some.inj (root.symm.trans keys)
  obtain ⟨_, _, claimed, _, scalar, _, _, s1, s2, ownerAt, _, binding, request,
    claimedAt, enough, valid, available, derived, scalarBound, before, after, decoded,
    balance, reduced, _, owned⟩ :=
    burnFrom_escrow_debit_matches_supply model env outputs state next supply modulus supplyCell bound run
  obtain ⟨_, _, key, _, idAt, _, _, _, _, fetched, generated, found, readKey, _⟩ := binding
  cases Option.some.inj (fromId.symm.trans ownerAt)
  cases Option.some.inj (caller.symm.trans idAt)
  cases Option.some.inj (cost.symm.trans request)
  cases Except.ok.inj (derived.symm.trans fetched)
  cases Option.some.inj (root.symm.trans found)
  have same := key_unique (p := spenderPk) (q := key) selected readKey
  subst key
  obtain ⟨rfl, rfl⟩ := spender_unique oldSpender before
  have matchesKey := model.base.generatorMul scalarBound generated
  have actual := model.base.encode_injective
    (Nat.lt_of_le_of_lt valid uint128_below_jubjub_order)
    (Nat.lt_of_le_of_lt limit uint128_below_jubjub_order)
    (decoded.symm.trans (decrypts scalar scalarBound matchesKey))
  subst claimed
  obtain ⟨pk, _, _, o1, o2, _, _, ownerRoot, ownerKey, previous, stored, changeOwner⟩ := owned
  cases Option.some.inj (root.symm.trans ownerRoot)
  have sameOwner := key_unique (p := ownerPk) (q := pk) registered ownerKey
  subst pk
  obtain ⟨rfl, rfl⟩ := owner_unique oldOwner previous
  have current := (burnFrom_frame ctx env outputs state next run).1.trans root
  refine ⟨enough, available, claimedAt, reduced, ⟨_, ownerPk, current, registered, ownerGen⟩,
    small, Nat.le_trans (Nat.sub_le _ _) limit, _, spenderPk, o1, o2, s1, s2, current,
    selected, stored, after,
    (changeOwner secret (model.base.generatorMul small ownerGen)).2.mpr opened, ?_⟩
  intro k hk matchKey
  have eq := model.base.encode_injective hk scalarBound (matchKey.symm.trans matchesKey)
  subst k
  exact balance

theorem Burns.accounting (model : TransferJubjubModel ctx G)
    {owner spender : List Nat} {state final : LedgerState} {values : List Nat}
    {secret amount supply : Nat} (history : Burns ctx owner spender state values final)
    (modulus : ctx.modulus = Field.modulus)
    (prior : EscrowAgreement model.base state owner spender secret amount)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (bound : supply ≤ uint128Max) :
    values.sum ≤ amount ∧ values.sum ≤ supply ∧
    final.cells.lookup "totalSupply" = some (.uint uint128Max (supply - values.sum)) ∧
    EscrowAgreement model.base final owner spender secret (amount - values.sum) := by
  induction history generalizing amount supply with
  | nil => exact ⟨Nat.zero_le _, Nat.zero_le _, supplyCell, prior⟩
  | cons fromId caller cost run _ ih =>
    obtain ⟨enough, available, _, reduced, current⟩ :=
      EscrowAgreement.step model prior modulus supplyCell bound fromId caller cost run
    obtain ⟨limit, covered, remaining, agreement⟩ :=
      ih current reduced (Nat.le_trans (Nat.sub_le _ _) bound)
    rw [List.sum_cons, ← Nat.sub_sub, ← Nat.sub_sub]
    exact ⟨by omega, by omega, remaining, agreement⟩

/-- The approval supplies the initial pair of matching ciphertexts and the
owner key. No plaintext bound on the sum of later requests is assumed. -/
theorem approve_burn_history (model : TransferJubjubModel ctx G)
    {owner spender values : List Nat} {state approved final : LedgerState}
    {env out : EvalEnv} {amount supply : Nat}
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (bound : supply ≤ uint128Max)
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spender" = some (.bytes 32 spender))
    (request : env.lookup "value" = some (.uint uint128Max amount))
    (approval : approveEntry.run ctx env state = .ok (out, approved))
    (history : Burns ctx owner spender approved values final) :
    values.sum ≤ amount ∧ values.sum ≤ supply ∧
    final.cells.lookup "totalSupply" = some (.uint uint128Max (supply - values.sum)) ∧
    ∃ secret, EscrowAgreement model.base final owner spender secret (amount - values.sum) := by
  obtain ⟨_, _, _, ownerPk, spenderPk, secret, s1, s2, o1, o2, entries,
    a, b, v, limit, keys, registered, selected, small, generated, _, _, spent,
    owned, opened, _, decrypts⟩ :=
    approve_establishes_agreement model.base env out state approved approval
  cases Option.some.inj (ownerAt.symm.trans a)
  cases Option.some.inj (spenderAt.symm.trans b)
  cases Option.some.inj (request.symm.trans v)
  obtain ⟨same, cells⟩ := approve_frame ctx env out state approved approval
  have root := same.trans keys
  have initial : EscrowAgreement model.base approved owner spender secret amount :=
    ⟨⟨entries, ownerPk, root, registered, generated⟩, small, limit, entries, spenderPk,
      o1, o2, s1, s2, root, selected, owned, spent, opened, fun k _ => decrypts k⟩
  obtain ⟨enough, available, reduced, finalKeys⟩ :=
    Burns.accounting model history modulus initial (by rw [cells]; exact supplyCell) bound
  exact ⟨enough, available, reduced, secret, finalKeys⟩

/-- Even with ample supply, neither an excessive request nor a stale
plaintext witness admits a successor after the recorded calls. -/
theorem invalid_next_burn (model : TransferJubjubModel ctx G)
    {owner spender values : List Nat} {state approved final : LedgerState}
    {env out nextEnv : EvalEnv} {amount supply cost : Nat}
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (bound : supply ≤ uint128Max)
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spender" = some (.bytes 32 spender))
    (request : env.lookup "value" = some (.uint uint128Max amount))
    (approval : approveEntry.run ctx env state = .ok (out, approved))
    (history : Burns ctx owner spender approved values final)
    (fromId : nextEnv.lookup "fromAddress" = some (.bytes 32 owner))
    (caller : nextEnv.lookup "spenderId" = some (.bytes 32 spender))
    (costAt : nextEnv.lookup "value" = some (.uint uint128Max cost))
    (invalid : amount < values.sum + cost ∨
      nextEnv.lookup "$helper18" ≠ some (.uint (2 ^ 248 - 1) (amount - values.sum))) :
    ¬ ∃ outputs next, burnFromEntry.run ctx nextEnv final = .ok (outputs, next) := by
  rintro ⟨outputs, next, run⟩
  obtain ⟨limit, _, reduced, _, agreement⟩ :=
    approve_burn_history model modulus supplyCell bound ownerAt spenderAt request approval history
  obtain ⟨enough, _, current, _⟩ := EscrowAgreement.step model agreement modulus reduced
    (Nat.le_trans (Nat.sub_le _ _) bound) fromId caller costAt run
  rcases invalid with excessive | stale
  · omega
  · exact stale current

end OpenZeppelinPort.ConfidentialTokenApprove
