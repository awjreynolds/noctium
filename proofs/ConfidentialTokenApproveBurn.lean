import proofs.ConfidentialTokenApproveOperation
import proofs.ConfidentialTokenApproveFrame
import proofs.ConfidentialTokenBurnFromLedger

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenTransferConservation ConfidentialTokenBurnFrom

theorem key_unique {entries : List (Value × LedgerValue)} {id : List Nat}
    {p q : Nat × Nat}
    (first : entries.lookup (.bytes 32 id) = some (.composite
      (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey") [.native p.1, .native p.2]))
    (second : entries.lookup (.bytes 32 id) = some (.composite
      (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey") [.native q.1, .native q.2])) :
    p = q := by
  have same := first.symm.trans second
  simpa [Prod.ext_iff] using same

private theorem points_unique {p q r s : Nat × Nat} {left right : List Value}
    (same : Value.native p.1 :: .native p.2 :: .native q.1 :: .native q.2 :: left =
      .native r.1 :: .native r.2 :: .native s.1 :: .native s.2 :: right) :
    p = r ∧ q = s := by
  simp only [List.cons.injEq, Value.native.injEq] at same
  exact ⟨Prod.ext same.1 same.2.1, Prod.ext same.2.2.1 same.2.2.2.1⟩

private theorem spender_unique {state : LedgerState} {owner spender : List Nat}
    {p q r s : Nat × Nat} (first : SpenderEscrow state owner spender p q)
    (second : SpenderEscrow state owner spender r s) : p = r ∧ q = s := by
  obtain ⟨_, _, _, root, child, selected, _⟩ := first
  obtain ⟨_, _, _, root', child', selected', _⟩ := second
  cases Option.some.inj (root.symm.trans root')
  cases Option.some.inj (child.symm.trans child')
  exact points_unique (LedgerValue.composite.inj (Option.some.inj
    (selected.symm.trans selected'))).2

theorem owner_unique {state : LedgerState} {owner spender : List Nat}
    {p q r s : Nat × Nat} (first : OwnerEscrow state owner spender p q)
    (second : OwnerEscrow state owner spender r s) : p = r ∧ q = s := by
  obtain ⟨_, _, front, _, root, child, selected, len, _⟩ := first
  obtain ⟨_, _, front', _, root', child', selected', len', _⟩ := second
  cases Option.some.inj (root.symm.trans root')
  cases Option.some.inj (child.symm.trans child')
  have eq := (LedgerValue.composite.inj (Option.some.inj (selected.symm.trans selected'))).2
  have suffix := congrArg (List.drop 4) eq
  rw [List.drop_append_of_le_length (by omega : 4 ≤ front.length),
    List.drop_append_of_le_length (by omega : 4 ≤ front'.length)] at suffix
  simp only [← len, List.drop_length, List.nil_append] at suffix
  apply points_unique
  simpa only [len, ← len', List.drop_length, List.nil_append] using suffix

/-- A delegated burn immediately following approval on the same pair needs
no assumption about agreement, a matching spender secret, or the escrow
amount. The two calls supply those facts. Approval leaves supply unchanged. -/
theorem approve_then_burn {G : Type} {ctx : EvalContext} (model : TransferJubjubModel ctx G)
    (env approvedEnv burnEnv outputs : EvalEnv) (state approved next : LedgerState)
    (supply : Nat) (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (approval : approveEntry.run ctx env state = .ok (approvedEnv, approved))
    (sameOwner : env.lookup "accountId" = burnEnv.lookup "fromAddress")
    (sameSpender : env.lookup "spender" = burnEnv.lookup "spenderId")
    (burn : burnFromEntry.run ctx burnEnv approved = .ok (outputs, next)) :
    ∃ owner spender allowance value ownerSecret spenderSecret s1 s2 o1 o2,
      env.lookup "accountId" = some (.bytes 32 owner) ∧
      env.lookup "spender" = some (.bytes 32 spender) ∧
      env.lookup "value" = some (.uint uint128Max allowance) ∧
      burnEnv.lookup "value" = some (.uint uint128Max value) ∧
      burnEnv.lookup "$helper18" = some (.uint (2 ^ 248 - 1) allowance) ∧
      outputs.lookup "caller" = some (.bytes 32 spender) ∧
      value ≤ allowance ∧ value ≤ supply ∧
      ownerSecret < Jubjub.scalarOrder ∧ spenderSecret < Jubjub.scalarOrder ∧
      OwnerRegistration ctx state owner ownerSecret ∧
      (encryptionScalarExpr "$helper11").eval ctx burnEnv = .ok spenderSecret ∧
      SpenderEscrow next owner spender s1 s2 ∧ OwnerEscrow next owner spender o1 o2 ∧
      model.base.decrypt spenderSecret s1 s2 = model.base.encode (allowance - value) ∧
      model.base.decrypt ownerSecret o1 o2 = model.base.encode (allowance - value) ∧
      approved.cells.lookup "totalSupply" = some (.uint uint128Max supply) ∧
      next.cells.lookup "totalSupply" = some (.uint uint128Max (supply - value)) ∧
      allowance - (allowance - value) = supply - (supply - value) := by
  obtain ⟨keysSame, cells⟩ := approve_frame ctx env approvedEnv state approved approval
  have approvedSupply : approved.cells.lookup "totalSupply" = some (.uint uint128Max supply) :=
    by rw [cells]; exact supplyCell
  obtain ⟨owner, spender, allowance, ownerPk, spenderPk, ownerSecret, a, b, c, d, entries,
    ownerAt, spenderAt, approvedValue, limit, keys, registeredOwner, registeredSpender,
    ownerSmall, ownerGen, matching, _, spenderOld, ownerOld, ownerOpen, _, spenderOpens⟩ :=
    approve_establishes_agreement model.base env approvedEnv state approved approval
  obtain ⟨fromId, id, amount, value, scalar, old1, old2, s1, s2, fromAt, _, binding,
    requested, witnessAt, enough, bound, available, derived, small, spent, spentNext,
    decoded, balance, supplyNext, decrease, owned⟩ :=
    burnFrom_escrow_debit_matches_supply model burnEnv outputs approved next supply modulus
      approvedSupply supplyBound burn
  obtain ⟨_, actual, key, table, idAt, _, _, _, _, fetched, generated, root, selected, caller⟩ :=
    binding
  cases Option.some.inj (ownerAt.symm.trans (sameOwner.trans fromAt))
  cases Option.some.inj (spenderAt.symm.trans (sameSpender.trans idAt))
  cases Except.ok.inj (derived.symm.trans fetched)
  have current := keysSame.trans keys
  cases Option.some.inj (current.symm.trans root)
  have keyEq := key_unique (p := spenderPk) (q := key) registeredSpender selected
  subst key
  obtain ⟨rfl, rfl⟩ := spender_unique spenderOld spent
  have supplied := spenderOpens scalar (model.base.generatorMul small generated)
  have identified := model.base.encode_injective
    (Nat.lt_of_le_of_lt bound uint128_below_jubjub_order)
    (Nat.lt_of_le_of_lt limit uint128_below_jubjub_order) (decoded.symm.trans supplied)
  subst amount
  obtain ⟨pk, p, q, o1, o2, _, _, ownerRoot, ownerKey, before, after, changeOwner⟩ := owned
  cases Option.some.inj (current.symm.trans ownerRoot)
  have ownerEq := key_unique (p := ownerPk) (q := pk) registeredOwner ownerKey
  subst pk
  obtain ⟨rfl, rfl⟩ := owner_unique ownerOld before
  have remaining := (changeOwner ownerSecret matching).2.mpr ownerOpen
  exact ⟨owner, spender, allowance, value, ownerSecret, scalar, s1, s2, o1, o2,
    ownerAt, spenderAt, approvedValue, requested, witnessAt, caller, enough, available,
    ownerSmall, small, ⟨entries, ownerPk, keys, registeredOwner, ownerGen⟩,
    derived, spentNext, after, balance, remaining, approvedSupply,
    supplyNext, decrease⟩

end OpenZeppelinPort.ConfidentialTokenApprove
