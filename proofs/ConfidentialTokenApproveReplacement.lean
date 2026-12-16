import proofs.ConfidentialTokenApproveHistory
import proofs.ConfidentialTokenApproveConservation
import proofs.ConfidentialTokenBurnFromFrame

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply ConfidentialTokenTransferConservation
open ConfidentialTokenTransferLedger ConfidentialTokenBurnFrom

variable {G : Type} {ctx : EvalContext}

private theorem registered_unique (m : MintJubjubModel ctx G)
    {state later : LedgerState} {owner : List Nat} {n k : Nat}
    (keys : later.trees.lookup "encryptionKeys" = state.trees.lookup "encryptionKeys")
    (first : OwnerRegistration ctx state owner n) (second : OwnerRegistration ctx later owner k)
    (firstBound : n < Jubjub.scalarOrder) (secondBound : k < Jubjub.scalarOrder) : n = k := by
  obtain ⟨entries, p, root, pk, generated⟩ := first
  obtain ⟨_, q, next, qk, derived⟩ := second
  cases Option.some.inj ((keys.trans root).symm.trans next)
  have same := key_unique (p := p) (q := q) pk qk
  subst q
  exact m.encode_injective firstBound secondBound
    ((m.generatorMul firstBound generated).symm.trans (m.generatorMul secondBound derived))

private theorem liquid_unchanged (m : MintJubjubModel ctx G)
    {state later : LedgerState} {owner : List Nat} {n : Nat} {liquid current : G}
    (frame : later.trees.lookup "balances" = state.trees.lookup "balances")
    (first : ∃ a b : Nat × Nat, spendableAt state owner =
      some (spendableCiphertext a.1 a.2 b.1 b.2) ∧ liquid = m.decrypt n a b)
    (second : ∃ a b : Nat × Nat, spendableAt later owner =
      some (spendableCiphertext a.1 a.2 b.1 b.2) ∧ current = m.decrypt n a b) :
    current = liquid := by
  obtain ⟨⟨a,b⟩, ⟨c,d⟩, old, rfl⟩ := first
  obtain ⟨⟨p,q⟩, ⟨r,s⟩, new, rfl⟩ := second
  unfold spendableAt at old new
  rw [frame] at new
  have same := Option.some.inj (old.symm.trans new)
  simp only [spendableCiphertext, LedgerValue.composite.injEq, List.cons.injEq,
    Value.native.injEq, true_and, and_true] at same
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same
  rfl

private theorem unspent_refund (m : MintJubjubModel ctx G)
    {state : LedgerState} {owner spender : List Nat} {n : Nat} {refund : G} {p q : Nat × Nat}
    (stored : OwnerEscrow state owner spender p q)
    (prior : PriorAllowance m state owner spender n refund) :
    refund = m.decrypt n p q := by
  rcases prior with ⟨⟨_, root, missing⟩, _⟩ | ⟨a, b, found, rfl⟩
  · obtain ⟨_, _, _, _, original, account, record, _⟩ := stored
    cases Option.some.inj (root.symm.trans original)
    rcases missing with noOwner | ⟨_, present, noSpender⟩
    · rw [noOwner] at account
      contradiction
    · cases Option.some.inj (present.symm.trans account)
      rw [noSpender] at record
      contradiction
  · obtain ⟨rfl, rfl⟩ := owner_unique stored found
    rfl

private theorem burn_history_frame {owner spender values : List Nat}
    {start finish : LedgerState} (history : Burns ctx owner spender start values finish) :
    finish.trees.lookup "encryptionKeys" = start.trees.lookup "encryptionKeys" ∧
    finish.trees.lookup "balances" = start.trees.lookup "balances" := by
  induction history with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ run _ ih =>
    obtain ⟨keys, balances⟩ := burnFrom_frame ctx _ _ _ _ run
    exact ⟨ih.1.trans keys, ih.2.trans balances⟩

/-- A replacement refunds exactly the original allowance less the sum of
all intervening delegated burns for this pair, including an empty history. -/
theorem replace_after_burns (model : TransferJubjubModel ctx G)
    (identity : model.base.point (0, 1) = model.base.group.zero)
    {env out replacement result : EvalEnv} {state approved burned next : LedgerState}
    {owner spender values : List Nat} {supply allowance : Nat}
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spender" = some (.bytes 32 spender))
    (requested : env.lookup "value" = some (.uint uint128Max allowance))
    (approval : approveEntry.run ctx env state = .ok (out, approved))
    (history : Burns ctx owner spender approved values burned)
    (ownerAgain : env.lookup "accountId" = replacement.lookup "accountId")
    (spenderAgain : env.lookup "spender" = replacement.lookup "spender")
    (replace : approveEntry.run ctx replacement burned = .ok (result, next)) :
    ∃ secret original newAmount liquid refund remaining reserved,
      env.lookup "$helper20" = some (.uint (2 ^ 248 - 1) original) ∧
      values.sum ≤ allowance ∧ allowance ≤ original ∧ values.sum ≤ supply ∧
      ApprovalAccounting model.base replacement burned next owner spender secret newAmount
        (original - values.sum) liquid refund remaining reserved ∧
      liquid = model.base.encode (original - allowance) ∧
      refund = model.base.encode (allowance - values.sum) ∧
      newAmount ≤ original - values.sum ∧
      remaining = model.base.encode (original - values.sum - newAmount) ∧
      reserved = model.base.encode newAmount ∧
      next.cells.lookup "totalSupply" = some (.uint uint128Max (supply - values.sum)) := by
  obtain ⟨enough, covered, reduced, secret, registered, small, _, _, _, _, _, _, _,
    _, _, stored, _, opened, _⟩ :=
    approve_burn_history model modulus supplyCell supplyBound ownerAt spenderAt requested approval history
  obtain ⟨keys, balances⟩ := burn_history_frame history
  have kept := keys.trans (approve_frame ctx env out state approved approval).1
  obtain ⟨_, _, firstSecret, v, original, _, _, _, _, first⟩ :=
    approve_conserves model identity env out state approved approval
  cases Option.some.inj (ownerAt.symm.trans first.ownerId)
  cases Option.some.inj (spenderAt.symm.trans first.spenderId)
  cases Option.some.inj (requested.symm.trans first.request)
  have firstKey := registered_unique model.base kept.symm registered first.registered small first.small
  subst firstSecret
  obtain ⟨_, _, nextSecret, newAmount, total, liquid, refund, remaining, reserved, last⟩ :=
    approve_conserves model identity replacement result burned next replace
  cases Option.some.inj (ownerAt.symm.trans (ownerAgain.trans last.ownerId))
  cases Option.some.inj (spenderAt.symm.trans (spenderAgain.trans last.spenderId))
  have same := registered_unique model.base rfl registered last.registered small last.small
  subst nextSecret
  have old := (liquid_unchanged model.base (n := secret) balances first.after last.before).trans
    first.balance
  have unspent := (unspent_refund model.base stored last.prior).trans opened
  obtain ⟨totalEq, _, _, _⟩ := last.exact_amounts (original - allowance) (allowance - values.sum)
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) first.bound)
    (Nat.le_trans (Nat.sub_le _ _) first.valueBound) old unspent
  have paid := first.enough
  have current : total = original - values.sum := by omega
  rw [current] at last
  exact ⟨secret, original, newAmount, liquid, refund, remaining, reserved, first.amountInput,
    enough, paid, covered, last, old, unspent, last.enough, last.balance, last.allowance,
    last.supply.trans reduced⟩

/-- Even a smaller replacement needs the current refundable balance. -/
theorem incorrect_refund_rejected (model : TransferJubjubModel ctx G)
    (identity : model.base.point (0, 1) = model.base.group.zero)
    {env out replacement : EvalEnv} {state approved burned : LedgerState}
    {owner spender values : List Nat} {supply allowance original : Nat}
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spender" = some (.bytes 32 spender))
    (requested : env.lookup "value" = some (.uint uint128Max allowance))
    (approval : approveEntry.run ctx env state = .ok (out, approved))
    (history : Burns ctx owner spender approved values burned)
    (ownerAgain : env.lookup "accountId" = replacement.lookup "accountId")
    (spenderAgain : env.lookup "spender" = replacement.lookup "spender")
    (initialAmount : env.lookup "$helper20" = some (.uint (2 ^ 248 - 1) original))
    (wrong : replacement.lookup "$helper20" ≠
      some (.uint (2 ^ 248 - 1) (original - values.sum))) :
    ¬ ∃ result next, approveEntry.run ctx replacement burned = .ok (result, next) := by
  rintro ⟨result, next, run⟩
  obtain ⟨_, _, _, _, _, _, _, total, _, _, _, book, _⟩ :=
    replace_after_burns model identity modulus supplyCell supplyBound ownerAt spenderAt requested
      approval history ownerAgain spenderAgain run
  cases Option.some.inj (initialAmount.symm.trans total)
  exact wrong book.amountInput

/-- After any successful delegated burn, a replacement on the same pair
can reserve only the unspent total. No hypothesis supplies a plaintext
balance, refund, private key, or agreement between the two stored copies. -/
theorem approve_burn_replace (model : TransferJubjubModel ctx G)
    (identity : model.base.point (0, 1) = model.base.group.zero)
    (env out burnEnv burnOut replacement result : EvalEnv)
    (state approved burned next : LedgerState)
    (supply : Nat) (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (approval : approveEntry.run ctx env state = .ok (out, approved))
    (sameOwner : env.lookup "accountId" = burnEnv.lookup "fromAddress")
    (sameSpender : env.lookup "spender" = burnEnv.lookup "spenderId")
    (burn : burnFromEntry.run ctx burnEnv approved = .ok (burnOut, burned))
    (ownerAgain : env.lookup "accountId" = replacement.lookup "accountId")
    (spenderAgain : env.lookup "spender" = replacement.lookup "spender")
    (replace : approveEntry.run ctx replacement burned = .ok (result, next)) :
    ∃ owner spender secret original allowance spent newAmount liquid refund remaining reserved,
      env.lookup "accountId" = some (.bytes 32 owner) ∧
      env.lookup "spender" = some (.bytes 32 spender) ∧
      env.lookup "$helper20" = some (.uint (2 ^ 248 - 1) original) ∧
      env.lookup "value" = some (.uint uint128Max allowance) ∧
      burnEnv.lookup "value" = some (.uint uint128Max spent) ∧
      spent ≤ allowance ∧ allowance ≤ original ∧ spent ≤ supply ∧
      ApprovalAccounting model.base replacement burned next owner spender secret newAmount
        (original - spent) liquid refund remaining reserved ∧
      liquid = model.base.encode (original - allowance) ∧
      refund = model.base.encode (allowance - spent) ∧
      newAmount ≤ original - spent ∧
      remaining = model.base.encode (original - spent - newAmount) ∧
      reserved = model.base.encode newAmount ∧
      next.cells.lookup "totalSupply" = some (.uint uint128Max (supply - spent)) := by
  obtain ⟨owner, spender, allowance, spent, _, _, _, _, _, _, ownerAt, spenderAt,
    requested, cost, _⟩ := approve_then_burn model env out burnEnv burnOut state approved burned
      supply modulus supplyCell supplyBound approval sameOwner sameSpender burn
  have history : Burns ctx owner spender approved [spent] burned :=
    .cons (sameOwner.symm.trans ownerAt) (sameSpender.symm.trans spenderAt) cost burn (.nil _)
  obtain ⟨secret, original, newAmount, liquid, refund, remaining, reserved, total,
    enough, paid, covered, accounting⟩ :=
    replace_after_burns model identity modulus supplyCell supplyBound ownerAt spenderAt requested
      approval history ownerAgain spenderAgain replace
  exact ⟨owner, spender, secret, original, allowance, spent, newAmount, liquid, refund,
    remaining, reserved, ownerAt, spenderAt, total, requested, cost, enough, paid, covered,
    accounting⟩

/-- A positive burn makes the pre-burn total invalid, even when the
replacement allowance itself would still fit. -/
theorem stale_refund_no_successor (model : TransferJubjubModel ctx G)
    (identity : model.base.point (0, 1) = model.base.group.zero)
    (env out burnEnv burnOut replacement : EvalEnv) (state approved burned : LedgerState)
    (supply cost : Nat) (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (approval : approveEntry.run ctx env state = .ok (out, approved))
    (sameOwner : env.lookup "accountId" = burnEnv.lookup "fromAddress")
    (sameSpender : env.lookup "spender" = burnEnv.lookup "spenderId")
    (burn : burnFromEntry.run ctx burnEnv approved = .ok (burnOut, burned))
    (ownerAgain : env.lookup "accountId" = replacement.lookup "accountId")
    (spenderAgain : env.lookup "spender" = replacement.lookup "spender")
    (amount : burnEnv.lookup "value" = some (.uint uint128Max cost))
    (positive : 0 < cost)
    (stale : env.lookup "$helper20" = replacement.lookup "$helper20") :
    ¬ ∃ result next, approveEntry.run ctx replacement burned = .ok (result, next) := by
  rintro ⟨result, next, run⟩
  obtain ⟨_, _, _, original, allowance, spent, _, _, _, _, _, _, _, total, _, used,
    enough, covered, _, book, _⟩ :=
    approve_burn_replace model identity env out burnEnv burnOut replacement result
      state approved burned next supply modulus supplyCell supplyBound approval sameOwner
      sameSpender burn ownerAgain spenderAgain run
  have same := (Value.uint.inj (Option.some.inj
    (total.symm.trans (stale.trans book.amountInput)))).2
  have paid := (Value.uint.inj (Option.some.inj (used.symm.trans amount))).2
  omega

end OpenZeppelinPort.ConfidentialTokenApprove
