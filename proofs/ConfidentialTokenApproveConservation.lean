import proofs.ConfidentialTokenApproveDecrypt
import proofs.ConfidentialTokenApproveBalance
import proofs.ConfidentialTokenApproveOperation
import proofs.ConfidentialTokenApproveFrame
import proofs.ConfidentialTokenApprovePrevious

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation

variable {G : Type} {ctx : EvalContext}

open ConfidentialTokenBurnFrom (OwnerEscrow)
open ConfidentialTokenTransferLedger (spendableAt spendableCiphertext)

/-- A missing nested record contributes zero. A present record contributes
the decryption of its owner copy, including after an earlier partial burn. -/
def PriorAllowance (m : MintJubjubModel ctx G) (state : LedgerState)
    (owner spender : List Nat) (secret : Nat) (refund : G) : Prop :=
  (NoAllowance state owner spender ∧ refund = m.group.zero) ∨
    ∃ c d, OwnerEscrow state owner spender c d ∧ refund = m.decrypt secret c d

private theorem pair_sum (m : MintJubjubModel ctx G) (secret : Nat)
    {a b c d x y : Nat × Nat} (first : ctx.jubjub.add a c = .ok x)
    (second : ctx.jubjub.add b d = .ok y) :
    m.decrypt secret x y = m.group.add (m.decrypt secret a b) (m.decrypt secret c d) := by
  have old : m.point b = m.group.add (m.decrypt secret a b)
      (m.group.scale secret (m.point a)) := (m.group.decrypt_eq _ _ _).mp rfl
  have prior : m.point d = m.group.add (m.decrypt secret c d)
      (m.group.scale secret (m.point c)) := (m.group.decrypt_eq _ _ _).mp rfl
  apply (m.group.decrypt_eq _ _ _).mpr
  rw [m.pointAdd first, m.pointAdd second, m.group.scale_add, old, prior,
    m.group.assoc, ← m.group.assoc (m.group.scale secret (m.point a)),
    m.group.comm (m.group.scale secret (m.point a)) (m.decrypt secret c d),
    m.group.assoc (m.decrypt secret c d), ← m.group.assoc]

private theorem absent_zero (m : MintJubjubModel ctx G) (secret : Nat)
    (identity : m.point (0, 1) = m.group.zero) :
    m.decrypt secret (0, 1) (0, 1) = m.group.zero := by
  have scale : m.group.scale secret m.group.zero = m.group.zero := by
    induction secret with
    | zero => rfl
    | succ n ih => rw [MintGroup.scale, ih, m.group.add_zero]
  unfold MintJubjubModel.decrypt
  rw [identity, scale, m.group.add_neg]

/-- Only the total needs a plaintext witness. Both sides of the stored
balance equation are determined even without separate discrete logs. -/
structure ApprovalAccounting (m : MintJubjubModel ctx G) (env : EvalEnv)
    (state next : LedgerState) (owner spender : List Nat) (secret value available : Nat)
    (liquid refund remaining reserved : G) : Prop where
  ownerId : env.lookup "accountId" = some (.bytes 32 owner)
  spenderId : env.lookup "spender" = some (.bytes 32 spender)
  request : env.lookup "value" = some (.uint uint128Max value)
  valueBound : value ≤ uint128Max
  amountInput : env.lookup "$helper20" = some (.uint (2 ^ 248 - 1) available)
  small : secret < Jubjub.scalarOrder
  registered : OwnerRegistration ctx state owner secret
  before : ∃ a b : Nat × Nat, spendableAt state owner =
    some (spendableCiphertext a.1 a.2 b.1 b.2) ∧ liquid = m.decrypt secret a b
  prior : PriorAllowance m state owner spender secret refund
  after : ∃ p q : Nat × Nat, spendableAt next owner =
    some (spendableCiphertext p.1 p.2 q.1 q.2) ∧ remaining = m.decrypt secret p q
  written : ∃ o1 o2, OwnerEscrow next owner spender o1 o2 ∧ reserved = m.decrypt secret o1 o2
  bound : available < 2 ^ 248
  enough : value ≤ available
  total : m.group.add liquid refund = m.encode available
  balance : remaining = m.encode (available - value)
  allowance : reserved = m.encode value
  conserved : m.group.add remaining reserved = m.group.add liquid refund
  supply : next.cells.lookup "totalSupply" = state.cells.lookup "totalSupply"

/-- When the two entering amounts are known, bounded encoding injectivity
identifies the exact natural-number refund. The sum cannot wrap the group. -/
theorem ApprovalAccounting.exact_amounts {m : MintJubjubModel ctx G} {env : EvalEnv}
    {state next : LedgerState} {owner spender : List Nat} {secret value available : Nat}
    {liquid refund remaining reserved : G}
    (book : ApprovalAccounting m env state next owner spender secret value available
      liquid refund remaining reserved)
    (spendable prior : Nat) (spendableBound : spendable < 2 ^ 248)
    (priorBound : prior ≤ uint128Max) (old : liquid = m.encode spendable)
    (previous : refund = m.encode prior) :
    available = spendable + prior ∧ value ≤ spendable + prior ∧
    remaining = m.encode (spendable + prior - value) ∧
    (spendable + prior - value) + value = spendable + prior := by
  have sum := book.total.symm
  rw [old, previous, MintJubjubModel.encode, MintJubjubModel.encode,
    MintJubjubModel.encode, ← m.group.add_scale] at sum
  have small : spendable + prior < Jubjub.scalarOrder := by
    have limit : 2 ^ 248 + uint128Max < Jubjub.scalarOrder := by decide
    omega
  have eq := m.encode_injective (Nat.lt_trans book.bound (by decide : 2 ^ 248 < Jubjub.scalarOrder))
    small sum
  rw [← eq]
  exact ⟨rfl, book.enough, book.balance, Nat.sub_add_cancel book.enough⟩

theorem approval_overspend_no_successor (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) (available value : Nat)
    (total : env.lookup "$helper20" = some (.uint (2 ^ 248 - 1) available))
    (request : env.lookup "value" = some (.uint uint128Max value))
    (excess : available < value) :
    ¬ ∃ outputs next, approveEntry.run ctx env state = .ok (outputs, next) := by
  rintro ⟨outputs, next, run⟩
  obtain ⟨_, _, _, circuit, _⟩ := approve_checks_from_run ctx env outputs state next run
  obtain ⟨finalEnv, trace⟩ := approval_trace circuit
  obtain ⟨v, n, _, _, _, _, _, _, facts⟩ := approval_refund_inputs env finalEnv trace
  have lhs := (Value.uint.inj (Option.some.inj (facts.amountInput.symm.trans total))).2
  have rhs := (Value.uint.inj (Option.some.inj (facts.request.symm.trans request))).2
  exact (Nat.not_le_of_lt excess) (by rw [← lhs, ← rhs]; exact facts.enough)

/-- A successful approval conserves the owner's spendable balance plus
the actual unspent allowance for this pair. It leaves supply unchanged.
For a missing record the source substitutes the Jubjub identity twice. -/
theorem approve_conserves (model : TransferJubjubModel ctx G)
    (identity : model.base.point (0, 1) = model.base.group.zero)
    (env outputs : EvalEnv) (state next : LedgerState)
    (run : approveEntry.run ctx env state = .ok (outputs, next)) :
    ∃ owner spender secret value available liquid refund remaining reserved,
      ApprovalAccounting model.base env state next owner spender secret value available
        liquid refund remaining reserved := by
  obtain ⟨owner, spender, value, ownerPk, _, secret, _, _, o1, o2, entries, ownerAt,
    spenderAt, request, limit, keys, registered, _, small, generated, _, ⟨finalEnv, trace, key⟩,
    _, written, reserved, _, _⟩ :=
    approve_establishes_agreement model.base env outputs state next run
  obtain ⟨values, _, _, circuit, _⟩ := approve_checks_from_run ctx env outputs state next run
  obtain ⟨requested, available, a, b, c, d, x, y, facts⟩ :=
    approval_refund_inputs env finalEnv trace
  have same := (Value.uint.inj (Option.some.inj (facts.request.symm.trans request))).2
  subst requested
  obtain ⟨total, p, q, pAt, qAt, remaining⟩ :=
    approval_liquid_decryptions model circuit trace facts key small
  have old := approve_spendable_before ctx env values outputs state next owner a b
    ownerAt facts.liquidFirst facts.liquidSecond circuit run
  have previous := approve_previous_owner ctx env outputs values state next owner spender c d
    ownerAt spenderAt facts.priorFirst facts.priorSecond circuit run
  have prior : PriorAllowance model.base state owner spender secret
      (model.base.decrypt secret c d) := by
    rcases previous with stored | ⟨missing, rfl, rfl⟩
    · exact .inr ⟨c, d, stored, rfl⟩
    · exact .inl ⟨missing, absent_zero model.base secret identity⟩
  obtain ⟨x1, y1, x2, y2⟩ := approval_balance_coordinates p q circuit trace pAt qAt
  have updated := approve_spendable_after ctx env values outputs state next owner p q
    ownerAt x1 y1 x2 y2 circuit run
  rw [pair_sum model.base secret facts.firstAdd facts.secondAdd] at total
  have frame := (approve_frame ctx env outputs state next run).2
  refine ⟨owner, spender, secret, value, available, model.base.decrypt secret a b,
    model.base.decrypt secret c d, model.base.decrypt secret p q, model.base.decrypt secret o1 o2,
    ownerAt, spenderAt, request, limit, facts.amountInput, small,
    ⟨entries, ownerPk, keys, registered, generated⟩, ⟨a, b, old, rfl⟩, prior, ⟨p, q, updated, rfl⟩,
    ⟨o1, o2, written, rfl⟩, facts.bound, facts.enough, total, remaining, reserved, ?_, ?_⟩
  · rw [remaining, reserved, total]
    unfold MintJubjubModel.encode
    rw [← model.base.group.add_scale, Nat.sub_add_cancel facts.enough]
  · rw [frame]

end OpenZeppelinPort.ConfidentialTokenApprove
