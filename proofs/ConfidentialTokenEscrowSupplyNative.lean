import proofs.ConfidentialTokenEscrowHistory
import proofs.ConfidentialTokenTotalSupplyNative

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply ConfidentialTokenBurnFrom
open Verification.NativeRelation Verification.NativeState Verification.GenericStateVM
open ConfidentialTokenTotalSupplyNative

/-- Supply accounting uses the successful circuit's own amount bound.
It does not depend on decryption, curve or memo assumptions. -/
theorem EscrowHistory.supply_debit {ctx : EvalContext} {owner spender : List Nat}
    {start final : LedgerState} {initialAmount amount supply spent : Nat}
    (history : EscrowHistory ctx owner spender start initialAmount final amount spent)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : start.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (bound : supply ≤ uint128Max) :
    spent ≤ supply ∧
    final.cells.lookup "totalSupply" = some (.uint uint128Max (supply - spent)) := by
  induction history with
  | nil => exact ⟨Nat.zero_le _, supplyCell⟩
  | interleave op _ success ih =>
    have kept := congrArg Prod.fst (op.preserves success)
    exact ⟨ih.1, (congrArg (fun cells => List.lookup "totalSupply" cells) kept).trans ih.2⟩
  | replace _ _ _ _ success ih =>
    rw [(approve_frame ctx _ _ _ _ success).2]
    exact ih
  | burn _ _ _ costAt success ih =>
    obtain ⟨_, checked⟩ := circuit_success success
    obtain ⟨_, _, _, _, request, limit, fits, _⟩ := burnFrom_witness_limit ctx _ _ checked
    cases Option.some.inj (costAt.symm.trans request)
    obtain ⟨available, reduced, _⟩ :=
      burnFrom_decreases_supply ctx _ _ _ _ _ _ modulus ih.2 costAt
        (Nat.le_trans (Nat.sub_le _ _) bound) (Nat.le_trans fits limit) success
    rw [← Nat.sub_sub]
    exact ⟨by omega, reduced⟩

/-- An encoding links the slot to the actual final cell without fixing the
expected supply or choosing a getter witness. -/
def EncodesSupply (state : LedgerState) (items : List Slot) : Prop :=
  ∃ n, state.cells.lookup "totalSupply" = some (.uint uint128Max n) ∧
    items[6]? = some (.cell (sized 16 (scalar n)))

/-- Across any mixed history, the native getter accepts exactly the supply
left after all burns. The premise relates only the final slot and cell. -/
theorem EscrowHistory.native_getter_iff {ctx : EvalContext} {owner spender : List Nat}
    {start final : LedgerState} {initialAmount amount supply spent : Nat}
    (history : EscrowHistory ctx owner spender start initialAmount final amount spent)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : start.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (bound : supply ≤ uint128Max)
    {items : List Slot} (encoded : EncodesSupply final items)
    (streams : InputStreams) (groups : List (List Scalar)) (returns : List Scalar)
    (afterVm : Machine) :
    (∃ assignment, run (readCellOps 6 (sized 16 (assignment inputName)))
      ⟨[.vector items], []⟩ = some afterVm ∧
      Satisfies (fun _ => zero) supplyProgram streams assignment groups returns) ↔
    streams = ⟨[scalar (supply - spent)], []⟩ ∧
    groups = supplyImpactGroups (supply - spent) ∧ returns = [scalar (supply - spent)] ∧
    afterVm = ⟨[.vector items], [sized 16 (scalar (supply - spent))]⟩ := by
  obtain ⟨_, current⟩ := history.supply_debit modulus supplyCell bound
  obtain ⟨n, decoded, slot6⟩ := encoded
  cases Option.some.inj (current.symm.trans decoded)
  have width : supply - spent ≤ supplyMaximum := Nat.le_trans (Nat.sub_le _ _) bound
  have canonical := scalar_no_wrap _ (Nat.lt_of_le_of_lt width
    (by decide : supplyMaximum < Field.modulus))
  rw [native_read_iff items _ slot6, canonical, and_iff_right width]

/-- Once a positive debit has occurred, no witness can restore the
initial public supply stream, regardless of groups, returns or VM result. -/
theorem EscrowHistory.stale_getter_rejected {ctx : EvalContext} {owner spender : List Nat}
    {start final : LedgerState} {initialAmount amount supply spent : Nat}
    (history : EscrowHistory ctx owner spender start initialAmount final amount spent)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : start.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (bound : supply ≤ uint128Max) (positive : 0 < spent)
    {items : List Slot} (encoded : EncodesSupply final items)
    (groups : List (List Scalar)) (returns : List Scalar) (afterVm : Machine) :
    ¬ ∃ assignment, run (readCellOps 6 (sized 16 (assignment inputName)))
      ⟨[.vector items], []⟩ = some afterVm ∧
      Satisfies (fun _ => zero) supplyProgram ⟨[scalar supply], []⟩ assignment groups returns := by
  intro accepted
  have same := ((history.native_getter_iff modulus supplyCell bound encoded _ _ _ _).mp accepted).1
  have eq := congrArg Fin.val (List.cons.inj (congrArg InputStreams.publicValues same)).1
  have small := Nat.lt_of_le_of_lt bound (by decide : uint128Max < Field.modulus)
  rw [scalar_no_wrap _ small, scalar_no_wrap _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) small)] at eq
  have paid := (history.supply_debit modulus supplyCell bound).1
  omega

end OpenZeppelinPort.ConfidentialTokenApprove
