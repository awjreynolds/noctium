import Noctium.Verification.NativeState
import proofs.EscrowVaultGroups

namespace Noctium.EscrowVaultPayout

open Verification NativeRelation NativeState

def amount (value : Scalar) : Cell := sized 8 value

/-- The payout suffix starts after the registry claim. Slot zero is an
abstract frame. The scalar machine neither interprets nor rewrites its contents. -/
def initial (frame : Slot) (locked credited payee : Scalar) : Machine :=
  ⟨[.vector [frame, .cell (amount locked), .cell (amount credited), .cell (field payee)]], []⟩

def successor (frame : Slot) (locked credited beneficiary : Scalar) : Machine :=
  {initial frame zero locked beneficiary with reads := [amount locked, amount credited]}

private theorem amount_inj (a b : Scalar) : amount a = amount b ↔ a = b := by
  simp [amount, sized, Cell.mk.injEq]

def operations (funded previous beneficiary : Scalar) : List Op :=
  [.dup, .index 1 Bool.false, .popeq (amount funded),
   .dup, .index 2 Bool.false, .popeq (amount previous),
   .push (slotKey 1) Bool.false, .push (amount zero) Bool.true, .insert 1,
   .push (slotKey 2) Bool.false, .push (amount funded) Bool.true, .insert 1,
   .push (slotKey 3) Bool.false, .push (field beneficiary) Bool.true, .insert 1]

theorem groups_eq (target0 target1 selector commitment funded previous beneficiary : Scalar) :
    NativeState.groups (operations funded previous beneficiary) =
      (EscrowVaultGroups.groups target0 target1 selector commitment funded previous beneficiary).drop 12 :=
  rfl

/-- The machine compares both reads to their original cells before writing.
The nonzero balance and zero prior credit checks belong to the circuit. -/
private theorem run_checked (frame : Slot)
    (locked credited payee funded previous beneficiary : Scalar) :
    run (operations funded previous beneficiary) (initial frame locked credited payee) =
      if funded = locked ∧ previous = credited then some (successor frame locked credited beneficiary)
      else none := by
  unfold operations initial
  rw [run_dup, run_index_vector _ _ _ (.cell (amount locked)) _ _ _ rfl]
  change run (.popeq (amount funded) :: _) ⟨.cell (amount locked) :: _, _⟩ = _
  rw [run_popeq]
  by_cases first : funded = locked
  · subst funded
    rw [ite_eq_left rfl, ite_eq_right (by decide : Bool.false ≠ Bool.true),
      run_dup, run_index_vector _ _ _ (.cell (amount credited)) _ _ _ rfl]
    change run (.popeq (amount previous) :: _) ⟨.cell (amount credited) :: _, _⟩ = _
    rw [run_popeq]
    by_cases second : previous = credited
    · subst previous
      rw [ite_eq_left rfl, ite_eq_right (by decide : Bool.false ≠ Bool.true),
        ite_eq_left ⟨rfl, rfl⟩]
      rfl
    · simp only [amount_inj, Ne.symm second, second, and_false, ite_false]
  · simp only [amount_inj, Ne.symm first, first, false_and, ite_false]

theorem execution (frame : Slot) (locked credited payee beneficiary : Scalar) :
    run (operations locked credited beneficiary) (initial frame locked credited payee) =
      some (successor frame locked credited beneficiary) := by
  rw [run_checked, ite_eq_left ⟨rfl, rfl⟩]

theorem reads_exact {frame : Slot} {funded previous beneficiary locked credited payee : Scalar}
    {after : Machine}
    (ran : run (operations funded previous beneficiary) (initial frame locked credited payee) =
      some after) :
    funded = locked ∧ previous = credited ∧ after = successor frame locked credited beneficiary := by
  rw [run_checked] at ran
  split at ran
  · next same => exact ⟨same.1, same.2, (Option.some.inj ran).symm⟩
  · contradiction

end Noctium.EscrowVaultPayout
