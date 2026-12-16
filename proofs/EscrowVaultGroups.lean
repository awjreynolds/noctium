import Noctium.Verification.NativeRelation

namespace Noctium.EscrowVaultGroups

open Verification.NativeRelation

/-- Public Impact groups for EscrowVault.release. The claim repeats both
address limbs from the registry read, then supplies the selector and commitment.
The credited amount comes from the same field as the locked balance read. -/
def groups (target0 target1 selector commitment funded previous beneficiary : Scalar) :
    List (List Scalar) :=
  let field := scalar (Field.modulus - 2)
  [[scalar 48], [scalar 80, one, field, zero], [scalar 12, one, scalar 32, target0, target1],
   [scalar 64], [scalar 128, one, one, scalar 3], [scalar 48], [scalar 4],
   [scalar 16, one, scalar 3, scalar 32, scalar 32, field,
    target0, target1, scalar 45, selector, commitment],
   [scalar 23, scalar 160], [scalar 16, zero], [scalar 162], [scalar 64],
   [scalar 48], [scalar 80, one, field, one], [scalar 12, one, field, funded],
   [scalar 48], [scalar 80, one, field, scalar 2], [scalar 12, one, field, previous],
   [scalar 16, one, one, field, one], [scalar 17, one, one, field, zero], [scalar 145],
   [scalar 16, one, one, field, scalar 2], [scalar 17, one, one, field, funded], [scalar 145],
   [scalar 16, one, one, field, scalar 3], [scalar 17, one, one, field, beneficiary], [scalar 145]]

theorem dimensions (target0 target1 selector commitment funded previous beneficiary : Scalar) :
    (groups target0 target1 selector commitment funded previous beneficiary).length = 27 ∧
    (groups target0 target1 selector commitment funded previous beneficiary).flatten.length = 85 :=
  ⟨rfl, rfl⟩

variable {target0 target1 selector commitment funded previous beneficiary : Scalar}
  {target0' target1' selector' commitment' funded' previous' beneficiary' : Scalar}

/-- The seven values are recoverable even after flattening the groups.
Offsets count from the first Impact field, excluding both proof header fields. -/
theorem flatten_injective
    (same : (groups target0 target1 selector commitment funded previous beneficiary).flatten =
      (groups target0' target1' selector' commitment' funded' previous' beneficiary').flatten) :
    target0 = target0' ∧ target1 = target1' ∧ selector = selector' ∧ commitment = commitment' ∧
      funded = funded' ∧ previous = previous' ∧ beneficiary = beneficiary' := by
  have atIndex (i : Nat) := congrArg (fun fields : List Scalar => fields[i]?) same
  exact ⟨Option.some.inj (atIndex 8), Option.some.inj (atIndex 9),
    Option.some.inj (atIndex 26), Option.some.inj (atIndex 27),
    Option.some.inj (atIndex 42), Option.some.inj (atIndex 51), Option.some.inj (atIndex 83)⟩

theorem groups_injective
    (same : groups target0 target1 selector commitment funded previous beneficiary =
      groups target0' target1' selector' commitment' funded' previous' beneficiary') :
    target0 = target0' ∧ target1 = target1' ∧ selector = selector' ∧ commitment = commitment' ∧
      funded = funded' ∧ previous = previous' ∧ beneficiary = beneficiary' :=
  flatten_injective (congrArg List.flatten same)

end Noctium.EscrowVaultGroups
