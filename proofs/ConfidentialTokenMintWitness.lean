import proofs.ConfidentialTokenMintOperation
import proofs.ConfidentialTokenMintRunExamples

namespace OpenZeppelinPort.ConfidentialTokenMintRunExamples

open Noctium
open OpenZeppelinPort.ConfidentialTokenMintSupply

private def intGroup : MintGroup Int where
  zero := 0
  add := Int.add
  neg := Int.neg
  assoc := Int.add_assoc
  comm := Int.add_comm
  add_zero := Int.add_zero
  add_neg := Int.add_right_neg

private theorem int_scale (n : Nat) (x : Int) : intGroup.scale n x = x * (n : Int) := by
  induction n with
  | zero => exact (Int.mul_zero x).symm
  | succ n ih =>
    rw [MintGroup.scale, ih, Int.natCast_succ, Int.mul_add, Int.mul_one]
    rfl

private def coordinate (p : Nat × Nat) : Int := 3 * (p.1 : Int) - (p.2 : Int)

/-- An integer interpretation of the example oracles. The generator (1, 2)
represents 1. This model witnesses the hypotheses of the source theorem
without making any claim about the native curve implementation. -/
def integerModel : MintJubjubModel testContext Int where
  group := intGroup
  generator := 1
  point := coordinate
  noShortPeriod := by
    intro n pos _
    rw [int_scale, Int.one_mul]
    exact Int.ofNat_ne_zero.mpr (Nat.ne_of_gt pos)
  coordinates := by
    intro x y p h
    cases h
    rfl
  generatorMul := by
    intro n p _ h
    cases h
    rw [int_scale, Int.one_mul]
    simp only [coordinate, Int.natCast_mul]
    omega
  pointMul := by
    intro p n q _ h
    cases h
    rw [int_scale]
    simp only [coordinate, Int.natCast_mul, Int.sub_mul, Int.mul_assoc]
  pointAdd := by
    intro p q r h
    cases h
    change coordinate (p.1 + q.1, p.2 + q.2) = coordinate p + coordinate q
    simp only [coordinate, Int.natCast_add]
    omega

def witnessRecipient : List Nat := 9 :: List.replicate 31 0

private theorem entering :
    MintEnteringRecords (initial (uint128Max - 1)) witnessRecipient 5 7 1 5 3 4 := by
  constructor
  · exact ⟨[(.bytes 32 witnessRecipient, .composite
      (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey") [.native 5, .native 7])],
      rfl, rfl⟩
  · exact ⟨[(.bytes 32 witnessRecipient, mintPendingCiphertext 1 5 3 4)], rfl, rfl⟩

/-- The complete mint run has a registered key representing 8 and an old
pending amount of 21. The theorem identifies the new stored ciphertext
and its unique UInt128 amount, 22, as the supply reaches its maximum. -/
theorem mint_recipient_credit_witness :
    mintEntry.run testContext (inputs 6 1) (initial (uint128Max - 1)) =
      .ok (expectedOutputs, expectedState) ∧
    integerModel.point (5, 7) = integerModel.encode 8 ∧
    integerModel.decrypt 8 (1, 5) (3, 4) = integerModel.encode 21 ∧
    expectedState.cells.lookup "totalSupply" = some (.uint uint128Max uint128Max) ∧
    mintPendingAt expectedState witnessRecipient = some (mintPendingCiphertext 3 9 14 20) ∧
    integerModel.decrypt 8 (3, 9) (14, 20) = 22 ∧
    ∀ candidate, candidate ≤ uint128Max →
      integerModel.decrypt 8 (3, 9) (14, 20) = integerModel.encode candidate → candidate = 22 := by
  have key : integerModel.point (5, 7) = integerModel.encode 8 := by rfl
  have previous : integerModel.decrypt 8 (1, 5) (3, 4) = integerModel.encode 21 := by rfl
  obtain ⟨written, _, _, a, b, stored, decrypted, _, unique⟩ :=
    mint_recipient_credit testContext integerModel (inputs 6 1) expectedOutputs
      (initial (uint128Max - 1)) expectedState witnessRecipient (uint128Max - 1) 1 21 8
      (5, 7) (1, 5) (3, 4) rfl rfl (by decide) rfl rfl entering key previous (by decide)
      mint_run_at_cap
  have observed : mintPendingAt expectedState witnessRecipient =
      some (mintPendingCiphertext 3 9 14 20) := by rfl
  rw [observed] at stored
  simp only [mintPendingCiphertext, Option.some.injEq, LedgerValue.composite.injEq,
    List.cons.injEq, Value.native.injEq] at stored
  have first : (3, 9) = a := Prod.ext stored.2.1 stored.2.2.1
  have second : (14, 20) = b := Prod.ext stored.2.2.2.1 stored.2.2.2.2.1
  subst a b
  exact ⟨mint_run_at_cap, key, previous, written, observed, decrypted, unique⟩

end OpenZeppelinPort.ConfidentialTokenMintRunExamples
