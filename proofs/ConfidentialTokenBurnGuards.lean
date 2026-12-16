import proofs.ConfidentialTokenBurnFromNativeRecord

namespace OpenZeppelinPort.ConfidentialTokenBurn.Guards

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeRecord (selected)

def rows : List Step :=
  [.shared (.fromCoordinates (.immediate zero) (.immediate one) "%v6"),
   .shared (.intoCoordinates "%v6" "%v7" "%v8"),
   .shared (.scalar (.equal (.immediate zero) (.reference "%v7"))),
   .shared (.scalar (.equal (.immediate one) (.reference "%v8"))),
   .pointTest "%v136" "%v6" "%v221",
   .shared (.scalar (.testEq (.reference "%v221") (.immediate zero) "%v222")),
   .shared (.scalar (.testEq (.reference "%v222") (.immediate one) "%v223")),
   .shared (.scalar (.assert (.reference "%v223"))),
   .shared (.encode "%v204" "%v224"),
   .shared (.scalar (.testEq (.reference "%v224") (.immediate zero) "%v225")),
   .shared (.scalar (.testEq (.reference "%v225") (.immediate zero) "%v226")),
   .shared (.scalar (.testEq (.reference "%v226") (.immediate one) "%v227")),
   .shared (.scalar (.assert (.reference "%v227")))]

abbrev Layout (steps : List Step) : Prop :=
  OpenZeppelinPort.ConfidentialTokenBurnFrom.FullCircuit.pick steps
    (List.range' 212 4 ++ List.range' 427 9) = rows

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Step}
  {streams : InputStreams}

/-- The selected circuit checks identify `%v6` as `(0, 1)`, reject that point
    as the derived key, and reject zero as the derived randomizer. -/
theorem key_nonidentity_randomizer_nonzero (layout : Layout steps)
    (sat : OpenZeppelinPort.ConfidentialTokenBurnFrom.FullCircuit.Satisfies
      ctx hash steps w streams) :
    w.point "%v6" = (0, 1) ∧
    w.point "%v136" ≠ (0, 1) ∧
    (w.exponent "%v204").val ≠ 0 := by
  have holds := selected sat layout
  simp only [rows, List.forall_mem_cons, List.not_mem_nil, false_implies] at holds
  obtain ⟨identityPoint, coordinates, xIsZero, yIsOne,
    keyTest, keyZero, keyOne, keyAssert,
    encoded, randomizerZero, randomizerZeroAgain, randomizerOne, randomizerAssert, _⟩ := holds
  have pointIdentity : w.point "%v6" = (0, 1) := by
    have xValue : (w.native "%v7").val = 0 := by
      change zero = w.native "%v7" at xIsZero
      simpa [zero] using (congrArg Fin.val xIsZero).symm
    have yValue : (w.native "%v8").val = 1 := by
      change one = w.native "%v8" at yIsOne
      simpa [one] using (congrArg Fin.val yIsOne).symm
    calc
      w.point "%v6" = ((w.native "%v7").val, (w.native "%v8").val) :=
        coordinates.2.symm
      _ = (0, 1) := by rw [xValue, yValue]
  have keyTestMeaning : w.native "%v221" =
      bit (decide (w.point "%v136" = w.point "%v6")) := keyTest.2.2
  have keyOneValue : w.native "%v222" = one := by
    change w.native "%v223" = bit (decide (w.native "%v222" = one)) at keyOne
    exact test_eq_assert_sound _ _ _ keyOne keyAssert
  have keyZeroValue : w.native "%v221" = zero := by
    change w.native "%v222" = bit (decide (w.native "%v221" = zero)) at keyZero
    have nonzero : w.native "%v222" ≠ zero := by
      rw [keyOneValue]
      exact Ne.symm zero_ne_one
    exact test_eq_assert_sound _ _ _ keyZero nonzero
  have keyDifferent : w.point "%v136" ≠ w.point "%v6" := by
    intro same
    rw [keyZeroValue] at keyTestMeaning
    simp [same, bit] at keyTestMeaning
    exact zero_ne_one keyTestMeaning
  have keyNonidentity : w.point "%v136" ≠ (0, 1) := by
    intro keyIsIdentity
    exact keyDifferent (keyIsIdentity.trans pointIdentity.symm)
  have randomizerOneValue : w.native "%v226" = one := by
    change w.native "%v227" = bit (decide (w.native "%v226" = one)) at randomizerOne
    exact test_eq_assert_sound _ _ _ randomizerOne randomizerAssert
  have randomizerZeroValue : w.native "%v225" = zero := by
    change w.native "%v226" = bit (decide (w.native "%v225" = zero)) at randomizerZeroAgain
    have nonzero : w.native "%v226" ≠ zero := by
      rw [randomizerOneValue]
      exact Ne.symm zero_ne_one
    exact test_eq_assert_sound _ _ _ randomizerZeroAgain nonzero
  have encodedNativeNonzero : w.native "%v224" ≠ zero := by
    intro isZero
    change w.native "%v225" = bit (decide (w.native "%v224" = zero)) at randomizerZero
    rw [isZero] at randomizerZero
    simp [bit] at randomizerZero
    rw [randomizerZeroValue] at randomizerZero
    exact zero_ne_one randomizerZero
  have exponentNonzero : (w.exponent "%v204").val ≠ 0 := by
    intro isZero
    apply encodedNativeNonzero
    apply Fin.ext
    rw [encoded, isZero]
    simp [zero]
  exact ⟨pointIdentity, keyNonidentity, exponentNonzero⟩

end OpenZeppelinPort.ConfidentialTokenBurn.Guards
