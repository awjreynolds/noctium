import proofs.ConfidentialTokenBurnPreflight

namespace OpenZeppelinPort.ConfidentialTokenBurn.RecoverCurve

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenBurnFrom.Relation (Step)
open ConfidentialTokenBurnFrom.NativeRecord (selected)

def curve (w : Witness) : CurveWitness.Curve :=
  ⟨w.point "%v140", w.point "%v205", w.point "%v206", w.point "%v207",
   w.point "%v208", w.point "%v209", w.point "%v210", w.point "%v211",
   w.point "%v228", w.point "%v229", w.point "%v230", w.point "%v232",
   w.point "%v212", w.point "%v213", w.point "%v214", w.point "%v216"⟩

variable {ctx : EvalContext} {hash : Hash} {w : Witness}
  {steps : List Step} {streams : InputStreams} {bytes : ArtifactBytes.Bytes}

/-- Replay the ciphertext debit and both openings from the actual point
wires of an arbitrary satisfying assignment. -/
theorem computed (checked : NativeProgram.check bytes = Bool.true)
    (decoded : Circuit.decodeBytes bytes = .ok steps)
    (sat : ConfidentialTokenBurnFrom.FullCircuit.Satisfies ctx hash steps w streams)
    (i : PrivateTape.Inputs)
    (amount : i.amount.val = (w.native "%input_value").val)
    (old : i.balance.val = (w.native "%input_$helper14").val)
    (remaining : (w.native "%v138").val = i.balance.val - i.amount.val)
    (key : w.point "%v136" = CurveWitness.key (ReadCircuit.supplied w.native))
    (first : w.point "%v0" = CurveWitness.firstInput (ReadCircuit.supplied w.native))
    (second : w.point "%v3" = CurveWitness.secondInput (ReadCircuit.supplied w.native)) :
    CurveWitness.compute ctx i (ReadCircuit.supplied w.native)
      (w.exponent "%v135") (w.exponent "%v204") = .ok (curve w) := by
  obtain ⟨_, _, _, _, _, _, opening, balance⟩ := NativeProgram.matched checked decoded
  have update := selected sat balance.2.2
  have entering := selected sat opening.2.1
  have leaving := selected sat opening.2.2
  simp only [Balance.update, NativeOpening.opening, List.forall_mem_cons,
    List.not_mem_nil, false_implies] at update entering leaving
  obtain ⟨cast, gen, mask, inverse, c1, shared, masked, negative, c2, _⟩ := update
  obtain ⟨_, oldShared, oldInverse, oldPlain, oldCast, oldGen, _⟩ := entering
  obtain ⟨_, newShared, newInverse, newPlain, newCast, newGen, _⟩ := leaving
  have amountEq : (CurveWitness.exponent i.amount.val).val = (w.exponent "%v139").val := by
    rw [amount]
    exact Eq.symm cast
  have oldEq : (CurveWitness.exponent i.balance.val).val = (w.exponent "%v231").val := by
    rw [old]
    exact Eq.symm oldCast
  have remainingEq : (CurveWitness.exponent (CurveWitness.remaining i)).val =
      (w.exponent "%v215").val := by
    rw [CurveWitness.remaining, ← remaining]
    exact Eq.symm newCast
  apply CurveWitness.Calls.computed
  refine ⟨?_, mask.1, inverse.2.1, ?_, ?_, masked.2.2.1, negative.2.1, ?_,
    ?_, oldInverse.2.1, ?_, ?_, newShared.2.1, newInverse.2.1, newPlain.2.2.1, ?_⟩
  · rw [amountEq]
    exact gen.1
  · rw [← first]
    exact c1.2.2.1
  · rw [← key]
    exact shared.2.1
  · rw [← second]
    exact c2.2.2.1
  · rw [← first]
    exact oldShared.2.1
  · rw [← second]
    exact oldPlain.2.2.1
  · rw [oldEq]
    exact oldGen.1
  · rw [remainingEq]
    exact newGen.1

end OpenZeppelinPort.ConfidentialTokenBurn.RecoverCurve
