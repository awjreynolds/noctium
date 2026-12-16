import proofs.ConfidentialTokenBurnRecoverCurve

namespace OpenZeppelinPort.ConfidentialTokenBurn.RecoverValidation

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidPoint)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step Holds)
open ConfidentialTokenBurnFrom.NativeRecord (selected)

open RecoverCurve (curve)

variable {ctx : EvalContext} {hash : Hash} {w : Witness}
  {steps : List Step} {streams : InputStreams} {bytes : ArtifactBytes.Bytes}

private theorem opening {a b amount p neg summed exponent generated test asserted : String}
    (holds : ∀ row ∈ NativeOpening.opening a b amount p neg summed exponent generated test asserted,
      Holds ctx hash w row) :
    ValidPoint ctx (w.point a) ∧ ValidPoint ctx (w.point b) ∧
    ValidPoint ctx (w.point p) ∧ ValidPoint ctx (w.point neg) ∧
    ValidPoint ctx (w.point summed) ∧ ValidPoint ctx (w.point generated) ∧
    w.point summed = w.point generated := by
  simp only [NativeOpening.opening, List.forall_mem_cons, List.not_mem_nil, false_implies] at holds
  obtain ⟨_, mul, inv, add, _, gen, eq, testRun, final, _⟩ := holds
  refine ⟨mul.1, add.1, mul.2.2, inv.2.2, add.2.2.2, gen.2, ?_⟩
  have same := test_eq_assert_sound (w.native test) one (w.native asserted) testRun final
  apply Classical.byContradiction
  intro different
  have e := eq.2.2
  rw [same] at e
  simp [different, bit, Ne.symm zero_ne_one] at e

/-- Each recovered point passed its own validity check. The two opening
assertions equate the actual points, without a group model or injectivity. -/
theorem validated (checked : NativeProgram.check bytes = Bool.true)
    (decoded : Circuit.decodeBytes bytes = .ok steps)
    (sat : ConfidentialTokenBurnFrom.FullCircuit.Satisfies ctx hash steps w streams)
    (first : w.point "%v0" = CurveWitness.firstInput (ReadCircuit.supplied w.native))
    (second : w.point "%v3" = CurveWitness.secondInput (ReadCircuit.supplied w.native)) :
    CurveWitness.validate ctx (ReadCircuit.supplied w.native) (curve w) = Bool.true := by
  obtain ⟨_, _, _, _, _, _, openings, balance⟩ := NativeProgram.matched checked decoded
  obtain ⟨a,b,p,q,r,s,oldEq⟩ := opening (selected sat openings.2.1)
  obtain ⟨u,v,x,y,z,t,nextEq⟩ := opening (selected sat openings.2.2)
  have update := selected sat balance.2.2
  simp only [Balance.update, List.forall_mem_cons, List.not_mem_nil, false_implies] at update
  obtain ⟨_,amount,mask,inverse,_,shared,masked,negative,_,_⟩ := update
  simp only [CurveWitness.validate, Bool.and_eq_true, List.all_eq_true, CurveWitness.valid_iff,
    decide_eq_true_eq, CurveWitness.points, List.forall_mem_cons, List.not_mem_nil, false_implies,
    ← first, ← second]
  exact ⟨⟨a,b,amount.2,mask.2,inverse.2.2,u,shared.2.2,masked.2.2.2,negative.2.2,v,
    p,q,r,s,x,y,z,t,fun _ => trivial⟩,oldEq,nextEq⟩

end OpenZeppelinPort.ConfidentialTokenBurn.RecoverValidation
