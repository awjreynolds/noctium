import proofs.ConfidentialTokenBurnPreflight

namespace OpenZeppelinPort.ConfidentialTokenBurn.RecoverGuards

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)
open ConfidentialTokenBurnFrom.NativeRecord (selected)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Step}
  {streams : InputStreams} {bytes : ArtifactBytes.Bytes}

/-- The decoded point rows bind the two ciphertext inputs and generated key
to the supplied record. The guard rows also identify the coordinate and
generator calls needed during preparation. -/
theorem ready (checked : NativeProgram.check bytes = Bool.true)
    (decoded : Circuit.decodeBytes bytes = .ok steps)
    (sat : ConfidentialTokenBurnFrom.FullCircuit.Satisfies ctx hash steps w streams) :
    let v := ReadCircuit.supplied w.native
    GuardWitness.Ready ctx (w.exponent "%v135") (w.exponent "%v204") (CurveWitness.key v) ∧
    w.point "%v136" = CurveWitness.key v ∧
    w.point "%v0" = CurveWitness.firstInput v ∧
    w.point "%v3" = CurveWitness.secondInput v ∧
    ctx.jubjub.fromCoordinates v.a.val v.b.val = .ok (CurveWitness.firstInput v) ∧
    ctx.jubjub.fromCoordinates v.c.val v.d.val = .ok (CurveWitness.secondInput v) := by
  obtain ⟨_, _, _, guards, _, _, _, balance⟩ := NativeProgram.matched checked decoded
  obtain ⟨identity, distinct, nonzero⟩ := Guards.key_nonidentity_randomizer_nonzero guards sat
  have checks := selected sat guards
  simp only [Guards.rows, List.forall_mem_cons, List.not_mem_nil, false_implies] at checks
  have inputs := selected sat balance.1
  simp only [Balance.inputs, Balance.point, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies] at inputs
  obtain ⟨first, _, _, _, second, _⟩ := inputs
  have outputs := selected sat balance.2.1
  simp only [Balance.coordinates, List.forall_mem_cons, List.not_mem_nil, false_implies] at outputs
  obtain ⟨generated, coords, _⟩ := outputs
  have key : w.point "%v136" = CurveWitness.key (ReadCircuit.supplied w.native) := coords.2.symm
  refine ⟨?_, key, first.1, second.1, ?_, ?_⟩
  · rw [← key]
    refine ⟨?_, ?_, generated.1, generated.2, distinct, nonzero⟩
    · rw [← identity]
      exact checks.1.2.1
    · rw [← identity]
      exact checks.1.2.2
  · rw [← show w.point "%v0" = CurveWitness.firstInput (ReadCircuit.supplied w.native) from first.1]
    exact first.2.1
  · rw [← show w.point "%v3" = CurveWitness.secondInput (ReadCircuit.supplied w.native) from second.1]
    exact second.2.1

end OpenZeppelinPort.ConfidentialTokenBurn.RecoverGuards
