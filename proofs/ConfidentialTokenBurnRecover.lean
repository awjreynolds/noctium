import proofs.ConfidentialTokenBurnPrivateTape

namespace OpenZeppelinPort.ConfidentialTokenBurn.Recover

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenBurnFrom.FullCircuit (Satisfies)
open ConfidentialTokenBurnFrom.NativeBytes (Block)
open ConfidentialTokenBurnFrom.NativeRecord (selected)
open ConfidentialTokenBurnFrom.PrivateInputs (Octets)
open ConfidentialTokenBurnFrom.PrivateTape (octets)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Step}
  {streams : InputStreams} {bytes : ArtifactBytes.Bytes}

private theorem recover_block {b : Block} (layout : b.Layout steps)
    (sat : Satisfies ctx hash steps w streams) :
    ∃ x : Octets, x.toList.map UInt8.toNat = b.bytes w := by
  have packing : b.Packing ctx hash w := ⟨selected sat layout.1, selected sat layout.2⟩
  refine ⟨⟨((b.bytes w).map UInt8.ofNat).toArray, by simp [Block.bytes]⟩, ?_⟩
  simp [Block.bytes, List.map_map, Function.comp_def]
  exact packing.byte_bound

/-- The checked widths recover all five typed inputs without truncation.
The same assignment fixes their order in the private transcript. -/
theorem private_inputs (checked : NativeProgram.check bytes = Bool.true)
    (decoded : Circuit.decodeBytes bytes = .ok steps)
    (sat : Satisfies ctx hash steps w streams) :
    ∃ i : PrivateTape.Inputs, i.amount.val = (w.native "%input_value").val ∧
      i.balance.val = (w.native "%input_$helper14").val ∧
      i.identity.toList.map UInt8.toNat = Circuit.identity.bytes w ∧
      i.opening.toList.map UInt8.toNat = Circuit.secret.bytes w ∧
      i.randomness.toList.map UInt8.toNat = Circuit.seed.bytes w ∧
      streams.privateValues = PrivateTape.tape i := by
  obtain ⟨_, _, caller, _, full, derivation, opening, _⟩ := NativeProgram.matched checked decoded
  have amount : (w.native "%input_value").val < 2 ^ 128 :=
    selected sat opening.1 _ (List.mem_cons_self ..)
  have balance : (w.native "%input_$helper14").val < 2 ^ 248 :=
    selected sat opening.2.1 _ (List.mem_cons_self ..)
  obtain ⟨owner, ho⟩ := recover_block caller.1 sat
  obtain ⟨secret, hs⟩ := recover_block derivation.1 sat
  obtain ⟨seed, hr⟩ := recover_block derivation.2.1 sat
  refine ⟨⟨⟨_, amount⟩, owner, secret, ⟨_, balance⟩, seed⟩, rfl, rfl, ho, hs, hr, ?_⟩
  have order := congrArg (List.map scalar) (Circuit.ordered full sat)
  have canon : (scalar ∘ (Fin.val : Scalar → Nat)) = id :=
    funext fun x => Fin.ext (Nat.mod_eq_of_lt x.isLt)
  rw [List.map_map, canon, List.map_id, ← ho, ← hs, ← hr] at order
  simpa only [Circuit.privateTape, PrivateTape.tape, octets, List.map_append,
    List.map_map, Function.comp_def, List.map_cons, List.map_nil] using order

end OpenZeppelinPort.ConfidentialTokenBurn.Recover
