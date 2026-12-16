import proofs.ConfidentialTokenBurnCircuit

namespace OpenZeppelinPort.ConfidentialTokenBurn.NativeCaller

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidDigest)
open OpenZeppelinPort.ConfidentialTokenBurn.Circuit (identity)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.FullCircuit (pick)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeEscrow (KeyAgreement)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeBytes (Block)
open ConfidentialTokenBurnFrom.NativeRecord (selected)

def identityRows : List Step :=
  [.shared (.persistentHash [.bytes32]
      [.reference (identity.byteName 31), .reference "%v68"] "%v69"),
   .shared (.bytesIntoNatives "%v69" "%v70" "%v71")]

def limbRows : List Step :=
  [.shared (.scalar (.testEq (.reference "%input__noctium_bytes32_accountId_high") (.reference "%v71") "%v217")),
   .shared (.scalar (.testEq (.reference "%input__noctium_bytes32_accountId_low31") (.reference "%v70") "%v218")),
   .shared (.scalar (.select (.reference "%v217") (.reference "%v218")
     (.immediate zero) "%v219")),
   .shared (.scalar (.testEq (.reference "%v219") (.immediate one) "%v220")),
   .shared (.scalar (.assert (.reference "%v220")))]

/-- The direct burn reuses the canonical identity byte packing, then checks
the digest limbs against the public account identifier. -/
abbrev Layout (steps : List Step) : Prop :=
  identity.Layout steps ∧
  pick steps [276, 277] = identityRows ∧
  pick steps (List.range' 422 5) = limbRows

variable {ctx : EvalContext} {hash : Hash} {w : Witness}
  {steps : List Step} {streams : InputStreams}

/-- A satisfying native direct-burn assignment binds the accountId limbs to
the persistent hash of the private identity bytes. -/
theorem binds_identity (layout : Layout steps)
    (sat : ConfidentialTokenBurnFrom.FullCircuit.Satisfies ctx hash steps w streams) :
    ctx.persistentHash32 (identity.bytes w) = .ok (w.digest "%v69") ∧
      ValidDigest (w.digest "%v69") ∧
      KeyAgreement w.native "accountId" (w.digest "%v69") := by
  have hashes := selected sat layout.2.1
  have tests := selected sat layout.2.2
  simp only [identityRows, limbRows, List.forall_mem_cons, List.not_mem_nil, false_implies]
    at hashes tests
  obtain ⟨⟨bytes, pre, hashed, valid⟩, ⟨_, small, _, packed⟩, _⟩ := hashes
  obtain ⟨a, b, ⟨_, sel⟩, test, final, _⟩ := tests
  have eq := test_eq_assert_sound (w.native "%v219") one (w.native "%v220") test final
  simp only [ConfidentialTokenBurnFrom.Relation.Holds, ConfidentialTokenMintNativeMeaning.Holds,
    Instruction.Holds, Operand.read] at a b
  simp only [Operand.read, eq, a, b, bit] at sel
  have hi : w.native "%input__noctium_bytes32_accountId_high" = w.native "%v71" := by
    apply Classical.byContradiction
    intro bad
    simp [bad, zero_ne_one, Ne.symm zero_ne_one] at sel
  have lo : w.native "%input__noctium_bytes32_accountId_low31" = w.native "%v70" := by
    apply Classical.byContradiction
    intro bad
    simp [hi, bad, Ne.symm zero_ne_one] at sel
  have input := Option.some.inj (pre.symm.trans (Block.packed layout.1 sat))
  rw [input] at hashed
  obtain ⟨value, len⟩ := ConfidentialTokenMintNativeMemo.pack_le (w.native "%v70").val 31 small
  have canon (x : Scalar) : scalar x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  refine ⟨hashed, valid, ?_⟩
  unfold KeyAgreement
  rw [packed, List.drop_left' len, List.take_left' len, value, canon]
  exact ⟨hi.trans (by simp [NativeRelationJson.littleEndianValue, canon]), lo⟩

end OpenZeppelinPort.ConfidentialTokenBurn.NativeCaller
