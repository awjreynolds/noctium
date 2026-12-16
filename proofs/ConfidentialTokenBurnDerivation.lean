import proofs.ConfidentialTokenBurnCircuit

namespace OpenZeppelinPort.ConfidentialTokenBurn.Derivation

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness preimage)
open ConfidentialTokenMintNativeMemo (low31)
open ConfidentialTokenMintNativeSeed (prepend_atom)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)
open ConfidentialTokenBurnFrom.FullCircuit (pick)
open ConfidentialTokenBurnFrom.NativeRecord (selected)
open ConfidentialTokenBurnFrom.NativeDerivation (Derived domain skTag low_limb)
open Circuit (secret seed)

def secretRows : List Step :=
  [.shared (.persistentHash [.bytes32, .bytes32] [.immediate zero, .immediate skTag,
    .reference (secret.byteName 31), .reference "%v131"] "%v132"),
   .shared (.bytesIntoNatives "%v132" "%v133" "%v134"),
   .shared (.scalarFromNative (.reference "%v133") "%v135")]

def debitTag := scalar 8032816871821983342400112846180

def seedRows : List Step :=
  [.shared (.persistentHash [.bytes32, .bytes32] [.reference (seed.byteName 31),
    .reference "%v200", .immediate zero, .immediate debitTag] "%v201"),
   .shared (.bytesIntoNatives "%v201" "%v202" "%v203"),
   .shared (.scalarFromNative (.reference "%v202") "%v204")]

abbrev Layout (steps : List Step) : Prop :=
  secret.Layout steps ∧ seed.Layout steps ∧
  pick steps (List.range' 338 3) = secretRows ∧ pick steps (List.range' 407 3) = seedRows

variable {ctx : EvalContext} {hash : Hash} {w : Witness}
  {steps : List Step} {streams : InputStreams}

/-- The two hashes use opposite orders for the domain and private bytes. -/
theorem scalars (layout : Layout steps)
    (sat : ConfidentialTokenBurnFrom.FullCircuit.Satisfies ctx hash steps w streams) :
    Derived ctx w (domain "ElGamal:secretToScalar" ++ secret.bytes w) 132 ∧
    Derived ctx w (seed.bytes w ++ domain "debit_balance") 201 := by
  obtain ⟨s, r, hs, hr⟩ := layout
  constructor
  · have h := selected sat hs
    simp only [secretRows, List.forall_mem_cons, List.not_mem_nil, false_implies] at h
    obtain ⟨⟨bs, pre, hashed, valid⟩, packed, cast, _⟩ := h
    have tag : preimage [.bytes32] [zero, skTag] = some (domain "ElGamal:secretToScalar") := by rfl
    have eq := Option.some.inj (pre.symm.trans
      (prepend_atom tag (ConfidentialTokenBurnFrom.NativeBytes.Block.packed s sat)))
    rw [eq] at hashed
    refine ⟨hashed, valid, ?_⟩
    change (w.exponent "%v135").val = low31 (w.digest "%v132") % Jubjub.scalarOrder
    rw [← low_limb (ctx := ctx) (hash := hash) packed]
    exact cast
  · have h := selected sat hr
    simp only [seedRows, List.forall_mem_cons, List.not_mem_nil, false_implies] at h
    obtain ⟨⟨bs, pre, hashed, valid⟩, packed, cast, _⟩ := h
    have tag : preimage [.bytes32] [zero, debitTag] = some (domain "debit_balance") := by rfl
    have eq := Option.some.inj (pre.symm.trans
      (prepend_atom (ConfidentialTokenBurnFrom.NativeBytes.Block.packed r sat) tag))
    rw [eq] at hashed
    refine ⟨hashed, valid, ?_⟩
    change (w.exponent "%v204").val = low31 (w.digest "%v201") % Jubjub.scalarOrder
    rw [← low_limb (ctx := ctx) (hash := hash) packed]
    exact cast

end OpenZeppelinPort.ConfidentialTokenBurn.Derivation
