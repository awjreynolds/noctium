import proofs.ConfidentialTokenClaimBinding

namespace OpenZeppelinPort.ConfidentialTokenClaimObservation

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintCaller (Claim Request Valid bindings claimEffect evaluateClaim mintSelector)
open ConfidentialTokenMintNativeMeaning (littleEndian)
open ConfidentialTokenMintProcessorScalar (ScalarState)
open ConfidentialTokenClaimBinding (requestOf)

/-- Decode the public route and selector only at the canonical Bytes32 widths.
The high byte precedes the little-endian low 31 bytes in the Impact group. -/
private def address (high low : Scalar) : Option (List Nat) := do
  guard (high.val < 256 ∧ low.val < 2 ^ 248)
  return littleEndian low.val 31 ++ [high.val]

/-- The pinned caller reads its route in group 2 and issues its claim in
group 7. Require the same two public wires in both places. -/
def observe (pub : List Scalar) (groups : List (List Scalar)) : Option Claim := do
  let [hi, lo] := pub | none
  guard (groups[2]? = some [scalar 12, one, scalar 32, hi, lo])
  let [tag, flag, arity, width, selectorWidth, fieldTag, h, l, sh, sl, d] ← groups[7]? | none
  guard ([tag, flag, arity, width, selectorWidth, fieldTag, h, l] =
    [scalar 16, one, scalar 3, scalar 32, scalar 32, scalar (Field.modulus - 2), hi, lo])
  return ⟨← address hi lo, ← address sh sl, d.val⟩

def matchesMint (pub : List Scalar) (groups : List (List Scalar))
    (target : List Nat) (commitment : Scalar) : _root_.Bool :=
  decide (observe pub groups = some ⟨target, mintSelector, commitment.val⟩)

variable {pub : List Scalar} {groups : List (List Scalar)}
  {target other : List Nat} {digest different : Scalar}

/-- Neither target nor commitment is inferred from the host's assertion
that two calls are linked. Both are determined by the caller fields. -/
theorem unique (a : matchesMint pub groups target digest = Bool.true)
    (b : matchesMint pub groups other different = Bool.true) :
    target = other ∧ digest = different := by
  simp only [matchesMint, decide_eq_true_eq] at a b
  have eq := Option.some.inj (a.symm.trans b)
  exact ⟨congrArg Claim.target eq, Fin.ext (congrArg Claim.commitment eq)⟩

theorem observed_source {ctx : EvalContext} {req : Request} {priv active : List Scalar}
    {caller : ArtifactBytes.Bytes} {out : ScalarState}
    (parsed : requestOf priv = some req)
    (ran : ConfidentialTokenClaimProcessor.replay caller pub priv active
      (req.preimage.map scalar) digest = some out)
    (valid : Valid ctx req target digest.val)
    (matched : matchesMint pub out.groups target digest = Bool.true) :
    ∃ c, observe pub out.groups = some c ∧
      evaluateClaim ctx (bindings req target) claimEffect = .ok c ∧
      c.selector = EntryPointHash.hash ConfidentialTokenMintSupply.mintEntry.name ∧
      out.memory "%v120" = some digest ∧ c.commitment = digest.val := by
  simp only [matchesMint, decide_eq_true_eq] at matched
  exact ⟨_, matched, ConfidentialTokenMintCaller.claim_prepared valid,
    ConfidentialTokenMintCaller.selector_exact,
    (ConfidentialTokenClaimBinding.operands_exact parsed ran).2, rfl⟩

end OpenZeppelinPort.ConfidentialTokenClaimObservation
