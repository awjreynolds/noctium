import Noctium.Verification.ScalarCache

namespace ScalarCacheTests

open Noctium Noctium.Backend Noctium.Verification NativeRelation ScalarLowering ScalarCache

/-- A cached hash key must point to the exact literal field domain. Operand
decoding alone does not permit substituting an arbitrary domain operand. -/
example (domain : Nat) (wrong : Scalar) (left right : Operand) (domainText a b output : String)
    (decoded : NativeRelationJson.decodeOperand (Lean.toJson domainText) = .ok (.immediate (scalar domain)))
    (different : wrong ≠ scalar domain) :
    ¬ CacheCorresponds ("transient_hash", [domainText, a, b], none) output
      (.hash [.immediate wrong, left, right] output) := by
  intro correspondence
  rcases correspondence with ⟨_, foundDomain, foundText, foundA, foundB, foundLeft, foundRight,
    keyEq, valuesEq, decodedFound, _, _, _⟩
  have textEq : domainText = foundText := by simpa using (List.cons.inj
    (congrArg (fun key : ExpressionKey => key.2.1) keyEq)).1
  subst foundText
  have equal := Operand.immediate.inj (Except.ok.inj (decodedFound.symm.trans decoded))
  simp only [List.cons.injEq, Operand.immediate.injEq] at valuesEq
  exact different (valuesEq.1.trans equal)

example (left right output : String) (a b : Operand) :
    ¬ CacheCorresponds ("test_eq", [left, right], none) output (.mul a b output) := by
  simp [CacheCorresponds]

#print axioms Noctium.Verification.ScalarCache.cached_testEq_meaning
#print axioms Noctium.Verification.ScalarCache.cached_neg_meaning
#print axioms Noctium.Verification.ScalarCache.cached_not_meaning
#print axioms Noctium.Verification.ScalarCache.cached_select_meaning
#print axioms Noctium.Verification.ScalarCache.cached_hash_meaning

end ScalarCacheTests
