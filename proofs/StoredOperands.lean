import Noctium.Verification.ImpactOperationAgreement

namespace Noctium.StoredOperands

open Lean Verification Verification.NativeRelation Verification.NativeState
open ImpactOperationAgreement ImpactExpressionEvaluation

variable {fuel : Nat} {ctx : EvalContext} {env : EvalEnv}

private theorem native_sized {raw : Json} {value : Nat}
    (found : evaluate fuel ctx env raw = some (.native value)) :
    ∀ width, 0 < width → width ≤ 32 → evaluateAligned fuel ctx env s!"bytes:{width}" raw =
      if (sized width (scalar value)).Fits then some (sized width (scalar value)) else none := by
  intro width positive bound
  unfold evaluateAligned
  rw [found]
  iterate 33
    rcases width with _ | width
    · first | exact absurd positive (Nat.lt_irrefl 0) | rfl
  omega

theorem sized_operand (width : Nat) {raw : Json} {value : Scalar}
    (found : evaluate fuel ctx env raw = some (.native value.val))
    (fits : (sized width value).Fits) :
    evaluateAligned fuel ctx env s!"bytes:{width}" raw = some (sized width value) := by
  rw [native_sized found width fits.1 fits.2.1,
    show scalar value.val = value from Fin.ext (scalar_no_wrap _ value.isLt), ite_eq_left fits]

theorem slot_operand (slot : Nat) (bound : slot < 256) (modulus : ctx.modulus = Field.modulus)
    {raw : Json} (decoded : ImpactExpressionNode.decode raw = .ok (.native (toString slot))) :
    evaluateAligned (fuel + 1) ctx env "bytes:1" raw = some (slotKey slot) := by
  have native : slot < Field.modulus := Nat.lt_trans bound (by decide)
  refine sized_operand (raw := raw) (value := scalar slot) 1 ?_
    ⟨by decide, by decide, by simpa [sized, scalar_no_wrap _ native] using bound⟩
  rw [evaluate_decoded fuel ctx env decoded, scalar_no_wrap _ native]
  simp only [evaluateNode, ImpactDecimal.parseCanonical_toString, Bind.bind, Option.bind_some,
    ImpactScalarPrimitives.nativeLiteral, modulus, ite_eq_left native]

theorem uint_cast {maximum : Nat} {name : String} {raw child : Json} {value : Scalar}
    (modulus : ctx.modulus = Field.modulus)
    (cast : ImpactExpressionNode.decode raw = .ok (.cast "Native" child))
    (named : ImpactExpressionNode.decode child = .ok (.reference name))
    (lookup : env.lookup name = some (.uint maximum value.val))
    (limit : maximum ≤ ScalarPolicy.maxUint) (bound : value.val ≤ maximum) :
    evaluate (fuel + 2) ctx env raw = some (.native value.val) := by
  have inside : value.val < ctx.modulus := by rw [modulus]; exact value.isLt
  have canonical : ImpactScalarPrimitives.canonical ctx.modulus (.uint maximum value.val) =
      Bool.true := by
    simp only [ImpactScalarPrimitives.canonical, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨limit, bound⟩, inside⟩
  have found : evaluate (fuel + 1) ctx env child = some (.uint maximum value.val) := by
    rw [evaluate_decoded fuel ctx env named]
    simp [evaluateNode, evaluateReference, lookup, canonical]
  rw [evaluate_decoded (fuel + 1) ctx env cast]
  simp only [evaluateNode, found]
  change ImpactScalarPrimitives.cast ctx.modulus .native (.uint maximum value.val) = _
  simp [ImpactScalarPrimitives.cast, canonical, ImpactScalarPrimitives.scalarNumber?,
    ImpactScalarPrimitives.nativeLiteral, inside]
  rfl

end Noctium.StoredOperands
