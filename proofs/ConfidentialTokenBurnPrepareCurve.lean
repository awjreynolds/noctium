import proofs.ConfidentialTokenBurnCurveWitness
import proofs.ConfidentialTokenBurnGuardWitness

namespace OpenZeppelinPort.ConfidentialTokenBurn.PrepareCurve

open Noctium
open CurveWitness (Curve Exponent Point firstInput secondInput key validPoint)
open PrivateTape (Inputs)
open Reads (Values)

private def returns (result : Except String Point) (expected : Point) : _root_.Bool :=
  match result with
  | .ok p => p == expected
  | .error _ => Bool.false

private theorem returns_iff {result : Except String Point} {p : Point} :
    returns result p = Bool.true ↔ result = .ok p := by
  cases result <;> simp [returns]

/-- Reject a different registered key, the identity, a zero mask or an
    entering ciphertext whose decoded coordinates differ from storage. -/
def inputs (ctx : EvalContext) (v : Values) (k r : Exponent) : _root_.Bool :=
  returns (ctx.jubjub.fromCoordinates 0 1) (0,1) && validPoint ctx (0,1) &&
    returns (ctx.jubjub.mulGenerator k.val) (key v) && validPoint ctx (key v) &&
    decide (key v ≠ (0,1) ∧ r.val ≠ 0) &&
    returns (ctx.jubjub.fromCoordinates v.a.val v.b.val) (firstInput v) &&
    returns (ctx.jubjub.fromCoordinates v.c.val v.d.val) (secondInput v)

def prepare (ctx : EvalContext) (i : Inputs) (v : Values) (k r : Exponent) : Option Curve :=
  if inputs ctx v k r then
    match CurveWitness.compute ctx i v k r with
    | .error _ => none
    | .ok c => if CurveWitness.validate ctx v c then some c else none
  else none

variable {ctx : EvalContext} {i : Inputs} {v : Values} {k r : Exponent} {c : Curve}

theorem prepared (ok : prepare ctx i v k r = some c) :
    GuardWitness.Ready ctx k r (key v) ∧ CurveWitness.Ready ctx i v k r c := by
  unfold prepare at ok
  split at ok
  · rename_i checked
    simp only [inputs, Bool.and_eq_true, returns_iff, CurveWitness.valid_iff,
      decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨⟨identity, validIdentity⟩, generated⟩, validKey⟩,
      distinct, nonzero⟩, first⟩, second⟩ := checked
    split at ok
    · contradiction
    · rename_i result computed
      split at ok
      · rename_i valid
        cases Option.some.inj ok
        exact ⟨⟨identity, validIdentity, generated, validKey, distinct, nonzero⟩,
          ⟨first, second, validKey, computed, valid⟩⟩
      · contradiction
  · contradiction

theorem prepare_iff : prepare ctx i v k r = some c ↔
    GuardWitness.Ready ctx k r (key v) ∧ CurveWitness.Ready ctx i v k r c := by
  refine ⟨prepared, ?_⟩
  rintro ⟨guard, curve⟩
  have checked : inputs ctx v k r = Bool.true := by
    simp only [inputs, Bool.and_eq_true, returns_iff, CurveWitness.valid_iff,
      decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨guard.identity, guard.validIdentity⟩, guard.generated⟩, guard.validKey⟩,
      guard.distinct, guard.nonzero⟩, curve.first⟩, curve.second⟩
  simp [prepare, checked, curve.computed, curve.validated]

end OpenZeppelinPort.ConfidentialTokenBurn.PrepareCurve
