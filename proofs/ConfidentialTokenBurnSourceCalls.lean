import proofs.ConfidentialTokenBurnCurveWitness

namespace OpenZeppelinPort.ConfidentialTokenBurn.CurveWitness

open Noctium
open ConfidentialTokenMintNativeMeaning (ValidPoint)
open PrivateTape (Inputs)
open Reads (Values)

variable {ctx : EvalContext} {i : Inputs} {v : Values} {k r : Exponent} {c : Curve}

/-- Replay the exact curve responses obtained from source evaluation. -/
theorem Calls.computed (calls : Calls ctx i v k r c) : compute ctx i v k r = .ok c := by
  simp only [compute, bind, Except.bind, pure, Except.pure,
    calls.amount, calls.mask, calls.inverse, calls.first, calls.shared, calls.masked,
    calls.negative, calls.second, calls.oldShared, calls.oldInverse, calls.oldPlain,
    calls.oldAmount, calls.nextShared, calls.nextInverse, calls.nextPlain, calls.nextAmount]

/-- The two input checks and sixteen result checks follow the wire order in
`points`. The last two equalities bind the openings to their encoded amounts. -/
theorem validate_of_points
    (input1 : ValidPoint ctx (firstInput v)) (input2 : ValidPoint ctx (secondInput v))
    (amount : ValidPoint ctx c.amount) (mask : ValidPoint ctx c.mask)
    (inverse : ValidPoint ctx c.inverse) (first : ValidPoint ctx c.first)
    (shared : ValidPoint ctx c.shared) (masked : ValidPoint ctx c.masked)
    (negative : ValidPoint ctx c.negative) (second : ValidPoint ctx c.second)
    (oldShared : ValidPoint ctx c.oldShared) (oldInverse : ValidPoint ctx c.oldInverse)
    (oldPlain : ValidPoint ctx c.oldPlain) (oldAmount : ValidPoint ctx c.oldAmount)
    (nextShared : ValidPoint ctx c.nextShared) (nextInverse : ValidPoint ctx c.nextInverse)
    (nextPlain : ValidPoint ctx c.nextPlain) (nextAmount : ValidPoint ctx c.nextAmount)
    (old : c.oldPlain = c.oldAmount) (next : c.nextPlain = c.nextAmount) :
    validate ctx v c = Bool.true := by
  simp only [validate, Bool.and_eq_true, List.all_eq_true, valid_iff, decide_eq_true_eq,
    points, List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨⟨input1, input2, amount, mask, inverse, first, shared, masked, negative, second,
    oldShared, oldInverse, oldPlain, oldAmount, nextShared, nextInverse, nextPlain, nextAmount,
    fun _ => trivial⟩, old, next⟩

end OpenZeppelinPort.ConfidentialTokenBurn.CurveWitness
