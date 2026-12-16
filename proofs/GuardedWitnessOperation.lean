import proofs.GuardedWitnessSource
import proofs.GuardedWitnessImpact

namespace Noctium.GuardedWitnessOperation

open Lean Verification NativeRelation NativeState
open GuardedWitnessImpact (Accepted Matches successor)
open GuardedWitnessSource (claim inputs state)

/-- Decode the private vector to the actual source inputs. Reject a malformed
flag or arity rather than treating a nonzero field as a true flag. -/
def sourceInputs (x : Scalar) : List Scalar → Option EvalEnv
  | [flag, yes, yesTail, no, noTail] =>
    if flag = zero ∨ flag = one then
      some [("expected", .native x.val), ("$helper1", .bool (decide (flag = one))),
        ("$helper4", .native yes.val), ("$helper9", .native yesTail.val),
        ("$helper12", .native no.val), ("$helper16", .native noTail.val)]
    else none
  | _ => none

theorem slot_inputs (x : Scalar) (choice : _root_.Bool) :
    sourceInputs x (GuardedWitnessRelation.slots x choice) = some (inputs x.val choice) := by
  cases choice <;> rfl

/-- Every admitted native assignment and VM run yields the same observed
value and total as the elaborated source call on those exact private fields. -/
theorem preservation (raw call : Json) (matched : Matches raw)
    (checked : GuardedWitnessRelation.checked call = Bool.true)
    (hash : Hash) (x old supplied proposed : Scalar) (slots : List Scalar) (after : Machine)
    (accepted : Accepted raw call hash x old supplied proposed slots after)
    (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus) :
    supplied = x ∧ proposed = x ∧ after = successor x ∧
    ∃ env, sourceInputs x slots = some env ∧
      claim.run ctx env (state old.val) =
        .ok ([("result", .native x.val), ("observed", .native x.val)], state x.val) := by
  obtain ⟨⟨choice, rfl⟩, given, written, final⟩ :=
    (GuardedWitnessImpact.accepted_iff raw call matched checked hash x old supplied proposed
      slots after).mp accepted
  exact ⟨given, written, final, _, slot_inputs x choice,
    GuardedWitnessSource.claim_run ctx modulus x.val old.val choice x.isLt⟩

/-- Neither choice needs an assumed witness or an assumed successful VM run. -/
theorem both_branches (raw call : Json) (matched : Matches raw)
    (checked : GuardedWitnessRelation.checked call = Bool.true)
    (hash : Hash) (x old : Scalar) (choice : _root_.Bool) :
    Accepted raw call hash x old x x (GuardedWitnessRelation.slots x choice) (successor x) :=
  (GuardedWitnessImpact.accepted_iff raw call matched checked hash x old x x _ _).mpr
    ⟨⟨choice, rfl⟩, rfl, rfl, rfl⟩

private theorem required_fields (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (x old y yt n nt : Scalar) (choice : _root_.Bool) (result : EvalEnv × LedgerState)
    (ok : claim.run ctx [("expected", .native x.val), ("$helper1", .bool choice),
        ("$helper4", .native y.val), ("$helper9", .native yt.val),
        ("$helper12", .native n.val), ("$helper16", .native nt.val)] (state old.val) = .ok result) :
    [bit choice, y, yt, n, nt] = GuardedWitnessRelation.slots x choice := by
  have valid : guardedWitnessValues.validate (evaluationCapabilities ctx) = .ok () := by
    unfold evaluationCapabilities
    rw [modulus]
    with_unfolding_all rfl
  have disclosed : Disclosure.entrypoint claim = .ok () := by with_unfolding_all rfl
  have exactCircuit : claim.circuit = guardedWitnessValues := rfl
  unfold Entrypoint.run at ok
  rw [disclosed, exactCircuit, Circuit.run, valid] at ok
  have zeroLt : 0 < Field.modulus := by decide
  cases choice <;>
    simp! [guardedWitnessValues, uniqueNames, Value.as, Value.pack, Expr.eval, canonical_eq,
      modulus, zeroLt, x.isLt, y.isLt, yt.isLt, n.isLt, nt.isLt, sameValue_native_eq,
      Nat.not_le.mpr x.isLt, Nat.not_le.mpr y.isLt, Nat.not_le.mpr yt.isLt,
      Nat.not_le.mpr n.isLt, Nat.not_le.mpr nt.isLt, runConstraints, Except.pure, Except.bind, Bind.bind, Pure.pure,
      show ["expected", "$helper1", "$helper4", "$helper9", "$helper12", "$helper16"].eraseDups.length
        = 6 by decide] at ok
  · by_cases a : y.val = 0
    · by_cases b : yt.val = 0
      · by_cases c : n.val = x.val
        · by_cases d : nt.val = x.val
          · simp [GuardedWitnessRelation.slots, bit, zero, Fin.ext_iff, a, b, c, d]
          · simp [a, b, c, d, Except.bind, throw] at ok
        · simp [a, b, c, Except.bind, throw] at ok
      · simp [a, beq_eq_false_iff_ne.mpr b, Except.bind] at ok
    · simp [beq_eq_false_iff_ne.mpr a, Except.bind] at ok
  · by_cases a : n.val = 0
    · by_cases b : nt.val = 0
      · by_cases c : y.val = x.val
        · by_cases d : yt.val = x.val
          · simp [GuardedWitnessRelation.slots, bit, zero, Fin.ext_iff, a, b, c, d]
          · simp [a, b, c, d, Except.bind, throw] at ok
        · simp [a, b, c, Except.bind, throw] at ok
      · simp [a, beq_eq_false_iff_ne.mpr b, Except.bind] at ok
    · simp [beq_eq_false_iff_ne.mpr a, Except.bind] at ok

/-- Source success is defined before requiring the active slots to match.
The source evaluator checks the actual constraints and assertions. -/
def SourceSuccess (ctx : EvalContext) (x old : Scalar) (fields : List Scalar) : Prop :=
  ∃ env result, sourceInputs x fields = some env ∧
    claim.run ctx env (state old.val) = .ok result

theorem source_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (x old : Scalar) (fields : List Scalar) :
    SourceSuccess ctx x old fields ↔ ∃ choice, fields = GuardedWitnessRelation.slots x choice := by
  constructor
  · rintro ⟨env, result, decoded, ok⟩
    unfold sourceInputs at decoded
    split at decoded
    · rename_i flag y yt n nt
      split at decoded
      · rename_i valid
        cases decoded
        refine ⟨decide (flag = one), ?_⟩
        have bitEq : bit (decide (flag = one)) = flag := by
          rcases valid with rfl | rfl <;> rfl
        have required := required_fields ctx modulus x old y yt n nt _ result ok
        rw [bitEq] at required
        exact required
      · contradiction
    · contradiction
  · rintro ⟨choice, rfl⟩
    exact ⟨_, _, slot_inputs x choice, GuardedWitnessSource.claim_run ctx modulus
      x.val old.val choice x.isLt⟩

theorem source_native_iff (raw call : Json) (matched : Matches raw)
    (checked : GuardedWitnessRelation.checked call = Bool.true)
    (hash : Hash) (x old : Scalar) (fields : List Scalar)
    (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus) :
    SourceSuccess ctx x old fields ↔ Accepted raw call hash x old x x fields (successor x) := by
  rw [source_iff ctx modulus, GuardedWitnessImpact.accepted_iff raw call matched checked]
  simp

end Noctium.GuardedWitnessOperation
