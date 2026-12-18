import proofs.SDKPairWitnessRelation

namespace Noctium.SDKPairArgumentsRelation

open Lean Verification NativeRelation NativeRelationJson

/-- The request moves from two private input instructions to the ordered CALL
header. The two reply leaves stay private. The last instruction returns the
amount. Reuse the intervening constraints and Impact rows verbatim. -/
def call : ScalarCall := {
  arguments := ["%input_request.amount", "%input_request.okay"]
  body := {
    instructions := SDKPairWitnessRelation.program.instructions.take 2 ++
      (SDKPairWitnessRelation.program.instructions.drop 4).dropLast ++
      [.output [.reference "%input_$helper7"]]
    outputArity := 1
    communicationsCommitment := true
  }
}

/-- Bind the ordered values passed to the communications commitment. No
assumption of hash injectivity or authenticated caller linkage enters here. -/
structure Header (p : ScalarCall) (w : Assignment) (arguments returns : List Scalar) : Prop where
  enabled : p.body.communicationsCommitment = Bool.true
  argumentsMatch : p.arguments.map w = arguments
  returnsMatch : p.body.returns w = returns

def checked (raw : Json) : Bool :=
  match decodeScalarCall raw with
  | .ok decoded => decide (decoded = call)
  | .error _ => false

theorem decode_checked {raw : Json} (ok : checked raw = true) :
    decodeScalarCall raw = .ok call := by
  cases decoded : decodeScalarCall raw with
  | error reason => simp [checked, decoded] at ok
  | ok p =>
    have eq : p = call := by simpa [checked, decoded] using ok
    rw [eq]

private theorem constraints (hash : Hash) (w : Assignment) :
    (∀ i ∈ call.body.instructions, i.Holds hash w) ↔
    (∀ i ∈ SDKPairWitnessRelation.program.instructions, i.Holds hash w) := by
  simp [call, SDKPairWitnessRelation.program, Instruction.Holds]

/-- Infer the two argument ranges, the exact private reply, the committed
return and the complete ordered public transcript from arbitrary satisfaction. -/
theorem sound {hash : Hash} {x : Scalar} {arguments inputs returns : List Scalar}
    {w : Assignment} {view : List (List Scalar)}
    (sat : CircuitSatisfies hash call.body ⟨[x], inputs⟩ w view)
    (header : Header call w arguments returns) :
    x.val < 256 ∧ (∃ a b : Scalar, a.val < 256 ∧ b.val < 2 ∧ arguments = [a, b]) ∧
    inputs = [x, one] ∧ returns = [x] ∧ view = SDKPairWitnessRelation.groups x ∧
    call.body.skips w = List.replicate 5 none := by
  have shared : CircuitSatisfies hash SDKPairWitnessRelation.program
      ⟨[x], [w "%input_request.amount", w "%input_request.okay",
        w "%input_$helper7", w "%input_$helper8"]⟩ w view :=
    ⟨(constraints hash w).mp sat.instructions, sat.publicInputs, rfl, sat.groups⟩
  obtain ⟨hx, ⟨a, b, ha, hb, order⟩, groups, _, skips⟩ := SDKPairWitnessRelation.sound shared
  simp only [List.cons.injEq, and_true] at order
  have args : arguments = [w "%input_request.amount", w "%input_request.okay"] :=
    header.argumentsMatch.symm
  have replies : inputs = [w "%input_$helper7", w "%input_$helper8"] := sat.privateInputs.symm
  have out : returns = [w "%input_$helper7"] := header.returnsMatch.symm
  simp only [order.1, order.2.1, order.2.2.1, order.2.2.2] at args replies out
  exact ⟨hx, ⟨a, b, ha, hb, args⟩, replies, out, groups, skips⟩

theorem complete (hash : Hash) (x amount flag : Scalar)
    (hx : x.val < 256) (ha : amount.val < 256) (hb : flag.val < 2) :
    ∃ w, CircuitSatisfies hash call.body ⟨[x], [x, one]⟩ w (SDKPairWitnessRelation.groups x) ∧
      Header call w [amount, flag] [x] := by
  obtain ⟨w, sat⟩ := SDKPairWitnessRelation.complete hash x amount flag hx ha hb
  have order : [w "%input_request.amount", w "%input_request.okay",
      w "%input_$helper7", w "%input_$helper8"] = [amount, flag, x, one] := sat.privateInputs
  simp only [List.cons.injEq, and_true] at order
  refine ⟨w, ⟨(constraints hash w).mpr sat.instructions, sat.publicInputs, ?_, sat.groups⟩,
    rfl, ?_, ?_⟩
  · change [w "%input_$helper7", w "%input_$helper8"] = [x, one]
    rw [order.2.2.1, order.2.2.2]
  · change [w "%input_request.amount", w "%input_request.okay"] = [amount, flag]
    rw [order.1, order.2.1]
  · change [w "%input_$helper7"] = [x]
    rw [order.2.2.1]

end Noctium.SDKPairArgumentsRelation
