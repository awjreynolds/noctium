import proofs.ConfidentialTokenApproveOutputs

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenBurnFrom (unshadowed)
open ConfidentialTokenMintBalanceConstruction (extend_append)

theorem add_native_ok {ctx : EvalContext} {env : EvalEnv} {a b : Expr .native} {result : Nat}
    (sum : (Expr.add a b).eval ctx env = .ok result) :
    ∃ x y, a.eval ctx env = .ok x ∧ b.eval ctx env = .ok y ∧ result = (x + y) % ctx.modulus := by
  rw [Expr.eval.eq_66] at sum
  split at sum <;> try contradiction
  obtain ⟨u, lhs, rest⟩ := bind_ok sum
  obtain ⟨v, rhs, finish⟩ := bind_ok rest
  cases finish
  exact ⟨u, v, lhs, rhs, rfl⟩

/-- The amount output inserts the masked sum before the coordinate
disclosures and binds its own disclosure after them. -/
private def amountSteps : List Step := approvalSteps.take 35 ++
  (⟨"$helper43", .native, .add (.ref "$helper23") (.ref "$helper42")⟩ ::
   (approvalSteps.drop 35 ++ [⟨"$helper60", .native, reveal 318 38 (.ref "$helper43")⟩]))

private def amountOutput : Output :=
  ⟨"result.ownerMemoAmount", .native, wrapTrace amountSteps (.ref "$helper60"),
    ⟨"examples/openzeppelin/ConfidentialToken.lean", 241, 1⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem memo_outputs_shape : approveEntry.circuit.outputs.drop 14 =
    [projected "result.ownerMemoEphemeralX" "$helper58",
     projected "result.ownerMemoEphemeralY" "$helper59", amountOutput] := by
  rw [approve_source]
  unfold projected amountOutput amountSteps approvalSteps approveEscrow
  with_unfolding_all rfl

private theorem approval_memo_amount {ctx : EvalContext} {env finalEnv : EvalEnv}
    {value mask result : Nat}
    (observed : amountOutput.value.eval ctx env = .ok result)
    (trace : extend ctx approvalSteps env = .ok finalEnv)
    (valueAt : finalEnv.lookup "$helper23" = some (.native value))
    (maskAt : finalEnv.lookup "$helper42" = some (.native mask)) :
    result = (value + mask) % ctx.modulus := by
  rw [← List.take_append_drop 35 approvalSteps, extend_append] at trace
  obtain ⟨before, common, coordinates⟩ := bind_ok trace
  change (wrapTrace amountSteps (.ref "$helper60" : Expr .native)).eval ctx env = .ok result
    at observed
  rw [eval_wrap] at observed
  obtain ⟨after, run, outputRead⟩ := bind_ok observed
  rw [amountSteps, extend_append, common] at run
  obtain ⟨total, sum, run⟩ := extendCons run
  obtain ⟨_, _, lhs, rhs, eq⟩ := add_native_ok sum
  have a := refNative lhs ((unshadowed "$helper23" (by with_unfolding_all rfl)
    coordinates).symm.trans valueAt)
  have b := refNative rhs ((unshadowed "$helper42" (by with_unfolding_all rfl)
    coordinates).symm.trans maskAt)
  rw [extend_append] at run
  obtain ⟨_, projection, last⟩ := bind_ok run
  obtain ⟨revealed, memoRead, doneRun⟩ := extendCons last
  rw [extend] at doneRun
  cases doneRun
  rw [reveal, disclose_evaluation] at memoRead
  have same := refNative (y := total) memoRead
    ((unshadowed "$helper43" (by with_unfolding_all rfl) projection).trans rfl)
  rw [refNative (y := revealed) outputRead rfl, same, eq, a, b]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- All three memo outputs use the same ephemeral point, amount and mask
as the checked approval trace. -/
theorem approval_memo_outputs (ctx : EvalContext) (env values finalEnv : EvalEnv)
    (ephemeral : Nat × Nat) (value mask : Nat)
    (circuit : approveEntry.circuit.run ctx env = .ok values)
    (trace : extend ctx approvalSteps env = .ok finalEnv)
    (pointAt : finalEnv.lookup "$helper39" = some (.jubjubPoint ephemeral.1 ephemeral.2))
    (valueAt : finalEnv.lookup "$helper23" = some (.native value))
    (maskAt : finalEnv.lookup "$helper42" = some (.native mask)) :
    values.lookup "result.ownerMemoEphemeralX" = some (.native ephemeral.1) ∧
    values.lookup "result.ownerMemoEphemeralY" = some (.native ephemeral.2) ∧
    values.lookup "result.ownerMemoAmount" = some (.native ((value + mask) % ctx.modulus)) := by
  have evaluated := outputs_ok circuit
  rw [output_shape, memo_outputs_shape] at evaluated
  obtain ⟨_, _, _, rest0, rfl⟩ := head_ok evaluated
  obtain ⟨_, _, _, rest1, rfl⟩ := head_ok rest0
  obtain ⟨_, _, _, rest2, rfl⟩ := head_ok rest1
  obtain ⟨_, _, _, rest3, rfl⟩ := head_ok rest2
  obtain ⟨_, _, _, rest4, rfl⟩ := head_ok rest3
  obtain ⟨_, _, _, rest5, rfl⟩ := head_ok rest4
  obtain ⟨_, _, _, rest6, rfl⟩ := head_ok rest5
  obtain ⟨_, _, _, rest7, rfl⟩ := head_ok rest6
  obtain ⟨_, _, _, rest8, rfl⟩ := head_ok rest7
  obtain ⟨_, _, _, rest9, rfl⟩ := head_ok rest8
  obtain ⟨_, _, _, rest10, rfl⟩ := head_ok rest9
  obtain ⟨_, _, _, rest11, rfl⟩ := head_ok rest10
  obtain ⟨_, _, _, rest12, rfl⟩ := head_ok rest11
  obtain ⟨_, _, _, rest13, rfl⟩ := head_ok rest12
  obtain ⟨x, _, hx, rest14, rfl⟩ := head_ok rest13
  obtain ⟨y, _, hy, rest15, rfl⟩ := head_ok rest14
  obtain ⟨amount, _, ha, _, rfl⟩ := head_ok rest15
  have xEq : x = ephemeral.1 := projected_coordinate 49 316 42 0 trace hx pointAt
    (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  have yEq : y = ephemeral.2 := projected_coordinate 50 317 42 1 trace hy pointAt
    (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  have amountEq := approval_memo_amount ha trace valueAt maskAt
  subst x y amount
  exact ⟨rfl, rfl, rfl⟩

end OpenZeppelinPort.ConfidentialTokenApprove
