import proofs.ConfidentialTokenBurnReconstruct

namespace OpenZeppelinPort.ConfidentialTokenBurn.ForwardOutputs

open Noctium Verification NativeRelation
open ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenMintNativeMeaning (ValidPoint)
open ConfidentialTokenMintBalanceConstruction (point_ref native_ref extend_step extend_append)

def values (v : Reads.Values) (res : Prepare.Result) : EvalEnv :=
  [("result.keyX", .native v.kx.val), ("result.keyY", .native v.ky.val),
   ("result.nextC1X", .native res.curve.first.1), ("result.nextC1Y", .native res.curve.first.2),
   ("result.nextC2X", .native res.curve.second.1), ("result.nextC2Y", .native res.curve.second.2)]

private def projections : List Step := [
  ⟨"$helper31", .native, reveal 233 27 (.jubjubCoordinate (.ref "$helper19") 0)⟩,
  ⟨"$helper32", .native, reveal 234 27 (.jubjubCoordinate (.ref "$helper19") 1)⟩,
  ⟨"$helper33", .native, reveal 235 30 (.jubjubCoordinate (.ref "$helper27") 0)⟩,
  ⟨"$helper34", .native, reveal 236 30 (.jubjubCoordinate (.ref "$helper27") 1)⟩,
  ⟨"$helper35", .native, reveal 237 30 (.jubjubCoordinate (.ref "$helper28") 0)⟩,
  ⟨"$helper36", .native, reveal 238 30 (.jubjubCoordinate (.ref "$helper28") 1)⟩]

private def projected (name slot : String) : Output :=
  ⟨name, .native, wrapTrace (debitSteps ++ projections) (.ref slot),
    ⟨"examples/openzeppelin/ConfidentialToken.lean", 193, 1⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem shape : burnEntry.circuit.outputs =
    [projected "result.keyX" "$helper31", projected "result.keyY" "$helper32",
     projected "result.nextC1X" "$helper33", projected "result.nextC1Y" "$helper34",
     projected "result.nextC2X" "$helper35", projected "result.nextC2Y" "$helper36"] := by
  have source : burnEntry.circuit = debitBalance := by
    unfold burnEntry
    with_unfolding_all rfl
  rw [source]
  unfold projected debitSteps debitBalance projections reveal
  with_unfolding_all rfl

variable {ctx : EvalContext} {env base : EvalEnv} {i : PrivateTape.Inputs}
  {v : Reads.Values} {res : Prepare.Result}

private def projectedEnv (v : Reads.Values) (res : Prepare.Result) (base : EvalEnv) : EvalEnv :=
  [("$helper36", .native res.curve.second.2), ("$helper35", .native res.curve.second.1),
   ("$helper34", .native res.curve.first.2), ("$helper33", .native res.curve.first.1),
   ("$helper32", .native v.ky.val), ("$helper31", .native v.kx.val)] ++ base

private theorem reveal_x {q : Nat × Nat} {name : String} (line column : Nat)
    (modulus : ctx.modulus = Field.modulus) (valid : ValidPoint ctx q)
    (found : env.lookup name = some (.jubjubPoint q.1 q.2)) :
    (reveal line column (.jubjubCoordinate (.ref name) 0)).eval ctx env = .ok q.1 := by
  rw [reveal, disclose_evaluation, Expr.eval.eq_30, point_ref modulus valid found]
  rfl

private theorem reveal_y {q : Nat × Nat} {name : String} (line column : Nat)
    (modulus : ctx.modulus = Field.modulus) (valid : ValidPoint ctx q)
    (found : env.lookup name = some (.jubjubPoint q.1 q.2)) :
    (reveal line column (.jubjubCoordinate (.ref name) 1)).eval ctx env = .ok q.2 := by
  rw [reveal, disclose_evaluation, Expr.eval.eq_30, point_ref modulus valid found]
  rfl

private theorem prependOutput {name slot : String} {n : Nat} {tail : List Output} {out : EvalEnv}
    (modulus : ctx.modulus = Field.modulus)
    (run : extend ctx (debitSteps ++ projections) env = .ok base)
    (small : n < Field.modulus) (found : base.lookup slot = some (.native n))
    (rest : evalOutputs ctx env tail = .ok out) :
    evalOutputs ctx env (projected name slot :: tail) = .ok ((name, .native n) :: out) := by
  have wire : (wrapTrace (debitSteps ++ projections) (.ref slot : Expr .native)).eval ctx env =
      .ok n := by
    rw [eval_wrap, run]
    exact native_ref (v := ⟨n, small⟩) modulus found
  unfold evalOutputs at rest ⊢
  rw [List.mapM_cons]
  simp only [projected, wire, rest]
  rfl

/-- The real outputs evaluate in declaration order. All six expressions
replay the same debit and coordinate projection steps. -/
theorem evaluated (modulus : ctx.modulus = Field.modulus)
    (prepared : Prepare.prepare ctx i v = some res)
    (steps : extend ctx debitSteps env = .ok base)
    (keyAt : base.lookup "$helper19" = some (.jubjubPoint v.kx.val v.ky.val))
    (firstAt : base.lookup "$helper27" = some (.jubjubPoint res.curve.first.1 res.curve.first.2))
    (secondAt : base.lookup "$helper28" = some (.jubjubPoint res.curve.second.1 res.curve.second.2)) :
    evalOutputs ctx env burnEntry.circuit.outputs = .ok (values v res) := by
  have curve := (Prepare.prepared prepared).2.2.2
  have points := (CurveWitness.validated curve.validated).1
  have first : ValidPoint ctx res.curve.first :=
    points ("%v207", res.curve.first) (by simp [CurveWitness.points])
  have second : ValidPoint ctx res.curve.second :=
    points ("%v211", res.curve.second) (by simp [CurveWitness.points])
  have full : extend ctx (debitSteps ++ projections) env = .ok (projectedEnv v res base) := by
    rw [extend_append, steps]
    change extend ctx projections base = _
    unfold projections
    apply extend_step (reveal_x _ _ modulus curve.validKey keyAt)
    refine extend_step (reveal_y _ _ modulus curve.validKey ?_) ?_
    · exact keyAt
    refine extend_step (reveal_x _ _ modulus first ?_) ?_
    · exact firstAt
    refine extend_step (reveal_y _ _ modulus first ?_) ?_
    · exact firstAt
    refine extend_step (reveal_x _ _ modulus second ?_) ?_
    · exact secondAt
    refine extend_step (reveal_y _ _ modulus second ?_) ?_
    · exact secondAt
    rfl
  rw [shape, values]
  apply prependOutput modulus full v.kx.isLt rfl
  apply prependOutput modulus full v.ky.isLt rfl
  apply prependOutput modulus full first.1 rfl
  apply prependOutput modulus full first.2.1 rfl
  apply prependOutput modulus full second.1 rfl
  apply prependOutput modulus full second.2.1 rfl
  rfl

end OpenZeppelinPort.ConfidentialTokenBurn.ForwardOutputs
