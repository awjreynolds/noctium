import proofs.ConfidentialTokenBurnFromTotalChecks
import proofs.ConfidentialTokenBurnFromImpactOperands

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.TotalOutputs

open Noctium Verification NativeRelation
open ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenMintBalanceConstruction
open ConfidentialTokenMintNativeMeaning (ValidPoint ValidDigest)
open ConfidentialTokenMintCreditCompleteness (low)
open CompleteWitness (prepare Result)
open CurveWitness (remaining)
open Randomizers (Params)
open RecordInputs (point)
open SourcePrepare (finish)
open ImpactOperands (nativeBindings outputNames)
open TotalSteps (Given pointAt common full)

/-- The thirteen circuit outputs, in declaration order. -/
def results (a : Params) (out : Result) : EvalEnv :=
  [("result.spenderKeyX", .native a.record.spenderKey.1.val),
   ("result.spenderKeyY", .native a.record.spenderKey.2.val)] ++
  nativeBindings outputNames (ImpactOperands.result a out)

private def coordinate (name slot : String) (index line column : Nat) : Step :=
  ⟨name, .native, reveal line column (.jubjubCoordinate (.ref slot) index)⟩

private def reveals : List Step := [
  coordinate "$helper41" "$helper15" 0 478 34, coordinate "$helper42" "$helper15" 1 479 34,
  coordinate "$helper43" "$helper30" 0 480 37, coordinate "$helper44" "$helper30" 1 481 37,
  coordinate "$helper45" "$helper31" 0 482 37, coordinate "$helper46" "$helper31" 1 483 37,
  coordinate "$helper47" "$helper32" 0 484 35, coordinate "$helper48" "$helper32" 1 485 35,
  coordinate "$helper49" "$helper33" 0 486 35, coordinate "$helper50" "$helper33" 1 487 35,
  coordinate "$helper51" "$helper34" 0 488 42, coordinate "$helper52" "$helper34" 1 489 42]

private def masked : Step :=
  ⟨"$helper38", .native, .add (.cast .native (.ref "$helper23" : Expr (.uint uint128Max)))
    (.ref "$helper37")⟩

private def pointSteps := limitSteps ++ reveals
private def amountSteps := limitSteps.take 32 ++ (masked :: (finish ++ (reveals ++
  [⟨"$helper53", .native, reveal 490 38 (.ref "$helper38")⟩])))

private def projected (steps : List Step) (name slot : String) : Output :=
  ⟨name, .native, wrapTrace steps (.ref slot),
    ⟨"examples/openzeppelin/ConfidentialToken.lean", 423, 1⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem shape : burnFromEntry.circuit.outputs = [
    projected pointSteps "result.spenderKeyX" "$helper41",
    projected pointSteps "result.spenderKeyY" "$helper42",
    projected pointSteps "result.nextSpenderC1X" "$helper43",
    projected pointSteps "result.nextSpenderC1Y" "$helper44",
    projected pointSteps "result.nextSpenderC2X" "$helper45",
    projected pointSteps "result.nextSpenderC2Y" "$helper46",
    projected pointSteps "result.nextOwnerC1X" "$helper47",
    projected pointSteps "result.nextOwnerC1Y" "$helper48",
    projected pointSteps "result.nextOwnerC2X" "$helper49",
    projected pointSteps "result.nextOwnerC2Y" "$helper50",
    projected pointSteps "result.ownerMemoEphemeralX" "$helper51",
    projected pointSteps "result.ownerMemoEphemeralY" "$helper52",
    projected amountSteps "result.ownerMemoAmount" "$helper53"] := by
  with_unfolding_all rfl

variable {ctx : EvalContext} {env base : EvalEnv} {a : Params} {out : Result}

private def revealed (a : Params) (out : Result) (tail : EvalEnv) : EvalEnv :=
  let c := out.curve
  [("$helper52", .native c.ephemeral.2), ("$helper51", .native c.ephemeral.1),
   ("$helper50", .native c.ownerSecond.2), ("$helper49", .native c.ownerSecond.1),
   ("$helper48", .native c.ownerFirst.2), ("$helper47", .native c.ownerFirst.1),
   ("$helper46", .native c.spenderSecond.2), ("$helper45", .native c.spenderSecond.1),
   ("$helper44", .native c.spenderFirst.2), ("$helper43", .native c.spenderFirst.1),
   ("$helper42", .native (point a.record.spenderKey).2),
   ("$helper41", .native (point a.record.spenderKey).1)] ++ tail

private theorem reveal_x {q : Nat × Nat} {name : String} (line column : Nat)
    (modulus : ctx.modulus = Field.modulus) (valid : ValidPoint ctx q)
    (found : env.lookup name = some (pointAt q)) :
    (reveal line column (.jubjubCoordinate (.ref name) 0)).eval ctx env = .ok q.1 := by
  rw [reveal, disclose_evaluation, Expr.eval.eq_30, point_ref modulus valid found]
  rfl

private theorem reveal_y {q : Nat × Nat} {name : String} (line column : Nat)
    (modulus : ctx.modulus = Field.modulus) (valid : ValidPoint ctx q)
    (found : env.lookup name = some (pointAt q)) :
    (reveal line column (.jubjubCoordinate (.ref name) 1)).eval ctx env = .ok q.2 := by
  rw [reveal, disclose_evaluation, Expr.eval.eq_30, point_ref modulus valid found]
  rfl

private structure Points (ctx : EvalContext) (a : Params) (out : Result) : Prop where
  key : ValidPoint ctx (point a.record.spenderKey)
  spenderFirst : ValidPoint ctx out.curve.spenderFirst
  spenderSecond : ValidPoint ctx out.curve.spenderSecond
  ownerFirst : ValidPoint ctx out.curve.ownerFirst
  ownerSecond : ValidPoint ctx out.curve.ownerSecond
  ephemeral : ValidPoint ctx out.curve.ephemeral

private theorem points (ready : Randomizers.Ready ctx a) (ok : prepare ctx a = some out) :
    Points ctx a out := by
  have valid := (CurveWitness.validated (CompleteWitness.prepared ok).2.2.validated).1
  exact ⟨ready.record.valid,
    valid ("%v235", _) (by simp [CurveWitness.points]),
    valid ("%v239", _) (by simp [CurveWitness.points]),
    valid ("%v242", _) (by simp [CurveWitness.points]),
    valid ("%v246", _) (by simp [CurveWitness.points]),
    valid ("%v247", _) (by simp [CurveWitness.points])⟩

private structure Seen (env : EvalEnv) (a : Params) (out : Result) : Prop where
  key : env.lookup "$helper15" = some (pointAt (point a.record.spenderKey))
  spenderFirst : env.lookup "$helper30" = some (pointAt out.curve.spenderFirst)
  spenderSecond : env.lookup "$helper31" = some (pointAt out.curve.spenderSecond)
  ownerFirst : env.lookup "$helper32" = some (pointAt out.curve.ownerFirst)
  ownerSecond : env.lookup "$helper33" = some (pointAt out.curve.ownerSecond)
  ephemeral : env.lookup "$helper34" = some (pointAt out.curve.ephemeral)

private theorem reveals_run (modulus : ctx.modulus = Field.modulus) (p : Points ctx a out)
    (s : Seen env a out) : extend ctx reveals env = .ok (revealed a out env) := by
  unfold reveals coordinate
  refine extend_step (reveal_x _ _ modulus p.key s.key) ?_
  refine extend_step (reveal_y _ _ modulus p.key s.key) ?_
  refine extend_step (reveal_x _ _ modulus p.spenderFirst s.spenderFirst) ?_
  refine extend_step (reveal_y _ _ modulus p.spenderFirst s.spenderFirst) ?_
  refine extend_step (reveal_x _ _ modulus p.spenderSecond s.spenderSecond) ?_
  refine extend_step (reveal_y _ _ modulus p.spenderSecond s.spenderSecond) ?_
  refine extend_step (reveal_x _ _ modulus p.ownerFirst s.ownerFirst) ?_
  refine extend_step (reveal_y _ _ modulus p.ownerFirst s.ownerFirst) ?_
  refine extend_step (reveal_x _ _ modulus p.ownerSecond s.ownerSecond) ?_
  refine extend_step (reveal_y _ _ modulus p.ownerSecond s.ownerSecond) ?_
  refine extend_step (reveal_x _ _ modulus p.ephemeral s.ephemeral) ?_
  refine extend_step (reveal_y _ _ modulus p.ephemeral s.ephemeral) ?_
  rfl

private def total (a : Params) (out : Result) : Scalar := scalar (remaining a + low out.memo.mask)

/-- The memo amount is added in the field, so the sum may wrap. -/
private theorem masked_sum (modulus : ctx.modulus = Field.modulus)
    (mask : ValidDigest out.memo.mask)
    (left : env.lookup "$helper23" = some (.uint uint128Max (remaining a)))
    (pad : env.lookup "$helper37" = some (.native (low out.memo.mask))) :
    (Expr.add (.cast .native (.ref "$helper23" : Expr (.uint uint128Max)))
      (.ref "$helper37") : Expr .native).eval ctx env = .ok (total a out).val := by
  have fits : low out.memo.mask < Field.modulus :=
    Nat.lt_trans (ConfidentialTokenMintInputCompleteness.packed mask).1 (by decide)
  have small : remaining a < 2 ^ 128 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.input.balance.isLt
  have nonzero : (ctx.modulus == 0) = Bool.false := by rw [modulus]; decide
  rw [Expr.eval.eq_66, nonzero, ite_eq_right Bool.false_ne_true,
    TotalSteps.cast_field (maximum := uint128Max) modulus (by decide)
      (Nat.le_sub_one_of_lt small) (Nat.lt_trans small (by decide)) left,
    native_ref (v := ⟨_, fits⟩) modulus pad, modulus]
  rfl

private theorem prepend {steps : List Step} {name slot : String} {n : Nat}
    {tail : List Output} {rest : EvalEnv}
    (modulus : ctx.modulus = Field.modulus) (run : extend ctx steps env = .ok base)
    (small : n < Field.modulus) (found : base.lookup slot = some (.native n))
    (ok : evalOutputs ctx env tail = .ok rest) :
    evalOutputs ctx env (projected steps name slot :: tail) =
      .ok ((name, .native n) :: rest) := by
  have value : (wrapTrace steps (.ref slot : Expr .native)).eval ctx env = .ok n := by
    rw [eval_wrap, run]
    exact native_ref (v := ⟨n, small⟩) modulus found
  unfold evalOutputs at ok ⊢
  rw [List.mapM_cons]
  simp only [projected, value, ok]
  rfl

private theorem canonical {n : Nat} (small : n < Field.modulus) : (scalar n).val = n :=
  Nat.mod_eq_of_lt small

/-- The outputs evaluate in declaration order. Twelve replay the third
constraint's steps and the masked amount inserts one addition before them. -/
theorem evaluated (modulus : ctx.modulus = Field.modulus)
    (ready : Randomizers.Ready ctx a) (ok : prepare ctx a = some out)
    (enough : a.input.amount.val ≤ a.input.balance.val) (g : Given env a) :
    evalOutputs ctx env burnFromEntry.circuit.outputs = .ok (results a out) := by
  have p := points ready ok
  have mask := (CompleteWitness.prepared ok).2.2.mask
  have pointRun : extend ctx pointSteps env = .ok (revealed a out (full a out env)) := by
    rw [pointSteps, extend_append, TotalSteps.steps modulus ready ok enough g]
    exact reveals_run (env := full a out env) modulus p ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have amountRun : ∃ base, extend ctx amountSteps env = .ok base ∧
      base.lookup "$helper53" = some (.native (total a out).val) := by
    let one := ("$helper38", Value.native (total a out).val) :: common a out env
    let two := [("$helper40", pointAt out.curve.nextAmount),
      ("$helper39", pointAt out.curve.nextPlain)] ++ one
    have run : extend ctx amountSteps env =
        .ok (("$helper53", .native (total a out).val) :: revealed a out two) := by
      rw [amountSteps, extend_append, TotalSteps.common_steps modulus ready ok enough g]
      refine extend_step (masked_sum (env := common a out env) modulus mask rfl rfl) ?_
      rw [extend_append, TotalSteps.finish_steps modulus ok rfl rfl rfl rfl]
      change extend ctx _ two = _
      rw [extend_append, reveals_run (env := two) modulus p ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩]
      refine extend_step (v := (total a out).val) ?_ rfl
      rw [reveal, disclose_evaluation]
      exact native_ref modulus rfl
    exact ⟨_, run, rfl⟩
  obtain ⟨_, amountRun, amountAt⟩ := amountRun
  have same : results a out = [
      ("result.spenderKeyX", .native a.record.spenderKey.1.val),
      ("result.spenderKeyY", .native a.record.spenderKey.2.val),
      ("result.nextSpenderC1X", .native out.curve.spenderFirst.1),
      ("result.nextSpenderC1Y", .native out.curve.spenderFirst.2),
      ("result.nextSpenderC2X", .native out.curve.spenderSecond.1),
      ("result.nextSpenderC2Y", .native out.curve.spenderSecond.2),
      ("result.nextOwnerC1X", .native out.curve.ownerFirst.1),
      ("result.nextOwnerC1Y", .native out.curve.ownerFirst.2),
      ("result.nextOwnerC2X", .native out.curve.ownerSecond.1),
      ("result.nextOwnerC2Y", .native out.curve.ownerSecond.2),
      ("result.ownerMemoEphemeralX", .native out.curve.ephemeral.1),
      ("result.ownerMemoEphemeralY", .native out.curve.ephemeral.2),
      ("result.ownerMemoAmount", .native (total a out).val)] := by
    simp only [results, nativeBindings, outputNames, ImpactOperands.result, List.map_cons,
      List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append,
      canonical p.spenderFirst.1, canonical p.spenderFirst.2.1, canonical p.spenderSecond.1,
      canonical p.spenderSecond.2.1, canonical p.ownerFirst.1, canonical p.ownerFirst.2.1,
      canonical p.ownerSecond.1, canonical p.ownerSecond.2.1, canonical p.ephemeral.1,
      canonical p.ephemeral.2.1, total]
  rw [shape, same]
  apply prepend modulus pointRun a.record.spenderKey.1.isLt rfl
  apply prepend modulus pointRun a.record.spenderKey.2.isLt rfl
  apply prepend modulus pointRun p.spenderFirst.1 rfl
  apply prepend modulus pointRun p.spenderFirst.2.1 rfl
  apply prepend modulus pointRun p.spenderSecond.1 rfl
  apply prepend modulus pointRun p.spenderSecond.2.1 rfl
  apply prepend modulus pointRun p.ownerFirst.1 rfl
  apply prepend modulus pointRun p.ownerFirst.2.1 rfl
  apply prepend modulus pointRun p.ownerSecond.1 rfl
  apply prepend modulus pointRun p.ownerSecond.2.1 rfl
  apply prepend modulus pointRun p.ephemeral.1 rfl
  apply prepend modulus pointRun p.ephemeral.2.1 rfl
  apply prepend modulus amountRun (total a out).isLt amountAt
  rfl

/-- The source circuit accepts every prepared input that has enough balance,
and returns the prepared values. No oracle law is assumed. -/
theorem circuit (modulus : ctx.modulus = Field.modulus)
    (ready : Randomizers.Ready ctx a) (ok : prepare ctx a = some out)
    (enough : a.input.amount.val ≤ a.input.balance.val) :
    burnFromEntry.circuit.run ctx (SourceArguments.bindings a) = .ok (results a out) := by
  rw [TotalInputs.run_of_canonical (TotalInputs.canonical modulus ready)
    (TotalInputs.validated modulus),
    TotalChecks.constraints modulus ready ok enough (TotalSteps.given a)]
  exact evaluated modulus ready ok enough (TotalSteps.given a)

end OpenZeppelinPort.ConfidentialTokenBurnFrom.TotalOutputs
