import proofs.ConfidentialTokenApproveRefund

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation TransferTrace
open ConfidentialTokenBurnFrom (unshadowed decryptExpr)

variable {G : Type} {ctx : EvalContext}

private def widePoint (name : String) : Expr .jubjubPoint :=
  .jubjubMulGenerator (.jubjubScalarFromNative
    (.cast .native (.ref name : Expr (.uint (2 ^ 248 - 1)))))

private def priorCheck : Expr .bool :=
  .eq (.eq (decryptExpr "$helper16" "$helper17") (widePoint "$helper21")) (.bool Bool.true)

private def remainingCheck : Expr .bool :=
  .eq (.eq (.ref "$helper33" : Expr .jubjubPoint) (.ref "$helper34")) (.bool Bool.true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem refund_checks : approveEntry.circuit.constraints.drop 7 =
    [wrapTrace (approvalSteps.take 35) priorCheck,
     wrapTrace (approvalSteps.take 35) remainingCheck] := by
  rw [approve_source]
  unfold approvalSteps approveEscrow
  with_unfolding_all rfl

private theorem check_prefix {env values finalEnv : EvalEnv}
    (circuit : approveEntry.circuit.run ctx env = .ok values)
    (trace : extend ctx approvalSteps env = .ok finalEnv) :
    ∃ base, priorCheck.eval ctx base = .ok Bool.true ∧
      remainingCheck.eval ctx base = .ok Bool.true ∧
      ∀ name, untouched 35 name → base.lookup name = finalEnv.lookup name := by
  have checks := constraints_drop _ 7 (constraints_run circuit)
  rw [refund_checks] at checks
  obtain ⟨first, tail⟩ := constraint_cons checks
  have last := (constraint_cons tail).1
  rw [eval_wrap] at first last
  rw [← List.take_append_drop 35 approvalSteps,
    ConfidentialTokenMintBalanceConstruction.extend_append] at trace
  obtain ⟨base, middle, rest⟩ := bind_ok trace
  rw [middle] at first last
  exact ⟨base, first, last, fun n h => (unshadowed n h rest).symm⟩

private theorem decrypt_wide (model : TransferJubjubModel ctx G) (env amountEnv : EvalEnv)
    (a b name : String) (one two : Nat × Nat) (secret amount : Nat)
    (small : secret < Jubjub.scalarOrder) (bound : amount < 2 ^ 248)
    (oneAt : env.lookup a = some (.jubjubPoint one.1 one.2))
    (twoAt : env.lookup b = some (.jubjubPoint two.1 two.2))
    (secretAt : env.lookup "$helper14" = some (.jubjubScalar secret))
    (amountAt : amountEnv.lookup name = some (.uint (2 ^ 248 - 1) amount))
    (p : Nat × Nat) (opened : (decryptExpr a b).eval ctx env = .ok p)
    (encoded : (widePoint name).eval ctx amountEnv = .ok p) :
    model.base.decrypt secret one two = model.base.encode amount :=
  ConfidentialTokenBurn.decrypt_checked_points model env amountEnv a b "$helper14"
    one two secret amount small (Nat.lt_trans bound (by decide : 2 ^ 248 < Jubjub.scalarOrder))
    oneAt twoAt secretAt (.cast .native (.ref name : Expr (.uint (2 ^ 248 - 1))))
    (fun _ run => value_cast_wide_native run amountAt) p opened encoded

private def recoverySteps : List Step := [
  ⟨"$helper33", .jubjubPoint, decryptExpr "$helper31" "$helper32"⟩,
  ⟨"$helper34", .jubjubPoint, widePoint "$helper22"⟩]

private theorem open_remaining (model : TransferJubjubModel ctx G)
    (env finalEnv base : EvalEnv) (secret remaining : Nat)
    (trace : extend ctx approvalSteps env = .ok finalEnv)
    (small : secret < Jubjub.scalarOrder) (bound : remaining < 2 ^ 248)
    (key : finalEnv.lookup "$helper14" = some (.jubjubScalar secret))
    (amount : finalEnv.lookup "$helper22" = some (.uint (2 ^ 248 - 1) remaining))
    (checked : remainingCheck.eval ctx base = .ok Bool.true)
    (keep : ∀ name, untouched 35 name → base.lookup name = finalEnv.lookup name) :
    ∃ p q : Nat × Nat, finalEnv.lookup "$helper31" = some (.jubjubPoint p.1 p.2) ∧
      finalEnv.lookup "$helper32" = some (.jubjubPoint q.1 q.2) ∧
      model.base.decrypt secret p q = model.base.encode remaining := by
  obtain ⟨prior, _, work, before, after⟩ :=
    interval 25 recoverySteps (by with_unfolding_all rfl) trace
  unfold recoverySteps at work
  obtain ⟨x, computed, work⟩ := extendCons work
  obtain ⟨y, encoded, work⟩ := extendCons work
  rw [extend] at work
  cases work
  unfold remainingCheck at checked
  obtain ⟨left, right, hx, hy, eq⟩ := point_eq_true (bool_eq_true checked)
  have ex : left = x := refPoint hx ((keep "$helper33" (by with_unfolding_all rfl)).trans
    ((after "$helper33" (by with_unfolding_all rfl)).trans rfl))
  have ey : right = y := refPoint hy ((keep "$helper34" (by with_unfolding_all rfl)).trans
    ((after "$helper34" (by with_unfolding_all rfl)).trans rfl))
  subst left right y
  obtain ⟨q, _, readQ, op, _⟩ := add_ok computed
  obtain ⟨_, mul, _⟩ := neg_ok op
  obtain ⟨p, _, readP, _, _⟩ := mul_ok mul
  have pAt := ref_ok readP
  have qAt := ref_ok readQ
  have remainingAt := (before "$helper22" (by with_unfolding_all rfl)).trans amount
  refine ⟨p, q, (before "$helper31" (by with_unfolding_all rfl)).symm.trans pAt,
    (before "$helper32" (by with_unfolding_all rfl)).symm.trans qAt, ?_⟩
  exact decrypt_wide model prior (("$helper33", Value.pack .jubjubPoint x) :: prior)
    "$helper31" "$helper32" "$helper22" p q secret remaining small bound pAt qAt
    ((before "$helper14" (by with_unfolding_all rfl)).trans key)
    (by simpa [List.lookup_cons] using remainingAt) x computed encoded

/-- The checked total and remainder use the same owner secret, witness and
output trace. Neither decryption is assumed. -/
theorem approval_liquid_decryptions (model : TransferJubjubModel ctx G)
    {env values finalEnv : EvalEnv} {secret value available : Nat} {a b c d x y : Nat × Nat}
    (circuit : approveEntry.circuit.run ctx env = .ok values)
    (trace : extend ctx approvalSteps env = .ok finalEnv)
    (facts : RefundInputs ctx env finalEnv value available a b c d x y)
    (key : finalEnv.lookup "$helper14" = some (.jubjubScalar secret))
    (small : secret < Jubjub.scalarOrder) :
    model.base.decrypt secret x y = model.base.encode available ∧
    ∃ p q : Nat × Nat, finalEnv.lookup "$helper31" = some (.jubjubPoint p.1 p.2) ∧
      finalEnv.lookup "$helper32" = some (.jubjubPoint q.1 q.2) ∧
      model.base.decrypt secret p q = model.base.encode (available - value) := by
  obtain ⟨base, prior, computed, keep⟩ := check_prefix circuit trace
  unfold priorCheck at prior
  obtain ⟨point, _, opened, encoded, rfl⟩ := point_eq_true (bool_eq_true prior)
  exact ⟨decrypt_wide model base base "$helper16" "$helper17" "$helper21" x y secret available
    small facts.bound ((keep _ (by with_unfolding_all rfl)).trans facts.first)
    ((keep _ (by with_unfolding_all rfl)).trans facts.second)
    ((keep _ (by with_unfolding_all rfl)).trans key)
    ((keep _ (by with_unfolding_all rfl)).trans facts.total) point opened encoded,
    open_remaining model env finalEnv base secret (available - value) trace small
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) facts.bound) key facts.rest computed keep⟩

end OpenZeppelinPort.ConfidentialTokenApprove
