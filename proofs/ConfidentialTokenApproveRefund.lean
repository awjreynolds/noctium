import proofs.ConfidentialTokenApproveOutputs

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation TransferTrace
open ConfidentialTokenBurnFrom (unshadowed decryptExpr)

variable {G : Type} {ctx : EvalContext}

private def refundSteps : List Step := [
  ⟨"$helper16", .jubjubPoint, .jubjubAdd (.ref "$helper4") (.ref "$helper6")⟩,
  ⟨"$helper17", .jubjubPoint, .jubjubAdd (.ref "$helper5") (.ref "$helper7")⟩,
  ⟨"$helper21", .uint (2 ^ 248 - 1), .ref "$helper20"⟩,
  ⟨"$helper22", .uint (2 ^ 248 - 1), .usub (.ref "$helper21")
    (.cast (.uint (2 ^ 248 - 1)) (.ref "$helper2" : Expr (.uint uint128Max)))⟩]

private def startingSteps : List Step := [
  ⟨"$helper2", .uint uint128Max, .ref "value"⟩,
  ⟨"$helper3", .jubjubPoint, .ref "spenderPk"⟩,
  ⟨"$helper4", .jubjubPoint, .ref "balanceC1"⟩,
  ⟨"$helper5", .jubjubPoint, .ref "balanceC2"⟩,
  ⟨"$helper6", .jubjubPoint, .ref "previousOwnerC1"⟩,
  ⟨"$helper7", .jubjubPoint, .ref "previousOwnerC2"⟩]

structure RefundInputs (ctx : EvalContext) (env finalEnv : EvalEnv)
    (value available : Nat) (a b c d x y : Nat × Nat) : Prop where
  request : env.lookup "value" = some (.uint uint128Max value)
  amountInput : env.lookup "$helper20" = some (.uint (2 ^ 248 - 1) available)
  bound : available < 2 ^ 248
  enough : value ≤ available
  liquidFirst : env.lookup "balanceC1" = some (.jubjubPoint a.1 a.2)
  liquidSecond : env.lookup "balanceC2" = some (.jubjubPoint b.1 b.2)
  priorFirst : env.lookup "previousOwnerC1" = some (.jubjubPoint c.1 c.2)
  priorSecond : env.lookup "previousOwnerC2" = some (.jubjubPoint d.1 d.2)
  firstAdd : ctx.jubjub.add a c = .ok x
  secondAdd : ctx.jubjub.add b d = .ok y
  first : finalEnv.lookup "$helper16" = some (.jubjubPoint x.1 x.2)
  second : finalEnv.lookup "$helper17" = some (.jubjubPoint y.1 y.2)
  total : finalEnv.lookup "$helper21" = some (.uint (2 ^ 248 - 1) available)
  rest : finalEnv.lookup "$helper22" = some (.uint (2 ^ 248 - 1) (available - value))

private theorem refund_add {env : EvalEnv} {left right : String} {a b p : Nat × Nat}
    (l : env.lookup left = some (.jubjubPoint a.1 a.2))
    (r : env.lookup right = some (.jubjubPoint b.1 b.2))
    (run : (Expr.jubjubAdd (.ref left) (.ref right)).eval ctx env = .ok p) :
    ctx.jubjub.add a b = .ok p := by
  obtain ⟨x, y, hx, hy, added⟩ := add_ok run
  rw [refPoint (q := a) hx l, refPoint (q := b) hy r] at added
  exact added

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Approval adds the prior owner ciphertext before the checked subtraction.
The plaintext witness is wide even though the requested allowance is UInt128. -/
theorem approval_refund_inputs (env finalEnv : EvalEnv)
    (trace : extend ctx approvalSteps env = .ok finalEnv) :
    ∃ value available a b c d x y, RefundInputs ctx env finalEnv value available a b c d x y := by
  have shape : approvalSteps = startingSteps ++
      ((approvalSteps.drop 6).take 6 ++ (refundSteps ++ approvalSteps.drop 16)) := by
    with_unfolding_all rfl
  rw [shape, ConfidentialTokenMintBalanceConstruction.extend_append] at trace
  obtain ⟨start, first, trace⟩ := bind_ok trace
  rw [ConfidentialTokenMintBalanceConstruction.extend_append] at trace
  obtain ⟨base, middle, trace⟩ := bind_ok trace
  rw [ConfidentialTokenMintBalanceConstruction.extend_append] at trace
  obtain ⟨after, calcRun, suffix⟩ := bind_ok trace
  unfold startingSteps at first
  obtain ⟨value, val, first⟩ := extendCons first
  obtain ⟨_, _, first⟩ := extendCons first
  obtain ⟨a, ha, first⟩ := extendCons first
  obtain ⟨b, hb, first⟩ := extendCons first
  obtain ⟨c, hc, first⟩ := extendCons first
  obtain ⟨d, hd, first⟩ := extendCons first
  rw [extend] at first
  cases first
  have keep (name : String) (h : ((approvalSteps.drop 6).take 6).all
      (fun step => step.name != name) = Bool.true) := unshadowed name h middle
  unfold refundSteps at calcRun
  obtain ⟨x, addX, calcRun⟩ := extendCons calcRun
  obtain ⟨y, addY, calcRun⟩ := extendCons calcRun
  obtain ⟨available, amount, calcRun⟩ := extendCons calcRun
  obtain ⟨remaining, debit, calcRun⟩ := extendCons calcRun
  rw [extend] at calcRun
  cases calcRun
  have requested : base.lookup "$helper2" = some (.uint uint128Max value) :=
    (keep "$helper2" (by with_unfolding_all rfl)).trans rfl
  obtain ⟨enough, rfl⟩ := ConfidentialTokenBurn.sub_amount
    (available := "$helper21") (requested := "$helper2") (amount := available)
    (value := value) rfl (by simpa [List.lookup_cons] using requested) debit
  have old := ref_wide_ok amount
  simp only [List.lookup_cons, Value.pack, String.reduceBEq] at old
  rw [keep "$helper20" (by with_unfolding_all rfl)] at old
  have sumX := refund_add (a := a) (b := c)
    ((keep "$helper4" (by with_unfolding_all rfl)).trans rfl)
    ((keep "$helper6" (by with_unfolding_all rfl)).trans rfl) addX
  have bAt : base.lookup "$helper5" = some (.jubjubPoint b.1 b.2) :=
    (keep "$helper5" (by with_unfolding_all rfl)).trans rfl
  have dAt : base.lookup "$helper7" = some (.jubjubPoint d.1 d.2) :=
    (keep "$helper7" (by with_unfolding_all rfl)).trans rfl
  have sumY := refund_add (left := "$helper5") (right := "$helper7") (a := b) (b := d)
    (by simpa [List.lookup_cons] using bAt) (by simpa [List.lookup_cons] using dAt) addY
  refine ⟨value, available, a, b, c, d, x, y, ref_ok val, ?_, wide_bound amount, enough,
    ?_, ?_, ?_, ?_, sumX, sumY, ?_, ?_, ?_, ?_⟩
  · simpa [List.lookup_cons] using old
  · simpa [List.lookup_cons, Value.pack] using ref_ok ha
  · simpa [List.lookup_cons, Value.pack] using ref_ok hb
  · simpa [List.lookup_cons, Value.pack] using ref_ok hc
  · simpa [List.lookup_cons, Value.pack] using ref_ok hd
  · exact (unshadowed "$helper16" (by with_unfolding_all rfl) suffix).trans rfl
  · exact (unshadowed "$helper17" (by with_unfolding_all rfl) suffix).trans rfl
  · exact (unshadowed "$helper21" (by with_unfolding_all rfl) suffix).trans rfl
  · exact (unshadowed "$helper22" (by with_unfolding_all rfl) suffix).trans rfl

end OpenZeppelinPort.ConfidentialTokenApprove
