import proofs.ConfidentialTokenBurnFromLimit

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenMintBalanceConstruction (extend_append)

private def outputTrace := stepsFuel 128 (burnFromEscrow.outputs[2]'(by decide)).value
private def keyReveals := (outputTrace.drop 34).take 2
private def ownerReveals := outputTrace.drop 40

private def spenderReveals : List Step := [
  ⟨"$helper43", .native, reveal 480 37 (.jubjubCoordinate (.ref "$helper30") 0)⟩,
  ⟨"$helper44", .native, reveal 481 37 (.jubjubCoordinate (.ref "$helper30") 1)⟩,
  ⟨"$helper45", .native, reveal 482 37 (.jubjubCoordinate (.ref "$helper31") 0)⟩,
  ⟨"$helper46", .native, reveal 483 37 (.jubjubCoordinate (.ref "$helper31") 1)⟩]

private def spenderSteps := limitSteps ++ (keyReveals ++ (spenderReveals ++ ownerReveals))

private def spenderOutput (name slot : String) : Output :=
  ⟨name, .native, wrapTrace spenderSteps (.ref slot),
    ⟨"examples/openzeppelin/ConfidentialToken.lean", 423, 1⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem spender_shape : burnFromEntry.circuit.outputs =
    spenderOutput "result.spenderKeyX" "$helper41" ::
    spenderOutput "result.spenderKeyY" "$helper42" ::
    spenderOutput "result.nextSpenderC1X" "$helper43" ::
    spenderOutput "result.nextSpenderC1Y" "$helper44" ::
    spenderOutput "result.nextSpenderC2X" "$helper45" ::
    spenderOutput "result.nextSpenderC2Y" "$helper46" ::
    burnFromEntry.circuit.outputs.drop 6 := by
  have source : burnFromEntry.circuit = burnFromEscrow := by
    unfold burnFromEntry
    with_unfolding_all rfl
  rw [source]
  unfold spenderOutput spenderSteps keyReveals spenderReveals ownerReveals outputTrace
    limitSteps burnFromEscrow reveal
  with_unfolding_all rfl

private theorem spender_coordinates {ctx : EvalContext} {base result : EvalEnv}
    (one two : Nat × Nat)
    (oneAt : base.lookup "$helper30" = some (.jubjubPoint one.1 one.2))
    (twoAt : base.lookup "$helper31" = some (.jubjubPoint two.1 two.2))
    (run : extend ctx spenderReveals base = .ok result) :
    result.lookup "$helper43" = some (.native one.1) ∧
    result.lookup "$helper44" = some (.native one.2) ∧
    result.lookup "$helper45" = some (.native two.1) ∧
    result.lookup "$helper46" = some (.native two.2) := by
  unfold spenderReveals at run
  obtain ⟨a, ha, run⟩ := extendCons run
  obtain ⟨b, hb, run⟩ := extendCons run
  obtain ⟨c, hc, run⟩ := extendCons run
  obtain ⟨d, hd, run⟩ := extendCons run
  have aEq := coord_ok ha oneAt
  have bEq := coord_ok (p := one) hb (by simpa [List.lookup_cons] using oneAt)
  have cEq := coord_ok (p := two) hc (by simpa [List.lookup_cons] using twoAt)
  have dEq := coord_ok (p := two) hd (by simpa [List.lookup_cons] using twoAt)
  simp at aEq bEq cEq dEq
  rw [extend] at run
  cases run
  simp [List.lookup_cons, Value.pack, aEq, bEq, cEq, dEq]

private theorem spender_read {ctx : EvalContext} {env result : EvalEnv}
    {name slot : String} {x y : Nat}
    (full : extend ctx spenderSteps env = .ok result)
    (observed : (spenderOutput name slot).value.eval ctx env = .ok x)
    (stored : result.lookup slot = some (.native y)) : x = y := by
  change (wrapTrace spenderSteps (.ref slot : Expr .native)).eval ctx env = .ok x at observed
  rw [eval_wrap, full] at observed
  exact refNative observed stored

/-- The four public spender coordinates come from the two ciphertext points
in the same trace used by the final escrow constraint. -/
theorem burnFrom_spender_outputs (ctx : EvalContext) (env values finalEnv : EvalEnv)
    (one two : Nat × Nat)
    (success : burnFromEntry.circuit.run ctx env = .ok values)
    (trace : extend ctx limitSteps env = .ok finalEnv)
    (oneAt : finalEnv.lookup "$helper30" = some (.jubjubPoint one.1 one.2))
    (twoAt : finalEnv.lookup "$helper31" = some (.jubjubPoint two.1 two.2)) :
    values.lookup "result.nextSpenderC1X" = some (.native one.1) ∧
    values.lookup "result.nextSpenderC1Y" = some (.native one.2) ∧
    values.lookup "result.nextSpenderC2X" = some (.native two.1) ∧
    values.lookup "result.nextSpenderC2Y" = some (.native two.2) := by
  have evaluated := outputs_ok success
  rw [spender_shape] at evaluated
  obtain ⟨_, _, _, tail1, rfl⟩ := head_ok evaluated
  obtain ⟨_, _, _, tail2, rfl⟩ := head_ok tail1
  obtain ⟨a, _, ha, tail3, rfl⟩ := head_ok tail2
  obtain ⟨b, _, hb, tail4, rfl⟩ := head_ok tail3
  obtain ⟨c, _, hc, tail5, rfl⟩ := head_ok tail4
  obtain ⟨d, _, hd, _, rfl⟩ := head_ok tail5
  have first := ha
  change (wrapTrace spenderSteps (.ref "$helper43" : Expr .native)).eval ctx env = .ok a at first
  rw [eval_wrap] at first
  obtain ⟨result, full, _⟩ := bind_ok first
  have run := full
  unfold spenderSteps at run
  rw [extend_append, trace] at run
  change extend ctx (keyReveals ++ (spenderReveals ++ ownerReveals)) finalEnv = .ok result at run
  rw [extend_append] at run
  obtain ⟨base, before, run⟩ := bind_ok run
  rw [extend_append] at run
  obtain ⟨projected, reveals, finish⟩ := bind_ok run
  obtain ⟨p, q, r, s⟩ := spender_coordinates one two
    ((unshadowed "$helper30" (by with_unfolding_all rfl) before).trans oneAt)
    ((unshadowed "$helper31" (by with_unfolding_all rfl) before).trans twoAt) reveals
  have aEq := spender_read full ha
    ((unshadowed "$helper43" (by with_unfolding_all rfl) finish).trans p)
  have bEq := spender_read full hb
    ((unshadowed "$helper44" (by with_unfolding_all rfl) finish).trans q)
  have cEq := spender_read full hc
    ((unshadowed "$helper45" (by with_unfolding_all rfl) finish).trans r)
  have dEq := spender_read full hd
    ((unshadowed "$helper46" (by with_unfolding_all rfl) finish).trans s)
  subst a b c d
  exact ⟨rfl, rfl, rfl, rfl⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom
