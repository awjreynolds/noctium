import proofs.ConfidentialTokenBurnFromLimit

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenMintBalanceConstruction (extend_append)

private def outputTrace := stepsFuel 128 (burnFromEscrow.outputs[2]'(by decide)).value
private def keyReveals := (outputTrace.drop 34).take 2
private def ownerAndMemo := outputTrace.drop 40

private def spenderReveals : List Step := [
  ⟨"$helper43", .native, reveal 480 37 (.jubjubCoordinate (.ref "$helper30") 0)⟩,
  ⟨"$helper44", .native, reveal 481 37 (.jubjubCoordinate (.ref "$helper30") 1)⟩,
  ⟨"$helper45", .native, reveal 482 37 (.jubjubCoordinate (.ref "$helper31") 0)⟩,
  ⟨"$helper46", .native, reveal 483 37 (.jubjubCoordinate (.ref "$helper31") 1)⟩]

private def outputSteps := limitSteps ++ (keyReveals ++ (spenderReveals ++ ownerAndMemo))

private def escrowOutput (name slot : String) : Output :=
  ⟨name, .native, wrapTrace outputSteps (.ref slot),
    ⟨"examples/openzeppelin/ConfidentialToken.lean", 423, 1⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem output_shape : burnFromEntry.circuit.outputs =
    escrowOutput "result.spenderKeyX" "$helper41" ::
    escrowOutput "result.spenderKeyY" "$helper42" ::
    escrowOutput "result.nextSpenderC1X" "$helper43" ::
    escrowOutput "result.nextSpenderC1Y" "$helper44" ::
    escrowOutput "result.nextSpenderC2X" "$helper45" ::
    escrowOutput "result.nextSpenderC2Y" "$helper46" ::
    escrowOutput "result.nextOwnerC1X" "$helper47" ::
    escrowOutput "result.nextOwnerC1Y" "$helper48" ::
    escrowOutput "result.nextOwnerC2X" "$helper49" ::
    escrowOutput "result.nextOwnerC2Y" "$helper50" ::
    burnFromEntry.circuit.outputs.drop 10 := by
  have source : burnFromEntry.circuit = burnFromEscrow := by
    unfold burnFromEntry
    with_unfolding_all rfl
  rw [source]
  unfold escrowOutput outputSteps keyReveals spenderReveals ownerAndMemo outputTrace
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

private theorem output_read {ctx : EvalContext} {env result : EvalEnv}
    {name slot : String} {x y : Nat}
    (full : extend ctx outputSteps env = .ok result)
    (observed : (escrowOutput name slot).value.eval ctx env = .ok x)
    (stored : result.lookup slot = some (.native y)) : x = y := by
  change (wrapTrace outputSteps (.ref slot : Expr .native)).eval ctx env = .ok x at observed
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
  rw [output_shape] at evaluated
  obtain ⟨_, _, _, tail1, rfl⟩ := head_ok evaluated
  obtain ⟨_, _, _, tail2, rfl⟩ := head_ok tail1
  obtain ⟨a, _, ha, tail3, rfl⟩ := head_ok tail2
  obtain ⟨b, _, hb, tail4, rfl⟩ := head_ok tail3
  obtain ⟨c, _, hc, tail5, rfl⟩ := head_ok tail4
  obtain ⟨d, _, hd, _, rfl⟩ := head_ok tail5
  have first := ha
  change (wrapTrace outputSteps (.ref "$helper43" : Expr .native)).eval ctx env = .ok a at first
  rw [eval_wrap] at first
  obtain ⟨result, full, _⟩ := bind_ok first
  have run := full
  unfold outputSteps at run
  rw [extend_append, trace] at run
  change extend ctx (keyReveals ++ (spenderReveals ++ ownerAndMemo)) finalEnv = .ok result at run
  rw [extend_append] at run
  obtain ⟨base, before, run⟩ := bind_ok run
  rw [extend_append] at run
  obtain ⟨projected, reveals, finish⟩ := bind_ok run
  obtain ⟨p, q, r, s⟩ := spender_coordinates one two
    ((unshadowed "$helper30" (by with_unfolding_all rfl) before).trans oneAt)
    ((unshadowed "$helper31" (by with_unfolding_all rfl) before).trans twoAt) reveals
  have aEq := output_read full ha
    ((unshadowed "$helper43" (by with_unfolding_all rfl) finish).trans p)
  have bEq := output_read full hb
    ((unshadowed "$helper44" (by with_unfolding_all rfl) finish).trans q)
  have cEq := output_read full hc
    ((unshadowed "$helper45" (by with_unfolding_all rfl) finish).trans r)
  have dEq := output_read full hd
    ((unshadowed "$helper46" (by with_unfolding_all rfl) finish).trans s)
  subst a b c d
  exact ⟨rfl, rfl, rfl, rfl⟩

private def ownerReveals : List Step := [
  ⟨"$helper47", .native, reveal 484 35 (.jubjubCoordinate (.ref "$helper32") 0)⟩,
  ⟨"$helper48", .native, reveal 485 35 (.jubjubCoordinate (.ref "$helper32") 1)⟩,
  ⟨"$helper49", .native, reveal 486 35 (.jubjubCoordinate (.ref "$helper33") 0)⟩,
  ⟨"$helper50", .native, reveal 487 35 (.jubjubCoordinate (.ref "$helper33") 1)⟩]

private def beforeOwner := outputTrace.drop 34 |>.take 6
private def memoReveals := outputTrace.drop 44

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem owner_split :
    outputSteps = limitSteps ++ (beforeOwner ++ (ownerReveals ++ memoReveals)) := by
  unfold outputSteps keyReveals spenderReveals ownerAndMemo beforeOwner ownerReveals
    memoReveals outputTrace burnFromEscrow reveal
  with_unfolding_all rfl

private theorem owner_coordinates {ctx : EvalContext} {base result : EvalEnv}
    (one two : Nat × Nat)
    (oneAt : base.lookup "$helper32" = some (.jubjubPoint one.1 one.2))
    (twoAt : base.lookup "$helper33" = some (.jubjubPoint two.1 two.2))
    (run : extend ctx ownerReveals base = .ok result) :
    result.lookup "$helper47" = some (.native one.1) ∧
    result.lookup "$helper48" = some (.native one.2) ∧
    result.lookup "$helper49" = some (.native two.1) ∧
    result.lookup "$helper50" = some (.native two.2) := by
  unfold ownerReveals at run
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

/-- Owner coordinates use the owner update in the same checked trace.
The last three outputs belong to the separately masked memo. -/
theorem burnFrom_owner_outputs (ctx : EvalContext) (env values finalEnv : EvalEnv)
    (one two : Nat × Nat)
    (success : burnFromEntry.circuit.run ctx env = .ok values)
    (trace : extend ctx limitSteps env = .ok finalEnv)
    (oneAt : finalEnv.lookup "$helper32" = some (.jubjubPoint one.1 one.2))
    (twoAt : finalEnv.lookup "$helper33" = some (.jubjubPoint two.1 two.2)) :
    values.lookup "result.nextOwnerC1X" = some (.native one.1) ∧
    values.lookup "result.nextOwnerC1Y" = some (.native one.2) ∧
    values.lookup "result.nextOwnerC2X" = some (.native two.1) ∧
    values.lookup "result.nextOwnerC2Y" = some (.native two.2) := by
  have evaluated := outputs_ok success
  rw [output_shape] at evaluated
  obtain ⟨_, _, _, tail1, rfl⟩ := head_ok evaluated
  obtain ⟨_, _, _, tail2, rfl⟩ := head_ok tail1
  obtain ⟨_, _, _, rest1, rfl⟩ := head_ok tail2
  obtain ⟨_, _, _, rest2, rfl⟩ := head_ok rest1
  obtain ⟨_, _, _, rest3, rfl⟩ := head_ok rest2
  obtain ⟨_, _, _, rest4, rfl⟩ := head_ok rest3
  obtain ⟨a, _, ha, tail3, rfl⟩ := head_ok rest4
  obtain ⟨b, _, hb, tail4, rfl⟩ := head_ok tail3
  obtain ⟨c, _, hc, tail5, rfl⟩ := head_ok tail4
  obtain ⟨d, _, hd, _, rfl⟩ := head_ok tail5
  have first := ha
  change (wrapTrace outputSteps (.ref "$helper47" : Expr .native)).eval ctx env = .ok a at first
  rw [eval_wrap] at first
  obtain ⟨result, full, _⟩ := bind_ok first
  have run := full
  rw [owner_split] at run
  rw [extend_append, trace] at run
  change extend ctx (beforeOwner ++ (ownerReveals ++ memoReveals)) finalEnv = .ok result at run
  rw [extend_append] at run
  obtain ⟨base, before, run⟩ := bind_ok run
  rw [extend_append] at run
  obtain ⟨projected, reveals, finish⟩ := bind_ok run
  obtain ⟨p, q, r, s⟩ := owner_coordinates one two
    ((unshadowed "$helper32" (by with_unfolding_all rfl) before).trans oneAt)
    ((unshadowed "$helper33" (by with_unfolding_all rfl) before).trans twoAt) reveals
  have aEq := output_read full ha
    ((unshadowed "$helper47" (by with_unfolding_all rfl) finish).trans p)
  have bEq := output_read full hb
    ((unshadowed "$helper48" (by with_unfolding_all rfl) finish).trans q)
  have cEq := output_read full hc
    ((unshadowed "$helper49" (by with_unfolding_all rfl) finish).trans r)
  have dEq := output_read full hd
    ((unshadowed "$helper50" (by with_unfolding_all rfl) finish).trans s)
  subst a b c d
  exact ⟨rfl, rfl, rfl, rfl⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom
