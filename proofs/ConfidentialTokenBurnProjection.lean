import proofs.ConfidentialTokenBurnSupply
import proofs.ConfidentialTokenTransferConservation

namespace OpenZeppelinPort.ConfidentialTokenBurn

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem debit_constraint_exists : 3 < debitBalance.constraints.length := by
  unfold debitBalance
  decide +kernel

/-- The let-chain shared by the debit constraints and the six projected outputs. -/
def burnSteps : List Step :=
  stepsFuel 128 (debitBalance.constraints[3]'debit_constraint_exists)

private def projectionSteps : List Step := [
  ⟨"$helper31", .native, reveal 233 27 (.jubjubCoordinate (.ref "$helper19") 0)⟩,
  ⟨"$helper32", .native, reveal 234 27 (.jubjubCoordinate (.ref "$helper19") 1)⟩,
  ⟨"$helper33", .native, reveal 235 30 (.jubjubCoordinate (.ref "$helper27") 0)⟩,
  ⟨"$helper34", .native, reveal 236 30 (.jubjubCoordinate (.ref "$helper27") 1)⟩,
  ⟨"$helper35", .native, reveal 237 30 (.jubjubCoordinate (.ref "$helper28") 0)⟩,
  ⟨"$helper36", .native, reveal 238 30 (.jubjubCoordinate (.ref "$helper28") 1)⟩]

private def projected (name slot : String) : Output :=
  ⟨name, .native, wrapTrace (burnSteps ++ projectionSteps) (.ref slot),
    ⟨"examples/openzeppelin/ConfidentialToken.lean", 193, 1⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem output_shape : burnEntry.circuit.outputs =
    [projected "result.keyX" "$helper31", projected "result.keyY" "$helper32",
     projected "result.nextC1X" "$helper33", projected "result.nextC1Y" "$helper34",
     projected "result.nextC2X" "$helper35", projected "result.nextC2Y" "$helper36"] := by
  have source : burnEntry.circuit = debitBalance := by
    unfold burnEntry
    with_unfolding_all rfl
  rw [source]
  unfold projected burnSteps debitBalance projectionSteps reveal
  with_unfolding_all rfl

private theorem projection_values (ctx : EvalContext) (base result : EvalEnv)
    (key next1 next2 : Nat × Nat)
    (keyAt : base.lookup "$helper19" = some (.jubjubPoint key.1 key.2))
    (one : base.lookup "$helper27" = some (.jubjubPoint next1.1 next1.2))
    (two : base.lookup "$helper28" = some (.jubjubPoint next2.1 next2.2))
    (run : extend ctx projectionSteps base = .ok result) :
    result.lookup "$helper31" = some (.native key.1) ∧
    result.lookup "$helper32" = some (.native key.2) ∧
    result.lookup "$helper33" = some (.native next1.1) ∧
    result.lookup "$helper34" = some (.native next1.2) ∧
    result.lookup "$helper35" = some (.native next2.1) ∧
    result.lookup "$helper36" = some (.native next2.2) := by
  unfold projectionSteps at run
  obtain ⟨a, ha, run⟩ := extendCons run
  obtain ⟨b, hb, run⟩ := extendCons run
  obtain ⟨c, hc, run⟩ := extendCons run
  obtain ⟨d, hd, run⟩ := extendCons run
  obtain ⟨e, he, run⟩ := extendCons run
  obtain ⟨f, hf, run⟩ := extendCons run
  have aEq := coord_ok ha keyAt
  have bEq := coord_ok (p := key) hb (by simpa [List.lookup_cons] using keyAt)
  have cEq := coord_ok (p := next1) hc (by simpa [List.lookup_cons] using one)
  have dEq := coord_ok (p := next1) hd (by simpa [List.lookup_cons] using one)
  have eEq := coord_ok (p := next2) he (by simpa [List.lookup_cons] using two)
  have fEq := coord_ok (p := next2) hf (by simpa [List.lookup_cons] using two)
  simp at aEq bEq cEq dEq eEq fEq
  rw [extend] at run
  cases run
  simp [List.lookup_cons, Value.pack, aEq, bEq, cEq, dEq, eEq, fEq]

private theorem read_projection {ctx : EvalContext} {env result : EvalEnv}
    {name slot : String} {x y : Nat}
    (full : extend ctx (burnSteps ++ projectionSteps) env = .ok result)
    (observed : (projected name slot).value.eval ctx env = .ok x)
    (stored : result.lookup slot = some (.native y)) : x = y := by
  change (wrapTrace (burnSteps ++ projectionSteps) (.ref slot : Expr .native)).eval ctx env =
    .ok x at observed
  rw [eval_wrap, full] at observed
  exact refNative observed stored

/-- Every successful debit circuit reveals the checked key and both updated
ciphertext points as the exact six coordinates consumed by the burn effects. -/
theorem burn_projections (ctx : EvalContext) (env values base : EvalEnv)
    (key next1 next2 : Nat × Nat)
    (run : burnEntry.circuit.run ctx env = .ok values)
    (steps : extend ctx burnSteps env = .ok base)
    (keyAt : base.lookup "$helper19" = some (.jubjubPoint key.1 key.2))
    (one : base.lookup "$helper27" = some (.jubjubPoint next1.1 next1.2))
    (two : base.lookup "$helper28" = some (.jubjubPoint next2.1 next2.2)) :
    values.lookup "result.keyX" = some (.native key.1) ∧
    values.lookup "result.keyY" = some (.native key.2) ∧
    values.lookup "result.nextC1X" = some (.native next1.1) ∧
    values.lookup "result.nextC1Y" = some (.native next1.2) ∧
    values.lookup "result.nextC2X" = some (.native next2.1) ∧
    values.lookup "result.nextC2Y" = some (.native next2.2) := by
  have evaluated := outputs_ok run
  rw [output_shape] at evaluated
  obtain ⟨a, _, ha, tail1, rfl⟩ := head_ok evaluated
  obtain ⟨b, _, hb, tail2, rfl⟩ := head_ok tail1
  obtain ⟨c, _, hc, tail3, rfl⟩ := head_ok tail2
  obtain ⟨d, _, hd, tail4, rfl⟩ := head_ok tail3
  obtain ⟨e, _, he, tail5, rfl⟩ := head_ok tail4
  obtain ⟨f, _, hf, _, rfl⟩ := head_ok tail5
  have first := ha
  change (wrapTrace (burnSteps ++ projectionSteps) (.ref "$helper31" : Expr .native)).eval
    ctx env = .ok a at first
  rw [eval_wrap] at first
  obtain ⟨result, full, _⟩ := bind_ok first
  have projectedRun := full
  rw [ConfidentialTokenMintBalanceConstruction.extend_append, steps] at projectedRun
  obtain ⟨p, q, r, s, t, u⟩ := projection_values ctx base result key next1 next2
    keyAt one two projectedRun
  have aEq := read_projection full ha p
  have bEq := read_projection full hb q
  have cEq := read_projection full hc r
  have dEq := read_projection full hd s
  have eEq := read_projection full he t
  have fEq := read_projection full hf u
  subst a
  subst b
  subst c
  subst d
  subst e
  subst f
  simp [projected, List.lookup_cons, Value.pack]

end OpenZeppelinPort.ConfidentialTokenBurn
