import proofs.ConfidentialTokenBurnFromLimit
import proofs.ConfidentialTokenEscrowMemo
import proofs.ConfidentialTokenApproveMemoOutputs

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenMintBalanceConstruction (extend_append)
open ConfidentialTokenEscrowMemo (memoSteps MemoWitness memo_trace)
open ConfidentialTokenApprove (add_native_ok)
open ConfidentialTokenOutputFrame (output_names)

variable {ctx : EvalContext}

private def memoPrefix := limitSteps.take 32
private def ownerMask :=
  memoSteps "$helper3" "$helper29" "$helper34" "$helper35" "$helper36" "$helper37"
private def ownerInput : Step := ⟨"$helper3", .jubjubPoint, .ref "ownerPk"⟩

private theorem prefix_shape :
    limitSteps = memoPrefix ++ limitSteps.drop 32 ∧
    memoPrefix = limitSteps.take 3 ++ (ownerInput :: ((limitSteps.drop 4).take 24 ++ ownerMask)) := by
  constructor
  · exact (List.take_append_drop _ _).symm
  · with_unfolding_all rfl

private theorem prefix_result (laws : ConfidentialTokenMintOracles.Laws ctx)
    {env finalEnv : EvalEnv} {remaining : Nat}
    (trace : extend ctx limitSteps env = .ok finalEnv)
    (stored : finalEnv.lookup "$helper23" = some (.uint uint128Max remaining)) :
    ∃ base pk p pad,
      extend ctx memoPrefix env = .ok base ∧
      env.lookup "ownerPk" = some (.jubjubPoint pk.1 pk.2) ∧
      base.lookup "$helper23" = some (.uint uint128Max remaining) ∧
      base.lookup "$helper34" = some (.jubjubPoint p.1 p.2) ∧
      base.lookup "$helper37" = some (.native pad) ∧ MemoWitness ctx pk p pad := by
  rw [prefix_shape.1, extend_append] at trace
  obtain ⟨base, common, rest⟩ := bind_ok trace
  have first := common
  rw [prefix_shape.2, extend_append] at first
  obtain ⟨_, start, steps⟩ := bind_ok first
  obtain ⟨pk, keyRead, steps⟩ := extendCons steps
  rw [extend_append] at steps
  obtain ⟨_, middle, mask⟩ := bind_ok steps
  have key := (unshadowed "ownerPk" (by with_unfolding_all rfl) start).symm.trans
    (ref_ok keyRead)
  obtain ⟨p, pad, pointAt, padAt, observed⟩ := memo_trace laws
    "$helper3" "$helper29" "$helper34" "$helper35" "$helper36" "$helper37" (by decide)
    (pk := pk) ((unshadowed "$helper3" (by with_unfolding_all rfl) middle).trans rfl) mask
  exact ⟨base, pk, p, pad, common, key,
    (unshadowed "$helper23" (by with_unfolding_all rfl) rest).symm.trans stored,
    pointAt, padAt, observed⟩

private def otherOutputs :=
  ((stepsFuel 128 (burnFromEscrow.outputs[10]'(by decide)).value).drop 32).take 12

private def pointReveals : List Step := [
  ⟨"$helper51", .native, reveal 488 42 (.jubjubCoordinate (.ref "$helper34") 0)⟩,
  ⟨"$helper52", .native, reveal 489 42 (.jubjubCoordinate (.ref "$helper34") 1)⟩]

private def pointSteps := memoPrefix ++ (otherOutputs ++ pointReveals)

private def masked : Step :=
  ⟨"$helper38", .native, .add (.cast .native (.ref "$helper23" : Expr (.uint uint128Max)))
    (.ref "$helper37")⟩

private def amountSteps := memoPrefix ++ (masked :: ((otherOutputs ++ pointReveals) ++
  [⟨"$helper53", .native, reveal 490 38 (.ref "$helper38")⟩]))

private def projectedMemo (name slot : String) (steps : List Step) : Output :=
  ⟨name, .native, wrapTrace steps (.ref slot),
    ⟨"examples/openzeppelin/ConfidentialToken.lean", 423, 1⟩⟩

private def earlier := burnFromEntry.circuit.outputs.take 10
private def memoOutputs := [
  projectedMemo "result.ownerMemoEphemeralX" "$helper51" pointSteps,
  projectedMemo "result.ownerMemoEphemeralY" "$helper52" pointSteps,
  projectedMemo "result.ownerMemoAmount" "$helper53" amountSteps]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem memo_shape : burnFromEntry.circuit.outputs = earlier ++ memoOutputs := by
  with_unfolding_all rfl

private theorem point_outputs {env base : EvalEnv} {p : Nat × Nat} {x y : Nat}
    (common : extend ctx memoPrefix env = .ok base)
    (pointAt : base.lookup "$helper34" = some (.jubjubPoint p.1 p.2))
    (xRun : (wrapTrace pointSteps (.ref "$helper51" : Expr .native)).eval ctx env = .ok x)
    (yRun : (wrapTrace pointSteps (.ref "$helper52" : Expr .native)).eval ctx env = .ok y) :
    x = p.1 ∧ y = p.2 := by
  rw [eval_wrap] at xRun yRun
  obtain ⟨result, full, rx⟩ := bind_ok xRun
  rw [full] at yRun
  unfold pointSteps at full
  rw [extend_append, common] at full
  change extend ctx (otherOutputs ++ pointReveals) base = .ok result at full
  rw [extend_append] at full
  obtain ⟨_, before, reveals⟩ := bind_ok full
  have key := (unshadowed "$helper34" (by with_unfolding_all rfl) before).trans pointAt
  unfold pointReveals at reveals
  obtain ⟨a, xAt, reveals⟩ := extendCons reveals
  obtain ⟨b, yAt, reveals⟩ := extendCons reveals
  rw [extend] at reveals
  cases reveals
  exact ⟨(refNative (y := a) rx rfl).trans (coord_ok xAt key),
    (refNative (y := b) yRun rfl).trans (coord_ok (p := p) yAt
      (by simpa [List.lookup_cons] using key))⟩

private theorem amount_output {env base : EvalEnv} {remaining pad amount : Nat}
    (common : extend ctx memoPrefix env = .ok base)
    (stored : base.lookup "$helper23" = some (.uint uint128Max remaining))
    (padAt : base.lookup "$helper37" = some (.native pad))
    (result : (wrapTrace amountSteps (.ref "$helper53" : Expr .native)).eval ctx env = .ok amount) :
    amount = (remaining + pad) % ctx.modulus := by
  rw [eval_wrap] at result
  obtain ⟨finalEnv, full, exported⟩ := bind_ok result
  unfold amountSteps at full
  rw [extend_append, common] at full
  obtain ⟨sum, computed, rest⟩ := extendCons full
  obtain ⟨n, m, castRun, maskRun, eq⟩ := add_native_ok computed
  rw [valueCast castRun stored, refNative maskRun padAt] at eq
  rw [extend_append] at rest
  obtain ⟨_, middle, revealStep⟩ := bind_ok rest
  have found := unshadowed "$helper38" (by with_unfolding_all rfl) middle
  obtain ⟨v, revealed, doneRun⟩ := extendCons revealStep
  rw [extend] at doneRun
  cases doneRun
  rw [reveal, disclose_evaluation] at revealed
  exact (refNative (y := v) exported rfl).trans
    ((refNative (y := sum) revealed (found.trans rfl)).trans eq)

theorem memo_from_prefix {env values base : EvalEnv} {p : Nat × Nat} {remaining pad : Nat}
    (success : burnFromEntry.circuit.run ctx env = .ok values)
    (common : extend ctx (limitSteps.take 32) env = .ok base)
    (stored : base.lookup "$helper23" = some (.uint uint128Max remaining))
    (pointAt : base.lookup "$helper34" = some (.jubjubPoint p.1 p.2))
    (padAt : base.lookup "$helper37" = some (.native pad)) :
    values.lookup "result.ownerMemoEphemeralX" = some (.native p.1) ∧
    values.lookup "result.ownerMemoEphemeralY" = some (.native p.2) ∧
    values.lookup "result.ownerMemoAmount" = some (.native ((remaining + pad) % ctx.modulus)) := by
  have evaluated := outputs_ok success
  rw [memo_shape, evalOutputs, List.mapM_append] at evaluated
  obtain ⟨prior, preceding, rest⟩ := bind_ok evaluated
  obtain ⟨_, projected, finished⟩ := bind_ok rest
  cases finished
  have names := output_names ctx env prior earlier preceding
  have noMatch (name : String) (unused : name ∉ earlier.map Output.name) :
      prior.lookup name = none := by
    apply List.lookup_eq_none_iff.mpr
    intro pair mem
    apply bne_iff_ne.mpr
    intro eq
    rw [← names] at unused
    exact unused (List.mem_map.mpr ⟨pair, mem, eq.symm⟩)
  change evalOutputs ctx env memoOutputs = _ at projected
  unfold memoOutputs at projected
  obtain ⟨x, _, xRun, tail, rfl⟩ := head_ok projected
  obtain ⟨y, _, yRun, last, rfl⟩ := head_ok tail
  obtain ⟨z, _, zRun, _, rfl⟩ := head_ok last
  obtain ⟨hx, hy⟩ := point_outputs common pointAt xRun yRun
  have hz := amount_output common stored padAt zRun
  subst x y z
  refine ⟨?_, ?_, ?_⟩
  all_goals rw [List.lookup_append, noMatch _ (by decide)]; rfl

/-- The amount output alone evaluates the masked sum. Its trace and both
coordinate traces share the checked subtraction and the owner mask. -/
theorem burnFrom_memo_outputs (laws : ConfidentialTokenMintOracles.Laws ctx)
    (env values : EvalEnv) (success : burnFromEntry.circuit.run ctx env = .ok values) :
    ∃ amount value pk p pad,
      env.lookup "$helper18" = some (.uint (2 ^ 248 - 1) amount) ∧
      env.lookup "value" = some (.uint uint128Max value) ∧
      env.lookup "ownerPk" = some (.jubjubPoint pk.1 pk.2) ∧
      values.lookup "result.ownerMemoEphemeralX" = some (.native p.1) ∧
      values.lookup "result.ownerMemoEphemeralY" = some (.native p.2) ∧
      values.lookup "result.ownerMemoAmount" =
        some (.native ((amount - value + pad) % ctx.modulus)) ∧
      MemoWitness ctx pk p pad := by
  obtain ⟨amount, value, finalEnv, wide, requested, _, _, trace, stored, _⟩ :=
    burnFrom_witness_limit ctx env values success
  obtain ⟨base, pk, p, pad, common, owner, remaining, pointAt, padAt, observed⟩ :=
    prefix_result laws trace stored
  obtain ⟨x,y,z⟩ := memo_from_prefix (p := p) success common remaining pointAt padAt
  exact ⟨amount, value, pk, p, pad, wide, requested, owner, x, y, z, observed⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom
