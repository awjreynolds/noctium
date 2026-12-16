import proofs.ConfidentialTokenBurnFromOperation

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace

private def limitTrace := stepsFuel 128 (burnFromEscrow.constraints[2]'(by decide))
def limitTail := tailFuel 128 (burnFromEscrow.constraints[2]'(by decide))

private def readAndSubtract : List Step := [
  ⟨"$helper19", .uint (2 ^ 248 - 1), .ref "$helper18"⟩,
  ⟨"$helper20", .uint uint128Max, .cast (.uint uint128Max)
    (.ref "$helper19" : Expr (.uint (2 ^ 248 - 1)))⟩,
  ⟨"$helper22", .bytes 32, .ref "$helper21"⟩,
  ⟨"$helper23", .uint uint128Max, .usub (n := uint128Max) (.ref "$helper20") (.ref "$helper2")⟩]

def limitSteps :=
  limitTrace.take 2 ++ (⟨"$helper2", .uint uint128Max, .ref "value"⟩ ::
    ((limitTrace.drop 3).take 11 ++ (readAndSubtract ++ limitTrace.drop 18)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem limit_shape :
    burnFromEntry.circuit.constraints.drop 2 = [wrapTrace limitSteps limitTail] := by
  have source : burnFromEntry.circuit = burnFromEscrow := by
    unfold burnFromEntry
    with_unfolding_all rfl
  rw [source]
  unfold limitSteps limitTail limitTrace readAndSubtract burnFromEscrow
  with_unfolding_all rfl

private theorem narrow {ctx : EvalContext} {env : EvalEnv} {amount n : Nat}
    (input : env.lookup "$helper19" = some (.uint (2 ^ 248 - 1) amount))
    (evaluated : (Expr.cast (.uint uint128Max)
      (.ref "$helper19" : Expr (.uint (2 ^ 248 - 1)))).eval ctx env = .ok n) :
    n = amount ∧ amount ≤ uint128Max := by
  rw [Expr.eval.eq_72] at evaluated
  simp only [Ty.isBytes, Ty.isJubjub, Ty.isForeign, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte] at evaluated
  obtain ⟨a, ha, evaluated⟩ := bind_ok evaluated
  have eq := (Value.uint.inj (Option.some.inj ((ref_wide_ok ha).symm.trans input))).2
  subst a
  change (if (uint128Max ≤ ScalarPolicy.maxUint && amount ≤ uint128Max &&
      amount < ctx.modulus) then Except.ok amount
    else Except.error "scalar conversion exceeds unsigned bound") =
      (.ok n : Except String Nat) at evaluated
  split at evaluated <;> try contradiction
  next good =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at good
    exact ⟨(Except.ok.inj evaluated).symm, good.1.2⟩

private theorem debit {ctx : EvalContext} {env : EvalEnv} {amount value result : Nat}
    (available : env.lookup "$helper20" = some (.uint uint128Max amount))
    (requested : env.lookup "$helper2" = some (.uint uint128Max value))
    (run : (Expr.usub (m := uint128Max) (n := uint128Max) (.ref "$helper20") (.ref "$helper2")).eval ctx env =
      .ok result) : value ≤ amount ∧ result = amount - value := by
  rw [Expr.eval.eq_71] at run
  obtain ⟨a, ha, run⟩ := bind_ok run
  obtain ⟨b, hb, run⟩ := bind_ok run
  have eqA := (Value.uint.inj (Option.some.inj ((ref_ok ha).symm.trans available))).2
  have eqB := (Value.uint.inj (Option.some.inj ((ref_ok hb).symm.trans requested))).2
  subst a b
  by_cases tooMuch : amount < value
  · simp [tooMuch, Bind.bind, Except.bind] at run
  refine ⟨Nat.le_of_not_gt tooMuch, ?_⟩
  simp only [tooMuch, ↓reduceIte] at run
  change (if (uint128Max ≤ ScalarPolicy.maxUint && amount - value ≤ uint128Max &&
      amount - value < ctx.modulus) then Except.ok (amount - value)
    else Except.error "scalar conversion exceeds unsigned bound") =
      (.ok result : Except String Nat) at run
  split at run <;> first | contradiction | exact (Except.ok.inj run).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Recover the original witness, the original requested value and the
actual subtraction from the final escrow decryption constraint. -/
theorem burnFrom_witness_limit (ctx : EvalContext) (env values : EvalEnv)
    (success : burnFromEntry.circuit.run ctx env = .ok values) :
    ∃ amount value finalEnv,
      env.lookup "$helper18" = some (.uint (2 ^ 248 - 1) amount) ∧
      env.lookup "value" = some (.uint uint128Max value) ∧
      amount ≤ uint128Max ∧ value ≤ amount ∧
      extend ctx limitSteps env = .ok finalEnv ∧
      finalEnv.lookup "$helper23" = some (.uint uint128Max (amount - value)) ∧
      limitTail.eval ctx finalEnv = .ok Bool.true := by
  have constraints := constraints_drop _ 2 (constraints_run success)
  rw [limit_shape] at constraints
  have checked := (constraint_cons constraints).1
  rw [eval_wrap] at checked
  obtain ⟨finalEnv, trace, satisfied⟩ := bind_ok checked
  have steps := trace
  unfold limitSteps at steps
  rw [ConfidentialTokenMintBalanceConstruction.extend_append] at steps
  obtain ⟨start, first, steps⟩ := bind_ok steps
  obtain ⟨value, request, steps⟩ := extendCons steps
  rw [ConfidentialTokenMintBalanceConstruction.extend_append] at steps
  obtain ⟨base, middle, steps⟩ := bind_ok steps
  rw [ConfidentialTokenMintBalanceConstruction.extend_append] at steps
  obtain ⟨result, arithmetic, rest⟩ := bind_ok steps
  unfold readAndSubtract at arithmetic
  obtain ⟨amount, original, arithmetic⟩ := extendCons arithmetic
  obtain ⟨n, narrowed, arithmetic⟩ := extendCons arithmetic
  obtain ⟨seed, _, arithmetic⟩ := extendCons arithmetic
  obtain ⟨remainder, subtraction, arithmetic⟩ := extendCons arithmetic
  rw [extend] at arithmetic
  cases arithmetic
  obtain ⟨rfl, fits⟩ := narrow rfl narrowed
  have requested := (unshadowed "value" (by with_unfolding_all rfl) first).symm.trans
    (ref_ok request)
  have amountInBase := ref_wide_ok original
  rw [unshadowed "$helper18" (by with_unfolding_all rfl) middle] at amountInBase
  change start.lookup "$helper18" = some (.uint (2 ^ 248 - 1) n) at amountInBase
  rw [unshadowed "$helper18" (by with_unfolding_all rfl) first] at amountInBase
  have copied : base.lookup "$helper2" = some (.uint uint128Max value) :=
    (unshadowed "$helper2" (by with_unfolding_all rfl) middle).trans rfl
  obtain ⟨enough, rfl⟩ := debit (amount := n) (value := value)
    (by rfl) (by simpa [List.lookup_cons] using copied) subtraction
  exact ⟨n, value, finalEnv, amountInBase, requested, fits, enough, trace,
    (unshadowed "$helper23" (by with_unfolding_all rfl) rest).trans rfl, satisfied⟩

/-- A successful delegated burn spends at most the supplied escrow witness.
The checked subtraction and the public supply write use the same amount.
Binding this witness to the entering ledger ciphertext needs a separate proof. -/
theorem burnFrom_checked_decrease (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState) (supply : Nat) (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    ∃ spender amount value finalEnv,
      SpenderBinding ctx env outputs state spender ∧
      env.lookup "$helper18" = some (.uint (2 ^ 248 - 1) amount) ∧
      env.lookup "value" = some (.uint uint128Max value) ∧
      value ≤ amount ∧ amount ≤ uint128Max ∧ value ≤ supply ∧
      extend ctx limitSteps env = .ok finalEnv ∧
      finalEnv.lookup "$helper23" = some (.uint uint128Max (amount - value)) ∧
      next.cells.lookup "totalSupply" = some (.uint uint128Max (supply - value)) ∧
      amount - (amount - value) = supply - (supply - value) := by
  obtain ⟨values, circuit⟩ := circuit_success run
  obtain ⟨amount, value, finalEnv, witnessAt, requested, fits, enough, trace, result, _⟩ :=
    burnFrom_witness_limit ctx env values circuit
  obtain ⟨spender, binding, valid, written, _⟩ := burnFrom_bound_supply ctx env outputs state next
    supply value modulus supplyCell requested supplyBound (Nat.le_trans enough fits) run
  exact ⟨spender, amount, value, finalEnv, binding, witnessAt, requested, enough, fits, valid,
    trace, result, written, by omega⟩

theorem escrow_overspend_no_successor (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (amount value : Nat)
    (witnessAt : env.lookup "$helper18" = some (.uint (2 ^ 248 - 1) amount))
    (requested : env.lookup "value" = some (.uint uint128Max value))
    (invalid : amount < value ∨ uint128Max < amount) :
    ¬ ∃ outputs next, burnFromEntry.run ctx env state = .ok (outputs, next) := by
  rintro ⟨outputs, next, run⟩
  obtain ⟨values, circuit⟩ := circuit_success run
  obtain ⟨_, _, _, wa, va, fits, enough, _⟩ := burnFrom_witness_limit ctx env values circuit
  cases Option.some.inj (wa.symm.trans witnessAt)
  cases Option.some.inj (va.symm.trans requested)
  exact invalid.elim (Nat.not_lt.mpr enough) (Nat.not_lt.mpr fits)

end OpenZeppelinPort.ConfidentialTokenBurnFrom
