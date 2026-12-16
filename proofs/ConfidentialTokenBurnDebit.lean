import proofs.ConfidentialTokenBurnSupply
import proofs.ConfidentialTokenTransferConservation

namespace OpenZeppelinPort.ConfidentialTokenBurn

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation TransferTrace

private def decryptExpr (first second : String) : Expr .jubjubPoint :=
  .jubjubAdd (.ref second) (.jubjubNeg (.jubjubMul (.ref first) (.ref "$helper18")))

private def encodingExpr (name : String) : Expr .jubjubPoint :=
  .jubjubMulGenerator (.jubjubScalarFromNative
    (.cast .native (.ref name : Expr (.uint (2 ^ 248 - 1)))))

/-- The shared let bindings in the two decryption constraints of debitBalance. -/
def debitSteps : List Step := [
  ⟨"$helper1", .uint uint128Max, .ref "value"⟩,
  ⟨"$helper2", .native, .ref "balanceC1X"⟩,
  ⟨"$helper3", .native, .ref "balanceC1Y"⟩,
  ⟨"$helper4", .native, .ref "balanceC2X"⟩,
  ⟨"$helper5", .native, .ref "balanceC2Y"⟩,
  ⟨"$helper7", .bytes 32, .ref "$helper6"⟩,
  ⟨"$helper9", .bytes 32, .ref "$helper8"⟩,
  ⟨"$helper11", .bytes 32, .ref "$helper10"⟩,
  ⟨"$helper15", .uint (2 ^ 248 - 1),
    .letE "$helper12" (.jubjubFromCoordinates (.ref "$helper2") (.ref "$helper3"))
      (.letE "$helper13" (.jubjubFromCoordinates (.ref "$helper4") (.ref "$helper5"))
        (.ref "$helper14"))⟩,
  ⟨"$helper16", .jubjubPoint, .jubjubFromCoordinates (.native 0) (.native 1)⟩,
  ⟨"$helper17", .bytes 32, .persistentHash32 (.ref "$helper7")⟩,
  ⟨"$helper18", .jubjubScalar, .jubjubScalarFromNative (.bytesField (.persistentHashVector32
    [.bytes32Literal ([69,108,71,97,109,97,108,58,115,101,99,114,101,116,84,111,83,99,
      97,108,97,114] ++ List.replicate 10 0), .ref "$helper9"]) 1)⟩,
  ⟨"$helper19", .jubjubPoint, .jubjubMulGenerator (.ref "$helper18")⟩,
  ⟨"$helper20", .jubjubPoint, .jubjubFromCoordinates (.ref "$helper2") (.ref "$helper3")⟩,
  ⟨"$helper21", .jubjubPoint, .jubjubFromCoordinates (.ref "$helper4") (.ref "$helper5")⟩,
  ⟨"$helper22", .uint (2 ^ 248 - 1), .usub (.ref "$helper15")
    (.cast (.uint (2 ^ 248 - 1)) (.ref "$helper1" : Expr (.uint uint128Max)))⟩,
  ⟨"$helper23", .native, .cast .native (.ref "$helper1" : Expr (.uint uint128Max))⟩,
  ⟨"$helper24", .jubjubPoint, .jubjubMulGenerator (.jubjubScalarFromNative (.ref "$helper23"))⟩,
  ⟨"$helper25", .bytes 32, .persistentHashVector32 [.ref "$helper11",
    .bytes32Literal ([100,101,98,105,116,95,98,97,108,97,110,99,101] ++ List.replicate 19 0)]⟩,
  ⟨"$helper26", .jubjubScalar, .jubjubScalarFromNative (.bytesField (.ref "$helper25" : Expr (.bytes 32)) 1)⟩,
  ⟨"$helper27", .jubjubPoint, .jubjubAdd (.ref "$helper20")
    (.jubjubNeg (.jubjubMulGenerator (.ref "$helper26")))⟩,
  ⟨"$helper28", .jubjubPoint, .jubjubAdd (.ref "$helper21")
    (.jubjubNeg (.jubjubAdd (.ref "$helper24") (.jubjubMul (.ref "$helper19") (.ref "$helper26"))))⟩,
  ⟨"$helper29", .jubjubPoint, decryptExpr "$helper27" "$helper28"⟩,
  ⟨"$helper30", .jubjubPoint, encodingExpr "$helper22"⟩]

private def enteringCheck : Expr .bool :=
  .eq (.eq (decryptExpr "$helper20" "$helper21") (encodingExpr "$helper15")) (.bool Bool.true)

private def leavingCheck : Expr .bool :=
  .eq (.eq (.ref "$helper29" : Expr .jubjubPoint) (.ref "$helper30")) (.bool Bool.true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem debit_constraints : burnEntry.circuit.constraints.drop 3 =
    [wrapTrace debitSteps enteringCheck, wrapTrace debitSteps leavingCheck] := by
  with_unfolding_all rfl

private theorem checks_pass {ctx : EvalContext} {env values : EvalEnv}
    (circuit : burnEntry.circuit.run ctx env = .ok values) :
    ∃ base, extend ctx debitSteps env = .ok base ∧
      enteringCheck.eval ctx base = .ok Bool.true ∧ leavingCheck.eval ctx base = .ok Bool.true := by
  have both := constraints_drop _ 3 (constraints_run circuit)
  rw [debit_constraints] at both
  obtain ⟨before, after⟩ := constraint_cons both
  have last := (constraint_cons after).1
  rw [eval_wrap] at before last
  obtain ⟨base, steps, first⟩ := bind_ok before
  rw [steps] at last
  exact ⟨base, steps, first, last⟩

theorem sub_amount {ctx : EvalContext} {env : EvalEnv} {available requested : String}
    {amount value result : Nat}
    (balance : env.lookup available = some (.uint (2 ^ 248 - 1) amount))
    (input : env.lookup requested = some (.uint uint128Max value))
    (run : (Expr.usub (m := 2 ^ 248 - 1) (.ref available)
      (.cast (.uint (2 ^ 248 - 1)) (.ref requested : Expr (.uint uint128Max)))).eval ctx env =
        .ok result) : value ≤ amount ∧ result = amount - value := by
  rw [Expr.eval.eq_71] at run
  obtain ⟨left, l, run⟩ := bind_ok run
  obtain ⟨right, r, run⟩ := bind_ok run
  have leq := (Value.uint.inj (Option.some.inj ((ref_wide_ok l).symm.trans balance))).2
  have req := cast_uint128_wide r input
  subst left right
  by_cases underflow : amount < value
  · simp [underflow, Bind.bind, Except.bind] at run
  refine ⟨Nat.le_of_not_gt underflow, ?_⟩
  simp only [underflow, ↓reduceIte] at run
  change (if (2 ^ 248 - 1 ≤ ScalarPolicy.maxUint && amount - value ≤ 2 ^ 248 - 1 &&
      amount - value < ctx.modulus) then Except.ok (amount - value)
    else Except.error "scalar conversion exceeds unsigned bound") =
      (.ok result : Except String Nat) at run
  split at run <;> first | contradiction | exact (Except.ok.inj run).symm

variable {G : Type} {ctx : EvalContext}

/-- Both burn circuits compare decryption with the same generator encoding.
Their key names and the conversion of the amount to a native field differ. -/
theorem decrypt_checked_points (model : TransferJubjubModel ctx G) (env amountEnv : EvalEnv)
    (a b keyName : String) (one two : Nat × Nat) (secret amount : Nat)
    (secretSmall : secret < Jubjub.scalarOrder) (small : amount < Jubjub.scalarOrder)
    (oneAt : env.lookup a = some (.jubjubPoint one.1 one.2))
    (twoAt : env.lookup b = some (.jubjubPoint two.1 two.2))
    (secretAt : env.lookup keyName = some (.jubjubScalar secret))
    (field : Expr .native)
    (convert : ∀ n, field.eval ctx amountEnv = .ok n → n = amount)
    (p : Nat × Nat)
    (pointRun : (Expr.jubjubAdd (.ref b)
      (.jubjubNeg (.jubjubMul (.ref a) (.ref keyName)))).eval ctx env = .ok p)
    (expected : (Expr.jubjubMulGenerator (.jubjubScalarFromNative field)).eval ctx amountEnv =
      .ok p) :
    model.base.decrypt secret one two = model.base.encode amount := by
  obtain ⟨q, opposite, qRead, negRead, add⟩ := add_ok pointRun
  obtain ⟨shared, mulRead, neg⟩ := neg_ok negRead
  obtain ⟨r, k, rRead, kRead, mul⟩ := mul_ok mulRead
  have qEq := refPoint (q := two) qRead twoAt
  have rEq := refPoint (q := one) rRead oneAt
  have kEq := refScalar kRead secretAt
  subst q r k
  obtain ⟨s, sRead, gen⟩ := mulGen_ok expected
  obtain ⟨native, nRead, reduced⟩ := scalar_ok sRead
  have nEq := convert native nRead
  subst native s
  rw [Nat.mod_eq_of_lt small] at gen
  change _ = model.base.group.scale amount model.base.generator
  rw [← model.base.generatorMul small gen, model.base.pointAdd add, model.pointNeg neg,
    model.base.pointMul secretSmall mul]
  rfl

private theorem decrypt_equality (model : TransferJubjubModel ctx G) (env amountEnv : EvalEnv)
    (a b name : String) (one two : Nat × Nat) (secret amount : Nat)
    (secretSmall : secret < Jubjub.scalarOrder) (amountSmall : amount < 2 ^ 248)
    (oneAt : env.lookup a = some (.jubjubPoint one.1 one.2))
    (twoAt : env.lookup b = some (.jubjubPoint two.1 two.2))
    (secretAt : env.lookup "$helper18" = some (.jubjubScalar secret))
    (amountAt : amountEnv.lookup name = some (.uint (2 ^ 248 - 1) amount))
    (p : Nat × Nat) (pointRun : (decryptExpr a b).eval ctx env = .ok p)
    (expected : (encodingExpr name).eval ctx amountEnv = .ok p) :
    model.base.decrypt secret one two = model.base.encode amount := by
  exact decrypt_checked_points model env amountEnv a b "$helper18" one two secret amount
    secretSmall (Nat.lt_trans amountSmall (by decide : 2 ^ 248 < Jubjub.scalarOrder))
    oneAt twoAt secretAt (.cast .native (.ref name : Expr (.uint (2 ^ 248 - 1))))
    (fun _ h => value_cast_wide_native h amountAt) p pointRun expected

/-- Both ciphertexts use one key. The private before-balance is read from
the actual witness input, and the burn amount is the same UInt128 used
in the checked subtraction. -/
structure DebitFacts (model : TransferJubjubModel ctx G) (env base : EvalEnv)
    (value amount secret : Nat) (key old1 old2 next1 next2 : Nat × Nat) : Prop where
  valueInput : env.lookup "value" = some (.uint uint128Max value)
  amountInput : env.lookup "$helper14" = some (.uint (2 ^ 248 - 1) amount)
  x1 : env.lookup "balanceC1X" = some (.native old1.1)
  y1 : env.lookup "balanceC1Y" = some (.native old1.2)
  x2 : env.lookup "balanceC2X" = some (.native old2.1)
  y2 : env.lookup "balanceC2Y" = some (.native old2.2)
  amountBound : amount < 2 ^ 248
  valueBound : value ≤ uint128Max
  enough : value ≤ amount
  secretBound : secret < Jubjub.scalarOrder
  keyGen : ctx.jubjub.mulGenerator secret = .ok key
  keyStored : base.lookup "$helper19" = some (.jubjubPoint key.1 key.2)
  oneStored : base.lookup "$helper27" = some (.jubjubPoint next1.1 next1.2)
  twoStored : base.lookup "$helper28" = some (.jubjubPoint next2.1 next2.2)
  entering : model.base.decrypt secret old1 old2 = model.base.encode amount
  leaving : model.base.decrypt secret next1 next2 = model.base.encode (amount - value)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem burn_circuit_debit (model : TransferJubjubModel ctx G) (env values : EvalEnv)
    (circuit : burnEntry.circuit.run ctx env = .ok values) :
    ∃ base value amount secret key old1 old2 next1 next2,
      extend ctx debitSteps env = .ok base ∧
      DebitFacts model env base value amount secret key old1 old2 next1 next2 := by
  obtain ⟨base, steps, before, after⟩ := checks_pass circuit
  obtain ⟨prior, _, beforeRead, beforeExpected, rfl⟩ := point_eq_true (bool_eq_true before)
  obtain ⟨post, _, afterRead, afterExpected, rfl⟩ := point_eq_true (bool_eq_true after)
  have h := steps
  unfold debitSteps at h
  obtain ⟨value, valRead, h⟩ := extendCons h
  obtain ⟨x1, x1Read, h⟩ := extendCons h
  obtain ⟨y1, y1Read, h⟩ := extendCons h
  obtain ⟨x2, x2Read, h⟩ := extendCons h
  obtain ⟨y2, y2Read, h⟩ := extendCons h
  obtain ⟨accountSecret, _, h⟩ := extendCons h
  obtain ⟨encryptionSecret, _, h⟩ := extendCons h
  obtain ⟨seed, _, h⟩ := extendCons h
  obtain ⟨amount, amountRun, h⟩ := extendCons h
  obtain ⟨identity, _, h⟩ := extendCons h
  obtain ⟨derivedAccount, _, h⟩ := extendCons h
  obtain ⟨secret, secretRun, h⟩ := extendCons h
  obtain ⟨key, keyRun, h⟩ := extendCons h
  obtain ⟨old1, oneRun, h⟩ := extendCons h
  obtain ⟨old2, twoRun, h⟩ := extendCons h
  obtain ⟨left, diffRun, h⟩ := extendCons h
  obtain ⟨field, _, h⟩ := extendCons h
  obtain ⟨encoded, _, h⟩ := extendCons h
  obtain ⟨digest, _, h⟩ := extendCons h
  obtain ⟨mask, _, h⟩ := extendCons h
  obtain ⟨next1, _, h⟩ := extendCons h
  obtain ⟨next2, _, h⟩ := extendCons h
  obtain ⟨recovered, recoveredRun, h⟩ := extendCons h
  obtain ⟨expected, expectedRun, h⟩ := extendCons h
  rw [extend] at h
  cases h
  rw [Expr.eval.eq_73] at amountRun
  obtain ⟨_, _, amountRun⟩ := bind_ok amountRun
  rw [Expr.eval.eq_73] at amountRun
  obtain ⟨_, _, amountRun⟩ := bind_ok amountRun
  have amountBound := wide_bound amountRun
  have amountInput := ref_wide_ok amountRun
  obtain ⟨raw, _, secretEq⟩ := scalar_ok secretRun
  have secretBound : secret < Jubjub.scalarOrder := by
    rw [secretEq]
    exact Nat.mod_lt _ (by decide)
  obtain ⟨k, kRead, kGen⟩ := mulGen_ok keyRun
  have keyEq := refScalar (y := secret) kRead rfl
  subst k
  have one := from_ok (x := x1) (y := y1) oneRun rfl rfl
  have two := from_ok (x := x2) (y := y2) twoRun rfl rfl
  obtain ⟨safe, diff⟩ := sub_amount (available := "$helper15") (requested := "$helper1")
    (amount := amount) (value := value) rfl rfl diffRun
  have recoveredEq := refPoint (q := recovered) afterRead rfl
  have expectedEq := refPoint (q := expected) afterExpected rfl
  have same : recovered = expected := recoveredEq.symm.trans expectedEq
  rw [← same] at expectedRun
  have old := decrypt_equality model _ _ "$helper20" "$helper21" "$helper15"
    old1 old2 secret amount secretBound amountBound rfl rfl rfl rfl prior beforeRead beforeExpected
  have leftSmall : left < 2 ^ 248 := by
    rw [diff]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) amountBound
  have newBalance := decrypt_equality model _ _ "$helper27" "$helper28" "$helper22"
    next1 next2 secret left secretBound leftSmall rfl rfl rfl rfl recovered recoveredRun expectedRun
  refine ⟨_, value, amount, secret, key, (x1,y1), (x2,y2), next1, next2, steps,
    ref_ok valRead, ?_, ?_, ?_, ?_, ?_, amountBound, value_ok valRead, safe, secretBound, kGen,
    rfl, rfl, rfl, ?_, diff ▸ newBalance⟩
  · simpa [List.lookup_cons] using amountInput
  · simpa [List.lookup_cons, Value.pack] using ref_ok x1Read
  · simpa [List.lookup_cons, Value.pack] using ref_ok y1Read
  · simpa [List.lookup_cons, Value.pack] using ref_ok x2Read
  · simpa [List.lookup_cons, Value.pack] using ref_ok y2Read
  · unfold MintJubjubModel.decrypt at old
    rw [model.base.coordinates one, model.base.coordinates two] at old
    exact old

end OpenZeppelinPort.ConfidentialTokenBurn
