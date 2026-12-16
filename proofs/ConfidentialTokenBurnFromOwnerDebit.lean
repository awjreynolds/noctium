import proofs.ConfidentialTokenBurnFromDebit

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation TransferTrace
open ConfidentialTokenMintBalanceConstruction (extend_append)

variable {G : Type} {ctx : EvalContext}

private def ownerInputs : List Step := [
  ⟨"$helper0", .bytes 32, .ref "fromAddress"⟩,
  ⟨"$helper1", .bytes 32, .ref "spenderId"⟩,
  ⟨"$helper2", .uint uint128Max, .ref "value"⟩,
  ⟨"$helper3", .jubjubPoint, .ref "ownerPk"⟩,
  ⟨"$helper4", .jubjubPoint, .ref "spenderC1"⟩,
  ⟨"$helper5", .jubjubPoint, .ref "spenderC2"⟩,
  ⟨"$helper6", .jubjubPoint, .ref "ownerC1"⟩,
  ⟨"$helper7", .jubjubPoint, .ref "ownerC2"⟩]

private def middle := (limitSteps.drop 8).take 18

private def amountSteps : List Step := [
  ⟨"$helper24", .native, .cast .native (.ref "$helper2" : Expr (.uint uint128Max))⟩,
  ⟨"$helper25", .jubjubPoint, .jubjubMulGenerator (.jubjubScalarFromNative (.ref "$helper24"))⟩]

private def nextOne : Expr .jubjubPoint :=
  .jubjubAdd (.ref "$helper6") (.jubjubNeg (.jubjubMulGenerator (.ref "$helper28")))

private def nextTwo : Expr .jubjubPoint :=
  .jubjubAdd (.ref "$helper7")
    (.jubjubNeg (.jubjubAdd (.ref "$helper25") (.jubjubMul (.ref "$helper3") (.ref "$helper28"))))

private def ownerSteps : List Step :=
  [⟨"$helper32", .jubjubPoint, nextOne⟩, ⟨"$helper33", .jubjubPoint, nextTwo⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem owner_shape :
    limitSteps = ownerInputs ++ (middle ++ (ownerSteps ++ limitSteps.drop 28)) ∧
    middle = middle.take 10 ++ (amountSteps ++ middle.drop 12) ∧
    ∃ e : Expr .native, middle = middle.take 14 ++
      (⟨"$helper28", .jubjubScalar, .jubjubScalarFromNative e⟩ :: middle.drop 15) := by
  refine ⟨?_, ?_, ?_⟩
  · with_unfolding_all rfl
  · with_unfolding_all rfl
  · with_unfolding_all exact ⟨_, rfl⟩

private theorem copied_inputs {env base : EvalEnv} {value : Nat}
    (requested : env.lookup "value" = some (.uint uint128Max value))
    (run : extend ctx ownerInputs env = .ok base) :
    ∃ key one two : Nat × Nat,
      env.lookup "ownerPk" = some (.jubjubPoint key.1 key.2) ∧
      env.lookup "ownerC1" = some (.jubjubPoint one.1 one.2) ∧
      env.lookup "ownerC2" = some (.jubjubPoint two.1 two.2) ∧
      base.lookup "$helper2" = some (.uint uint128Max value) ∧
      base.lookup "$helper3" = some (.jubjubPoint key.1 key.2) ∧
      base.lookup "$helper6" = some (.jubjubPoint one.1 one.2) ∧
      base.lookup "$helper7" = some (.jubjubPoint two.1 two.2) := by
  unfold ownerInputs at run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨n, nRead, run⟩ := extendCons run
  obtain ⟨key, keyRead, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨one, oneRead, run⟩ := extendCons run
  obtain ⟨two, twoRead, run⟩ := extendCons run
  rw [extend] at run
  cases run
  have same := (Value.uint.inj (Option.some.inj ((ref_ok nRead).symm.trans
    (by simpa [List.lookup_cons] using requested)))).2
  subst n
  exact ⟨key, one, two, by simpa [List.lookup_cons, Value.pack] using ref_ok keyRead,
    by simpa [List.lookup_cons, Value.pack] using ref_ok oneRead,
    by simpa [List.lookup_cons, Value.pack] using ref_ok twoRead,
    rfl, rfl, rfl, rfl⟩

private theorem amount_point {base result : EvalEnv} {value : Nat}
    (requested : base.lookup "$helper2" = some (.uint uint128Max value))
    (trace : extend ctx middle base = .ok result) :
    ∃ amount : Nat × Nat, result.lookup "$helper25" = some (.jubjubPoint amount.1 amount.2) ∧
      ctx.jubjub.mulGenerator (value % Jubjub.scalarOrder) = .ok amount := by
  rw [owner_shape.2.1, extend_append] at trace
  obtain ⟨initial, first, trace⟩ := bind_ok trace
  rw [extend_append] at trace
  obtain ⟨_, computed, rest⟩ := bind_ok trace
  unfold amountSteps at computed
  obtain ⟨field, castRun, computed⟩ := extendCons computed
  obtain ⟨amount, genRun, computed⟩ := extendCons computed
  rw [extend] at computed
  cases computed
  have copied := (unshadowed "$helper2" (by with_unfolding_all rfl) first).trans requested
  have eq := valueCast castRun copied
  subst field
  obtain ⟨s, sRead, gen⟩ := mulGen_ok genRun
  obtain ⟨n, nRead, reduced⟩ := scalar_ok sRead
  have nEq := refNative (y := value) nRead rfl
  subst n s
  exact ⟨amount, (unshadowed "$helper25" (by with_unfolding_all rfl) rest).trans rfl, gen⟩

private theorem owner_randomizer {base result : EvalEnv}
    (trace : extend ctx middle base = .ok result) :
    ∃ r : Nat, result.lookup "$helper28" = some (.jubjubScalar r) ∧ r < Jubjub.scalarOrder := by
  obtain ⟨_, splitSteps⟩ := owner_shape.2.2
  rw [splitSteps, extend_append] at trace
  obtain ⟨_, _, tail⟩ := bind_ok trace
  obtain ⟨r, derived, remaining⟩ := extendCons tail
  obtain ⟨_, _, reduced⟩ := scalar_ok derived
  refine ⟨r, (unshadowed "$helper28" (by with_unfolding_all rfl) remaining).trans rfl, ?_⟩
  rw [reduced]
  exact Nat.mod_lt _ (by decide)

private theorem owner_algebra (model : TransferJubjubModel ctx G) (value secret r : Nat)
    (one two after1 after2 : Nat × Nat)
    (first : model.base.point after1 = model.base.group.add (model.base.point one)
      (model.base.group.neg (model.base.encode r)))
    (second : model.base.point after2 = model.base.group.add (model.base.point two)
      (model.base.group.neg (model.base.group.add (model.base.encode value)
        (model.base.group.scale secret (model.base.encode r))))) :
    model.base.decrypt secret after1 after2 =
      model.base.group.add (model.base.decrypt secret one two)
        (model.base.group.neg (model.base.encode value)) := by
  let g := model.base.group
  have old1 := (g.decrypt_eq _ _ _).mp first.symm
  have old2 := (g.decrypt_eq _ _ _).mp second.symm
  have current : model.base.point after2 = g.add (model.base.decrypt secret after1 after2)
      (g.scale secret (model.base.point after1)) := (g.decrypt_eq _ _ _).mp rfl
  have rearrange (a b c d : G) :
      g.add (g.add a b) (g.add c d) = g.add (g.add a c) (g.add b d) := by
    rw [g.assoc, ← g.assoc b, g.comm b c, g.assoc c, ← g.assoc]
  symm
  apply (g.decrypt_eq _ _ _).mpr
  apply (g.decrypt_eq _ _ _).mpr
  rw [old1, old2, current, g.scale_add]
  exact rearrange _ _ _ _

private theorem owner_points (model : TransferJubjubModel ctx G)
    {base : EvalEnv} {value r : Nat} {key one two amount after1 after2 : Nat × Nat}
    (bound : value ≤ uint128Max) (small : r < Jubjub.scalarOrder)
    (generated : ctx.jubjub.mulGenerator (value % Jubjub.scalarOrder) = .ok amount)
    (keyAt : base.lookup "$helper3" = some (.jubjubPoint key.1 key.2))
    (oneAt : base.lookup "$helper6" = some (.jubjubPoint one.1 one.2))
    (twoAt : base.lookup "$helper7" = some (.jubjubPoint two.1 two.2))
    (amountAt : base.lookup "$helper25" = some (.jubjubPoint amount.1 amount.2))
    (rAt : base.lookup "$helper28" = some (.jubjubScalar r))
    (first : nextOne.eval ctx base = .ok after1)
    (second : nextTwo.eval ctx (("$helper32", .jubjubPoint after1.1 after1.2) :: base) = .ok after2)
    (secret : Nat) (matchesKey : model.base.point key = model.base.encode secret) :
    model.base.decrypt secret after1 after2 = model.base.group.add (model.base.decrypt secret one two)
      (model.base.group.neg (model.base.encode value)) := by
  unfold nextOne at first
  unfold nextTwo at second
  obtain ⟨a, _, aRead, oppositeMask, plus1⟩ := add_ok first
  obtain ⟨_, maskRead, negateMask⟩ := neg_ok oppositeMask
  obtain ⟨s, sRead, mask⟩ := mulGen_ok maskRead
  have eqA := refPoint aRead oneAt
  have eqS := refScalar sRead rAt
  subst a s
  obtain ⟨b, _, bRead, oppositeDebit, plus2⟩ := add_ok second
  obtain ⟨_, debitRead, negateDebit⟩ := neg_ok oppositeDebit
  obtain ⟨v, shared, vRead, sharedRead, debit⟩ := add_ok debitRead
  obtain ⟨pk, t, pkRead, tRead, mul⟩ := mul_ok sharedRead
  have eqB := refPoint (q := two) bRead (by simpa [List.lookup_cons] using twoAt)
  have eqV := refPoint (q := amount) vRead (by simpa [List.lookup_cons] using amountAt)
  have eqKey := refPoint (q := key) pkRead (by simpa [List.lookup_cons] using keyAt)
  have eqT := refScalar (y := r) tRead (by simpa [List.lookup_cons] using rAt)
  subst b v pk t
  have valueSmall := Nat.lt_of_le_of_lt bound uint128_below_jubjub_order
  rw [Nat.mod_eq_of_lt valueSmall] at generated
  have sharedEq : model.base.point shared =
      model.base.group.scale secret (model.base.encode r) := by
    rw [model.base.pointMul small mul, matchesKey]
    exact model.base.group.scale_comm r secret model.base.generator
  apply owner_algebra model value secret r one two after1 after2
  · rw [model.base.pointAdd plus1, model.pointNeg negateMask, model.base.generatorMul small mask]
    rfl
  · rw [model.base.pointAdd plus2, model.pointNeg negateDebit, model.base.pointAdd debit,
      model.base.generatorMul valueSmall generated, sharedEq]
    rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The owner's ciphertext loses exactly the encoded debit for any secret
matching the supplied owner key. The prior owner and spender balances need
not agree for this group equality. -/
theorem burnFrom_owner_delta (model : TransferJubjubModel ctx G) (env finalEnv : EvalEnv)
    (value : Nat)
    (trace : extend ctx limitSteps env = .ok finalEnv)
    (requested : env.lookup "value" = some (.uint uint128Max value))
    (bound : value ≤ uint128Max) :
    ∃ key old1 old2 next1 next2 : Nat × Nat,
      env.lookup "ownerPk" = some (.jubjubPoint key.1 key.2) ∧
      env.lookup "ownerC1" = some (.jubjubPoint old1.1 old1.2) ∧
      env.lookup "ownerC2" = some (.jubjubPoint old2.1 old2.2) ∧
      finalEnv.lookup "$helper32" = some (.jubjubPoint next1.1 next1.2) ∧
      finalEnv.lookup "$helper33" = some (.jubjubPoint next2.1 next2.2) ∧
      ∀ secret, model.base.point key = model.base.encode secret →
        model.base.decrypt secret next1 next2 = model.base.group.add
          (model.base.decrypt secret old1 old2) (model.base.group.neg (model.base.encode value)) := by
  rw [owner_shape.1, extend_append] at trace
  obtain ⟨initial, inputs, trace⟩ := bind_ok trace
  obtain ⟨key, one, two, keyInput, oneInput, twoInput, valueAt, keyAt, oneAt, twoAt⟩ :=
    copied_inputs requested inputs
  rw [extend_append] at trace
  obtain ⟨base, computations, trace⟩ := bind_ok trace
  obtain ⟨amount, amountAt, generated⟩ := amount_point valueAt computations
  obtain ⟨r, rAt, small⟩ := owner_randomizer computations
  rw [extend_append] at trace
  obtain ⟨_, updates, rest⟩ := bind_ok trace
  unfold ownerSteps at updates
  obtain ⟨next1, first, updates⟩ := extendCons updates
  obtain ⟨next2, second, updates⟩ := extendCons updates
  rw [extend] at updates
  cases updates
  refine ⟨key, one, two, next1, next2, keyInput, oneInput, twoInput,
    (unshadowed "$helper32" (by with_unfolding_all rfl) rest).trans rfl,
    (unshadowed "$helper33" (by with_unfolding_all rfl) rest).trans rfl, ?_⟩
  exact owner_points model bound small generated
    ((unshadowed "$helper3" (by with_unfolding_all rfl) computations).trans keyAt)
    ((unshadowed "$helper6" (by with_unfolding_all rfl) computations).trans oneAt)
    ((unshadowed "$helper7" (by with_unfolding_all rfl) computations).trans twoAt)
    amountAt rAt first second

end OpenZeppelinPort.ConfidentialTokenBurnFrom
