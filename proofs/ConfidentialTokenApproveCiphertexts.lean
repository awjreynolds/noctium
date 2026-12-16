import proofs.ConfidentialTokenApproveBase
import proofs.ConfidentialTokenBurnFromDebit

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenBurnFrom (unshadowed)
open ConfidentialTokenMintBalanceConstruction (extend_append)

variable {G : Type} {ctx : EvalContext}

def untouched (i : Nat) (name : String) : Prop :=
  (approvalSteps.drop i).all (fun step => step.name != name) = Bool.true

def segment (i : Nat) (steps : List Step) : Prop :=
  approvalSteps.drop i = steps ++ approvalSteps.drop (i + steps.length)

/-- Isolate an evaluated interval. A lookup survives to the final environment
when no remaining step assigns the same name. -/
theorem interval {env finalEnv : EvalEnv} (i : Nat) (steps : List Step)
    (shape : segment i steps) (trace : extend ctx approvalSteps env = .ok finalEnv) :
    ∃ before after, extend ctx steps before = .ok after ∧
      (∀ name, untouched i name → before.lookup name = finalEnv.lookup name) ∧
      (∀ name, untouched (i + steps.length) name → finalEnv.lookup name = after.lookup name) := by
  rw [← List.take_append_drop i approvalSteps, extend_append] at trace
  obtain ⟨before, _, suffixRun⟩ := bind_ok trace
  have suffix := suffixRun
  unfold segment at shape
  rw [shape, extend_append] at suffixRun
  obtain ⟨after, work, rest⟩ := bind_ok suffixRun
  exact ⟨before, after, work, fun name fresh => (unshadowed name fresh suffix).symm,
    fun name fresh => unshadowed name fresh rest⟩

private theorem inputs {env finalEnv : EvalEnv}
    (trace : extend ctx approvalSteps env = .ok finalEnv) :
    ∃ (value : Nat) (pk : Nat × Nat), env.lookup "value" = some (.uint uint128Max value) ∧
      value ≤ uint128Max ∧ env.lookup "spenderPk" = some (.jubjubPoint pk.1 pk.2) ∧
      finalEnv.lookup "$helper2" = some (.uint uint128Max value) ∧
      finalEnv.lookup "$helper3" = some (.jubjubPoint pk.1 pk.2) := by
  have shape : approvalSteps =
      ⟨"$helper2", .uint uint128Max, .ref "value"⟩ ::
      ⟨"$helper3", .jubjubPoint, .ref "spenderPk"⟩ :: approvalSteps.drop 2 := by
    with_unfolding_all rfl
  rw [shape] at trace
  obtain ⟨value, requested, trace⟩ := extendCons trace
  obtain ⟨pk, supplied, trace⟩ := extendCons trace
  exact ⟨value, pk, ref_ok requested, value_ok requested,
    by simpa [List.lookup_cons, Value.pack] using ref_ok supplied,
    (unshadowed "$helper2" (by with_unfolding_all rfl) trace).trans rfl,
    (unshadowed "$helper3" (by with_unfolding_all rfl) trace).trans rfl⟩

private theorem amount_point {env finalEnv : EvalEnv} {value : Nat}
    (model : MintJubjubModel ctx G) (bound : value ≤ uint128Max)
    (valueAt : finalEnv.lookup "$helper2" = some (.uint uint128Max value))
    (trace : extend ctx approvalSteps env = .ok finalEnv) :
    ∃ amount : Nat × Nat, finalEnv.lookup "$helper24" = some (.jubjubPoint amount.1 amount.2) ∧
      model.point amount = model.encode value := by
  obtain ⟨_, _, work, before, after⟩ := interval 16
    [⟨"$helper23", .native, .cast .native (.ref "$helper2" : Expr (.uint uint128Max))⟩,
     ⟨"$helper24", .jubjubPoint, .jubjubMulGenerator (.jubjubScalarFromNative (.ref "$helper23"))⟩]
    (by with_unfolding_all rfl) trace
  obtain ⟨field, castRun, work⟩ := extendCons work
  obtain ⟨amount, generator, work⟩ := extendCons work
  rw [extend] at work
  cases work
  have same := valueCast castRun ((before "$helper2" (by with_unfolding_all rfl)).trans valueAt)
  subst field
  obtain ⟨s, sRead, gen⟩ := mulGen_ok generator
  obtain ⟨n, nRead, reduced⟩ := scalar_ok sRead
  have eq := refNative (y := value) nRead rfl
  subst n s
  have small := Nat.lt_of_le_of_lt bound uint128_below_jubjub_order
  rw [Nat.mod_eq_of_lt small] at gen
  exact ⟨amount, (after "$helper24" (by with_unfolding_all rfl)).trans rfl,
    model.generatorMul small gen⟩

private theorem derived_scalar {env finalEnv : EvalEnv} (i : Nat) (name : String)
    (shape : ∃ e : Expr .native, segment i [⟨name, .jubjubScalar, .jubjubScalarFromNative e⟩])
    (fresh : untouched (i + 1) name)
    (trace : extend ctx approvalSteps env = .ok finalEnv) :
    ∃ scalar : Nat, finalEnv.lookup name = some (.jubjubScalar scalar) ∧
      scalar < Jubjub.scalarOrder := by
  obtain ⟨_, shape⟩ := shape
  obtain ⟨_, _, work, _, after⟩ := interval i _ shape trace
  obtain ⟨r, scalarRun, work⟩ := extendCons work
  rw [extend] at work
  cases work
  obtain ⟨_, _, reduced⟩ := scalar_ok scalarRun
  refine ⟨r, (after name fresh).trans List.lookup_cons_self, ?_⟩
  rw [reduced]
  exact Nat.mod_lt _ (by decide)

/-- The owner key comes from a bounded scalar in the same approval trace. -/
theorem approval_owner_key_exists (model : MintJubjubModel ctx G) (env finalEnv : EvalEnv)
    (trace : extend ctx approvalSteps env = .ok finalEnv) :
    ∃ (ownerPk : Nat × Nat) (scalar : Nat),
      finalEnv.lookup "$helper15" = some (.jubjubPoint ownerPk.1 ownerPk.2) ∧
      finalEnv.lookup "$helper14" = some (.jubjubScalar scalar) ∧
      scalar < Jubjub.scalarOrder ∧ ctx.jubjub.mulGenerator scalar = .ok ownerPk ∧
      model.point ownerPk = model.encode scalar := by
  obtain ⟨s, stored, small⟩ := derived_scalar 10 "$helper14"
    (by with_unfolding_all exact ⟨_, rfl⟩) (by with_unfolding_all rfl) trace
  obtain ⟨_, _, work, before, after⟩ := interval 11
    [⟨"$helper15", .jubjubPoint, .jubjubMulGenerator (.ref "$helper14")⟩]
    (by with_unfolding_all rfl) trace
  obtain ⟨pk, generated, work⟩ := extendCons work
  rw [extend] at work
  cases work
  obtain ⟨n, nRead, gen⟩ := mulGen_ok generated
  have eq := refScalar nRead ((before "$helper14" (by with_unfolding_all rfl)).trans stored)
  subst n
  exact ⟨pk, s, (after "$helper15" (by with_unfolding_all rfl)).trans rfl,
    stored, small, gen, model.generatorMul small gen⟩

private def encryptSteps (first second key mask : String) : List Step :=
  [⟨first, .jubjubPoint, .jubjubMulGenerator (.ref mask)⟩,
   ⟨second, .jubjubPoint, .jubjubAdd (.ref "$helper24") (.jubjubMul (.ref key) (.ref mask))⟩]

/-- The two multiplications use the same randomizer. Their shared term
cancels under any secret whose encoded point equals the public key. -/
private theorem encrypt_pair (model : MintJubjubModel ctx G) {env finalEnv : EvalEnv}
    {value r : Nat} {amount pk : Nat × Nat} (i : Nat) (first second key mask : String)
    (shape : segment i (encryptSteps first second key mask))
    (names : first ≠ second ∧ "$helper24" ≠ first ∧ key ≠ first ∧ mask ≠ first)
    (kept : untouched i "$helper24" ∧ untouched i key ∧ untouched i mask ∧
      untouched (i + 2) first ∧ untouched (i + 2) second)
    (amountAt : finalEnv.lookup "$helper24" = some (.jubjubPoint amount.1 amount.2))
    (encoded : model.point amount = model.encode value)
    (keyAt : finalEnv.lookup key = some (.jubjubPoint pk.1 pk.2))
    (maskAt : finalEnv.lookup mask = some (.jubjubScalar r))
    (small : r < Jubjub.scalarOrder)
    (trace : extend ctx approvalSteps env = .ok finalEnv) :
    ∃ one two : Nat × Nat,
      finalEnv.lookup first = some (.jubjubPoint one.1 one.2) ∧
      finalEnv.lookup second = some (.jubjubPoint two.1 two.2) ∧
      ∀ secret, model.point pk = model.encode secret →
        model.decrypt secret one two = model.encode value := by
  obtain ⟨before, _, work, input, retained⟩ := interval i _ shape trace
  obtain ⟨distinct, amountName, keyName, maskName⟩ := names
  obtain ⟨a, k, m, x, y⟩ := kept
  unfold encryptSteps at work
  obtain ⟨one, genRun, work⟩ := extendCons work
  obtain ⟨two, addRun, work⟩ := extendCons work
  rw [extend] at work
  cases work
  obtain ⟨s, sRead, generated⟩ := mulGen_ok genRun
  have same := refScalar sRead ((input mask m).trans maskAt)
  subst s
  obtain ⟨v, shared, vRead, sharedRead, plus⟩ := add_ok addRun
  obtain ⟨p, t, pRead, tRead, times⟩ := mul_ok sharedRead
  have vEq := refPoint (q := amount) vRead (by
    rw [List.lookup_cons, beq_false_of_ne amountName]
    exact (input _ a).trans amountAt)
  have pEq := refPoint (q := pk) pRead (by
    rw [List.lookup_cons, beq_false_of_ne keyName]
    exact (input _ k).trans keyAt)
  have tEq := refScalar (y := r) tRead (by
    rw [List.lookup_cons, beq_false_of_ne maskName]
    exact (input _ m).trans maskAt)
  subst v p t
  refine ⟨one, two, (retained first x).trans ?_, (retained second y).trans List.lookup_cons_self, ?_⟩
  · rw [List.lookup_cons, beq_false_of_ne distinct]
    exact List.lookup_cons_self
  · intro secret matchesKey
    apply (model.group.decrypt_eq _ _ _).mpr
    rw [model.pointAdd plus, encoded, model.pointMul small times, matchesKey,
      model.generatorMul small generated]
    exact congrArg (model.group.add (model.encode value))
      (model.group.scale_comm r secret model.generator)

/-- Both approval ciphertexts encrypt the same checked UInt128 value.
Only the key relation is required from each party when opening its copy. -/
theorem approval_encrypts_value (model : MintJubjubModel ctx G) (env finalEnv : EvalEnv)
    (trace : extend ctx approvalSteps env = .ok finalEnv) :
    ∃ (value : Nat) (ownerPk spenderPk s1 s2 o1 o2 : Nat × Nat),
      env.lookup "value" = some (.uint uint128Max value) ∧ value ≤ uint128Max ∧
      env.lookup "spenderPk" = some (.jubjubPoint spenderPk.1 spenderPk.2) ∧
      finalEnv.lookup "$helper15" = some (.jubjubPoint ownerPk.1 ownerPk.2) ∧
      finalEnv.lookup "$helper35" = some (.jubjubPoint s1.1 s1.2) ∧
      finalEnv.lookup "$helper36" = some (.jubjubPoint s2.1 s2.2) ∧
      finalEnv.lookup "$helper37" = some (.jubjubPoint o1.1 o1.2) ∧
      finalEnv.lookup "$helper38" = some (.jubjubPoint o2.1 o2.2) ∧
      (∀ secret, model.point spenderPk = model.encode secret →
        model.decrypt secret s1 s2 = model.encode value) ∧
      (∀ secret, model.point ownerPk = model.encode secret →
        model.decrypt secret o1 o2 = model.encode value) := by
  obtain ⟨value, spenderPk, supplied, bound, spenderInput, valueAt, spenderAt⟩ := inputs trace
  obtain ⟨ownerPk, _, ownerAt, _⟩ := approval_owner_key_exists model env finalEnv trace
  obtain ⟨_, amountAt, encoded⟩ := amount_point model bound valueAt trace
  obtain ⟨_, spenderR, smallS⟩ := derived_scalar 20 "$helper28"
    (by with_unfolding_all exact ⟨_, rfl⟩) (by with_unfolding_all rfl) trace
  obtain ⟨_, ownerR, smallO⟩ := derived_scalar 21 "$helper29"
    (by with_unfolding_all exact ⟨_, rfl⟩) (by with_unfolding_all rfl) trace
  obtain ⟨s1, s2, s1At, s2At, spenderOpens⟩ :=
    encrypt_pair model 27 "$helper35" "$helper36" "$helper3" "$helper28"
      (by with_unfolding_all rfl) (by decide)
      (by with_unfolding_all exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
      amountAt encoded spenderAt spenderR smallS trace
  obtain ⟨o1, o2, o1At, o2At, ownerOpens⟩ :=
    encrypt_pair model 29 "$helper37" "$helper38" "$helper15" "$helper29"
      (by with_unfolding_all rfl) (by decide)
      (by with_unfolding_all exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
      amountAt encoded ownerAt ownerR smallO trace
  exact ⟨value, ownerPk, spenderPk, s1, s2, o1, o2, supplied, bound, spenderInput, ownerAt,
    s1At, s2At, o1At, o2At, spenderOpens, ownerOpens⟩

end OpenZeppelinPort.ConfidentialTokenApprove
