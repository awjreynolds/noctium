import proofs.ConfidentialTokenBurnFromSourceArguments

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.TotalInputs

open Noctium Verification NativeRelation
open ConfidentialTokenMintSupply (uint128Max)
open ConfidentialTokenMintNativeMeaning (ValidDigest)
open PrivateInputs (Octets)
open Randomizers (Params)
open RecordInputs (Pair Good)
open SourceArguments (bindings pointValue)

def schema : List (String × Ty) :=
  [("fromAddress", .bytes 32), ("spenderId", .bytes 32), ("ownerPk", .jubjubPoint),
   ("spenderC1", .jubjubPoint), ("spenderC2", .jubjubPoint), ("ownerC1", .jubjubPoint),
   ("ownerC2", .jubjubPoint), ("spendEpoch", .uint (2^64-1)), ("value", .uint uint128Max),
   ("$helper9", .bytes 32), ("$helper11", .bytes 32), ("$helper18", .uint (2^248-1)),
   ("$helper21", .bytes 32)]

/-- The circuit declares the private value third. Bindings list it ninth, so the
match is up to order, which the evaluator ignores. -/
theorem actual_inputs : burnFromEntry.circuit.inputs.map (fun i => (i.name, i.ty)) =
    schema.take 2 ++ ("value", .uint uint128Max) :: (schema.drop 2).take 6 ++ schema.drop 9 := by
  with_unfolding_all rfl

private def Admitted (ctx : EvalContext) (env : EvalEnv) (field : String × Ty) : Prop :=
  ∃ v, (Expr.ref field.1 : Expr field.2).eval ctx env = .ok v

structure Canonical (ctx : EvalContext) (env : EvalEnv) : Prop where
  names : ∀ item ∈ env, item.1 ∈ burnFromEntry.circuit.inputs.map Input.name
  unique : uniqueNames (env.map Prod.fst) = Bool.true
  references : ∀ input ∈ burnFromEntry.circuit.inputs,
    ∃ v, (Expr.ref input.name : Expr input.ty).eval ctx env = .ok v

variable {ctx : EvalContext} {env : EvalEnv} {a : Params}

private theorem bytes_admitted {name : String} {raw : List Nat}
    (found : env.lookup name = some (.bytes 32 raw)) (valid : ValidDigest raw) :
    Admitted ctx env (name, .bytes 32) := by
  refine ⟨raw, ?_⟩
  have all : raw.all (· ≤ 255) = Bool.true :=
    List.all_eq_true.mpr fun b mem => decide_eq_true (Nat.le_of_lt_succ (valid.2 b mem))
  simp [Expr.eval, found, Value.as, canonical_eq, valid.1, all] <;> rfl

private theorem point_admitted {name : String} {p : Pair}
    (found : env.lookup name = some (pointValue p)) (modulus : ctx.modulus = Field.modulus)
    (good : Good ctx p) : Admitted ctx env (name, .jubjubPoint) :=
  ⟨(p.1.val, p.2.val), ConfidentialTokenMintBalanceConstruction.point_ref modulus good.2 found⟩

private theorem uint_admitted {name : String} {n maximum : Nat}
    (found : env.lookup name = some (.uint maximum n)) (modulus : ctx.modulus = Field.modulus)
    (supported : maximum ≤ ScalarPolicy.maxUint) (bounded : n ≤ maximum)
    (small : n < Field.modulus) : Admitted ctx env (name, .uint maximum) := by
  refine ⟨n, ?_⟩
  simp [Expr.eval, found, Value.as, canonical_eq, modulus, small, supported, bounded] <;> rfl

theorem digest (x : Octets) : ValidDigest (x.toList.map UInt8.toNat) := by
  refine ⟨by simp, ?_⟩
  intro b h
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  exact UInt8.toNat_lt _

theorem canonical (modulus : ctx.modulus = Field.modulus) (ready : Randomizers.Ready ctx a) :
    Canonical ctx (bindings a) := by
  have names := congrArg (List.map Prod.fst) actual_inputs
  rw [List.map_map] at names
  refine ⟨?_, rfl, ?_⟩
  · change burnFromEntry.circuit.inputs.map Input.name = _ at names
    rw [names]
    simp only [bindings, List.forall_mem_cons, List.not_mem_nil, false_implies, schema]
    simp
  · have admitted : ∀ field ∈ schema, Admitted ctx (bindings a) field := by
      simp only [schema, List.forall_mem_cons, List.not_mem_nil, false_implies]
      exact ⟨bytes_admitted rfl ready.valid, bytes_admitted rfl ready.digests.validCaller,
        point_admitted (p := a.record.ownerKey) rfl modulus ready.record.ownerKey,
        point_admitted (p := a.record.s1) rfl modulus ready.record.s1,
        point_admitted (p := a.record.s2) rfl modulus ready.record.s2,
        point_admitted (p := a.record.o1) rfl modulus ready.record.o1,
        point_admitted (p := a.record.o2) rfl modulus ready.record.o2,
        uint_admitted (n := a.req.val) rfl modulus (by decide) (Nat.le_sub_one_of_lt a.req.isLt)
          (Nat.lt_trans a.req.isLt (by decide)),
        uint_admitted (n := a.input.amount.val) rfl modulus (by decide)
          (Nat.le_sub_one_of_lt a.input.amount.isLt)
          (Nat.lt_trans a.input.amount.isLt (by decide)),
        bytes_admitted rfl (digest a.input.identity), bytes_admitted rfl (digest a.input.opening),
        uint_admitted (n := a.input.balance.val) rfl modulus (by decide)
          (Nat.le_sub_one_of_lt (Nat.lt_trans a.input.balance.isLt (by decide)))
          (Nat.lt_trans a.input.balance.isLt (by decide)),
        bytes_admitted rfl (digest a.input.randomness), fun _ => trivial⟩
    intro input mem
    have listed : (input.name, input.ty) ∈ burnFromEntry.circuit.inputs.map
        (fun i => (i.name, i.ty)) := List.mem_map_of_mem mem
    rw [actual_inputs] at listed
    apply admitted (input.name, input.ty)
    simp only [schema, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
    grind

private theorem loop {α : Type} {xs : List α} {f : α → PUnit → Except String (ForInStep PUnit)}
    (ok : ∀ x ∈ xs, f x PUnit.unit = .ok (.yield PUnit.unit)) :
    forIn xs PUnit.unit f = .ok PUnit.unit := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.forIn_cons, ok x (by simp)]
    exact ih (fun y mem => ok y (by simp [mem]))

/-- Discharge both input loops of the circuit interpreter. -/
theorem run_of_canonical (valid : Canonical ctx env)
    (validated : burnFromEntry.circuit.validate (evaluationCapabilities ctx) = .ok ()) :
    burnFromEntry.circuit.run ctx env = (do
      runConstraints ctx env burnFromEntry.circuit.constraints
      burnFromEntry.circuit.outputs.mapM fun o => do
        pure (o.name, Value.pack o.ty (← o.value.eval ctx env))) := by
  unfold Circuit.run
  rw [validated]
  simp only [valid.unique, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [loop, loop]
  · rfl
  · intro input mem
    obtain ⟨v, eval⟩ := valid.references input mem
    rw [Expr.eval] at eval
    split at eval <;> try contradiction
    next raw lookup =>
      split at eval <;> try contradiction
      next value typed =>
        dsimp only at eval
        split at eval <;> try contradiction
        next canonical => simp only [lookup, typed, canonical]; rfl
  · intro item mem
    obtain ⟨i, hi, same⟩ := List.mem_map.mp (valid.names item mem)
    have existsName : burnFromEntry.circuit.inputs.any (fun i => i.name == item.1) = Bool.true :=
      List.any_eq_true.mpr ⟨i, hi, beq_iff_eq.mpr same⟩
    simp [existsName] <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem validated (modulus : ctx.modulus = Field.modulus) :
    burnFromEntry.circuit.validate (evaluationCapabilities ctx) = .ok () := by
  unfold evaluationCapabilities
  rw [modulus]
  with_unfolding_all rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The entrypoint passes the disclosure check that `run` performs first. -/
theorem disclosure : Disclosure.entrypoint burnFromEntry = .ok () := by
  with_unfolding_all rfl

end OpenZeppelinPort.ConfidentialTokenBurnFrom.TotalInputs
