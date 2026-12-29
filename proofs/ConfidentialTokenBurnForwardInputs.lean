import proofs.ConfidentialTokenBurnReconstruct

namespace OpenZeppelinPort.ConfidentialTokenBurn.ForwardInputs

open Noctium Verification NativeRelation
open ConfidentialTokenMintSupply (uint128Max)
open ConfidentialTokenMintNativeMeaning (ValidDigest)
open ConfidentialTokenBurnFrom.PrivateInputs (Octets)

def schema : List (String × Ty) :=
  [("accountId", .bytes 32), ("value", .uint uint128Max),
   ("balanceC1X", .native), ("balanceC1Y", .native),
   ("balanceC2X", .native), ("balanceC2Y", .native),
   ("$helper6", .bytes 32), ("$helper8", .bytes 32), ("$helper10", .bytes 32),
   ("$helper14", .uint (2^248-1))]

theorem actual_inputs : burnEntry.circuit.inputs.map (fun i => (i.name, i.ty)) = schema := by
  with_unfolding_all rfl

/-- Check references with the source evaluator itself. It requires both a
matching type and the canonicality predicate used by Circuit.run. -/
structure Canonical (ctx : EvalContext) (env : EvalEnv) : Prop where
  names : env.map Prod.fst = burnEntry.circuit.inputs.map Input.name
  unique : uniqueNames (env.map Prod.fst) = Bool.true
  references : ∀ input ∈ burnEntry.circuit.inputs,
    ∃ v, (Expr.ref input.name : Expr input.ty).eval ctx env = .ok v

variable {ctx : EvalContext} {i : PrivateTape.Inputs} {v : Reads.Values} {res : Prepare.Result}

private def Admitted (ctx : EvalContext) (env : EvalEnv) (field : String × Ty) : Prop :=
  ∃ v, (Expr.ref field.1 : Expr field.2).eval ctx env = .ok v

private theorem bytes_admitted {env : EvalEnv} {name : String} {raw : List Nat}
    (found : env.lookup name = some (.bytes 32 raw)) (valid : ValidDigest raw) :
    Admitted ctx env (name, .bytes 32) := by
  refine ⟨raw, ?_⟩
  have all : raw.all (· ≤ 255) = Bool.true :=
    List.all_eq_true.mpr fun b mem => decide_eq_true (Nat.le_of_lt_succ (valid.2 b mem))
  simp [Expr.eval, found, Value.as, canonical_eq, valid.1, all] <;> rfl

private theorem native_admitted {env : EvalEnv} {name : String} (v : Scalar)
    (found : env.lookup name = some (.native v.val)) (modulus : ctx.modulus = Field.modulus) :
    Admitted ctx env (name, .native) := by
  refine ⟨v.val, ?_⟩
  simp [Expr.eval, found, Value.as, canonical_eq, modulus, v.isLt] <;> rfl

private theorem uint_admitted {env : EvalEnv} {name : String} {maximum : Nat} (v : Scalar)
    (found : env.lookup name = some (.uint maximum v.val)) (modulus : ctx.modulus = Field.modulus)
    (supported : maximum ≤ ScalarPolicy.maxUint) (bounded : v.val ≤ maximum) :
    Admitted ctx env (name, .uint maximum) := by
  refine ⟨v.val, ?_⟩
  simp [Expr.eval, found, Value.as, canonical_eq, modulus, v.isLt, supported, bounded] <;> rfl

private theorem digest (x : Octets) : ValidDigest (x.toList.map UInt8.toNat) := by
  refine ⟨by simp,?_⟩
  intro b h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact a.toNat_lt

theorem canonical (modulus : ctx.modulus = Field.modulus)
    (ok : Prepare.prepare ctx i v = some res) :
    Canonical ctx (Admission.environment res.address v i) := by
  refine ⟨?_,rfl,?_⟩
  · have names := congrArg (List.map Prod.fst) actual_inputs
    rw [List.map_map] at names
    exact names.symm
  · have admitted : ∀ field ∈ schema, Admitted ctx (Admission.environment res.address v i) field := by
      simp only [schema, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨bytes_admitted rfl (Prepare.prepared ok).1.validAddress,
        uint_admitted ⟨i.amount.val,Nat.lt_trans i.amount.isLt (by decide)⟩ rfl modulus
          (by decide) (Nat.le_sub_one_of_lt i.amount.isLt),
        native_admitted v.a rfl modulus, native_admitted v.b rfl modulus,
        native_admitted v.c rfl modulus, native_admitted v.d rfl modulus,
        bytes_admitted rfl (digest i.identity), bytes_admitted rfl (digest i.opening),
        bytes_admitted rfl (digest i.randomness),
        uint_admitted ⟨i.balance.val,Nat.lt_trans i.balance.isLt (by decide)⟩ rfl modulus
          (by decide) (Nat.le_sub_one_of_lt i.balance.isLt)⟩
    rw [← actual_inputs] at admitted
    intro input mem
    exact admitted (input.name, input.ty) (List.mem_map_of_mem mem)

private theorem loop {α : Type} {xs : List α} {f : α → PUnit → Except String (ForInStep PUnit)}
    (ok : ∀ x ∈ xs, f x PUnit.unit = .ok (.yield PUnit.unit)) :
    forIn xs PUnit.unit f = .ok PUnit.unit := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.forIn_cons, ok x (by simp)]
    exact ih (fun y mem => ok y (by simp [mem]))

/-- Discharge both input loops in the real Circuit.run. The remaining
obligations are circuit validation, constraints and output expressions. -/
theorem run_of_canonical {env : EvalEnv} (valid : Canonical ctx env)
    (validated : burnEntry.circuit.validate (evaluationCapabilities ctx) = .ok ()) :
    burnEntry.circuit.run ctx env = (do
      runConstraints ctx env burnEntry.circuit.constraints
      burnEntry.circuit.outputs.mapM fun o => do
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
  · intro pair mem
    have declared : pair.1 ∈ burnEntry.circuit.inputs.map Input.name := by
      rw [← valid.names]
      exact List.mem_map_of_mem mem
    obtain ⟨i, hi, same⟩ := List.mem_map.mp declared
    have existsName : burnEntry.circuit.inputs.any (fun i => i.name == pair.1) = Bool.true :=
      List.any_eq_true.mpr ⟨i, hi, beq_iff_eq.mpr same⟩
    simp [existsName] <;> rfl


-- Validation uses the pinned modulus.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem validated (modulus : ctx.modulus = Field.modulus) :
    burnEntry.circuit.validate (evaluationCapabilities ctx) = .ok () := by
  unfold evaluationCapabilities
  rw [modulus]
  with_unfolding_all rfl

end OpenZeppelinPort.ConfidentialTokenBurn.ForwardInputs
