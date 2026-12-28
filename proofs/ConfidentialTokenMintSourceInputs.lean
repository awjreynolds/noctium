import proofs.ConfidentialTokenMintNativeReads

namespace OpenZeppelinPort.ConfidentialTokenMintSourceInputs

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintSupply (mintEntry uint128Max)
open ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintNativeSupply (supplyCall)
open ConfidentialTokenMintRelation (MintProgram)
open ConfidentialTokenMintNativeReads (recipient Covers Bounds)

/-- Source inputs in declaration order. Ledger observations and circuit
outputs are absent, including the flattened aliases for recipientPk. -/
def environment (w : Witness) (streams : InputStreams) : EvalEnv :=
  [("recipient", .bytes 32 (recipient w.native)),
   ("value", .uint uint128Max (w.native "%input_value").val),
   ("recipientPk", .jubjubPoint (w.native "%input_recipientPk_x").val
     (w.native "%input_recipientPk_y").val),
   ("previousC1X", .native (w.native "%input_previousC1X").val),
   ("previousC1Y", .native (w.native "%input_previousC1Y").val),
   ("previousC2X", .native (w.native "%input_previousC2X").val),
   ("previousC2Y", .native (w.native "%input_previousC2Y").val),
   ("epoch", .uint (2 ^ 64 - 1) (w.native "%input_epoch").val),
   ("$helper8", .bytes 32 (streams.privateValues.map Fin.val))]

/-- Project the three call fields, first seven public fields and private
bytes. The circuit supplies the point-validity check in checked_inputs. -/
def reconstruct (args : List Scalar) (streams : InputStreams) : Option EvalEnv := do
  let [hi, lo, amount] := args | none
  let [x, y, a, b, c, d, epoch] := streams.publicValues.take 7 | none
  guard (hi.val < 256 ∧ lo.val < 2 ^ 248 ∧ amount.val ≤ uint128Max ∧
    epoch.val ≤ 2 ^ 64 - 1 ∧ streams.privateValues.length = 32 ∧
    streams.privateValues.all (fun byte => byte.val < 256) = Bool.true)
  return [("recipient", .bytes 32 (littleEndian lo.val 31 ++ [hi.val])),
    ("value", .uint uint128Max amount.val), ("recipientPk", .jubjubPoint x.val y.val),
    ("previousC1X", .native a.val), ("previousC1Y", .native b.val),
    ("previousC2X", .native c.val), ("previousC2Y", .native d.val),
    ("epoch", .uint (2 ^ 64 - 1) epoch.val),
    ("$helper8", .bytes 32 (streams.privateValues.map Fin.val))]

def schema : List (String × Ty) :=
  [("recipient", .bytes 32), ("value", .uint uint128Max), ("recipientPk", .jubjubPoint),
   ("previousC1X", .native), ("previousC1Y", .native),
   ("previousC2X", .native), ("previousC2Y", .native),
   ("epoch", .uint (2 ^ 64 - 1)), ("$helper8", .bytes 32)]

theorem actual_inputs : mintEntry.circuit.inputs.map (fun i => (i.name, i.ty)) = schema := by
  with_unfolding_all rfl

/-- Check references with the source evaluator itself. It requires both a
matching type and the canonicality predicate used by Circuit.run. -/
structure Canonical (ctx : EvalContext) (env : EvalEnv) : Prop where
  names : env.map Prod.fst = mintEntry.circuit.inputs.map Input.name
  unique : uniqueNames (env.map Prod.fst) = Bool.true
  references : ∀ input ∈ mintEntry.circuit.inputs,
    ∃ v, (Expr.ref input.name : Expr input.ty).eval ctx env = .ok v

variable {ctx : EvalContext} {hash : Hash} {p : MintProgram} {w : Witness}
    {args : List Scalar} {streams : InputStreams} {groups : List (List Scalar)}

private theorem seed_size (layout : Layout p) (sat : Satisfies ctx hash p w args streams groups) :
    streams.privateValues.length = 32 := by
  rw [(typed_inputs layout sat).2.2.1, List.length_map]
  rfl

theorem from_tapes (header : p.arguments = supplyCall.arguments) (layout : Layout p)
    (covers : Covers p) (sat : Satisfies ctx hash p w args streams groups) :
    reconstruct args streams = some (environment w streams) := by
  obtain ⟨hi, lo, _, bytes, pub⟩ := typed_inputs layout sat
  have bounds := ConfidentialTokenMintNativeReads.bounded covers sat
  have bytesOk : streams.privateValues.all (fun byte => byte.val < 256) = Bool.true :=
    List.all_eq_true.mpr fun b mem => decide_eq_true (bytes b mem)
  have width := And.intro hi (And.intro lo (And.intro bounds.amount
    (And.intro bounds.epoch (And.intro (seed_size layout sat) bytesOk))))
  have argsEq := sat.arguments.symm
  rw [header] at argsEq
  unfold reconstruct
  rw [argsEq, pub]
  simp only [supplyCall, List.map_cons, List.map_nil, publicNames, List.take_succ_cons,
    List.take_zero, guard, ite_eq_left width]
  rfl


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

private theorem point_admitted {env : EvalEnv} {name : String} {x y : Nat}
    (found : env.lookup name = some (.jubjubPoint x y)) (modulus : ctx.modulus = Field.modulus)
    (valid : ValidPoint ctx (x, y)) : Admitted ctx env (name, .jubjubPoint) := by
  refine ⟨(x, y), ?_⟩
  obtain ⟨hx, hy, valid⟩ := valid
  change x < Field.modulus at hx
  change y < Field.modulus at hy
  simp [Expr.eval, found, Value.as, canonical_eq, modulus, hx, hy, valid] <;> rfl

theorem canonical (layout : Layout p) (covers : Covers p)
    (sat : Satisfies ctx hash p w args streams groups) :
    Canonical ctx (environment w streams) := by
  have bounds := ConfidentialTokenMintNativeReads.bounded covers sat
  have seedValid : ValidDigest (streams.privateValues.map Fin.val) := by
    refine ⟨by rw [List.length_map, seed_size layout sat], ?_⟩
    intro b mem
    obtain ⟨byte, h, rfl⟩ := List.mem_map.mp mem
    exact (typed_inputs layout sat).2.2.2.1 byte h
  refine ⟨?_, ?_, ?_⟩
  · have names := congrArg (List.map Prod.fst) actual_inputs
    rw [List.map_map] at names
    exact names.symm
  · rfl
  · have admitted : ∀ field ∈ schema, Admitted ctx (environment w streams) field := by
      simp only [schema, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨bytes_admitted rfl (ConfidentialTokenMintNativeReads.recipient_valid layout sat),
        uint_admitted _ rfl sat.modulus (by decide) bounds.amount,
        point_admitted rfl sat.modulus bounds.point,
        native_admitted (w.native "%input_previousC1X") rfl sat.modulus,
        native_admitted (w.native "%input_previousC1Y") rfl sat.modulus,
        native_admitted (w.native "%input_previousC2X") rfl sat.modulus,
        native_admitted (w.native "%input_previousC2Y") rfl sat.modulus,
        uint_admitted _ rfl sat.modulus (by decide) bounds.epoch,
        bytes_admitted rfl seedValid⟩
    rw [← actual_inputs] at admitted
    intro input mem
    exact admitted (input.name, input.ty) (List.mem_map_of_mem mem)


/-- The checked bytes fix the input positions and their types. No success
assumption about the source evaluator appears here. -/
theorem checked_inputs {zkir impact : ArtifactBytes.Bytes}
    (checked : ConfidentialTokenMintNativeReads.check zkir impact = Bool.true)
    (decoded : ConfidentialTokenMintRelation.decode (ArtifactBytes.tree zkir) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    reconstruct args streams = some (environment w streams) ∧
      Canonical ctx (environment w streams) := by
  obtain ⟨_, _, _, _, program, found, header, layout, covers⟩ :=
    ConfidentialTokenMintNativeReads.check_sound checked
  rw [decoded] at found
  cases found
  exact ⟨from_tapes header layout covers sat, canonical layout covers sat⟩

/-- Changing the remaining twelve ledger-only fields or any auxiliary lane
leaves the source input environment unchanged. -/
theorem determined {zkir impact : ArtifactBytes.Bytes} {other : Witness}
    {more : InputStreams} {otherGroups : List (List Scalar)}
    (checked : ConfidentialTokenMintNativeReads.check zkir impact = Bool.true)
    (decoded : ConfidentialTokenMintRelation.decode (ArtifactBytes.tree zkir) = .ok p)
    (first : Satisfies ctx hash p w args streams groups)
    (second : Satisfies ctx hash p other args more otherGroups)
    (pub : streams.publicValues.take 7 = more.publicValues.take 7)
    (priv : streams.privateValues = more.privateValues) :
    environment w streams = environment other more := by
  have same : reconstruct args streams = reconstruct args more := by
    unfold reconstruct
    rw [pub, priv]
  rw [(checked_inputs checked decoded first).1,
    (checked_inputs checked decoded second).1] at same
  exact Option.some.inj same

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
    (validated : mintEntry.circuit.validate (evaluationCapabilities ctx) = .ok ()) :
    mintEntry.circuit.run ctx env = (do
      runConstraints ctx env mintEntry.circuit.constraints
      mintEntry.circuit.outputs.mapM fun o => do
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
    have declared : pair.1 ∈ mintEntry.circuit.inputs.map Input.name := by
      rw [← valid.names]
      exact List.mem_map_of_mem mem
    obtain ⟨i, hi, same⟩ := List.mem_map.mp declared
    have existsName : mintEntry.circuit.inputs.any (fun i => i.name == pair.1) = Bool.true :=
      List.any_eq_true.mpr ⟨i, hi, beq_iff_eq.mpr same⟩
    simp [existsName] <;> rfl


/-- The validation capabilities depend only on the field modulus. -/
theorem validated (modulus : ctx.modulus = Field.modulus) :
    mintEntry.circuit.validate (evaluationCapabilities ctx) = .ok () := by
  unfold evaluationCapabilities
  rw [modulus]
  with_unfolding_all rfl

/-- The decoded assignment discharges all validation and input checks in
the actual source run. Constraints and outputs remain explicit. -/
theorem checked_run {zkir impact : ArtifactBytes.Bytes}
    (checked : ConfidentialTokenMintNativeReads.check zkir impact = Bool.true)
    (decoded : ConfidentialTokenMintRelation.decode (ArtifactBytes.tree zkir) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    mintEntry.circuit.run ctx (environment w streams) = (do
      runConstraints ctx (environment w streams) mintEntry.circuit.constraints
      mintEntry.circuit.outputs.mapM fun o => do
        pure (o.name, Value.pack o.ty (← o.value.eval ctx (environment w streams)))) :=
  run_of_canonical (checked_inputs checked decoded sat).2 (validated sat.modulus)

/-- A private seed must contain exactly 32 bytes. A public epoch must fit
its source type even when its native field encoding is canonical. -/
theorem malformed_inputs :
    let args := [zero, zero, one]
    let pub := List.replicate 19 zero
    let seed := List.replicate 32 zero
    reconstruct args ⟨pub, seed.drop 1⟩ = none ∧
    reconstruct args ⟨pub, seed.set 0 (scalar 256)⟩ = none ∧
    reconstruct args ⟨pub.set 6 (scalar (2 ^ 64)), seed⟩ = none := by
  exact ⟨rfl, rfl, rfl⟩

end OpenZeppelinPort.ConfidentialTokenMintSourceInputs
