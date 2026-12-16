import proofs.ConfidentialTokenBurnReconstruct
import proofs.ConfidentialTokenBurnForwardOutputs
import proofs.ConfidentialTokenBurnForwardRecords
import proofs.ConfidentialTokenBurnForwardWrites

namespace OpenZeppelinPort.ConfidentialTokenBurn.ForwardEffects

open Noctium Verification NativeRelation
open ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenMintNativeMeaning (ValidDigest ValidPoint)
open Reads (Values)
open PrivateTape (Inputs)

private abbrev Entries := List (Value × LedgerValue)

private def checks : List Effect := [
  .readCell "initialized" "isInitialized" .bool,
  .require (.eq (.ref "isInitialized") (.bool _root_.Bool.true)),
  .memberPath "encryptionKeys" "registered" (burnAccountPath 735 27),
  .require (.eq (.ref "registered") (.bool _root_.Bool.true)),
  .readCompositePath "encryptionKeys" "senderKey" (burnAccountPath 737 25)
    (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
    [("senderKey_x", .native), ("senderKey_y", .native)],
  .require (.eq (ty := .native) (.ref "senderKey_x") (.ref "result.keyX")),
  .require (.eq (ty := .native) (.ref "senderKey_y") (.ref "result.keyY")),
  .readCompositePath "balances" "oldBalance" (burnAccountPath 740 19)
    (.structure "OpenZeppelinPort.ConfidentialToken.SpendableCiphertext")
    [("oldBalance_c1x", .native), ("oldBalance_c1y", .native),
     ("oldBalance_c2x", .native), ("oldBalance_c2y", .native)],
  .require (.eq (ty := .native) (.ref "oldBalance_c1x") (.ref "balanceC1X")),
  .require (.eq (ty := .native) (.ref "oldBalance_c1y") (.ref "balanceC1Y")),
  .require (.eq (ty := .native) (.ref "oldBalance_c2x") (.ref "balanceC2X")),
  .require (.eq (ty := .native) (.ref "oldBalance_c2y") (.ref "balanceC2Y"))]

variable {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {addr : List Nat} {es : Entries} {l c : Nat}

private theorem member_ok {name dst : String} {present : _root_.Bool}
    (valid : ValidDigest addr) (input : env.lookup "accountId" = some (.bytes 32 addr))
    (root : state.trees.lookup name = some (.map es))
    (existsKey : (es.lookup (.bytes 32 addr)).isSome = present) :
    runEffectWithEnv ctx (.memberPath name dst (burnAccountPath l c)) env state =
      .ok ((dst, .bool present) :: env, state) := by
  have mem : (mint_semantics_helper% treeMember) (.map es) [.bytes 32 addr] =
      .ok present := by rw [← existsKey]; rfl
  simp only [runEffectWithEnv, ForwardWrites.path_ok valid input, root, mem, Bind.bind, Except.bind]
  rfl

private theorem lookup_ok {value : LedgerValue}
    (found : es.lookup (.bytes 32 addr) = some value) :
    (mint_semantics_helper% treeLookup) (.map es) [.bytes 32 addr] = some value := by
  change (es.lookup (.bytes 32 addr)).bind (fun v => some v) = _
  rw [found]
  rfl

private theorem bind_record (modulus : ctx.modulus = Field.modulus)
    (xs : List (String × Scalar)) (te ce : String) :
    (mint_semantics_helper% checkedRecordBindings) ctx (xs.map fun x => (x.1, .native))
      (xs.map fun x => .native x.2.val) te ce =
      .ok (xs.map fun x => (x.1, .native x.2.val)) := by
  change (if ((xs.map _).length == (xs.map _).length) = Bool.true then
    ((xs.map _).zip (xs.map _)).mapM _ else Except.error te) = _
  simp only [List.length_map, beq_self_eq_true, ite_true]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, ih]
    simp [Value.as, canonical_eq, x.2.isLt, modulus] <;> rfl

private theorem read_ok {name dst : String} {ty : Types.CompositeType}
    (xs : List (String × Scalar)) (modulus : ctx.modulus = Field.modulus)
    (valid : ValidDigest addr) (input : env.lookup "accountId" = some (.bytes 32 addr))
    (root : state.trees.lookup name = some (.map es))
    (found : es.lookup (.bytes 32 addr) = some (.composite ty (xs.map fun x => .native x.2.val))) :
    runEffectWithEnv ctx (.readCompositePath name dst (burnAccountPath l c) ty
      (xs.map fun x => (x.1, .native))) env state =
      .ok (env ++ xs.map (fun x => (x.1, .native x.2.val)), state) := by
  simp only [runEffectWithEnv, ForwardWrites.path_ok valid input, root, lookup_ok found,
    beq_self_eq_true, bind_record modulus,
    Bind.bind, Except.bind]
  rfl

private theorem native_eq {lhs rhs : String} {x : Scalar}
    (modulus : ctx.modulus = Field.modulus)
    (left : env.lookup lhs = some (.native x.val)) (right : env.lookup rhs = some (.native x.val)) :
    runEffectWithEnv ctx (.require (.eq (ty := .native) (.ref lhs) (.ref rhs)))
      env state = .ok (env, state) := by
  simp [runEffectWithEnv, Expr.eval, left, right, Value.as, canonical_eq,
    modulus, x.isLt, sameValue_native_eq, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem initialized_ok (empty : ctx.pagedBindings = [])
    (emptyV2 : ctx.pagedBindingsV2 = [])
    (ok : state.cells.lookup "initialized" = some (.bool Bool.true)) :
    runEffectWithEnv ctx (.readCell "initialized" "isInitialized" .bool) env state =
      .ok (("isInitialized", .bool Bool.true) :: env, state) := by
  simp [runEffectWithEnv, ok, empty, emptyV2, List.any_nil]
  rfl

private theorem advance {effect : Effect} {rest : List Effect} {middle last : EvalEnv}
    (noWrite : effect.writeTarget = none)
    (ok : runEffectWithEnv ctx effect env state = .ok (middle, state))
    (remaining : runEffectsWithEnv ctx rest middle state = .ok (last, state)) :
    runEffectsWithEnv ctx (effect :: rest) env state = .ok (last, state) := by
  rw [← runEffectsWithEnv_singleton_no_writeTarget ctx effect env state noWrite] at ok
  change runEffectsWithEnv ctx ([effect] ++ rest) env state = _
  unfold runEffectsWithEnv at ok ⊢
  rw [List.foldlM_append, ok]
  exact remaining

private def pre (env : EvalEnv) (v : Values) : EvalEnv :=
  (("registered", .bool Bool.true) :: ("isInitialized", .bool Bool.true) :: env) ++
    [("senderKey_x", .native v.kx.val), ("senderKey_y", .native v.ky.val)] ++
    [("oldBalance_c1x", .native v.a.val), ("oldBalance_c1y", .native v.b.val),
     ("oldBalance_c2x", .native v.c.val), ("oldBalance_c2y", .native v.d.val)]

variable {i : Inputs} {v : Values} {res : Prepare.Result}

private def start (i : Inputs) (v : Values) (res : Prepare.Result) :=
  ForwardOutputs.values v res ++ Admission.environment res.address v i

set_option maxHeartbeats 2000000 in
private theorem prelude (modulus : ctx.modulus = Field.modulus)
    (valid : ValidDigest res.address) (found : ForwardRecords.Found state res.address v)
    (i : Inputs) :
    runEffectsWithEnv (installed ctx) (burnEntry.effects.take 12) (start i v res)
      (initial state) = .ok (pre (start i v res) v, initial state) := by
  have shape : burnEntry.effects.take 12 = checks := by
    unfold burnEntry checks burnAccountPath
    with_unfolding_all rfl
  rw [shape]
  unfold checks
  obtain ⟨init,⟨ks,kr,kf⟩,⟨bs,br,bf⟩⟩ := found
  have m : (installed ctx).modulus = Field.modulus := modulus
  refine advance rfl (initialized_ok rfl rfl init) ?_
  refine advance rfl (middle := ("isInitialized", .bool Bool.true) :: start i v res)
    (by with_unfolding_all rfl) ?_
  refine advance rfl (member_ok (present := Bool.true) valid (by rfl) kr (by rw [kf]; rfl)) ?_
  refine advance rfl (middle := ("registered", .bool Bool.true) ::
    ("isInitialized", .bool Bool.true) :: start i v res) (by with_unfolding_all rfl) ?_
  refine advance rfl (read_ok [("senderKey_x", v.kx), ("senderKey_y", v.ky)] m
    valid (by rfl) kr kf) ?_
  refine advance rfl (native_eq (x := v.kx) m (by rfl) (by rfl)) ?_
  refine advance rfl (native_eq (x := v.ky) m (by rfl) (by rfl)) ?_
  refine advance rfl (read_ok [("oldBalance_c1x", v.a), ("oldBalance_c1y", v.b),
    ("oldBalance_c2x", v.c), ("oldBalance_c2y", v.d)] m valid (by rfl) br bf) ?_
  refine advance rfl (native_eq (x := v.a) m (by rfl) (by rfl)) ?_
  refine advance rfl (native_eq (x := v.b) m (by rfl) (by rfl)) ?_
  refine advance rfl (native_eq (x := v.c) m (by rfl) (by rfl)) ?_
  refine advance rfl (native_eq (x := v.d) m (by rfl) (by rfl)) ?_
  rfl

set_option maxRecDepth 8192 in
private theorem unguarded (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) :
    runEffectsWithGuardsAndEnv (installed ctx) burnEntry.effects burnEntry.effectGuards env state =
      runEffectsWithEnv (installed ctx) burnEntry.effects env state := by
  obtain ⟨_,_,_,noGuards,aligned,_⟩ := burn_operations
  rw [runEffectsWithGuardsAndEnv, aligned, noGuards]
  with_unfolding_all rfl

/-- The return expression reads the same account as the ledger operations. -/
theorem returned (ctx : EvalContext) (valid : ValidDigest addr)
    (input : env.lookup "accountId" = some (.bytes 32 addr)) :
    Entrypoint.evalReturns (installed ctx) burnEntry env = .ok [("caller", .bytes 32 addr)] := by
  have shape : burnEntry.returns = [{
      name := "caller"
      ty := .bytes 32
      value := .ref "accountId"
      span := ⟨"examples/openzeppelin/ConfidentialToken.lean", 749, 5⟩ }] := by
    with_unfolding_all rfl
  have all : addr.all (· ≤ 255) = Bool.true :=
    List.all_eq_true.mpr fun b mem => decide_eq_true (Nat.le_of_lt_succ (valid.2 b mem))
  simp only [Entrypoint.evalReturns, shape, List.mapM_cons, Expr.eval, input, Value.as,
    canonical_eq, valid.1, all, beq_self_eq_true, Bool.and_self, ite_true,
    Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]
  rfl

private theorem combine (modulus : ctx.modulus = Field.modulus)
    (valid : ValidDigest res.address) (found : ForwardRecords.Found state res.address v)
    {last : EvalEnv} {next : LedgerState}
    (suffix : runEffectsWithEnv (installed ctx) (burnEntry.effects.drop 12)
        (pre (start i v res) v) (initial state) = .ok (last, next)) :
    runEffectsWithGuardsAndEnv (installed ctx) burnEntry.effects burnEntry.effectGuards
      (ForwardOutputs.values v res ++ Admission.environment res.address v i)
      (initial state) = .ok (last, next) := by
  rw [unguarded, ← List.take_append_drop 12 burnEntry.effects]
  have prior := prelude modulus valid found i
  change runEffectsWithEnv _ _ (start i v res) _ = _
  unfold runEffectsWithEnv at prior ⊢
  rw [List.foldlM_append, prior]
  exact suffix

/-- Run the fifteen direct burn effects with the prepared output coordinates.
    The resulting environment still binds the address used for both reads. -/
theorem run (modulus : ctx.modulus = Field.modulus) (ok : Prepare.prepare ctx i v = some res)
    (found : ForwardRecords.Found state res.address v) (supply : Fin (2^128))
    (total : state.cells.lookup "totalSupply" = some (.uint uint128Max supply.val))
    (enough : i.amount.val ≤ supply.val) :
    ∃ finalEnv next, runEffectsWithGuardsAndEnv (installed ctx) burnEntry.effects
      burnEntry.effectGuards (ForwardOutputs.values v res ++ Admission.environment res.address v i)
      (initial state) = .ok (finalEnv, next) ∧
      finalEnv.lookup "accountId" = some (.bytes 32 res.address) := by
  obtain ⟨caller,_,_,curve⟩ := Prepare.prepared ok
  have valid := caller.validAddress
  have points := (CurveWitness.validated curve.validated).1
  have first : ValidPoint ctx res.curve.first :=
    points ("%v207", res.curve.first) (by simp [CurveWitness.points])
  have second : ValidPoint ctx res.curve.second :=
    points ("%v211", res.curve.second) (by simp [CurveWitness.points])
  obtain ⟨src,root,_⟩ := found.balances
  obtain ⟨last,next,suffix,kept⟩ := ForwardWrites.finish modulus res.address valid
    (pre (start i v res) v) state supply i.amount enough total ⟨src,root⟩ rfl rfl
    res.curve.first res.curve.second first second rfl rfl rfl rfl
  exact ⟨last, next, combine modulus valid found suffix, kept⟩

end OpenZeppelinPort.ConfidentialTokenBurn.ForwardEffects
