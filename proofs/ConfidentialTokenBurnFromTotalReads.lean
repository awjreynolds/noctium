import proofs.ConfidentialTokenBurnFromTotalOutputs
import proofs.ConfidentialTokenBurnFromTotalRecords
import proofs.ConfidentialTokenBurnFromEpochInitialization

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.TotalReads

open Noctium Verification NativeRelation
open ConfidentialTokenMintSupply MintTrace EpochTrace
open ConfidentialTokenMintNativeMeaning (ValidDigest)
open CompleteWitness (Result)
open Randomizers (Params)
open TotalRecords (Found keyValue escrowValue)

variable {ctx : EvalContext} {env mid : EvalEnv} {state : LedgerState}
  {owner spender : List Nat} {path : List Value} {root : LedgerValue}

/-- Prepend one successful step to a successful run of the rest. -/
theorem advance {start next finish : Frame} {item : Effect × Nat} {rest : Items}
    (ok : step ctx start item = .ok next)
    (more : forIn rest next (callerStep burnFromEntry (mintEffectContext ctx)) = .ok finish) :
    forIn (item :: rest) start (callerStep burnFromEntry (mintEffectContext ctx)) =
      .ok finish := by
  rw [List.forIn_cons]
  unfold step at ok
  simp only [callerStep, ok]
  exact more

private def simple : Effect → _root_.Bool
  | .readCell .. | .memberPath .. | .require .. | .readCompositePath .. |
      .writeCompositePath .. | .writeCell .. => Bool.true
  | _ => Bool.false

theorem plain {effect : Effect} {n : Nat} (kind : simple effect = Bool.true)
    (unguarded : callerGuard burnFromEntry n = none) :
    step ctx (env, state) (effect, n) =
      runEffectWithEnv (mintEffectContext ctx) effect env state := by
  unfold step
  rw [unguarded, (mint_semantics_helper% runGuardedEffectStep_unguarded)]
  mint_unfold_semantics runGuardedActiveEffect
  mint_unfold_semantics protectPagedEffect
  cases effect <;> simp only [simple, Bool.false_eq_true] at kind
  all_goals
    simp [Effect.writeTarget, mintEffectContext, runEffectWithEnv, Bind.bind, Except.bind]
    rfl

def ownerPath (line column : Nat) : List PathKey :=
  [.mk (.bytes 32) (.disclose ⟨"examples/openzeppelin/ConfidentialToken.lean", line, column⟩
    (.ref "fromAddress"))]

def spenderPath (line column : Nat) : List PathKey :=
  [.mk (.bytes 32) (.disclose ⟨"examples/openzeppelin/ConfidentialToken.lean", line, column⟩
    (.ref "spenderId"))]

private theorem key_step {name : String} {addr : List Nat} {span : SourceSpan}
    (valid : ValidDigest addr) (found : env.lookup name = some (.bytes 32 addr)) :
    (do
      let value ← (Expr.disclose span (.ref name) : Expr (.bytes 32)).eval ctx env
      if !(mint_semantics_helper% canonical) ctx (.bytes 32) value then
        throw "noncanonical nested map key"
      pure (Value.pack (.bytes 32) value) : Except String Value) = .ok (.bytes 32 addr) := by
  have accepted : (mint_semantics_helper% canonical) ctx (.bytes 32) addr = Bool.true := by
    rw [canonical_eq]
    exact ConfidentialTokenMintBalanceConstruction.valid_digest valid
  have value : (Expr.disclose span (.ref name) : Expr (.bytes 32)).eval ctx env = .ok addr := by
    rw [disclose_evaluation]
    exact ConfidentialTokenMintBalanceConstruction.eval_bytes_ref found valid
  rw [value]
  simp only [Bind.bind, Except.bind, accepted, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

theorem owner_eval (valid : ValidDigest owner)
    (found : env.lookup "fromAddress" = some (.bytes 32 owner)) (l c : Nat) :
    (mint_semantics_helper% evaluatePath) ctx env (ownerPath l c) = .ok [.bytes 32 owner] := by
  mint_unfold_semantics evaluatePath
  simp only [ownerPath, List.mapM_cons, List.mapM_nil, key_step valid found]
  rfl

theorem spender_eval (valid : ValidDigest spender)
    (found : env.lookup "spenderId" = some (.bytes 32 spender)) (l c : Nat) :
    (mint_semantics_helper% evaluatePath) ctx env (spenderPath l c) =
      .ok [.bytes 32 spender] := by
  mint_unfold_semantics evaluatePath
  simp only [spenderPath, List.mapM_cons, List.mapM_nil, key_step valid found]
  rfl

theorem pair_eval (vo : ValidDigest owner) (vs : ValidDigest spender)
    (o : env.lookup "fromAddress" = some (.bytes 32 owner))
    (s : env.lookup "spenderId" = some (.bytes 32 spender)) (l c d : Nat) :
    (mint_semantics_helper% evaluatePath) ctx env (escrowPath l c d) =
      .ok [.bytes 32 owner, .bytes 32 spender] := by
  mint_unfold_semantics evaluatePath
  simp only [escrowPath, List.mapM_cons, List.mapM_nil, key_step vo o, key_step vs s]
  rfl

theorem member_ok {name dst : String} {keys : List PathKey} {present : _root_.Bool}
    (at_ : (mint_semantics_helper% evaluatePath) ctx env keys = .ok path)
    (found : state.trees.lookup name = some root)
    (mem : (mint_semantics_helper% treeMember) root path = .ok present) :
    runEffectWithEnv ctx (.memberPath name dst keys) env state =
      .ok ((dst, .bool present) :: env, state) := by
  simp only [runEffectWithEnv, at_, found, mem, Bind.bind, Except.bind]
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

theorem read_ok {name dst : String} {ty : Types.CompositeType} {keys : List PathKey}
    (xs : List (String × Scalar)) (modulus : ctx.modulus = Field.modulus)
    (at_ : (mint_semantics_helper% evaluatePath) ctx env keys = .ok path)
    (found : state.trees.lookup name = some root)
    (leaf : (mint_semantics_helper% treeLookup) root path =
      some (.composite ty (xs.map fun x => .native x.2.val))) :
    runEffectWithEnv ctx (.readCompositePath name dst keys ty
      (xs.map fun x => (x.1, .native))) env state =
      .ok (env ++ xs.map (fun x => (x.1, .native x.2.val)), state) := by
  simp only [runEffectWithEnv, at_, found, leaf, beq_self_eq_true, bind_record modulus,
    Bind.bind, Except.bind]
  rfl

theorem native_eq {lhs rhs : String} {x : Scalar} (modulus : ctx.modulus = Field.modulus)
    (left : env.lookup lhs = some (.native x.val)) (right : env.lookup rhs = some (.native x.val)) :
    runEffectWithEnv ctx (.require (.eq (ty := .native) (.ref lhs) (.ref rhs)))
      env state = .ok (env, state) := by
  simp [runEffectWithEnv, Expr.eval, left, right, Value.as, canonical_eq,
    modulus, x.isLt, sameValue_native_eq, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- A stored coordinate matches the coordinate of a valid public point. -/
theorem coordinate_eq {field point : String} {index : Nat} {x : Scalar} {p : RecordInputs.Pair}
    (modulus : ctx.modulus = Field.modulus)
    (valid : ConfidentialTokenMintNativeMeaning.ValidPoint ctx (RecordInputs.point p))
    (left : env.lookup field = some (.native x.val))
    (right : env.lookup point = some (.jubjubPoint p.1.val p.2.val))
    (same : x = if index = 0 then p.1 else p.2) (known : index = 0 ∨ index = 1) :
    runEffectWithEnv ctx (.require (.eq (.ref field) (.jubjubCoordinate (.ref point) index)))
      env state = .ok (env, state) := by
  have l := ConfidentialTokenMintBalanceConstruction.native_ref (ctx := ctx) modulus left
  have r := ConfidentialTokenMintBalanceConstruction.point_ref (ctx := ctx)
    (q := RecordInputs.point p) modulus valid right
  have both : (Expr.eq (.ref field) (.jubjubCoordinate (.ref point) index)).eval ctx env =
      .ok Bool.true := by
    rcases known with rfl | rfl <;>
      simp [Expr.eval.eq_30, Expr.eval, l, r, same, RecordInputs.point, sameValue_native_eq,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp only [runEffectWithEnv, both]
  rfl

private theorem initialized_ok
    (ok : state.cells.lookup "initialized" = some (.bool Bool.true)) :
    runEffectWithEnv (mintEffectContext ctx) (.readCell "initialized" "isInitialized" .bool)
      env state = .ok (("isInitialized", .bool Bool.true) :: env, state) := by
  simp [runEffectWithEnv, mintEffectContext, ok, List.any_nil]
  rfl

private def flagged (name : String) : Effect :=
  .require (.eq (.ref name) (.bool Bool.true))
private def stored (field result : String) : Effect :=
  .require (.eq (ty := .native) (.ref field) (.ref result))
private def coordinate (field point : String) (index : Nat) : Effect :=
  .require (.eq (.ref field) (.jubjubCoordinate (.ref point) index))
private def readKey (dst : String) (path : List PathKey) : Effect :=
  .readCompositePath "encryptionKeys" dst path
    (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
    [(dst ++ "_x", .native), (dst ++ "_y", .native)]

private def escrowNames := [
  "oldEscrow_spenderCtC1X", "oldEscrow_spenderCtC1Y",
  "oldEscrow_spenderCtC2X", "oldEscrow_spenderCtC2Y",
  "oldEscrow_ownerCtC1X", "oldEscrow_ownerCtC1Y",
  "oldEscrow_ownerCtC2X", "oldEscrow_ownerCtC2Y",
  "oldEscrow_ownerMemoEphemeralX", "oldEscrow_ownerMemoEphemeralY",
  "oldEscrow_ownerMemoAmount"]

private def reads : Items := [
  (.readCell "initialized" "isInitialized" .bool, 0), (flagged "isInitialized", 1),
  (.memberPath "encryptionKeys" "ownerRegistered" (ownerPath 964 27), 2),
  (flagged "ownerRegistered", 3),
  (.memberPath "encryptionKeys" "spenderRegistered" (spenderPath 966 27), 4),
  (flagged "spenderRegistered", 5),
  (readKey "storedSpenderKey" (spenderPath 968 25), 6),
  (stored "storedSpenderKey_x" "result.spenderKeyX", 7),
  (stored "storedSpenderKey_y" "result.spenderKeyY", 8),
  (readKey "storedOwnerKey" (ownerPath 971 25), 9),
  (coordinate "storedOwnerKey_x" "ownerPk" 0, 10),
  (coordinate "storedOwnerKey_y" "ownerPk" 1, 11),
  (.memberPath "escrow" "ownerEscrowPresent" (ownerPath 974 19), 12),
  (flagged "ownerEscrowPresent", 13),
  (.memberPath "escrow" "escrowPresent" (escrowPath 976 19 42), 14),
  (flagged "escrowPresent", 15),
  (.readCompositePath "escrow" "oldEscrow" (escrowPath 978 17 40)
    (.structure "OpenZeppelinPort.ConfidentialToken.EscrowEntry")
    (escrowNames.map fun name => (name, Ty.native)), 16),
  (coordinate "oldEscrow_spenderCtC1X" "spenderC1" 0, 17),
  (coordinate "oldEscrow_spenderCtC1Y" "spenderC1" 1, 18),
  (coordinate "oldEscrow_spenderCtC2X" "spenderC2" 0, 19),
  (coordinate "oldEscrow_spenderCtC2Y" "spenderC2" 1, 20),
  (coordinate "oldEscrow_ownerCtC1X" "ownerC1" 0, 21),
  (coordinate "oldEscrow_ownerCtC1Y" "ownerC1" 1, 22),
  (coordinate "oldEscrow_ownerCtC2X" "ownerC2" 0, 23),
  (coordinate "oldEscrow_ownerCtC2Y" "ownerC2" 1, 24)]

set_option maxRecDepth 8192 in
private theorem reads_shape : before = reads := by
  with_unfolding_all rfl

/-- Run one unguarded effect through the ordinary effect semantics. -/
theorem next {effect : Effect} {n : Nat} {middle finish : Frame} {rest : Items}
    (kind : simple effect = Bool.true) (unguarded : callerGuard burnFromEntry n = none)
    (ok : runEffectWithEnv (mintEffectContext ctx) effect env state = .ok middle)
    (more : forIn rest middle (callerStep burnFromEntry (mintEffectContext ctx)) = .ok finish) :
    forIn ((effect, n) :: rest) (env, state)
      (callerStep burnFromEntry (mintEffectContext ctx)) = .ok finish :=
  advance ((plain kind unguarded).trans ok) more

private theorem flag_ok {name : String} (found : env.lookup name = some (.bool Bool.true)) :
    runEffectWithEnv ctx (flagged name) env state = .ok (env, state) := by
  have value : (Expr.eq (.ref name) (.bool Bool.true)).eval ctx env = .ok Bool.true := by
    simp [Expr.eval, found, Value.as, canonical_eq, Bind.bind, Except.bind, Pure.pure,
      Except.pure] <;> rfl
  simp only [flagged, runEffectWithEnv, value]
  rfl

private theorem member_one {es : Tree} {k : Value} {v : LedgerValue}
    (found : es.lookup k = some v) :
    (mint_semantics_helper% treeMember) (.map es) [k] = .ok Bool.true := by
  have eq : (mint_semantics_helper% treeMember) (.map es) [k] = .ok (es.lookup k).isSome := rfl
  rw [eq, found]
  rfl

private theorem lookup_one {es : Tree} {k : Value} {v : LedgerValue}
    (found : es.lookup k = some v) :
    (mint_semantics_helper% treeLookup) (.map es) [k] = some v := by
  change (es.lookup k).bind some = _
  rw [found]
  rfl

theorem lookup_two {es xs : Tree} {k l : Value} {v : LedgerValue}
    (outer : es.lookup k = some (.map xs)) (inner : xs.lookup l = some v) :
    (mint_semantics_helper% treeLookup) (.map es) [k, l] = some v := by
  change (es.lookup k).bind (fun c => (mint_semantics_helper% treeLookup) c [l]) = _
  rw [outer]
  exact lookup_one inner

theorem member_two {es xs : Tree} {k l : Value}
    (outer : es.lookup k = some (.map xs)) :
    (mint_semantics_helper% treeMember) (.map es) [k, l] = .ok (xs.lookup l).isSome := by
  mint_unfold_semantics treeMember
  simp only [List.length_cons, List.length_nil, List.take, lookup_one outer]
  rfl

/-- The frame in which the effects start. -/
def entering (a : Params) (out : Result) : EvalEnv :=
  TotalOutputs.results a out ++ SourceArguments.bindings a

/-- Bindings after the twenty-five reads and checks. -/
def loaded (a : Params) (out : Result) : EvalEnv :=
  ("escrowPresent", .bool Bool.true) :: ("ownerEscrowPresent", .bool Bool.true) ::
    ("spenderRegistered", .bool Bool.true) :: ("ownerRegistered", .bool Bool.true) ::
    ("isInitialized", .bool Bool.true) :: entering a out ++
    [("storedSpenderKey_x", .native a.record.spenderKey.1.val),
     ("storedSpenderKey_y", .native a.record.spenderKey.2.val)] ++
    [("storedOwnerKey_x", .native a.record.ownerKey.1.val),
     ("storedOwnerKey_y", .native a.record.ownerKey.2.val)] ++
    (escrowNames.zip a.record.values).map fun x => (x.1, .native x.2.val)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Every read and every comparison before the counter update succeeds. -/
theorem reads_run {a : Params} (out : Result) {supply : DebitWitness.Amount}
    (modulus : ctx.modulus = Field.modulus) (ready : Randomizers.Ready ctx a)
    (found : Found state a.owner a.digests.caller a.record supply) :
    forIn before (entering a out, state)
      (callerStep burnFromEntry (mintEffectContext ctx)) = .ok (loaded a out, state) := by
  obtain ⟨init, _, ⟨ks, keyRoot, ownerAt, spenderAt⟩, ⟨es, xs, root, outer, inner⟩⟩ := found
  have vo := ready.valid
  have vs := ready.digests.validCaller
  have m : (mintEffectContext ctx).modulus = Field.modulus := modulus
  have r := ready.record
  rw [reads_shape]
  unfold reads
  refine next rfl (by with_unfolding_all rfl) (initialized_ok init) ?_
  refine next rfl (by with_unfolding_all rfl) (flag_ok rfl) ?_
  refine next rfl (by with_unfolding_all rfl)
    (member_ok (owner_eval vo rfl _ _) keyRoot (member_one ownerAt)) ?_
  refine next rfl (by with_unfolding_all rfl) (flag_ok rfl) ?_
  refine next rfl (by with_unfolding_all rfl)
    (member_ok (spender_eval vs rfl _ _) keyRoot (member_one spenderAt)) ?_
  refine next rfl (by with_unfolding_all rfl) (flag_ok rfl) ?_
  refine next rfl (by with_unfolding_all rfl)
    (read_ok [("storedSpenderKey_x", a.record.spenderKey.1),
      ("storedSpenderKey_y", a.record.spenderKey.2)] m (spender_eval vs rfl _ _) keyRoot
      (lookup_one spenderAt)) ?_
  refine next rfl (by with_unfolding_all rfl)
    (native_eq (x := a.record.spenderKey.1) m rfl rfl) ?_
  refine next rfl (by with_unfolding_all rfl)
    (native_eq (x := a.record.spenderKey.2) m rfl rfl) ?_
  refine next rfl (by with_unfolding_all rfl)
    (read_ok [("storedOwnerKey_x", a.record.ownerKey.1),
      ("storedOwnerKey_y", a.record.ownerKey.2)] m (owner_eval vo rfl _ _) keyRoot
      (lookup_one ownerAt)) ?_
  refine next rfl (by with_unfolding_all rfl)
    (coordinate_eq (p := a.record.ownerKey) m r.ownerKey.2 rfl rfl rfl (.inl rfl)) ?_
  refine next rfl (by with_unfolding_all rfl)
    (coordinate_eq (p := a.record.ownerKey) m r.ownerKey.2 rfl rfl rfl (.inr rfl)) ?_
  refine next rfl (by with_unfolding_all rfl)
    (member_ok (owner_eval vo rfl _ _) root (member_one outer)) ?_
  refine next rfl (by with_unfolding_all rfl) (flag_ok rfl) ?_
  refine next rfl (by with_unfolding_all rfl)
    (member_ok (present := Bool.true) (pair_eval vo vs rfl rfl _ _ _) root
      ((member_two outer).trans (by rw [inner]; rfl))) ?_
  refine next rfl (by with_unfolding_all rfl) (flag_ok rfl) ?_
  refine next rfl (by with_unfolding_all rfl)
    (read_ok (escrowNames.zip a.record.values) m (pair_eval vo vs rfl rfl _ _ _) root
      (lookup_two outer inner)) ?_
  refine next rfl (by with_unfolding_all rfl)
    (coordinate_eq (p := a.record.s1) m r.s1.2 rfl rfl rfl (.inl rfl)) ?_
  refine next rfl (by with_unfolding_all rfl)
    (coordinate_eq (p := a.record.s1) m r.s1.2 rfl rfl rfl (.inr rfl)) ?_
  refine next rfl (by with_unfolding_all rfl)
    (coordinate_eq (p := a.record.s2) m r.s2.2 rfl rfl rfl (.inl rfl)) ?_
  refine next rfl (by with_unfolding_all rfl)
    (coordinate_eq (p := a.record.s2) m r.s2.2 rfl rfl rfl (.inr rfl)) ?_
  refine next rfl (by with_unfolding_all rfl)
    (coordinate_eq (p := a.record.o1) m r.o1.2 rfl rfl rfl (.inl rfl)) ?_
  refine next rfl (by with_unfolding_all rfl)
    (coordinate_eq (p := a.record.o1) m r.o1.2 rfl rfl rfl (.inr rfl)) ?_
  refine next rfl (by with_unfolding_all rfl)
    (coordinate_eq (p := a.record.o2) m r.o2.2 rfl rfl rfl (.inl rfl)) ?_
  refine next rfl (by with_unfolding_all rfl)
    (coordinate_eq (p := a.record.o2) m r.o2.2 rfl rfl rfl (.inr rfl)) ?_
  rfl

end OpenZeppelinPort.ConfidentialTokenBurnFrom.TotalReads
