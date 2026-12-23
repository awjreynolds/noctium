import proofs.ConfidentialTokenBurnFromTotalReads

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.TotalCounter

open Noctium Verification NativeRelation
open ConfidentialTokenMintSupply MintTrace EpochTrace EpochInitialization
open ConfidentialTokenMintNativeMeaning (ValidDigest)
open TotalReads (advance next member_ok member_two lookup_two pair_eval)

variable {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
  {owner spender : List Nat} {request : Nat} {prior : Option Nat}

/-- The counter update leaves every cell and every other tree alone. -/
def Kept (state after : LedgerState) : Prop :=
  after.cells = state.cells ∧
    ∀ query, (name != query) = Bool.true → after.trees.lookup query = state.trees.lookup query

private theorem kept_refl (state : LedgerState) : Kept state state := ⟨rfl, fun _ _ => rfl⟩

private theorem kept_trans {a b c : LedgerState} (l : Kept a b) (r : Kept b c) : Kept a c :=
  ⟨r.1.trans l.1, fun q ne => (r.2 q ne).trans (l.2 q ne)⟩

private def replaced (state : LedgerState) (root : LedgerValue) : LedgerState :=
  {state with trees := updateAssoc name root state.trees}

private theorem kept_replaced (state : LedgerState) (root : LedgerValue) :
    Kept state (replaced state root) :=
  ⟨rfl, fun _ ne => other_tree state.trees root ne⟩

private theorem owner_eval (valid : ValidDigest owner)
    (found : env.lookup "fromAddress" = some (.bytes 32 owner)) (l c : Nat) :
    (mint_semantics_helper% evaluatePath) ctx env (parentPath l c) = .ok [.bytes 32 owner] :=
  TotalReads.owner_eval valid found l c

/-- Create the owner's inner map when it is missing. -/
private theorem parent_ok (vo : ValidDigest owner)
    (fromAt : env.lookup "fromAddress" = some (.bytes 32 owner))
    (initial : SourceEncoding.priorAt state owner spender prior) :
    ∃ (present : _root_.Bool) (after : LedgerState),
      step ctx (env, state) (ownerTest, 25) =
        .ok (("spendEpochOwnerPresent", .bool present) :: env, state) ∧
      step ctx (("spendEpochOwnerPresent", .bool present) :: env, state) (create, 26) =
        .ok (("spendEpochOwnerPresent", .bool present) :: env, after) ∧
      Kept state after ∧ Stored after owner spender prior := by
  obtain ⟨owners, root, cases_⟩ := initial
  have test (present : _root_.Bool)
      (at_ : (owners.lookup (.bytes 32 owner)).isSome = present) :
      step ctx (env, state) (ownerTest, 25) =
        .ok (("spendEpochOwnerPresent", .bool present) :: env, state) := by
    rw [ownerTest_step]
    exact member_ok (owner_eval vo fromAt _ _) root (congrArg Except.ok at_)
  rcases cases_ with ⟨missing, rfl⟩ | ⟨children, outer, stored⟩
  · refine ⟨Bool.false, replaced state (.map (updateAssoc (.bytes 32 owner) (.map []) owners)),
      test _ (by rw [missing]; rfl), ?_, kept_replaced _ _,
      _, [], List.lookup_cons_self, inserted _ _ _, rfl⟩
    rw [create_step, ite_eq_right Bool.false_ne_true]
    have at_ := owner_eval (ctx := mintEffectContext ctx) (owner := owner)
      (env := ("spendEpochOwnerPresent", .bool Bool.false) :: env) vo fromAt 989 32
    have changed : (mint_semantics_helper% resetMapAt) state name [.bytes 32 owner] =
        .ok (replaced state (.map (updateAssoc (.bytes 32 owner) (.map []) owners))) := by
      mint_unfold_semantics resetMapAt
      have at_root : state.trees.lookup name = some (.map owners) := root
      simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ite_false, at_root]
      rfl
    simp only [create, runEffectWithEnv, at_, changed, Bind.bind, Except.bind]
    rfl
  · refine ⟨Bool.true, state, test _ (by rw [outer]; rfl), ?_, kept_refl _,
      owners, children, root, outer, stored⟩
    rw [create_step]
    rfl

private theorem written {owners spenders : Tree} (n : Nat)
    (outer : owners.lookup (.bytes 32 owner) = some (.map spenders)) :
    ∃ changed, (mint_semantics_helper% treeSet) (.map owners)
        [.bytes 32 owner, .bytes 32 spender] (counterValue n) = some (.map changed) ∧
      changed.lookup (.bytes 32 owner) =
        some (.map (updateAssoc (.bytes 32 spender) (counterValue n) spenders)) := by
  refine ⟨_, ?_, inserted owner _ owners⟩
  change (owners.lookup (.bytes 32 owner)).bind (fun child =>
    ((mint_semantics_helper% treeSet) child [.bytes 32 spender] (counterValue n)).bind
      fun result => some (LedgerValue.map (updateAssoc (.bytes 32 owner) result owners))) = _
  rw [outer]
  rfl

/-- Start a missing counter at zero and leave an existing counter unchanged. -/
private theorem child_ok (vo : ValidDigest owner) (vs : ValidDigest spender)
    (fromAt : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spenderId" = some (.bytes 32 spender))
    (initial : Stored state owner spender prior) :
    ∃ after, step ctx (env, state) (spenderTest, 27) =
        .ok (("spendEpochPresent", .bool prior.isSome) :: env, state) ∧
      step ctx (("spendEpochPresent", .bool prior.isSome) :: env, state) (resetEpoch, 28) =
        .ok (("spendEpochPresent", .bool prior.isSome) :: env, after) ∧
      Kept state after ∧ Stored after owner spender (some (prior.getD 0)) := by
  obtain ⟨owners, spenders, root, outer, stored⟩ := initial
  have test : step ctx (env, state) (spenderTest, 27) =
      .ok (("spendEpochPresent", .bool prior.isSome) :: env, state) := by
    rw [spenderTest_step]
    refine member_ok (pair_eval vo vs fromAt spenderAt _ _ _) root ?_
    rw [member_two outer, stored, Option.isSome_map]
  cases prior with
  | some n =>
    refine ⟨state, test, ?_, kept_refl _, owners, spenders, root, outer, stored⟩
    rw [resetEpoch_step]
    rfl
  | none =>
    obtain ⟨changed, change_, parentAt⟩ := written (spender := spender) 0 outer
    refine ⟨replaced state (.map changed), test, ?_, kept_replaced _ _,
      changed, _, List.lookup_cons_self, parentAt, inserted _ _ _⟩
    rw [resetEpoch_step]
    have at_ := pair_eval (ctx := mintEffectContext ctx)
      (env := ("spendEpochPresent", .bool Bool.false) :: env) vo vs fromAt spenderAt 994 31 54
    unfold counterValue at change_
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, resetEpoch, runEffectWithEnv,
      at_, root, change_, Bind.bind, Except.bind]
    rfl

private theorem current {n : Nat} {owners spenders : Tree}
    (modulus : ctx.modulus = Field.modulus) (bound : n ≤ maximum)
    (outer : owners.lookup (.bytes 32 owner) = some (.map spenders))
    (inner : spenders.lookup (.bytes 32 spender) = some (counterValue n)) :
    (mint_semantics_helper% counterValueAt) ctx (.map owners)
      [.bytes 32 owner, .bytes 32 spender] = .ok n := by
  have small : n < Field.modulus := Nat.lt_of_le_of_lt bound (by decide)
  mint_unfold_semantics counterValueAt
  rw [lookup_two outer inner]
  simp [counterValue, Value.as, canonical_eq, modulus, small, bound,
    show maximum ≤ ScalarPolicy.maxUint by decide]
  rfl

private theorem bump_ok {n : Nat} (modulus : ctx.modulus = Field.modulus)
    (vo : ValidDigest owner) (vs : ValidDigest spender) (bound : n + 1 ≤ maximum)
    (fromAt : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spenderId" = some (.bytes 32 spender))
    (initial : Stored state owner spender (some n)) :
    ∃ after, step ctx (env, state) (bump, 29) = .ok (env, after) ∧
      Kept state after ∧ Stored after owner spender (some (n + 1)) := by
  obtain ⟨owners, spenders, root, outer, inner⟩ := initial
  obtain ⟨changed, change_, parentAt⟩ := written (spender := spender) (n + 1) outer
  refine ⟨replaced state (.map changed), ?_, kept_replaced _ _,
    changed, _, List.lookup_cons_self, parentAt, inserted _ _ _⟩
  rw [bump_step]
  have at_ := pair_eval (ctx := mintEffectContext ctx) (env := env) vo vs fromAt spenderAt 997 33 56
  have m : (mintEffectContext ctx).modulus = Field.modulus := modulus
  have old := current (ctx := mintEffectContext ctx) m (Nat.le_of_succ_le bound) outer inner
  have one : (Expr.uint (2 ^ 32 - 1) 1).eval (mintEffectContext ctx) env = .ok 1 := by
    have fits : (mint_semantics_helper% canonical) (mintEffectContext ctx)
        (.uint (2 ^ 32 - 1)) 1 = Bool.true := by
      rw [canonical_eq, m]
      exact (by decide : (decide (2 ^ 32 - 1 ≤ ScalarPolicy.maxUint) &&
        decide (1 ≤ 2 ^ 32 - 1) && decide (1 < Field.modulus)) = Bool.true)
    rw [Expr.eval, fits]
    rfl
  have added : (mint_semantics_helper% adjustCounter) n 1 Bool.false = .ok (n + 1) := by
    mint_unfold_semantics adjustCounter
    have fits : ¬ n > 2 ^ 64 - 1 - 1 := by unfold maximum at bound; omega
    simp only [Bool.false_eq_true, ite_false, fits]
    rfl
  unfold counterValue at change_
  simp only [bump, runEffectWithEnv, at_, root, old, one, added, change_, Bind.bind, Except.bind]
  rfl

private theorem fetch_ok {n : Nat} (modulus : ctx.modulus = Field.modulus)
    (vo : ValidDigest owner) (vs : ValidDigest spender) (bound : n ≤ maximum)
    (fromAt : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spenderId" = some (.bytes 32 spender))
    (initial : Stored state owner spender (some n)) :
    step ctx (env, state) (fetch, 30) =
      .ok (("actualSpendEpoch", .uint maximum n) :: env, state) := by
  obtain ⟨owners, spenders, root, outer, inner⟩ := initial
  rw [fetch_step]
  have at_ := pair_eval (ctx := mintEffectContext ctx) (env := env) vo vs fromAt spenderAt 998 28 51
  have m : (mintEffectContext ctx).modulus = Field.modulus := modulus
  have old := current (ctx := mintEffectContext ctx) m bound outer inner
  simp only [fetch, runEffectWithEnv, at_, root, old, Bind.bind, Except.bind]
  rfl

private theorem compare_ok {n : Nat} (modulus : ctx.modulus = Field.modulus)
    (bound : n ≤ maximum) (left : env.lookup "actualSpendEpoch" = some (.uint maximum n))
    (right : env.lookup "spendEpoch" = some (.uint maximum n)) :
    step ctx (env, state) (compareEpoch, 31) = .ok (env, state) := by
  rw [compareEpoch_step]
  have m : (mintEffectContext ctx).modulus = Field.modulus := modulus
  have small : n < Field.modulus := Nat.lt_of_le_of_lt bound (by decide)
  have read_ (name : String) := ConfidentialTokenBurn.ForwardPrefix.number (name := name)
    (ctx := mintEffectContext ctx) (env := env) m (by decide) bound small
  have same : (mint_semantics_helper% sameValue) (.uint maximum) n n = Bool.true :=
    beq_self_eq_true n
  have value : (Expr.eq (.ref "actualSpendEpoch" : Expr (.uint maximum))
      (.ref "spendEpoch")).eval (mintEffectContext ctx) env = .ok Bool.true := by
    rw [Expr.eval, read_ _ left, read_ _ right]
    simp only [Bind.bind, Except.bind, same]
    rfl
  simp only [compareEpoch, runEffectWithEnv, value, Bind.bind, Except.bind]
  rfl

/-- The seven counter effects succeed exactly at the successor of the stored
value, including a first spend and a missing owner map. -/
theorem run {supplied : EvalEnv} (modulus : ctx.modulus = Field.modulus)
    (vo : ValidDigest owner) (vs : ValidDigest spender)
    (input : Inputs supplied owner spender request)
    (initial : SourceEncoding.priorAt state owner spender prior)
    (advanced : request = prior.getD 0 + 1) (bound : request ≤ maximum) :
    ∃ (present : _root_.Bool) (after : LedgerState),
      forIn segment (supplied, state) (callerStep burnFromEntry (mintEffectContext ctx)) =
        .ok (("actualSpendEpoch", .uint maximum request) ::
          ("spendEpochPresent", .bool prior.isSome) ::
          ("spendEpochOwnerPresent", .bool present) :: supplied, after) ∧ Kept state after := by
  obtain ⟨present, s1, test1, make1, keep1, stored1⟩ :=
    parent_ok (ctx := ctx) vo input.fromAt initial
  let e1 := ("spendEpochOwnerPresent", Value.bool present) :: supplied
  obtain ⟨s2, test2, make2, keep2, stored2⟩ :=
    child_ok (ctx := ctx) (env := e1) vo vs input.fromAt input.spenderAt stored1
  let e2 := ("spendEpochPresent", Value.bool prior.isSome) :: e1
  obtain ⟨s3, add, keep3, stored3⟩ :=
    bump_ok (env := e2) modulus vo vs (advanced ▸ bound) input.fromAt input.spenderAt stored2
  rw [← advanced] at stored3
  refine ⟨present, s3, ?_, kept_trans keep1 (kept_trans keep2 keep3)⟩
  unfold segment
  refine advance test1 (advance make1 (advance test2 (advance make2 (advance add ?_))))
  refine advance (fetch_ok (env := e2) modulus vo vs bound input.fromAt input.spenderAt stored3) ?_
  exact advance (compare_ok (n := request) modulus bound rfl input.requested) rfl

end OpenZeppelinPort.ConfidentialTokenBurnFrom.TotalCounter
