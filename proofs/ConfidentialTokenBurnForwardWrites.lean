import proofs.ConfidentialTokenBurnReconstruct

namespace OpenZeppelinPort.ConfidentialTokenBurn.ForwardWrites

open Noctium Verification NativeRelation SourceEffects
open ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenMintNativeMeaning (ValidDigest ValidPoint)

private abbrev Entries := List (Value × LedgerValue)
variable {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {addr : List Nat} {es : Entries}

theorem path_ok (valid : ValidDigest addr)
    (input : env.lookup "accountId" = some (.bytes 32 addr)) (l c : Nat) :
    (mint_semantics_helper% evaluatePath) ctx env (burnAccountPath l c) = .ok [.bytes 32 addr] := by
  change ([_].mapM (fun key : PathKey => match key with
    | .mk ty expression => do
      let v ← expression.eval ctx env
      if !(mint_semantics_helper% canonical) ctx ty v then throw "noncanonical nested map key"
      pure (Value.pack ty v))) = (Except.ok _ : Except String _)
  have all : addr.all (· ≤ 255) = Bool.true :=
    List.all_eq_true.mpr fun b mem => decide_eq_true (Nat.le_of_lt_succ (valid.2 b mem))
  simp only [List.mapM_cons, Expr.eval, input, Value.as, canonical_eq, valid.1, all, beq_self_eq_true,
    Bool.and_self, ite_true, Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]
  rfl

private def replace (s : LedgerState) (name : String) (xs : Entries)
    (addr : List Nat) (v : LedgerValue) : LedgerState :=
  {s with trees := updateAssoc name (.map (updateAssoc (.bytes 32 addr) v xs)) s.trees}

private theorem field_ok {name : String} {x : Scalar}
    (modulus : ctx.modulus = Field.modulus) (input : env.lookup name = some (.native x.val)) :
    (mint_semantics_helper% evalLedgerField) ctx env (.mk .native (.ref name)) =
      .ok (.native x.val) := by
  change (do
    let value ← (Expr.ref name : Expr .native).eval ctx env
    unless (mint_semantics_helper% canonical) ctx .native value do
      throw "noncanonical ledger record field"
    pure (Value.pack .native value)) = (Except.ok _ : Except String _)
  simp [Expr.eval, input, Value.as, canonical_eq, modulus, x.isLt] <;> rfl

private theorem store_ok {a b c d : Scalar}
    (modulus : ctx.modulus = Field.modulus) (valid : ValidDigest addr)
    (input : env.lookup "accountId" = some (.bytes 32 addr))
    (root : state.trees.lookup "balances" = some (.map es))
    (nextX : env.lookup "result.nextC1X" = some (.native a.val))
    (nextY : env.lookup "result.nextC1Y" = some (.native b.val))
    (otherX : env.lookup "result.nextC2X" = some (.native c.val))
    (otherY : env.lookup "result.nextC2Y" = some (.native d.val)) :
    runEffectWithEnv ctx (.writeCompositePath "balances" (burnAccountPath 746 20)
      (.structure "OpenZeppelinPort.ConfidentialToken.SpendableCiphertext")
      [.mk .native (.ref "result.nextC1X"), .mk .native (.ref "result.nextC1Y"),
       .mk .native (.ref "result.nextC2X"), .mk .native (.ref "result.nextC2Y")]) env state =
      .ok (env, replace state "balances" es addr
        (.composite (.structure "OpenZeppelinPort.ConfidentialToken.SpendableCiphertext")
          [.native a.val,.native b.val,.native c.val,.native d.val])) := by
  simp only [runEffectWithEnv, path_ok valid input, root, List.mapM_cons, List.mapM_nil,
    field_ok modulus nextX, field_ok modulus nextY, field_ok modulus otherX,
    field_ok modulus otherY, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rfl

private theorem suffix : burnEntry.effects.drop 12 =
    [mintSupplyRead, .writeCompositePath "balances" (burnAccountPath 746 20)
      (.structure "OpenZeppelinPort.ConfidentialToken.SpendableCiphertext")
      [.mk .native (.ref "result.nextC1X"), .mk .native (.ref "result.nextC1Y"),
       .mk .native (.ref "result.nextC2X"), .mk .native (.ref "result.nextC2Y")], burnSupplyWrite] := by
  with_unfolding_all rfl

theorem finish (modulus : ctx.modulus = Field.modulus) (addr : List Nat)
    (valid : ValidDigest addr) (pre : EvalEnv) (state : LedgerState)
    (supply amount : Fin (2^128)) (enough : amount.val ≤ supply.val)
    (total : state.cells.lookup "totalSupply" = some (.uint uint128Max supply.val))
    (balances : ∃ src, state.trees.lookup "balances" = some (.map src))
    (account : pre.lookup "accountId" = some (.bytes 32 addr))
    (value : pre.lookup "value" = some (.uint uint128Max amount.val))
    (p q : Nat × Nat) (vp : ValidPoint ctx p) (vq : ValidPoint ctx q)
    (x1 : pre.lookup "result.nextC1X" = some (.native p.1))
    (y1 : pre.lookup "result.nextC1Y" = some (.native p.2))
    (x2 : pre.lookup "result.nextC2X" = some (.native q.1))
    (y2 : pre.lookup "result.nextC2Y" = some (.native q.2)) :
    ∃ finalEnv next, runEffectsWithEnv (installed ctx) (burnEntry.effects.drop 12)
      pre (initial state) = .ok (finalEnv,next) ∧
      finalEnv.lookup "accountId" = some (.bytes 32 addr) := by
  obtain ⟨src,root⟩ := balances
  let e : EvalEnv := ("oldSupply", .uint uint128Max supply.val) :: pre
  have bound : supply.val ≤ uint128Max := Nat.le_sub_one_of_lt supply.isLt
  have small := Nat.lt_of_le_of_lt bound uint128_model_bounds.2.2
  have readOk : runEffectWithEnv (installed ctx) mintSupplyRead pre (initial state) =
      .ok (e,initial state) := by
    simp [runEffectWithEnv, mintSupplyRead, installed, initial, total, Value.as,
      canonical_eq, modulus, bound, uint128_model_bounds.1, small, e, burn_operations.2.1, burn_operations.2.2.1]
    rfl
  have mod : (installed ctx).modulus = Field.modulus := modulus
  have store := store_ok (env := e) (state := initial state) (es := src)
    (a := ⟨p.1,vp.1⟩) (b := ⟨p.2,vp.2.1⟩) (c := ⟨q.1,vq.1⟩) (d := ⟨q.2,vq.2.1⟩)
    mod valid (by simpa [e,List.lookup_cons] using account) root
    (by simpa [e,List.lookup_cons] using x1) (by simpa [e,List.lookup_cons] using y1)
    (by simpa [e,List.lookup_cons] using x2) (by simpa [e,List.lookup_cons] using y2)
  have arithmetic := burn_subtract (installed ctx) e supply.val amount.val mod rfl
    (by simpa [e,List.lookup_cons] using value) bound (Nat.le_sub_one_of_lt amount.isLt)
  rw [ite_eq_right (Nat.not_lt.mpr enough)] at arithmetic
  have writeOk (st : LedgerState) (same : st.cells = state.cells) :
      runEffectWithEnv (installed ctx) burnSupplyWrite e st =
        .ok (e,supplyUpdatedState st (supply.val - amount.val)) := by
    have legacy : (installed ctx).pagedBindings = [] := rfl
    simp [runEffectWithEnv, burnSupplyWrite, legacy, same, total, Value.as, arithmetic,
      supplyUpdatedState]
    rfl
  rw [suffix, runEffectsWithEnv_cons_unpaged (installed ctx) rfl rfl, readOk]
  simp only [Bind.bind, Except.bind]
  rw [runEffectsWithEnv_cons_unpaged (installed ctx) rfl rfl, store]
  simp only [Bind.bind, Except.bind]
  rw [runEffectsWithEnv_cons_unpaged (installed ctx) rfl rfl, writeOk]
  · exact ⟨e,_,rfl,by simpa [e,List.lookup_cons] using account⟩
  rfl

end OpenZeppelinPort.ConfidentialTokenBurn.ForwardWrites
