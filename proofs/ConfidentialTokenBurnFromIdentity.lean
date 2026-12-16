import proofs.ConfidentialTokenBurnFromSupply
import proofs.ConfidentialTokenTransferConservation
import proofs.ConfidentialTokenMintInputCompleteness

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenMintNativeMeaning (ValidDigest)
open ConfidentialTokenMintInputCompleteness (packed chunks)

private def field (name : String) (index : Nat) : Expr .native :=
  .bytesField (.ref name : Expr (.bytes 32)) index

private def matchesField (index : Nat) : Expr .bool :=
  .eq (field "$helper1" index) (field "$helper13" index)

private def identityCheck : Expr .bool :=
  .eq (.select (matchesField 0) (matchesField 1) (.bool Bool.false)) (.bool Bool.true)

def encryptionScalarExpr (name : String) : Expr .jubjubScalar :=
  .jubjubScalarFromNative (.bytesField (.persistentHashVector32
    [.bytes32Literal ([69,108,71,97,109,97,108,58,115,101,99,114,101,116,84,111,83,99,
      97,108,97,114] ++ List.replicate 10 0), .ref name]) 1)

private def identitySteps : List Step := [
  ⟨"$helper1", .bytes 32, .ref "spenderId"⟩,
  ⟨"$helper10", .bytes 32, .ref "$helper9"⟩,
  ⟨"$helper12", .bytes 32, .ref "$helper11"⟩,
  ⟨"$helper13", .bytes 32, .persistentHash32 (.ref "$helper10")⟩,
  ⟨"$helper14", .jubjubScalar, encryptionScalarExpr "$helper12"⟩,
  ⟨"$helper15", .jubjubPoint, .jubjubMulGenerator (.ref "$helper14")⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem identity_constraint : burnFromEntry.circuit.constraints =
    wrapTrace identitySteps identityCheck :: burnFromEntry.circuit.constraints.drop 1 := by
  have source : burnFromEntry.circuit = burnFromEscrow := by
    unfold burnFromEntry
    with_unfolding_all rfl
  rw [source]
  unfold burnFromEscrow identitySteps identityCheck matchesField field encryptionScalarExpr
  with_unfolding_all rfl

theorem bytes_read {ctx : EvalContext} {env : EvalEnv} {name : String}
    {bs : List Nat} (h : (Expr.ref name : Expr (.bytes 32)).eval ctx env = .ok bs) :
    env.lookup name = some (.bytes 32 bs) ∧ ValidDigest bs := by
  rw [Expr.eval.eq_65] at h
  split at h <;> try contradiction
  next raw lookup =>
    split at h <;> try contradiction
    next val obtained =>
      dsimp only at h
      split at h <;> try contradiction
      cases h
      cases raw <;> simp only [Value.as, reduceCtorEq] at obtained <;> try contradiction
      next n xs =>
        split at obtained <;> try contradiction
        next good =>
          cases obtained
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at good
          exact ⟨by rw [lookup, ← good.1.1], good.1.2,
            fun b mem => Nat.lt_succ_of_le (good.2 b mem)⟩

private theorem field_read {ctx : EvalContext} {env : EvalEnv} {name : String}
    {index x : Nat} {bs : List Nat} (found : env.lookup name = some (.bytes 32 bs))
    (run : (field name index).eval ctx env = .ok x) :
    x = (mint_semantics_helper% bytesFieldChunk) 32 index bs := by
  unfold field at run
  rw [Expr.eval] at run
  obtain ⟨v, fetched, run⟩ := bind_ok run
  have same := (Value.bytes.inj (Option.some.inj ((bytes_read fetched).1.symm.trans found))).2
  subst v
  dsimp only at run
  split at run <;> cases run
  rfl

private theorem equal_chunk {ctx : EvalContext} {env : EvalEnv} {index : Nat}
    {left right : List Nat}
    (l : env.lookup "$helper1" = some (.bytes 32 left))
    (r : env.lookup "$helper13" = some (.bytes 32 right))
    (run : (matchesField index).eval ctx env = .ok Bool.true) :
    (mint_semantics_helper% bytesFieldChunk) 32 index left =
      (mint_semantics_helper% bytesFieldChunk) 32 index right := by
  unfold matchesField at run
  rw [Expr.eval] at run
  obtain ⟨a, ha, run⟩ := bind_ok run
  obtain ⟨b, hb, run⟩ := bind_ok run
  change (.ok (a == b) : Except String _root_.Bool) = .ok Bool.true at run
  rw [← field_read l ha, ← field_read r hb]
  exact beq_iff_eq.mp (Except.ok.inj run)

private theorem equal_bytes {ctx : EvalContext} {env : EvalEnv}
    {left right : List Nat} (vl : ValidDigest left) (vr : ValidDigest right)
    (l : env.lookup "$helper1" = some (.bytes 32 left))
    (r : env.lookup "$helper13" = some (.bytes 32 right))
    (run : identityCheck.eval ctx env = .ok Bool.true) : left = right := by
  unfold identityCheck at run
  have test := bool_eq_true run
  rw [Expr.eval] at test
  obtain ⟨hi, high, test⟩ := bind_ok test
  obtain ⟨lo, low, test⟩ := bind_ok test
  obtain ⟨no, disabled, test⟩ := bind_ok test
  rw [Expr.eval] at disabled
  cases disabled
  change (.ok (if hi then lo else Bool.false) : Except String _root_.Bool) =
    .ok Bool.true at test
  have both := Except.ok.inj test
  cases hi <;> cases lo <;> simp at both
  have first := equal_chunk l r high
  have second := equal_chunk l r low
  rw [(chunks vl).1, (chunks vr).1] at first
  rw [(chunks vl).2, (chunks vr).2] at second
  exact (packed vl).2.2.symm.trans (by rw [first, second]; exact (packed vr).2.2)

/-- The first actual constraint compares both canonical field chunks.
A successful circuit binds the public spender to the hash of the account
secret read from Wallet. This uses no injectivity assumption about the hash. -/
theorem burnFrom_account_hash (ctx : EvalContext) (env values : EvalEnv)
    (success : burnFromEntry.circuit.run ctx env = .ok values) :
    ∃ spender secret, env.lookup "spenderId" = some (.bytes 32 spender) ∧
      env.lookup "$helper9" = some (.bytes 32 secret) ∧
      ctx.persistentHash32 secret = .ok spender ∧ ValidDigest spender ∧ ValidDigest secret := by
  have checks := constraints_run success
  rw [identity_constraint] at checks
  have test := (constraint_cons checks).1
  rw [eval_wrap] at test
  obtain ⟨result, steps, checked⟩ := bind_ok test
  unfold identitySteps at steps
  obtain ⟨spender, supplied, steps⟩ := extendCons steps
  obtain ⟨secret, account, steps⟩ := extendCons steps
  obtain ⟨enc, _, steps⟩ := extendCons steps
  obtain ⟨digest, h, steps⟩ := extendCons steps
  obtain ⟨s, _, steps⟩ := extendCons steps
  obtain ⟨pk, _, steps⟩ := extendCons steps
  rw [extend] at steps
  cases steps
  obtain ⟨found, valid⟩ := bytes_read supplied
  obtain ⟨input, validInput⟩ := bytes_read account
  rw [Expr.eval] at h
  obtain ⟨preimage, hp, oracle⟩ := bind_ok h
  have preimageEq : preimage = secret := by
    have stored := (bytes_read hp).1
    simpa [List.lookup_cons, Value.pack] using stored.symm
  subst preimage
  change (do
    let result ← ctx.persistentHash32 secret
    if result.length != 32 || !result.all (· ≤ 255) then
      throw "persistent-hash oracle returned a malformed Bytes32 digest"
    pure result) = (Except.ok digest : Except String _) at oracle
  obtain ⟨answer, hashed, accepted⟩ := bind_ok oracle
  dsimp only at accepted
  split at accepted <;> cases accepted
  next good =>
    simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', not_or, Decidable.not_not,
      Bool.not_eq_false] at good
    have validOutput : ValidDigest digest := ⟨good.1, fun b mem =>
      Nat.lt_succ_of_le (of_decide_eq_true (List.all_eq_true.mp good.2 b mem))⟩
    have same := equal_bytes valid validOutput rfl rfl checked
    exact ⟨spender, secret, found, by simpa [List.lookup_cons] using input,
      same.symm ▸ hashed, valid, validInput⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom
