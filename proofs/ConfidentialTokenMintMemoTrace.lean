import proofs.ConfidentialTokenMintCreditCompleteness
import proofs.ConfidentialTokenMintNativeMemo
import proofs.ConfidentialTokenMintSeedCompleteness

namespace OpenZeppelinPort.ConfidentialTokenMintMemoCompleteness

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintNativeMeaning ConfidentialTokenMintRelation
open ConfidentialTokenMintInputCompleteness (Inputs Bounds packed)
open ConfidentialTokenMintCreditCompleteness (CreditData low high)
open ConfidentialTokenMintNativeMemo (pointBytes memoDomain)
open ConfidentialTokenMintSupply ConfidentialTokenMintSupply.MintTrace

structure MemoData where
  ephemeral : Nat × Nat
  shared : Nat × Nat
  pointDigest : List Nat
  maskDigest : List Nat

structure Ready (ctx : EvalContext) (i : Inputs) (d : CreditData) (m : MemoData) : Prop where
  ephemeral : ctx.jubjub.mulGenerator d.memoR.val = .ok m.ephemeral
  validEphemeral : ValidPoint ctx m.ephemeral
  shared : ctx.jubjub.mul i.pk d.memoR.val = .ok m.shared
  validShared : ValidPoint ctx m.shared
  first : ctx.persistentHash32 (pointBytes m.shared) = .ok m.pointDigest
  firstValid : ValidDigest m.pointDigest
  second : ctx.persistentHash32 (m.pointDigest ++ memoDomain) = .ok m.maskDigest
  secondValid : ValidDigest m.maskDigest

open ConfidentialTokenMintBalanceConstruction (extend_append point_ref eval_bytes_ref)
open ConfidentialTokenMintOracles (Laws)
open ConfidentialTokenMintCreditCompleteness (gen_ok pointmul_ok digest_ok)

variable {ctx : EvalContext} {i : Inputs} {d : CreditData} {env outputs : EvalEnv}

private def sharedHash : Expr (.bytes 32) :=
  .persistentHashNativeVector [
    .jubjubCoordinate (.ref "$helper21") 0, .jubjubCoordinate (.ref "$helper21") 1]

private def maskHash : Expr (.bytes 32) :=
  .persistentHashVector32 [.ref "$helper22", .bytes32Literal memoDomain]

private theorem point_digest {p : Nat × Nat} {bs : List Nat} (laws : Laws ctx)
    (valid : ValidPoint ctx p) (found : env.lookup "$helper21" = some (.jubjubPoint p.1 p.2))
    (h : sharedHash.eval ctx env = .ok bs) :
    ctx.persistentHash32 (pointBytes p) = .ok bs ∧ ValidDigest bs := by
  have coord := point_ref laws.modulus valid found
  simp [sharedHash, Expr.eval.eq_46, List.forIn_cons, Expr.eval.eq_30, coord,
    Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  exact digest_ok (bytes := pointBytes p) h

private theorem mask_digest {bs : List Nat} {pad : Nat} (valid : ValidDigest bs)
    (found : env.lookup "$helper22" = some (.bytes 32 bs))
    (h : (Expr.bytesField maskHash 1).eval ctx env = .ok pad) :
    ∃ ds, ctx.persistentHash32 (bs ++ memoDomain) = .ok ds ∧ ValidDigest ds := by
  rw [Expr.eval.eq_7] at h
  obtain ⟨ds, hashed, _⟩ := bind_ok h
  have input := eval_bytes_ref (ctx := ctx) found valid
  have tag : (Expr.bytes32Literal memoDomain).eval ctx env = .ok memoDomain := by
    rw [Expr.eval.eq_12]
    rfl
  simp [maskHash, Expr.eval.eq_44, List.forIn_cons, input, tag,
    Bind.bind, Except.bind, Pure.pure, Except.pure] at hashed
  exact ⟨ds, digest_ok (bytes := bs ++ memoDomain) hashed⟩

private theorem credit_run (success : mintEntry.circuit.run ctx i.source = .ok outputs) :
    ∃ final, extend ctx creditSteps i.source = .ok final := by
  have h := outputs_ok success
  rw [actual_outputs, outputShape] at h
  obtain ⟨_, _, first, _, _⟩ := cons_ok h
  rw [evalWrap, coords, extend_append] at first
  obtain ⟨_, extended, _⟩ := bind_ok first
  obtain ⟨base, prefixRun, _⟩ := bind_ok extended
  exact ⟨base, prefixRun⟩

/-- Recover each memo oracle answer from the successful source lets. The
scalar and public key come from the same prefix used for balance encryption. -/
theorem prepare (laws : Laws ctx) (b : Bounds ctx i)
    (ready : ConfidentialTokenMintCreditCompleteness.Ready i ctx d)
    (success : mintEntry.circuit.run ctx i.source = .ok outputs) :
    ∃ m, Ready ctx i d m := by
  obtain ⟨base, prefixRun, key, _, scalar, _, _⟩ := ready.steps
  obtain ⟨final, h⟩ := credit_run success
  rw [← List.take_append_drop 19 creditSteps, extend_append, prefixRun] at h
  change extend ctx [
    ⟨"$helper20", .jubjubPoint, .jubjubMulGenerator (.ref "$helper17")⟩,
    ⟨"$helper21", .jubjubPoint, .jubjubMul (.ref "$helper10") (.ref "$helper17")⟩,
    ⟨"$helper22", .bytes 32, sharedHash⟩,
    ⟨"$helper23", .native, .bytesField maskHash 1⟩] base = .ok final at h
  obtain ⟨ephemeral, generatorRun, h⟩ := extendCons h
  obtain ⟨shared, sharedRun, h⟩ := extendCons h
  obtain ⟨digest, digestRun, h⟩ := extendCons h
  obtain ⟨pad, padRun, _⟩ := extendCons h
  obtain ⟨_, usedRun, generator, validEphemeral⟩ := gen_ok laws generatorRun
  rw [refScalar usedRun scalar] at generator
  obtain ⟨_, _, pkRead, rRead, multiply, validShared⟩ := pointmul_ok laws sharedRun
  have pk := point_ref (env := ("$helper20", Value.pack .jubjubPoint ephemeral) :: base)
    (name := "$helper10") laws.modulus b.key key
  rw [Except.ok.inj (pkRead.symm.trans pk), refScalar rRead scalar] at multiply
  obtain ⟨first, validFirst⟩ := point_digest laws validShared rfl digestRun
  obtain ⟨mask, second, validSecond⟩ := mask_digest validFirst rfl padRun
  exact ⟨⟨ephemeral, shared, digest, mask⟩, generator, validEphemeral, multiply, validShared,
    first, validFirst, second, validSecond⟩

end OpenZeppelinPort.ConfidentialTokenMintMemoCompleteness
