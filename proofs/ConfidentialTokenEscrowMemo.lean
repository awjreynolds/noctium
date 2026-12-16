import proofs.ConfidentialTokenMintCreditCompleteness
import proofs.ConfidentialTokenMintNativeMemo
import proofs.ConfidentialTokenMintDecryption

namespace OpenZeppelinPort.ConfidentialTokenEscrowMemo

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenMintNativeMeaning (ValidPoint ValidDigest)
open ConfidentialTokenMintOracles (Laws)
open ConfidentialTokenMintNativeMemo (pointBytes low31)
open ConfidentialTokenMintCreditCompleteness (gen_ok pointmul_ok digest_ok)
open ConfidentialTokenMintBalanceConstruction (point_ref eval_bytes_ref)
open ConfidentialTokenMintInputCompleteness (packed chunks)

variable {ctx : EvalContext} {G : Type}

def domain : List Nat := "OZ_CFT_escrow_owner_v1".toList.map Char.toNat ++ List.replicate 10 0

private def pointHash (shared : String) : Expr (.bytes 32) :=
  .persistentHashNativeVector [
    .jubjubCoordinate (.ref shared) 0, .jubjubCoordinate (.ref shared) 1]

private def maskHash (digest : String) : Expr (.bytes 32) :=
  .persistentHashVector32 [.ref digest, .bytes32Literal domain]

def memoSteps (key randomizer ephemeral shared digest mask : String) : List Step := [
  ⟨ephemeral, .jubjubPoint, .jubjubMulGenerator (.ref randomizer)⟩,
  ⟨shared, .jubjubPoint, .jubjubMul (.ref key) (.ref randomizer)⟩,
  ⟨digest, .bytes 32, pointHash shared⟩,
  ⟨mask, .native, .bytesField (maskHash digest) 1⟩]

/-- Both oracle multiplications use the same scalar. The mask uses the
low 31 bytes of the second digest, in little-endian order. -/
def MemoWitness (ctx : EvalContext) (pk ephemeral : Nat × Nat) (pad : Nat) : Prop :=
  ∃ r shared digest masked, r < Jubjub.scalarOrder ∧
    ctx.jubjub.mulGenerator r = .ok ephemeral ∧ ValidPoint ctx ephemeral ∧
    ctx.jubjub.mul pk r = .ok shared ∧ ValidPoint ctx shared ∧
    ctx.persistentHash32 (pointBytes shared) = .ok digest ∧ ValidDigest digest ∧
    ctx.persistentHash32 (digest ++ domain) = .ok masked ∧ ValidDigest masked ∧
    pad = low31 masked

theorem shared_digest {env : EvalEnv} {name : String} {p : Nat × Nat} {bs : List Nat}
    (modulus : ctx.modulus = Field.modulus) (valid : ValidPoint ctx p)
    (found : env.lookup name = some (.jubjubPoint p.1 p.2))
    (run : (pointHash name).eval ctx env = .ok bs) :
    ctx.persistentHash32 (pointBytes p) = .ok bs ∧ ValidDigest bs := by
  have coord := point_ref modulus valid found
  simp [pointHash, Expr.eval.eq_46, List.forIn_cons, Expr.eval.eq_30, coord,
    Bind.bind, Except.bind, Pure.pure, Except.pure] at run
  exact digest_ok (bytes := pointBytes p) run

theorem mask_digest {env : EvalEnv} {name : String} {bs : List Nat} {pad : Nat}
    (valid : ValidDigest bs) (found : env.lookup name = some (.bytes 32 bs))
    (run : (Expr.bytesField (maskHash name) 1).eval ctx env = .ok pad) :
    ∃ ds, ctx.persistentHash32 (bs ++ domain) = .ok ds ∧ ValidDigest ds ∧ pad = low31 ds := by
  rw [Expr.eval.eq_7] at run
  obtain ⟨ds, h, accepted⟩ := bind_ok run
  have input := eval_bytes_ref (ctx := ctx) found valid
  have tag : (Expr.bytes32Literal domain).eval ctx env = .ok domain := by
    rw [Expr.eval.eq_12]
    rfl
  simp [maskHash, Expr.eval.eq_44, List.forIn_cons, input, tag,
    Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  obtain ⟨actual, validMask⟩ := digest_ok (bytes := bs ++ domain) h
  refine ⟨ds, actual, validMask, ?_⟩
  dsimp only at accepted
  split at accepted <;> cases accepted
  exact (chunks validMask).2

private theorem scalar_small {env : EvalEnv} {name : String} {n : Nat}
    (run : (Expr.ref name : Expr .jubjubScalar).eval ctx env = .ok n) :
    n < Jubjub.scalarOrder := by
  have found := ref_ok run
  simp only [Value.pack] at found
  rw [Expr.eval.eq_65, found] at run
  by_cases h : n < Jubjub.scalarOrder
  · exact h
  · simp [Value.as, canonical_eq, h, Bind.bind, Except.bind] at run

theorem memo_trace (laws : Laws ctx)
    (key randomizer ephemeral shared digest mask : String)
    (names : key ≠ ephemeral ∧ randomizer ≠ ephemeral ∧ ephemeral ≠ shared ∧
      ephemeral ≠ digest ∧ ephemeral ≠ mask)
    {env after : EvalEnv} {pk : Nat × Nat}
    (pkAt : env.lookup key = some (.jubjubPoint pk.1 pk.2))
    (run : extend ctx (memoSteps key randomizer ephemeral shared digest mask) env = .ok after) :
    ∃ p pad, after.lookup ephemeral = some (.jubjubPoint p.1 p.2) ∧
      after.lookup mask = some (.native pad) ∧ MemoWitness ctx pk p pad := by
  obtain ⟨neKey, neR, neS, neD, neM⟩ := names
  unfold memoSteps at run
  obtain ⟨p, generator, run⟩ := extendCons run
  obtain ⟨q, sharedRun, run⟩ := extendCons run
  obtain ⟨bs, digestRun, run⟩ := extendCons run
  obtain ⟨pad, padRun, run⟩ := extendCons run
  rw [extend] at run
  cases run
  obtain ⟨r, used, gen, validP⟩ := gen_ok laws generator
  obtain ⟨_, _, pkRead, rRead, multiply, validQ⟩ := pointmul_ok laws sharedRun
  rw [refPoint (q := pk) pkRead (by simpa [List.lookup_cons, beq_false_of_ne neKey] using pkAt),
    refScalar (y := r) rRead (by simpa [List.lookup_cons, beq_false_of_ne neR, Value.pack] using ref_ok used)]
    at multiply
  obtain ⟨hash, valid⟩ := shared_digest laws.modulus validQ List.lookup_cons_self digestRun
  obtain ⟨ds, hashed, well, low⟩ := mask_digest valid List.lookup_cons_self padRun
  refine ⟨p, pad, ?_, List.lookup_cons_self, r, q, bs, ds, scalar_small used, gen, validP, multiply, validQ,
    hash, valid, hashed, well, low⟩
  simp [List.lookup_cons, beq_false_of_ne neS, beq_false_of_ne neD, beq_false_of_ne neM, Value.pack]

end OpenZeppelinPort.ConfidentialTokenEscrowMemo
