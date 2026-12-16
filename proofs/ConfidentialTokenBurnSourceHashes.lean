import proofs.ConfidentialTokenBurnDebit
import proofs.ConfidentialTokenBurnFromIdentity
import proofs.ConfidentialTokenMintCreditCompleteness

namespace OpenZeppelinPort.ConfidentialTokenBurn.SourceHashes

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenBurnFrom (bytes_read)
open ConfidentialTokenMintCreditCompleteness (digest_ok maskScalar)
open ConfidentialTokenMintInputCompleteness (chunks)
open ConfidentialTokenMintNativeMeaning (ValidDigest)

variable {ctx : EvalContext} {env : EvalEnv} {bs out : List Nat} {n : Nat}

def secretTag := [69,108,71,97,109,97,108,58,115,101,99,114,101,116,84,111,83,99,
  97,108,97,114] ++ List.replicate 10 0

def debitTag := [100,101,98,105,116,95,98,97,108,97,110,99,101] ++ List.replicate 19 0

def callerExpr : Expr (.bytes 32) := .persistentHash32 (.ref "$helper7")

def secretExpr : Expr .jubjubScalar :=
  .jubjubScalarFromNative (.bytesField
    (.persistentHashVector32 [.bytes32Literal secretTag, .ref "$helper9"]) 1)

def seedExpr : Expr (.bytes 32) :=
  .persistentHashVector32 [.ref "$helper11", .bytes32Literal debitTag]

def randomExpr : Expr .jubjubScalar :=
  .jubjubScalarFromNative (.bytesField (.ref "$helper25" : Expr (.bytes 32)) 1)

private theorem reference {name : String} {actual : List Nat}
    (atInput : env.lookup name = some (.bytes 32 bs))
    (run : (Expr.ref name : Expr (.bytes 32)).eval ctx env = .ok actual) :
    actual = bs :=
  (Value.bytes.inj (Option.some.inj ((bytes_read run).1.symm.trans atInput))).2

theorem caller (atInput : env.lookup "$helper7" = some (.bytes 32 bs))
    (run : callerExpr.eval ctx env = .ok out) :
    ctx.persistentHash32 bs = .ok out ∧ ValidDigest out := by
  unfold callerExpr at run
  rw [Expr.eval] at run
  obtain ⟨actual, fetched, hashed⟩ := bind_ok run
  rw [reference atInput fetched] at hashed
  exact digest_ok hashed

/-- The opening domain precedes the private bytes. A successful scalar cast
uses the low 31 bytes of the validated digest in little-endian order. -/
theorem secret (atInput : env.lookup "$helper9" = some (.bytes 32 bs))
    (run : secretExpr.eval ctx env = .ok n) :
    ∃ out, ctx.persistentHash32 (secretTag ++ bs) = .ok out ∧ ValidDigest out ∧
      n = (maskScalar out).val := by
  obtain ⟨raw, packed, reduced⟩ := scalar_ok run
  rw [Expr.eval.eq_7] at packed
  obtain ⟨digest, computed, accepted⟩ := bind_ok packed
  rw [Expr.eval.eq_44] at computed
  simp only [List.length_cons, List.length_nil, show
    (decide (2 < 1) || decide (2 > 32)) = Bool.false by decide,
    Bool.false_eq_true, ite_false, List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind] at computed
  obtain ⟨tag, literal, computed⟩ := bind_ok computed
  obtain ⟨actual, fetched, computed⟩ := bind_ok computed
  rw [Expr.eval.eq_12] at literal
  split at literal <;> cases literal
  obtain ⟨hashed, valid⟩ := digest_ok computed
  rw [reference atInput fetched, List.nil_append] at hashed
  dsimp only at accepted
  split at accepted <;> cases accepted
  refine ⟨digest, hashed, valid, ?_⟩
  rw [reduced, (chunks valid).2]
  rfl

/-- The debit randomizer reverses the order, with the domain last. -/
theorem seed (atInput : env.lookup "$helper11" = some (.bytes 32 bs))
    (run : seedExpr.eval ctx env = .ok out) :
    ctx.persistentHash32 (bs ++ debitTag) = .ok out ∧ ValidDigest out := by
  unfold seedExpr at run
  rw [Expr.eval.eq_44] at run
  simp only [List.length_cons, List.length_nil, show
    (decide (2 < 1) || decide (2 > 32)) = Bool.false by decide,
    Bool.false_eq_true, ite_false, List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind] at run
  obtain ⟨actual, fetched, run⟩ := bind_ok run
  obtain ⟨tag, literal, run⟩ := bind_ok run
  rw [Expr.eval.eq_12] at literal
  split at literal <;> cases literal
  obtain ⟨hashed, valid⟩ := digest_ok run
  rw [reference atInput fetched, List.nil_append] at hashed
  exact ⟨hashed,valid⟩

theorem random (atInput : env.lookup "$helper25" = some (.bytes 32 bs))
    (run : randomExpr.eval ctx env = .ok n) : n = (maskScalar bs).val := by
  obtain ⟨raw, packed, reduced⟩ := scalar_ok run
  rw [Expr.eval.eq_7] at packed
  obtain ⟨digest, fetched, accepted⟩ := bind_ok packed
  have valid := (bytes_read fetched).2
  have same := reference atInput fetched
  subst digest
  dsimp only at accepted
  split at accepted <;> cases accepted
  rw [reduced, (chunks valid).2]
  rfl

end OpenZeppelinPort.ConfidentialTokenBurn.SourceHashes
