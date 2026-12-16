import proofs.ConfidentialTokenBurnFromLimit
import proofs.ConfidentialTokenBurnDebit

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation TransferTrace

def decryptExpr (first second : String) : Expr .jubjubPoint :=
  .jubjubAdd (.ref second) (.jubjubNeg (.jubjubMul (.ref first) (.ref "$helper14")))

def encodingExpr (name : String) : Expr .jubjubPoint :=
  .jubjubMulGenerator (.jubjubScalarFromNative
    (.cast .native (.ref name : Expr (.uint uint128Max))))

variable {G : Type} {ctx : EvalContext}

theorem decrypt_equality (model : TransferJubjubModel ctx G) (env amountEnv : EvalEnv)
    (a b name : String) (one two : Nat × Nat) (secret amount : Nat)
    (secretSmall : secret < Jubjub.scalarOrder) (amountSmall : amount ≤ uint128Max)
    (oneAt : env.lookup a = some (.jubjubPoint one.1 one.2))
    (twoAt : env.lookup b = some (.jubjubPoint two.1 two.2))
    (secretAt : env.lookup "$helper14" = some (.jubjubScalar secret))
    (amountAt : amountEnv.lookup name = some (.uint uint128Max amount))
    (p : Nat × Nat) (pointRun : (decryptExpr a b).eval ctx env = .ok p)
    (expected : (encodingExpr name).eval ctx amountEnv = .ok p) :
    model.base.decrypt secret one two = model.base.encode amount := by
  refine ConfidentialTokenBurn.decrypt_checked_points model env amountEnv a b "$helper14"
    one two secret amount secretSmall (Nat.lt_of_le_of_lt amountSmall (by decide))
    oneAt twoAt secretAt (.cast .native (.ref name : Expr (.uint uint128Max)))
    ?_ p pointRun expected
  intro n run
  rw [Expr.eval.eq_72] at run
  simp only [Ty.isBytes, Ty.isJubjub, Ty.isForeign, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨input, inputRun, run⟩ := bind_ok run
  have same := (Value.uint.inj (Option.some.inj ((ref_ok inputRun).symm.trans amountAt))).2
  change (if input < ctx.modulus then Except.ok input
    else Except.error "noncanonical scalar conversion") = .ok n at run
  split at run <;> try contradiction
  exact (Except.ok.inj run).symm.trans same

end OpenZeppelinPort.ConfidentialTokenBurnFrom
