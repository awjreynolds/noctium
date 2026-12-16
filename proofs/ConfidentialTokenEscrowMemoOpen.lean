import proofs.ConfidentialTokenEscrowMemo

namespace OpenZeppelinPort.ConfidentialTokenEscrowMemo

open Noctium ConfidentialTokenMintSupply
open ConfidentialTokenMintNativeMeaning (ValidPoint)
open ConfidentialTokenMintNativeMemo (pointBytes low31)
open ConfidentialTokenMintInputCompleteness (packed)

variable {ctx : EvalContext} {G : Type}

/-- An owner needs multiplication on valid points. Hashing the shared
point also requires a unique coordinate representation for each point. -/
structure MemoCurve (model : MintJubjubModel ctx G) : Prop where
  mul : ∀ {p n}, ValidPoint ctx p → n < Jubjub.scalarOrder →
    ∃ q, ctx.jubjub.mul p n = .ok q ∧ ValidPoint ctx q
  unique : ∀ {p q}, ValidPoint ctx p → ValidPoint ctx q → model.point p = model.point q → p = q

def readMemo (ctx : EvalContext) (secret : Nat) (ephemeral : Nat × Nat)
    (cipher : Nat) : Except String Nat := do
  let shared ← ctx.jubjub.mul ephemeral secret
  let digest ← ctx.persistentHash32 (pointBytes shared)
  let masked ← ctx.persistentHash32 (digest ++ domain)
  pure ((ctx.modulus + cipher - low31 masked) % ctx.modulus)

theorem readMemo_recovers {model : MintJubjubModel ctx G}
    (curve : MemoCurve model) (modulus : ctx.modulus = Field.modulus)
    {pk p : Nat × Nat} {secret value pad : Nat}
    (small : secret < Jubjub.scalarOrder) (matching : model.point pk = model.encode secret)
    (bound : value ≤ uint128Max) (observed : MemoWitness ctx pk p pad) :
    readMemo ctx secret p ((value + pad) % ctx.modulus) = .ok value := by
  obtain ⟨r, shared, digest, masked, smallR, gen, validP, sharedMul, validShared,
    hash, _, maskHash, validMask, rfl⟩ := observed
  obtain ⟨q, mul, validQ⟩ := curve.mul validP small
  have same : q = shared := by
    apply curve.unique validQ validShared
    rw [model.pointMul small mul, model.generatorMul smallR gen,
      model.pointMul smallR sharedMul, matching]
    exact model.group.scale_comm secret r model.generator
  subst q
  have maskBound : low31 masked < 2 ^ 248 := (packed validMask).1
  have large : uint128Max + 2 ^ 248 < Field.modulus := by decide
  have fits : value + low31 masked < Field.modulus := by omega
  simp only [readMemo, mul, hash, maskHash, Bind.bind, Except.bind, Pure.pure, Except.pure,
    modulus, Nat.mod_eq_of_lt fits]
  rw [show Field.modulus + (value + low31 masked) - low31 masked = Field.modulus + value by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

end OpenZeppelinPort.ConfidentialTokenEscrowMemo
