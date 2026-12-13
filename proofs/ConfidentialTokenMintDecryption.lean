import proofs.ConfidentialTokenMintCircuit

/-!
Interpret the two pending-balance points in a model of the successful
Jubjub oracle calls. Decryption here returns a group element. Uniqueness
of its bounded amount does not give a discrete logarithm algorithm.
-/

namespace OpenZeppelinPort.ConfidentialTokenMintSupply

open Noctium

/-- The group operations used by additive ElGamal. Scalar multiplication
below is repeated addition, so its laws need no extra oracle assumptions. -/
structure MintGroup (G : Type) where
  zero : G
  add : G → G → G
  neg : G → G
  assoc : ∀ x y z, add (add x y) z = add x (add y z)
  comm : ∀ x y, add x y = add y x
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero

namespace MintGroup

variable {G : Type} (g : MintGroup G)

def scale : Nat → G → G
  | 0, _ => g.zero
  | n + 1, x => g.add (scale n x) x

private theorem rearrange (a b c d : G) :
    g.add (g.add a b) (g.add c d) = g.add (g.add a c) (g.add b d) := by
  rw [g.assoc, ← g.assoc b, g.comm b c, g.assoc c, ← g.assoc]

theorem scale_add (n : Nat) (x y : G) :
    g.scale n (g.add x y) = g.add (g.scale n x) (g.scale n y) := by
  induction n with
  | zero => simp only [scale, g.add_zero]
  | succ n ih => rw [scale, ih, g.rearrange, scale, scale]

theorem add_scale (n m : Nat) (x : G) :
    g.scale (n + m) x = g.add (g.scale n x) (g.scale m x) := by
  induction m with
  | zero => rw [Nat.add_zero, scale, g.add_zero]
  | succ m ih => rw [Nat.add_succ, scale, ih, scale, g.assoc]

private theorem scale_zero (n : Nat) : g.scale n g.zero = g.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scale, ih, g.add_zero]

theorem scale_comm (n m : Nat) (x : G) :
    g.scale n (g.scale m x) = g.scale m (g.scale n x) := by
  induction m with
  | zero => rw [scale, scale, g.scale_zero]
  | succ m ih => rw [scale, g.scale_add, ih, scale]

theorem decrypt_eq (x y m : G) :
    g.add y (g.neg x) = m ↔ y = g.add m x := by
  constructor
  · intro h
    rw [← h, g.assoc, g.comm (g.neg x), g.add_neg, g.add_zero]
  · intro h
    rw [h, g.assoc, g.add_neg, g.add_zero]

end MintGroup

/-- The generator has no smaller positive period than the pinned scalar
order. Only successful coordinate and group operations need agree with the
model. No assumption mentions minting, a ciphertext or a balance. -/
structure MintJubjubModel (ctx : EvalContext) (G : Type) where
  group : MintGroup G
  generator : G
  point : Nat × Nat → G
  noShortPeriod : ∀ n, 0 < n → n < Jubjub.scalarOrder →
    group.scale n generator ≠ group.zero
  coordinates : ∀ {x y p}, ctx.jubjub.fromCoordinates x y = .ok p → point p = point (x, y)
  generatorMul : ∀ {n p}, n < Jubjub.scalarOrder →
    ctx.jubjub.mulGenerator n = .ok p → point p = group.scale n generator
  pointMul : ∀ {p n q}, n < Jubjub.scalarOrder →
    ctx.jubjub.mul p n = .ok q → point q = group.scale n (point p)
  pointAdd : ∀ {p q r}, ctx.jubjub.add p q = .ok r →
    point r = group.add (point p) (point q)

namespace MintJubjubModel

variable {ctx : EvalContext} {G : Type} (model : MintJubjubModel ctx G)

def encode (n : Nat) : G := model.group.scale n model.generator

def decrypt (secret : Nat) (c1 c2 : Nat × Nat) : G :=
  model.group.add (model.point c2) (model.group.neg (model.group.scale secret (model.point c1)))

private theorem distinct {a b : Nat} (lt : a < b) (bound : b < Jubjub.scalarOrder) :
    model.encode a ≠ model.encode b := by
  intro equal
  have diff : model.encode (b - a) = model.group.zero := by
    have split : model.encode b = model.group.add (model.encode (b - a)) (model.encode a) := by
      unfold encode
      rw [← model.group.add_scale, Nat.sub_add_cancel (Nat.le_of_lt lt)]
    have cancelled := (model.group.decrypt_eq _ _ _).mpr (equal.trans split)
    rw [model.group.add_neg] at cancelled
    exact cancelled.symm
  exact model.noShortPeriod (b - a) (Nat.sub_pos_of_lt lt)
    (Nat.lt_of_le_of_lt (Nat.sub_le b a) bound) diff

theorem encode_injective {a b : Nat} (ha : a < Jubjub.scalarOrder) (hb : b < Jubjub.scalarOrder)
    (equal : model.encode a = model.encode b) : a = b := by
  rcases Nat.lt_trichotomy a b with lt | eq | gt
  · exact (model.distinct lt hb equal).elim
  · exact eq
  · exact (model.distinct gt ha equal.symm).elim

end MintJubjubModel

theorem uint128_below_jubjub_order : uint128Max < Jubjub.scalarOrder := by decide

/-- Decryption cancels the shared mask because the generator and the
recipient's public key are multiplied by the same scalar. -/
theorem mint_credit_decryption_delta {ctx : EvalContext} {G : Type}
    (model : MintJubjubModel ctx G) {value secret balanceR : Nat}
    {pk old1 old2 next1 next2 : Nat × Nat}
    (credit : MintCredit ctx value pk old1 old2 next1 next2 balanceR)
    (key : model.point pk = model.encode secret) :
    model.decrypt secret next1 next2 =
      model.group.add (model.decrypt secret old1 old2) (model.encode value) := by
  obtain ⟨valueBound, maskBound, base1, base2, mask, amount, credited, shared,
    read1, read2, genMask, add1, genAmount, addedValue, mulKey, add2⟩ := credit
  have small := Nat.lt_of_le_of_lt valueBound uint128_below_jubjub_order
  rw [Nat.mod_eq_of_lt small] at genAmount
  have first : model.point next1 = model.group.add (model.point old1) (model.encode balanceR) := by
    rw [model.pointAdd add1, model.coordinates read1, model.generatorMul maskBound genMask]
    rfl
  have sharedEq : model.point shared = model.group.scale secret (model.encode balanceR) := by
    rw [model.pointMul maskBound mulKey, key]
    exact model.group.scale_comm balanceR secret model.generator
  have second : model.point next2 =
      model.group.add (model.group.add (model.point old2) (model.encode value))
        (model.group.scale secret (model.encode balanceR)) := by
    rw [model.pointAdd add2, sharedEq, model.pointAdd addedValue, model.coordinates read2,
      model.generatorMul small genAmount]
    rfl
  have previous : model.point old2 = model.group.add (model.decrypt secret old1 old2)
      (model.group.scale secret (model.point old1)) :=
    (model.group.decrypt_eq _ _ _).mp rfl
  apply (model.group.decrypt_eq _ _ _).mpr
  rw [first, model.group.scale_add, second, previous, model.group.assoc,
    model.group.rearrange]

/-- Given the old plaintext and a representable sum, the new ciphertext
encodes exactly the natural-number sum. The UInt128 encoding is unique. The prior
balance bound and the recipient's key relation are hypotheses. Authorization
of the issuer is outside this result. -/
theorem mint_credit_decrypts {ctx : EvalContext} {G : Type}
    (model : MintJubjubModel ctx G) {value secret balanceR oldAmount : Nat}
    {pk old1 old2 next1 next2 : Nat × Nat}
    (credit : MintCredit ctx value pk old1 old2 next1 next2 balanceR)
    (key : model.point pk = model.encode secret)
    (prior : model.decrypt secret old1 old2 = model.encode oldAmount)
    (fits : oldAmount + value ≤ uint128Max) :
    model.decrypt secret next1 next2 = model.encode (oldAmount + value) ∧
      oldAmount + value < Jubjub.scalarOrder ∧
      ∀ candidate, candidate ≤ uint128Max →
        model.decrypt secret next1 next2 = model.encode candidate →
        candidate = oldAmount + value := by
  have exactSum : model.decrypt secret next1 next2 = model.encode (oldAmount + value) := by
    rw [mint_credit_decryption_delta model credit key, prior]
    exact (model.group.add_scale oldAmount value model.generator).symm
  have noWrap := Nat.lt_of_le_of_lt fits uint128_below_jubjub_order
  refine ⟨exactSum, noWrap, ?_⟩
  intro candidate bound equal
  exact model.encode_injective (Nat.lt_of_le_of_lt bound uint128_below_jubjub_order)
    noWrap (equal.symm.trans exactSum)

end OpenZeppelinPort.ConfidentialTokenMintSupply
