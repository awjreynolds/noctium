import proofs.ConfidentialTokenBurnDebit
import proofs.ConfidentialTokenMintNativeMeaning

namespace OpenZeppelinPort.ConfidentialTokenBurn.SourcePoints

open ConfidentialTokenMintNativeMeaning (ValidPoint)
open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace

variable {ctx : EvalContext} {env : EvalEnv} {p : Nat × Nat}

private theorem point_valid {p q : Nat × Nat} (modulus : ctx.modulus = Field.modulus)
    (h : (do
      if p.1 >= ctx.modulus || p.2 >= ctx.modulus then
        throw "noncanonical Jubjub coordinate"
      ctx.jubjub.pointValid p
      pure p : Except String (Nat × Nat)) = .ok q) : p = q ∧ ValidPoint ctx q := by
  dsimp only at h
  split at h <;> try contradiction
  next good =>
    obtain ⟨u, valid, h⟩ := bind_ok h
    have same : p = q := Except.ok.inj h
    subst q
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le, modulus] at good
    exact ⟨rfl, good.1, good.2, valid⟩

theorem genChecked {env : EvalEnv} (modulus : ctx.modulus = Field.modulus) {e : Expr .jubjubScalar}
    {p : Nat × Nat} (h : (Expr.jubjubMulGenerator e).eval ctx env = .ok p) :
    ∃ s, e.eval ctx env = .ok s ∧ ctx.jubjub.mulGenerator s = .ok p ∧ ValidPoint ctx p := by
  rw [Expr.eval.eq_26] at h
  obtain ⟨s, hs, h⟩ := bind_ok h
  obtain ⟨q, hq, h⟩ := bind_ok h
  obtain ⟨eq, valid⟩ := point_valid (p := q) (q := p) modulus h
  exact ⟨s, hs, eq ▸ hq, valid⟩

private theorem mulChecked {env : EvalEnv} (modulus : ctx.modulus = Field.modulus) {a : Expr .jubjubPoint}
    {b : Expr .jubjubScalar} {p : Nat × Nat} (h : (a.jubjubMul b).eval ctx env = .ok p) :
    ∃ x y, a.eval ctx env = .ok x ∧ b.eval ctx env = .ok y ∧ ctx.jubjub.mul x y = .ok p ∧ ValidPoint ctx p := by
  rw [Expr.eval.eq_27] at h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨y, hy, h⟩ := bind_ok h
  obtain ⟨q, hq, h⟩ := bind_ok h
  obtain ⟨eq, valid⟩ := point_valid (p := q) (q := p) modulus h
  exact ⟨x, y, hx, hy, eq ▸ hq, valid⟩

private theorem addChecked {env : EvalEnv} (modulus : ctx.modulus = Field.modulus) {a b : Expr .jubjubPoint}
    {p : Nat × Nat} (h : (a.jubjubAdd b).eval ctx env = .ok p) :
    ∃ x y, a.eval ctx env = .ok x ∧ b.eval ctx env = .ok y ∧ ctx.jubjub.add x y = .ok p ∧ ValidPoint ctx p := by
  rw [Expr.eval.eq_28] at h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨y, hy, h⟩ := bind_ok h
  obtain ⟨q, hq, h⟩ := bind_ok h
  obtain ⟨eq, valid⟩ := point_valid (p := q) (q := p) modulus h
  exact ⟨x, y, hx, hy, eq ▸ hq, valid⟩

private theorem negChecked (modulus : ctx.modulus = Field.modulus) {e : Expr .jubjubPoint}
    (h : (Expr.jubjubNeg e).eval ctx env = .ok p) :
    ∃ x, e.eval ctx env = .ok x ∧ ctx.jubjub.neg x = .ok p ∧ ValidPoint ctx p := by
  rw [Expr.eval.eq_29] at h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨q, hq, h⟩ := bind_ok h
  obtain ⟨eq, valid⟩ := point_valid (p := q) (q := p) modulus h
  exact ⟨x, hx, eq ▸ hq, valid⟩

theorem fromChecked (modulus : ctx.modulus = Field.modulus) {a b : Expr .native}
    (h : (Expr.jubjubFromCoordinates a b).eval ctx env = .ok p) :
    ∃ x y, a.eval ctx env = .ok x ∧ b.eval ctx env = .ok y ∧
      ctx.jubjub.fromCoordinates x y = .ok p ∧ ValidPoint ctx p := by
  rw [Expr.eval.eq_31] at h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨y, hy, h⟩ := bind_ok h
  obtain ⟨q, hq, h⟩ := bind_ok h
  obtain ⟨eq, valid⟩ := point_valid (p := q) (q := p) modulus h
  exact ⟨x, y, hx, hy, eq ▸ hq, valid⟩

/-- The debit amount first passes through a checked native cast. -/
theorem field (v : Nat) (source : env.lookup "$helper1" = some (.uint uint128Max v))
    {n : Nat} (run : (Expr.cast .native (.ref "$helper1" : Expr (.uint uint128Max))).eval ctx env =
      .ok n) : n = v :=
  valueCast run source

theorem amount (modulus : ctx.modulus = Field.modulus) (v : Nat) (fieldAt : env.lookup "$helper23" = some (.native v))
    (run : (Expr.jubjubMulGenerator (.jubjubScalarFromNative (.ref "$helper23"))).eval ctx env =
      .ok p) : ctx.jubjub.mulGenerator (v % Jubjub.scalarOrder) = .ok p ∧ ValidPoint ctx p := by
  obtain ⟨_, scalarRun, generated, valid⟩ := genChecked modulus run
  obtain ⟨_, readField, reduced⟩ := scalar_ok scalarRun
  rw [reduced, refNative readField fieldAt] at generated
  exact ⟨generated, valid⟩

theorem first (modulus : ctx.modulus = Field.modulus) (old : Nat × Nat) (r : Nat)
    (oldAt : env.lookup "$helper20" = some (.jubjubPoint old.1 old.2))
    (randomAt : env.lookup "$helper26" = some (.jubjubScalar r))
    (run : (Expr.jubjubAdd (.ref "$helper20")
      (.jubjubNeg (.jubjubMulGenerator (.ref "$helper26")))).eval ctx env = .ok p) :
    ∃ mask inverse, ctx.jubjub.mulGenerator r = .ok mask ∧
      ctx.jubjub.neg mask = .ok inverse ∧ ctx.jubjub.add old inverse = .ok p ∧
      ValidPoint ctx mask ∧ ValidPoint ctx inverse ∧ ValidPoint ctx p := by
  obtain ⟨_, inverse, readOld, negRun, added, valid⟩ := addChecked modulus run
  obtain ⟨mask, genRun, inverted, vi⟩ := negChecked modulus negRun
  obtain ⟨_, readRandom, generated, vm⟩ := genChecked modulus genRun
  rw [refPoint (q := old) readOld oldAt] at added
  rw [refScalar readRandom randomAt] at generated
  exact ⟨mask, inverse, generated, inverted, added, vm, vi, valid⟩

theorem second (modulus : ctx.modulus = Field.modulus) (old key cost : Nat × Nat) (r : Nat)
    (oldAt : env.lookup "$helper21" = some (.jubjubPoint old.1 old.2))
    (keyAt : env.lookup "$helper19" = some (.jubjubPoint key.1 key.2))
    (costAt : env.lookup "$helper24" = some (.jubjubPoint cost.1 cost.2))
    (randomAt : env.lookup "$helper26" = some (.jubjubScalar r))
    (run : (Expr.jubjubAdd (.ref "$helper21")
      (.jubjubNeg (.jubjubAdd (.ref "$helper24") (.jubjubMul (.ref "$helper19") (.ref "$helper26"))))).eval
        ctx env = .ok p) :
    ∃ shared masked inverse, ctx.jubjub.mul key r = .ok shared ∧
      ctx.jubjub.add cost shared = .ok masked ∧ ctx.jubjub.neg masked = .ok inverse ∧
      ctx.jubjub.add old inverse = .ok p ∧
      ValidPoint ctx shared ∧ ValidPoint ctx masked ∧ ValidPoint ctx inverse ∧ ValidPoint ctx p := by
  obtain ⟨_, inverse, readOld, negRun, added, valid⟩ := addChecked modulus run
  obtain ⟨masked, sumRun, inverted, vi⟩ := negChecked modulus negRun
  obtain ⟨_, shared, readCost, mulRun, summed, vm⟩ := addChecked modulus sumRun
  obtain ⟨_, _, readKey, readRandom, computed, vs⟩ := mulChecked modulus mulRun
  rw [refPoint (q := old) readOld oldAt] at added
  rw [refPoint (q := cost) readCost costAt] at summed
  rw [refPoint (q := key) readKey keyAt, refScalar readRandom randomAt] at computed
  exact ⟨shared, masked, inverse, computed, summed, inverted, added, vs, vm, vi, valid⟩

/-- Both the entering and resulting openings use the same source secret. -/
theorem decrypt (modulus : ctx.modulus = Field.modulus) (a b : String) (one two : Nat × Nat) (secret : Nat)
    (oneAt : env.lookup a = some (.jubjubPoint one.1 one.2))
    (twoAt : env.lookup b = some (.jubjubPoint two.1 two.2))
    (secretAt : env.lookup "$helper18" = some (.jubjubScalar secret))
    (run : (Expr.jubjubAdd (.ref b)
      (.jubjubNeg (.jubjubMul (.ref a) (.ref "$helper18")))).eval ctx env = .ok p) :
    ∃ shared inverse, ctx.jubjub.mul one secret = .ok shared ∧
      ctx.jubjub.neg shared = .ok inverse ∧ ctx.jubjub.add two inverse = .ok p ∧
      ValidPoint ctx shared ∧ ValidPoint ctx inverse ∧ ValidPoint ctx p := by
  obtain ⟨_, inverse, readTwo, negRun, added, valid⟩ := addChecked modulus run
  obtain ⟨shared, mulRun, inverted, vi⟩ := negChecked modulus negRun
  obtain ⟨_, _, readOne, readSecret, multiplied, vs⟩ := mulChecked modulus mulRun
  rw [refPoint (q := two) readTwo twoAt] at added
  rw [refPoint (q := one) readOne oneAt, refScalar readSecret secretAt] at multiplied
  exact ⟨shared, inverse, multiplied, inverted, added, vs, vi, valid⟩

theorem encode (modulus : ctx.modulus = Field.modulus) (name : String) (v : Nat)
    (amountAt : env.lookup name = some (.uint (2 ^ 248 - 1) v))
    (run : (Expr.jubjubMulGenerator (.jubjubScalarFromNative
      (.cast .native (.ref name : Expr (.uint (2 ^ 248 - 1)))))).eval ctx env = .ok p) :
    ctx.jubjub.mulGenerator (v % Jubjub.scalarOrder) = .ok p ∧ ValidPoint ctx p := by
  obtain ⟨_, scalarRun, generated, valid⟩ := genChecked modulus run
  obtain ⟨_, castRun, reduced⟩ := scalar_ok scalarRun
  rw [reduced, value_cast_wide_native castRun amountAt] at generated
  exact ⟨generated, valid⟩

end OpenZeppelinPort.ConfidentialTokenBurn.SourcePoints
