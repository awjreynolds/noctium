import proofs.ConfidentialTokenBurnFromSourceCurve
import proofs.ConfidentialTokenBurnSourcePoints

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceCalls

open Noctium Verification NativeRelation
open ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenMintNativeMeaning (ValidPoint ValidDigest littleEndian)
open ConfidentialTokenMintCreditCompleteness (digest_ok maskScalar)
open ConfidentialTokenMintInputCompleteness (chunks)
open ConfidentialTokenBurn.SourcePoints (genChecked)
open NativeDerivation (domain)
open CurveWitness (exponent)
open Randomizers (Params)
open SourceReturns (pointAt)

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

theorem mul_checked (modulus : ctx.modulus = Field.modulus) {a b : String} {q : Nat × Nat} {n : Nat}
    (run : (Expr.jubjubMul (.ref a) (.ref b)).eval ctx env = .ok p)
    (source : pointAt env a q) (scalarAt : env.lookup b = some (.jubjubScalar n)) :
    ctx.jubjub.mul q n = .ok p ∧ ValidPoint ctx p := by
  rw [Expr.eval.eq_27] at run
  obtain ⟨x, hx, run⟩ := bind_ok run
  obtain ⟨y, hy, run⟩ := bind_ok run
  obtain ⟨r, hr, run⟩ := bind_ok run
  obtain ⟨rfl, valid⟩ := point_valid modulus run
  rw [refPoint (q := q) hx source, refScalar hy scalarAt] at hr
  exact ⟨hr, valid⟩

theorem gen_checked (modulus : ctx.modulus = Field.modulus) {b : String} {n : Nat}
    (run : (Expr.jubjubMulGenerator (.ref b)).eval ctx env = .ok p)
    (scalarAt : env.lookup b = some (.jubjubScalar n)) :
    ctx.jubjub.mulGenerator n = .ok p ∧ ValidPoint ctx p := by
  obtain ⟨_, got, called, valid⟩ := genChecked modulus run
  rw [refScalar got scalarAt] at called
  exact ⟨called, valid⟩

theorem add_checked (modulus : ctx.modulus = Field.modulus) {a b : Expr .jubjubPoint}
    (run : (a.jubjubAdd b).eval ctx env = .ok p) :
    ∃ x y, a.eval ctx env = .ok x ∧ b.eval ctx env = .ok y ∧
      ctx.jubjub.add x y = .ok p ∧ ValidPoint ctx p := by
  rw [Expr.eval.eq_28] at run
  obtain ⟨x, hx, run⟩ := bind_ok run
  obtain ⟨y, hy, run⟩ := bind_ok run
  obtain ⟨_, called, run⟩ := bind_ok run
  obtain ⟨rfl, valid⟩ := point_valid modulus run
  exact ⟨x, y, hx, hy, called, valid⟩

theorem neg_checked (modulus : ctx.modulus = Field.modulus) {e : Expr .jubjubPoint}
    (run : (Expr.jubjubNeg e).eval ctx env = .ok p) :
    ∃ x, e.eval ctx env = .ok x ∧ ctx.jubjub.neg x = .ok p ∧ ValidPoint ctx p := by
  rw [Expr.eval.eq_29] at run
  obtain ⟨x, hx, run⟩ := bind_ok run
  obtain ⟨_, called, run⟩ := bind_ok run
  obtain ⟨rfl, valid⟩ := point_valid modulus run
  exact ⟨x, hx, called, valid⟩

/-- Subtract an ephemeral mask from the first component of a ciphertext. -/
theorem first (modulus : ctx.modulus = Field.modulus) {old r : String} {q : Nat × Nat} {n : Nat}
    (run : (Expr.jubjubAdd (.ref old) (.jubjubNeg (.jubjubMulGenerator (.ref r)))).eval ctx env =
      .ok p)
    (oldAt : pointAt env old q) (randomAt : env.lookup r = some (.jubjubScalar n)) :
    ∃ mask inverse, ctx.jubjub.mulGenerator n = .ok mask ∧
      ctx.jubjub.neg mask = .ok inverse ∧ ctx.jubjub.add q inverse = .ok p ∧
      ValidPoint ctx mask ∧ ValidPoint ctx inverse ∧ ValidPoint ctx p := by
  obtain ⟨_, inverse, readOld, negRun, added, valid⟩ := add_checked modulus run
  obtain ⟨mask, genRun, inverted, vi⟩ := neg_checked modulus negRun
  obtain ⟨generated, vm⟩ := gen_checked modulus genRun randomAt
  rw [refPoint (q := q) readOld oldAt] at added
  exact ⟨mask, inverse, generated, inverted, added, vm, vi, valid⟩

/-- Subtract the encoded value and the shared mask from the second component. -/
theorem second (modulus : ctx.modulus = Field.modulus) {old cost key r : String}
    {q c k : Nat × Nat} {n : Nat}
    (run : (Expr.jubjubAdd (.ref old)
      (.jubjubNeg (.jubjubAdd (.ref cost) (.jubjubMul (.ref key) (.ref r))))).eval ctx env =
        .ok p)
    (oldAt : pointAt env old q) (costAt : pointAt env cost c) (keyAt : pointAt env key k)
    (randomAt : env.lookup r = some (.jubjubScalar n)) :
    ∃ shared masked inverse, ctx.jubjub.mul k n = .ok shared ∧
      ctx.jubjub.add c shared = .ok masked ∧ ctx.jubjub.neg masked = .ok inverse ∧
      ctx.jubjub.add q inverse = .ok p ∧ ValidPoint ctx shared ∧ ValidPoint ctx masked ∧
      ValidPoint ctx inverse ∧ ValidPoint ctx p := by
  obtain ⟨_, inverse, readOld, negRun, added, valid⟩ := add_checked modulus run
  obtain ⟨masked, sumRun, inverted, vi⟩ := neg_checked modulus negRun
  obtain ⟨_, shared, readCost, mulRun, summed, vm⟩ := add_checked modulus sumRun
  obtain ⟨computed, vs⟩ := mul_checked modulus mulRun keyAt randomAt
  rw [refPoint (q := q) readOld oldAt] at added
  rw [refPoint (q := c) readCost costAt] at summed
  exact ⟨shared, masked, inverse, computed, summed, inverted, added, vs, vm, vi, valid⟩

theorem decrypt (modulus : ctx.modulus = Field.modulus) {a b : String} {one two : Nat × Nat}
    {secret : Nat} (run : (decryptExpr a b).eval ctx env = .ok p)
    (oneAt : pointAt env a one) (twoAt : pointAt env b two)
    (secretAt : env.lookup "$helper14" = some (.jubjubScalar secret)) :
    ∃ shared inverse, ctx.jubjub.mul one secret = .ok shared ∧
      ctx.jubjub.neg shared = .ok inverse ∧ ctx.jubjub.add two inverse = .ok p ∧
      ValidPoint ctx shared ∧ ValidPoint ctx inverse ∧ ValidPoint ctx p := by
  obtain ⟨_, inverse, readTwo, negRun, added, valid⟩ := add_checked modulus run
  obtain ⟨shared, mulRun, inverted, vi⟩ := neg_checked modulus negRun
  obtain ⟨multiplied, vs⟩ := mul_checked modulus mulRun oneAt secretAt
  rw [refPoint (q := two) readTwo twoAt] at added
  exact ⟨shared, inverse, multiplied, inverted, added, vs, vi, valid⟩

theorem encode (modulus : ctx.modulus = Field.modulus) {name : String} {v : Nat}
    (run : (encodingExpr name).eval ctx env = .ok p)
    (amountAt : env.lookup name = some (.uint uint128Max v)) :
    ctx.jubjub.mulGenerator (exponent v).val = .ok p ∧ ValidPoint ctx p := by
  obtain ⟨_, scalarRun, generated, valid⟩ := genChecked modulus run
  obtain ⟨_, castRun, reduced⟩ := scalar_ok scalarRun
  rw [reduced, valueCast castRun amountAt] at generated
  exact ⟨generated, valid⟩

theorem encode_field (modulus : ctx.modulus = Field.modulus) {name : String} {v : Nat}
    (run : (Expr.jubjubMulGenerator (.jubjubScalarFromNative (.ref name))).eval ctx env =
      .ok p)
    (fieldAt : env.lookup name = some (.native v)) :
    ctx.jubjub.mulGenerator (exponent v).val = .ok p ∧ ValidPoint ctx p := by
  obtain ⟨_, scalarRun, generated, valid⟩ := genChecked modulus run
  obtain ⟨_, readField, reduced⟩ := scalar_ok scalarRun
  rw [reduced, refNative readField fieldAt] at generated
  exact ⟨generated, valid⟩

private theorem reference {name : String} {actual bs : List Nat}
    (atInput : env.lookup name = some (.bytes 32 bs))
    (run : (Expr.ref name : Expr (.bytes 32)).eval ctx env = .ok actual) :
    actual = bs :=
  (Value.bytes.inj (Option.some.inj ((bytes_read run).1.symm.trans atInput))).2

private theorem literal {tag actual : List Nat}
    (run : (Expr.bytes32Literal tag).eval ctx env = .ok actual) : actual = tag := by
  rw [Expr.eval.eq_12] at run
  split at run <;> cases run
  rfl

private theorem reduced {e : Expr (.bytes 32)} {n : Nat}
    (run : (Expr.jubjubScalarFromNative (.bytesField e 1)).eval ctx env = .ok n) :
    ∃ digest, e.eval ctx env = .ok digest ∧ (ValidDigest digest → n = (maskScalar digest).val) := by
  obtain ⟨raw, packed, same⟩ := scalar_ok run
  rw [Expr.eval.eq_7] at packed
  obtain ⟨digest, computed, accepted⟩ := bind_ok packed
  dsimp only at accepted
  split at accepted <;> cases accepted
  refine ⟨digest, computed, fun valid => ?_⟩
  rw [same, (chunks valid).2]
  rfl

theorem secret {name : String} {bs : List Nat} {n : Nat}
    (run : (encryptionScalarExpr name).eval ctx env = .ok n)
    (atInput : env.lookup name = some (.bytes 32 bs)) :
    ∃ out, ctx.persistentHash32 (domain "ElGamal:secretToScalar" ++ bs) = .ok out ∧
      ValidDigest out ∧ n = (maskScalar out).val := by
  obtain ⟨digest, computed, same⟩ := reduced run
  rw [Expr.eval.eq_44] at computed
  simp only [List.length_cons, List.length_nil, show
    (decide (2 < 1) || decide (2 > 32)) = Bool.false by decide,
    Bool.false_eq_true, ite_false, List.forIn_cons, List.forIn_nil, bind_assoc,
    pure_bind] at computed
  obtain ⟨tag, tagRun, computed⟩ := bind_ok computed
  obtain ⟨actual, fetched, computed⟩ := bind_ok computed
  obtain ⟨hashed, valid⟩ := digest_ok computed
  rw [reference atInput fetched, literal tagRun, List.nil_append] at hashed
  exact ⟨digest, hashed, valid, same valid⟩

/-- All three randomizers hash the seed, a distinct tag, both addresses and
the requested epoch in this order. -/
theorem randomizer {a : Params} {label : String} {n : Nat}
    (run : (SourceScalars.hashExpr label).eval ctx env = .ok n)
    (inputs : SourceScalars.Inputs env a) :
    ∃ out, ctx.persistentHash32 (Randomizers.message a label) = .ok out ∧
      ValidDigest out ∧ n = (maskScalar out).val := by
  obtain ⟨digest, computed, same⟩ := reduced run
  rw [Expr.eval.eq_44] at computed
  simp only [List.length_cons, List.length_nil, show
    (decide (5 < 1) || decide (5 > 32)) = Bool.false by decide,
    Bool.false_eq_true, ite_false, List.forIn_cons, List.forIn_nil, bind_assoc,
    pure_bind] at computed
  obtain ⟨_, seedRun, computed⟩ := bind_ok computed
  obtain ⟨_, tagRun, computed⟩ := bind_ok computed
  obtain ⟨_, ownerRun, computed⟩ := bind_ok computed
  obtain ⟨_, spenderRun, computed⟩ := bind_ok computed
  obtain ⟨_, epochRun, computed⟩ := bind_ok computed
  obtain ⟨hashed, valid⟩ := digest_ok computed
  rw [reference inputs.seed seedRun, literal tagRun, reference inputs.owner ownerRun,
    reference inputs.spender spenderRun, reference inputs.epoch epochRun] at hashed
  simp only [List.nil_append, List.append_assoc] at hashed
  exact ⟨digest, hashed, valid, same valid⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceCalls
