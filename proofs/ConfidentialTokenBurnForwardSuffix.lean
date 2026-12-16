import proofs.ConfidentialTokenBurnReconstruct
import proofs.ConfidentialTokenBurnForwardPrefix

namespace OpenZeppelinPort.ConfidentialTokenBurn.ForwardSuffix

open Noctium Verification NativeRelation
open ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenMintNativeMeaning (ValidPoint)
open ConfidentialTokenMintBalanceConstruction
open ConfidentialTokenMintCreditCompleteness (maskScalar)
open PrivateTape (Inputs)
open Reads (Values)

def baseWith (i : Inputs) (v : Values) (res : Prepare.Result) (tail : EvalEnv) : EvalEnv :=
  [("$helper30", .jubjubPoint res.curve.nextAmount.1 res.curve.nextAmount.2),
   ("$helper29", .jubjubPoint res.curve.nextPlain.1 res.curve.nextPlain.2),
   ("$helper28", .jubjubPoint res.curve.second.1 res.curve.second.2),
   ("$helper27", .jubjubPoint res.curve.first.1 res.curve.first.2),
   ("$helper26", .jubjubScalar (maskScalar res.hashes.seed).val),
   ("$helper25", .bytes 32 res.hashes.seed),
   ("$helper24", .jubjubPoint res.curve.amount.1 res.curve.amount.2),
   ("$helper23", .native i.amount.val),
   ("$helper22", .uint (2^248-1) (i.balance.val - i.amount.val))] ++
  ForwardPrefix.baseWith i v res tail

def base (i : Inputs) (v : Values) (res : Prepare.Result) :=
  baseWith i v res (Admission.environment res.address v i)

variable {ctx : EvalContext} {env : EvalEnv} {i : Inputs} {v : Values} {res : Prepare.Result}

private theorem field {name : String} {n maximum : Nat}
    (modulus : ctx.modulus = Field.modulus) (supported : maximum ≤ ScalarPolicy.maxUint)
    (bound : n ≤ maximum) (small : n < Field.modulus)
    (found : env.lookup name = some (.uint maximum n)) :
    (Expr.cast .native (.ref name : Expr (.uint maximum))).eval ctx env = .ok n := by
  rw [Expr.eval.eq_72]
  simp only [Ty.isBytes, Ty.isJubjub, Ty.isForeign, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, ForwardPrefix.number modulus supported bound small found]
  change (if n < ctx.modulus then Except.ok n else .error "noncanonical scalar conversion") = _
  rw [modulus, ite_eq_left small]

private theorem wide {n : Nat} (modulus : ctx.modulus = Field.modulus) (small : n < 2^248) :
    (if (2^248-1 ≤ ScalarPolicy.maxUint && n ≤ 2^248-1 && n < ctx.modulus)
       then Except.ok n else Except.error "scalar conversion exceeds unsigned bound") =
      (.ok n : Except String Nat) := by
  rw [ite_eq_left]
  simp only [Bool.and_eq_true, decide_eq_true_eq, modulus]
  exact ⟨⟨by decide, Nat.le_sub_one_of_lt small⟩, Nat.lt_trans small (by decide)⟩

private theorem subtract (modulus : ctx.modulus = Field.modulus)
    (enough : i.amount.val ≤ i.balance.val)
    (funds : env.lookup "$helper15" = some (.uint (2^248-1) i.balance.val))
    (amount : env.lookup "$helper1" = some (.uint uint128Max i.amount.val)) :
    (Expr.usub (m := 2^248-1) (.ref "$helper15")
      (.cast (.uint (2^248-1)) (.ref "$helper1" : Expr (.uint uint128Max)))).eval ctx env =
        .ok (i.balance.val - i.amount.val) := by
  have small := Nat.lt_of_le_of_lt enough i.balance.isLt
  have cost := ForwardPrefix.number (limit := uint128Max) (ctx := ctx) modulus (by decide) (Nat.le_sub_one_of_lt i.amount.isLt)
    (Nat.lt_trans i.amount.isLt (by decide)) amount
  have debit : (Expr.cast (.uint (2^248-1)) (.ref "$helper1" : Expr (.uint uint128Max))).eval
      ctx env = .ok i.amount.val := by
    rw [Expr.eval.eq_72]
    simp only [Ty.isBytes, Ty.isJubjub, Ty.isForeign, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    rw [cost]
    exact wide modulus small
  have initial := ForwardPrefix.number (ctx := ctx) modulus (by decide) (Nat.le_sub_one_of_lt i.balance.isLt)
    (Nat.lt_trans i.balance.isLt (by decide)) funds
  rw [Expr.eval.eq_71, initial, debit]
  simp only [Bind.bind, Except.bind, Nat.not_lt.mpr enough, ↓reduceIte]
  exact wide modulus (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.balance.isLt)

private theorem generator {a : Expr .jubjubScalar} {n : Nat} {p : Nat × Nat}
    (modulus : ctx.modulus = Field.modulus) (value : a.eval ctx env = .ok n)
    (gen : ctx.jubjub.mulGenerator n = .ok p) (vp : ValidPoint ctx p) :
    (Expr.jubjubMulGenerator a).eval ctx env = .ok p := by
  rw [Expr.eval.eq_26, value]
  simp only [Bind.bind, Except.bind, gen]
  exact checked_point modulus vp

private theorem multiply {a : Expr .jubjubPoint} {b : Expr .jubjubScalar}
    {x p : Nat × Nat} {n : Nat} (modulus : ctx.modulus = Field.modulus)
    (point : a.eval ctx env = .ok x) (value : b.eval ctx env = .ok n)
    (mul : ctx.jubjub.mul x n = .ok p) (vp : ValidPoint ctx p) :
    (Expr.jubjubMul a b).eval ctx env = .ok p := by
  rw [Expr.eval.eq_27, point, value]
  simp only [Bind.bind, Except.bind, mul]
  exact checked_point modulus vp

private theorem negate {a : Expr .jubjubPoint} {x p : Nat × Nat}
    (modulus : ctx.modulus = Field.modulus) (point : a.eval ctx env = .ok x)
    (neg : ctx.jubjub.neg x = .ok p) (vp : ValidPoint ctx p) :
    (Expr.jubjubNeg a).eval ctx env = .ok p := by
  rw [Expr.eval.eq_29, point]
  simp only [Bind.bind, Except.bind, neg]
  exact checked_point modulus vp

private theorem sum {a b : Expr .jubjubPoint} {x y p : Nat × Nat}
    (modulus : ctx.modulus = Field.modulus) (left : a.eval ctx env = .ok x)
    (right : b.eval ctx env = .ok y) (add : ctx.jubjub.add x y = .ok p)
    (vp : ValidPoint ctx p) : (Expr.jubjubAdd a b).eval ctx env = .ok p := by
  rw [Expr.eval.eq_28, left, right]
  simp only [Bind.bind, Except.bind, add]
  exact checked_point modulus vp

theorem decrypt (modulus : ctx.modulus = Field.modulus) (a b : String)
    (one two : Nat × Nat) (secret : Fin Jubjub.scalarOrder) {shared inverse p : Nat × Nat}
    (oneAt : env.lookup a = some (.jubjubPoint one.1 one.2))
    (twoAt : env.lookup b = some (.jubjubPoint two.1 two.2))
    (secretAt : env.lookup "$helper18" = some (.jubjubScalar secret.val))
    (mul : ctx.jubjub.mul one secret.val = .ok shared)
    (neg : ctx.jubjub.neg shared = .ok inverse) (add : ctx.jubjub.add two inverse = .ok p)
    (v1 : ValidPoint ctx one) (v2 : ValidPoint ctx two) (vs : ValidPoint ctx shared)
    (vi : ValidPoint ctx inverse) (vp : ValidPoint ctx p) :
    (Expr.jubjubAdd (.ref b) (.jubjubNeg (.jubjubMul (.ref a) (.ref "$helper18")))).eval
      ctx env = .ok p :=
  sum modulus (point_ref modulus v2 twoAt)
    (negate modulus (multiply modulus (point_ref modulus v1 oneAt) (scalar_ref secretAt)
       mul vs) neg vi) add vp

theorem encode (modulus : ctx.modulus = Field.modulus) (name : String) (n : Nat)
    {p : Nat × Nat} (small : n < 2^248)
    (amountAt : env.lookup name = some (.uint (2^248-1) n))
    (gen : ctx.jubjub.mulGenerator (n % Jubjub.scalarOrder) = .ok p) (vp : ValidPoint ctx p) :
    (Expr.jubjubMulGenerator (.jubjubScalarFromNative
      (.cast .native (.ref name : Expr (.uint (2^248-1)))))).eval ctx env = .ok p := by
  refine generator modulus ?_ gen vp
  rw [Expr.eval.eq_24, field modulus (by decide) (Nat.le_sub_one_of_lt small)
    (Nat.lt_trans small (by decide)) amountAt]
  rfl

private theorem seed (ready : DigestWitness.Ready ctx i res.hashes)
    (found : env.lookup "$helper11" = some (.bytes 32 (i.randomness.toList.map UInt8.toNat))) :
    SourceHashes.seedExpr.eval ctx env = .ok res.hashes.seed := by
  have tag : (Expr.bytes32Literal SourceHashes.debitTag).eval ctx env =
      .ok SourceHashes.debitTag := by rw [Expr.eval.eq_12]; rfl
  simp only [SourceHashes.seedExpr, Expr.eval.eq_44, List.length_cons, List.length_nil,
    show (decide (2 < 1) || decide (2 > 32)) = Bool.false by decide,
    Bool.false_eq_true, ite_false, List.forIn_cons, List.forIn_nil, tag,
    eval_bytes_ref found (ForwardPrefix.valid i.randomness), Bind.bind, Except.bind, Pure.pure, Except.pure, List.nil_append]
  exact hash_ok ready.seedHash ready.validSeed

private theorem random (modulus : ctx.modulus = Field.modulus)
    (ready : DigestWitness.Ready ctx i res.hashes)
    (found : env.lookup "$helper25" = some (.bytes 32 res.hashes.seed)) :
    SourceHashes.randomExpr.eval ctx env = .ok (maskScalar res.hashes.seed).val := by
  rw [SourceHashes.randomExpr, Expr.eval.eq_24, Expr.eval.eq_7, eval_bytes_ref found ready.validSeed]
  have small := (ConfidentialTokenMintInputCompleteness.packed ready.validSeed).1
  simp only [Bind.bind, Except.bind, (ConfidentialTokenMintInputCompleteness.chunks ready.validSeed).2,
    modulus, ite_eq_left (Nat.lt_trans small (by decide : 2^248 < Field.modulus))]
  rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem run (modulus : ctx.modulus = Field.modulus)
    (ok : Prepare.prepare ctx i v = some res) (enough : i.amount.val ≤ i.balance.val)
    (tail : EvalEnv) :
    extend ctx (debitSteps.drop 15) (ForwardPrefix.baseWith i v res tail) =
      .ok (baseWith i v res tail) := by
  obtain ⟨_, digests, guard, curve⟩ := Prepare.prepared ok
  have calls := CurveWitness.calls curve.computed
  have points := (CurveWitness.validated curve.validated).1
  simp only [CurveWitness.points, List.forall_mem_cons] at points
  obtain ⟨v0,v3,v140,v205,v206,v207,v208,v209,v210,v211,_,_,_,_,
    v212,v213,v214,v216,_⟩ := points
  simp only [debitSteps, List.drop_succ_cons, List.drop_zero]
  refine extend_step (subtract modulus enough rfl rfl) ?_
  refine extend_step (field (maximum := uint128Max) modulus (by decide)
    (Nat.le_sub_one_of_lt i.amount.isLt) (Nat.lt_trans i.amount.isLt (by decide)) rfl) ?_
  refine extend_step (generator modulus ?_ calls.amount v140) ?_
  · have bound : i.amount.val < Field.modulus := Nat.lt_trans i.amount.isLt (by decide)
    rw [Expr.eval.eq_24, native_ref (v := ⟨i.amount.val,bound⟩) modulus rfl]
    rfl
  refine extend_step (seed digests rfl) ?_
  refine extend_step (random modulus digests rfl) ?_
  refine extend_step (sum modulus (point_ref modulus v0 rfl)
    (negate modulus (generator modulus (scalar_ref (k := maskScalar res.hashes.seed) rfl)
      calls.mask v205) calls.inverse v206) calls.first v207) ?_
  refine extend_step (sum modulus (point_ref modulus v3 rfl)
    (negate modulus (sum modulus (point_ref modulus v140 rfl)
      (multiply modulus (point_ref modulus guard.validKey rfl)
        (scalar_ref (k := maskScalar res.hashes.seed) rfl) calls.shared v208)
      calls.masked v209) calls.negative v210) calls.second v211) ?_
  refine extend_step (decrypt modulus "$helper27" "$helper28" res.curve.first res.curve.second
    (maskScalar res.hashes.secret) rfl rfl rfl calls.nextShared calls.nextInverse calls.nextPlain
    v207 v211 v212 v213 v214) ?_
  refine extend_step (encode modulus "$helper22" (CurveWitness.remaining i)
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.balance.isLt) rfl calls.nextAmount v216) ?_
  rfl

end OpenZeppelinPort.ConfidentialTokenBurn.ForwardSuffix
