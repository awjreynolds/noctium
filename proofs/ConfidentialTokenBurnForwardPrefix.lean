import proofs.ConfidentialTokenBurnReconstruct

namespace OpenZeppelinPort.ConfidentialTokenBurn.ForwardPrefix

open Noctium Verification NativeRelation
open ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenMintBalanceConstruction
open ConfidentialTokenMintCreditCompleteness (maskScalar)
open ConfidentialTokenMintNativeMeaning (ValidDigest ValidPoint)
open PrivateTape (Inputs)
open Reads (Values)

def baseWith (i : Inputs) (v : Values) (res : Prepare.Result) (tail : EvalEnv) : EvalEnv :=
  [("$helper21", .jubjubPoint v.c.val v.d.val),
   ("$helper20", .jubjubPoint v.a.val v.b.val),
   ("$helper19", .jubjubPoint v.kx.val v.ky.val),
   ("$helper18", .jubjubScalar (maskScalar res.hashes.secret).val),
   ("$helper17", .bytes 32 res.address),
   ("$helper16", .jubjubPoint 0 1),
   ("$helper15", .uint (2^248-1) i.balance.val),
   ("$helper11", .bytes 32 (i.randomness.toList.map UInt8.toNat)),
   ("$helper9", .bytes 32 (i.opening.toList.map UInt8.toNat)),
   ("$helper7", .bytes 32 (i.identity.toList.map UInt8.toNat)),
   ("$helper5", .native v.d.val), ("$helper4", .native v.c.val),
   ("$helper3", .native v.b.val), ("$helper2", .native v.a.val),
   ("$helper1", .uint uint128Max i.amount.val)] ++ tail

def base (i : Inputs) (v : Values) (res : Prepare.Result) : EvalEnv :=
  baseWith i v res (Admission.environment res.address v i)

variable {ctx : EvalContext} {i : Inputs} {v : Values} {res : Prepare.Result} {env : EvalEnv}

theorem valid (x : ConfidentialTokenBurnFrom.PrivateInputs.Octets) :
    ValidDigest (x.toList.map UInt8.toNat) := by
  refine ⟨by simp, ?_⟩
  intro n mem
  obtain ⟨byte,_,rfl⟩ := List.mem_map.mp mem
  exact byte.toNat_lt

theorem number {name : String} {n limit : Nat}
    (modulus : ctx.modulus = Field.modulus) (supported : limit ≤ ScalarPolicy.maxUint)
    (fits : n ≤ limit) (small : n < Field.modulus)
    (found : env.lookup name = some (.uint limit n)) :
    (Expr.ref name : Expr (.uint limit)).eval ctx env = .ok n := by
  simp [Expr.eval.eq_65, found, Value.as, canonical_eq, modulus, supported, fits, small]
  rfl

private theorem point {x y : String} {a b : Scalar} {q : Nat × Nat}
    (modulus : ctx.modulus = Field.modulus) (checked : ValidPoint ctx q)
    (computed : ctx.jubjub.fromCoordinates a.val b.val = .ok q)
    (left : env.lookup x = some (.native a.val)) (right : env.lookup y = some (.native b.val)) :
    (Expr.jubjubFromCoordinates (.ref x) (.ref y)).eval ctx env = .ok q := by
  rw [Expr.eval.eq_31]
  simp only [native_ref modulus left, native_ref modulus right, Bind.bind, Except.bind, computed]
  exact checked_point modulus checked

private theorem identity (modulus : ctx.modulus = Field.modulus)
    (computed : ctx.jubjub.fromCoordinates 0 1 = .ok (0,1)) (checked : ValidPoint ctx (0,1)) :
    (Expr.jubjubFromCoordinates (.native 0) (.native 1)).eval ctx env = .ok (0,1) := by
  rw [Expr.eval.eq_31, Expr.eval.eq_1, Expr.eval.eq_1]
  simp only [modulus, show 0 < Field.modulus by decide, show 1 < Field.modulus by decide,
    ite_true, Bind.bind, Except.bind, Pure.pure, Except.pure, computed]
  exact checked_point modulus checked

private theorem key {n : Fin Jubjub.scalarOrder} {q : Nat × Nat}
    (modulus : ctx.modulus = Field.modulus) (checked : ValidPoint ctx q)
    (computed : ctx.jubjub.mulGenerator n.val = .ok q)
    (found : env.lookup "$helper18" = some (.jubjubScalar n.val)) :
    (Expr.jubjubMulGenerator (.ref "$helper18")).eval ctx env = .ok q := by
  rw [Expr.eval.eq_26]
  simp only [scalar_ref found, Bind.bind, Except.bind, computed]
  exact checked_point modulus checked

private theorem caller (ready : CallerWitness.Ready ctx i res.address)
    (found : env.lookup "$helper7" = some (.bytes 32 (i.identity.toList.map UInt8.toNat))) :
    SourceHashes.callerExpr.eval ctx env = .ok res.address := by
  rw [SourceHashes.callerExpr, Expr.eval.eq_43, eval_bytes_ref found (valid _)]
  exact hash_ok ready.identityHash ready.validAddress

private theorem secret (modulus : ctx.modulus = Field.modulus)
    (ready : DigestWitness.Ready ctx i res.hashes)
    (found : env.lookup "$helper9" = some (.bytes 32 (i.opening.toList.map UInt8.toNat))) :
    SourceHashes.secretExpr.eval ctx env = .ok (maskScalar res.hashes.secret).val := by
  have digest : (Expr.persistentHashVector32 [.bytes32Literal SourceHashes.secretTag,
      .ref "$helper9"]).eval ctx env = .ok res.hashes.secret := by
    have tag : (Expr.bytes32Literal SourceHashes.secretTag).eval ctx env =
        .ok SourceHashes.secretTag := by rw [Expr.eval.eq_12]; rfl
    simp only [Expr.eval.eq_44, List.length_cons, List.length_nil, show
      (decide (2 < 1) || decide (2 > 32)) = Bool.false by decide,
      Bool.false_eq_true, ite_false, List.forIn_cons, List.forIn_nil, tag,
      eval_bytes_ref found (valid _), Bind.bind, Except.bind, Pure.pure, Except.pure, List.nil_append]
    exact hash_ok ready.secretHash ready.validSecret
  rw [SourceHashes.secretExpr, Expr.eval.eq_24, Expr.eval.eq_7, digest]
  have small := (ConfidentialTokenMintInputCompleteness.packed ready.validSecret).1
  simp only [Bind.bind, Except.bind, (ConfidentialTokenMintInputCompleteness.chunks ready.validSecret).2,
    modulus, ite_eq_left (Nat.lt_trans small (by decide : 2^248 < Field.modulus))]
  rfl

private def initial (i : Inputs) (v : Values) (res : Prepare.Result) (extra : _root_.Bool) : EvalEnv :=
  let e := Admission.environment res.address v i
  if extra then ("$helper0",.bytes 32 res.address) :: e else e

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem prefixRun (modulus : ctx.modulus = Field.modulus)
    (ok : Prepare.prepare ctx i v = some res) (extra : _root_.Bool) :
    extend ctx (debitSteps.take 15) (initial i v res extra) =
      .ok (baseWith i v res (initial i v res extra)) := by
  obtain ⟨owner, digests, guard, curve⟩ := Prepare.prepared ok
  have points := (CurveWitness.validated curve.validated).1
  have left := points ("%v0", CurveWitness.firstInput v) (by simp [CurveWitness.points])
  have right := points ("%v3", CurveWitness.secondInput v) (by simp [CurveWitness.points])
  simp only [debitSteps, List.take_succ_cons, List.take_zero]
  refine extend_step (number (n := i.amount.val) modulus (by decide)
    (Nat.le_sub_one_of_lt i.amount.isLt) (Nat.lt_trans i.amount.isLt (by decide))
    (by cases extra <;> rfl)) ?_
  refine extend_step (native_ref (v := v.a) modulus (by cases extra <;> rfl)) ?_
  refine extend_step (native_ref (v := v.b) modulus (by cases extra <;> rfl)) ?_
  refine extend_step (native_ref (v := v.c) modulus (by cases extra <;> rfl)) ?_
  refine extend_step (native_ref (v := v.d) modulus (by cases extra <;> rfl)) ?_
  refine extend_step (eval_bytes_ref (by cases extra <;> rfl) (valid i.identity)) ?_
  refine extend_step (eval_bytes_ref (by cases extra <;> rfl) (valid i.opening)) ?_
  refine extend_step (eval_bytes_ref (by cases extra <;> rfl) (valid i.randomness)) ?_
  refine extend_step (v := i.balance.val) ?_ ?_
  · rw [Expr.eval.eq_73, point modulus left curve.first rfl rfl]
    simp only [Bind.bind, Except.bind]
    rw [Expr.eval.eq_73, point modulus right curve.second rfl rfl]
    exact number modulus (by decide) (Nat.le_sub_one_of_lt i.balance.isLt)
      (Nat.lt_trans i.balance.isLt (by decide)) (by cases extra <;> rfl)
  refine extend_step (identity modulus guard.identity guard.validIdentity) ?_
  refine extend_step (caller owner rfl) ?_
  refine extend_step (secret modulus digests rfl) ?_
  refine extend_step (key modulus guard.validKey guard.generated rfl) ?_
  refine extend_step (point modulus left curve.first rfl rfl) ?_
  refine extend_step (point modulus right curve.second rfl rfl) ?_
  rfl

theorem run (modulus : ctx.modulus = Field.modulus)
    (ok : Prepare.prepare ctx i v = some res) :
    extend ctx (debitSteps.take 15) (Admission.environment res.address v i) =
      .ok (base i v res) :=
  prefixRun modulus ok Bool.false

theorem augmented (modulus : ctx.modulus = Field.modulus)
    (ok : Prepare.prepare ctx i v = some res) :
    let e := ("$helper0",Value.bytes 32 res.address) :: Admission.environment res.address v i
    extend ctx (debitSteps.take 15) e = .ok (baseWith i v res e) :=
  prefixRun modulus ok Bool.true

end OpenZeppelinPort.ConfidentialTokenBurn.ForwardPrefix
