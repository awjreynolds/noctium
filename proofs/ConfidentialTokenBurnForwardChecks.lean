import proofs.ConfidentialTokenBurnReconstruct
import proofs.ConfidentialTokenBurnForwardSuffix

namespace OpenZeppelinPort.ConfidentialTokenBurn.ForwardChecks

open Noctium Verification NativeRelation
open ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenMintBalanceConstruction
open ConfidentialTokenMintCreditCompleteness (maskScalar)
open ConfidentialTokenMintNativeMeaning (ValidDigest ValidPoint)
open ConfidentialTokenMintInputCompleteness (chunks packed)
open PrivateTape (Inputs)
open Reads (Values)
open CurveWitness (firstInput secondInput key)

private def field (n : String) (j : Nat) : Expr .native :=
  .bytesField (.ref n : Expr (.bytes 32)) j

private def caller : Expr .bool :=
  .select
    (.eq (field "$helper0" 0) (field "$helper17" 0))
    (.eq (field "$helper0" 1) (field "$helper17" 1))
    (.bool Bool.false)

private def keyIdentity : Expr .bool :=
  .eq (.ref "$helper19" : Expr .jubjubPoint) (.ref "$helper16")

private def maskZero : Expr .bool :=
  .eq (.jubjubScalarToNative (.ref "$helper26")) (.native 0)

private def decrypt : Expr .jubjubPoint :=
  .jubjubAdd (.ref "$helper21") (.jubjubNeg (.jubjubMul (.ref "$helper20") (.ref "$helper18")))

private def encode : Expr .jubjubPoint :=
  .jubjubMulGenerator (.jubjubScalarFromNative
    (.cast .native (.ref "$helper15" : Expr (.uint (2 ^ 248 - 1)))))

private def post : Expr .bool :=
  .eq (.ref "$helper29" : Expr .jubjubPoint) (.ref "$helper30")

private def asserts (x : Expr .bool) := wrapTrace debitSteps (.eq x (.bool Bool.true))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem shape : burnEntry.circuit.constraints =
    [.letE "$helper0" (.ref "accountId" : Expr (.bytes 32)) (asserts caller),
      asserts (.eq keyIdentity (.bool Bool.false)),
      asserts (.eq maskZero (.bool Bool.false)), asserts (.eq decrypt encode), asserts post] := by
  with_unfolding_all rfl

variable {ctx : EvalContext} {env : EvalEnv} {i : Inputs} {v : Values} {res : Prepare.Result}

private theorem chunk {bs : List Nat} {idx : Nat}
    (modulus : ctx.modulus = Field.modulus)
    (valid : ValidDigest bs) (a : env.lookup "$helper0" = some (.bytes 32 bs))
    (b : env.lookup "$helper17" = some (.bytes 32 bs))
    (small : (mint_semantics_helper% bytesFieldChunk) 32 idx bs < Field.modulus) :
    (Expr.eq (field "$helper0" idx) (field "$helper17" idx)).eval ctx env = .ok Bool.true := by
  unfold field
  rw [Expr.eval, Expr.eval.eq_7, Expr.eval.eq_7, eval_bytes_ref a valid, eval_bytes_ref b valid]
  simp only [modulus, ite_eq_left small, Bind.bind, Except.bind, Pure.pure, Except.pure,
    sameValue_native_eq, beq_self_eq_true]

private theorem caller_ok {bs : List Nat}
    (modulus : ctx.modulus = Field.modulus)
    (valid : ValidDigest bs) (a : env.lookup "$helper0" = some (.bytes 32 bs))
    (b : env.lookup "$helper17" = some (.bytes 32 bs)) :
    caller.eval ctx env = .ok Bool.true := by
  have hi := chunk (idx := 0) modulus valid a b (by
    rw [(chunks valid).1]; exact Nat.lt_trans (packed valid).2.1 (by decide))
  have lo := chunk (idx := 1) modulus valid a b (by
    rw [(chunks valid).2]; exact Nat.lt_trans (packed valid).1 (by decide))
  unfold caller
  rw [Expr.eval, hi, lo, Expr.eval]
  rfl

private theorem eq_point {p q : Nat × Nat} {x y : Expr .jubjubPoint}
    (left : x.eval ctx env = .ok p) (right : y.eval ctx env = .ok q) :
    (Expr.eq x y).eval ctx env = .ok (p == q) := by
  rw [Expr.eval, left, right]
  rfl

private theorem mask_ok {r : Fin Jubjub.scalarOrder}
    (modulus : ctx.modulus = Field.modulus)
    (found : env.lookup "$helper26" = some (.jubjubScalar r.val)) (nz : r.val ≠ 0) :
    maskZero.eval ctx env = .ok Bool.false := by
  have fit : r.val < Field.modulus := Nat.lt_trans r.isLt (by decide)
  have pos : 0 < Field.modulus := by decide
  simp [maskZero, Expr.eval, found, Value.as, canonical_eq, r.isLt, modulus, fit, pos,
    Bind.bind, Except.bind, Pure.pure, Except.pure, sameValue_native_eq, nz]

open ForwardSuffix (base baseWith)

private def callerEnv (i : Inputs) (v : Values) (res : Prepare.Result) : EvalEnv :=
  ("$helper0", .bytes 32 res.address) :: Admission.environment res.address v i

private theorem check {x : Expr .bool} {result : EvalEnv}
    (steps : extend ctx debitSteps env = .ok result)
    (yes : x.eval ctx result = .ok Bool.true) :
    (asserts x).eval ctx env = .ok Bool.true := by
  unfold asserts
  rw [eval_wrap, steps]
  change (x.eq (.bool Bool.true)).eval ctx result = _
  rw [Expr.eval, yes, Expr.eval]
  rfl

private theorem check_not {x : Expr .bool} {result : EvalEnv}
    (steps : extend ctx debitSteps env = .ok result)
    (no : x.eval ctx result = .ok Bool.false) :
    (asserts (x.eq (.bool Bool.false))).eval ctx env = .ok Bool.true := by
  apply check steps
  rw [Expr.eval, no, Expr.eval]
  rfl

private theorem first (modulus : ctx.modulus = Field.modulus)
    (valid : ValidDigest res.address)
    (steps : extend ctx debitSteps (callerEnv i v res) =
      .ok (baseWith i v res (callerEnv i v res))) :
    (Expr.letE "$helper0" (.ref "accountId" : Expr (.bytes 32)) (asserts caller)).eval
      ctx (Admission.environment res.address v i) = .ok Bool.true := by
  rw [Expr.eval.eq_73, eval_bytes_ref (bs := res.address) rfl valid]
  exact check steps (caller_ok modulus valid rfl rfl)

private theorem key_ok (modulus : ctx.modulus = Field.modulus)
    (ok : Prepare.prepare ctx i v = some res) :
    keyIdentity.eval ctx (base i v res) = .ok Bool.false := by
  have g := (Prepare.prepared ok).2.2.1
  have pk := point_ref (env := base i v res) (name := "$helper19") modulus g.validKey rfl
  have id := point_ref (env := base i v res) (name := "$helper16") modulus g.validIdentity rfl
  unfold keyIdentity
  rw [eq_point pk id, beq_eq_false_iff_ne.mpr g.distinct]

private theorem post_ok (modulus : ctx.modulus = Field.modulus)
    (ok : Prepare.prepare ctx i v = some res) :
    post.eval ctx (base i v res) = .ok Bool.true := by
  obtain ⟨points, _, same⟩ := CurveWitness.validated (Prepare.prepared ok).2.2.2.validated
  have plain : ValidPoint ctx res.curve.nextPlain :=
    points ("%v214",res.curve.nextPlain) (by simp [CurveWitness.points])
  have encoded : ValidPoint ctx res.curve.nextAmount :=
    points ("%v216",res.curve.nextAmount) (by simp [CurveWitness.points])
  have a := point_ref (env := base i v res) (name := "$helper29") modulus plain rfl
  have b := point_ref (env := base i v res) (name := "$helper30") modulus encoded rfl
  unfold post
  rw [eq_point a b, same, beq_self_eq_true]

private theorem satisfied (modulus : ctx.modulus = Field.modulus)
    (ok : Prepare.prepare ctx i v = some res)
    (steps : extend ctx debitSteps (Admission.environment res.address v i) = .ok (base i v res))
    (extra : extend ctx debitSteps (callerEnv i v res) = .ok (baseWith i v res (callerEnv i v res)))
    (old : decrypt.eval ctx (base i v res) = .ok res.curve.oldPlain)
    (amount : encode.eval ctx (base i v res) = .ok res.curve.oldAmount) :
    runConstraints ctx (Admission.environment res.address v i) burnEntry.circuit.constraints =
      .ok () := by
  obtain ⟨id, _, guard, curve⟩ := Prepare.prepared ok
  have h1 := first modulus id.validAddress extra
  have h2 := check_not steps (key_ok modulus ok)
  have h3 := check_not steps (mask_ok modulus rfl guard.nonzero)
  have h4 := check (x := .eq decrypt encode) steps (by
    rw [eq_point old amount, (CurveWitness.validated curve.validated).2.1, beq_self_eq_true])
  have h5 := check steps (post_ok modulus ok)
  rw [shape]
  simp only [runConstraints, h1, h2, h3, h4, h5]

private theorem combine (tail : EvalEnv)
    (prefixOk : extend ctx (debitSteps.take 15) tail = .ok (ForwardPrefix.baseWith i v res tail))
    (suffixOk : extend ctx (debitSteps.drop 15) (ForwardPrefix.baseWith i v res tail) =
      .ok (baseWith i v res tail)) :
    extend ctx debitSteps tail = .ok (baseWith i v res tail) := by
  rw [← List.take_append_drop 15 debitSteps, extend_append, prefixOk]
  exact suffixOk

private theorem entering (modulus : ctx.modulus = Field.modulus)
    (ok : Prepare.prepare ctx i v = some res) :
    decrypt.eval ctx (base i v res) = .ok res.curve.oldPlain ∧
    encode.eval ctx (base i v res) = .ok res.curve.oldAmount := by
  have curve := (Prepare.prepared ok).2.2.2
  have calls := CurveWitness.calls curve.computed
  have valid := (CurveWitness.validated curve.validated).1
  constructor
  · exact ForwardSuffix.decrypt (env := base i v res) modulus "$helper20" "$helper21"
      (firstInput v) (secondInput v) (maskScalar res.hashes.secret) rfl rfl rfl
      calls.oldShared calls.oldInverse calls.oldPlain
      (valid ("%v0",firstInput v) (by simp [CurveWitness.points]))
      (valid ("%v3",secondInput v) (by simp [CurveWitness.points]))
      (valid ("%v228",res.curve.oldShared) (by simp [CurveWitness.points]))
      (valid ("%v229",res.curve.oldInverse) (by simp [CurveWitness.points]))
      (valid ("%v230",res.curve.oldPlain) (by simp [CurveWitness.points]))
  · exact ForwardSuffix.encode (env := base i v res) modulus "$helper15" i.balance.val
      i.balance.isLt rfl calls.oldAmount
      (valid ("%v232",res.curve.oldAmount) (by simp [CurveWitness.points]))

/-- The caller check extends its own copy of the argument environment with
the account identifier. The four remaining checks use the ordinary copy. -/
theorem of_suffix (modulus : ctx.modulus = Field.modulus)
    (ok : Prepare.prepare ctx i v = some res)
    (suffix : ∀ tail : EvalEnv, extend ctx (debitSteps.drop 15)
      (ForwardPrefix.baseWith i v res tail) = .ok (baseWith i v res tail)) :
    extend ctx debitSteps (Admission.environment res.address v i) = .ok (base i v res) ∧
    runConstraints ctx (Admission.environment res.address v i) burnEntry.circuit.constraints =
      .ok () := by
  have ordinary := combine (i := i) (v := v) (res := res) (Admission.environment res.address v i)
    (ForwardPrefix.run modulus ok) (suffix _)
  have augmented := combine (i := i) (v := v) (res := res) (callerEnv i v res)
    (ForwardPrefix.augmented modulus ok) (suffix _)
  obtain ⟨old, amount⟩ := entering modulus ok
  exact ⟨ordinary, satisfied modulus ok ordinary augmented old amount⟩

end OpenZeppelinPort.ConfidentialTokenBurn.ForwardChecks
