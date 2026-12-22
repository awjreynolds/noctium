import proofs.ConfidentialTokenBurnFromTotalInputs
import proofs.ConfidentialTokenBurnFromSourcePrepare
import proofs.ConfidentialTokenBurnForwardPrefix

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.TotalSteps

open Noctium Verification NativeRelation
open ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenMintBalanceConstruction
open ConfidentialTokenMintNativeMeaning (ValidPoint ValidDigest littleEndian)
open ConfidentialTokenMintCreditCompleteness (maskScalar low)
open CompleteWitness (prepare Result)
open CurveWitness (exponent remaining)
open Randomizers (Params Hashes)
open RecordInputs (point)
open SourcePrepare (startSteps finish)
open TotalInputs (digest)
open ConfidentialTokenBurn.ForwardPrefix (number)

abbrev pointAt (p : Nat × Nat) : Value := .jubjubPoint p.1 p.2

def bytesOf (x : PrivateInputs.Octets) : List Nat := x.toList.map UInt8.toNat

/-- Values assigned by the first 21 steps, newest first. -/
def start (a : Params) (cost : Nat × Nat) (tail : EvalEnv) : EvalEnv :=
  [("$helper26", .bytes 32 (littleEndian a.req.val 32)),
   ("$helper25", pointAt cost),
   ("$helper24", .native a.input.amount.val),
   ("$helper23", .uint uint128Max (remaining a)),
   ("$helper22", .bytes 32 (bytesOf a.input.randomness)),
   ("$helper20", .uint uint128Max a.input.balance.val),
   ("$helper19", .uint (2 ^ 248 - 1) a.input.balance.val),
   ("$helper15", pointAt (point a.record.spenderKey)),
   ("$helper14", .jubjubScalar (maskScalar a.digests.opening).val),
   ("$helper13", .bytes 32 a.digests.caller),
   ("$helper12", .bytes 32 (bytesOf a.input.opening)),
   ("$helper10", .bytes 32 (bytesOf a.input.identity)),
   ("$helper8", .uint (2 ^ 64 - 1) a.req.val),
   ("$helper7", pointAt (point a.record.o2)),
   ("$helper6", pointAt (point a.record.o1)),
   ("$helper5", pointAt (point a.record.s2)),
   ("$helper4", pointAt (point a.record.s1)),
   ("$helper3", pointAt (point a.record.ownerKey)),
   ("$helper2", .uint uint128Max a.input.amount.val),
   ("$helper1", .bytes 32 a.digests.caller),
   ("$helper0", .bytes 32 a.owner)] ++ tail

def common (a : Params) (out : Result) (tail : EvalEnv) : EvalEnv :=
  [("$helper37", .native (low out.memo.mask)),
   ("$helper36", .bytes 32 out.memo.first),
   ("$helper35", pointAt out.curve.shared),
   ("$helper34", pointAt out.curve.ephemeral),
   ("$helper33", pointAt out.curve.ownerSecond),
   ("$helper32", pointAt out.curve.ownerFirst),
   ("$helper31", pointAt out.curve.spenderSecond),
   ("$helper30", pointAt out.curve.spenderFirst),
   ("$helper29", .jubjubScalar (maskScalar out.hashes.memo).val),
   ("$helper28", .jubjubScalar (maskScalar out.hashes.owner).val),
   ("$helper27", .jubjubScalar (maskScalar out.hashes.spender).val)] ++
  start a out.curve.amount tail

def full (a : Params) (out : Result) (tail : EvalEnv) : EvalEnv :=
  [("$helper40", pointAt out.curve.nextAmount), ("$helper39", pointAt out.curve.nextPlain)] ++
  common a out tail

variable {ctx : EvalContext} {env : EvalEnv} {a : Params} {out : Result}

theorem cast_field {name : String} {n maximum : Nat}
    (modulus : ctx.modulus = Field.modulus) (supported : maximum ≤ ScalarPolicy.maxUint)
    (bound : n ≤ maximum) (small : n < Field.modulus)
    (found : env.lookup name = some (.uint maximum n)) :
    (Expr.cast .native (.ref name : Expr (.uint maximum))).eval ctx env = .ok n := by
  rw [Expr.eval.eq_72]
  simp only [Ty.isBytes, Ty.isJubjub, Ty.isForeign, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, number modulus supported bound small found]
  change (if n < ctx.modulus then Except.ok n else .error "noncanonical scalar conversion") = _
  rw [modulus, ite_eq_left small]

private theorem fits128 (modulus : ctx.modulus = Field.modulus) (n : Fin (2 ^ 128)) :
    (if (uint128Max ≤ ScalarPolicy.maxUint && n.val ≤ uint128Max && n.val < ctx.modulus)
       then Except.ok n.val else Except.error "scalar conversion exceeds unsigned bound") =
      (.ok n.val : Except String Nat) := by
  rw [ite_eq_left]
  simp only [Bool.and_eq_true, decide_eq_true_eq, modulus]
  exact ⟨⟨by decide, Nat.le_sub_one_of_lt n.isLt⟩, Nat.lt_trans n.isLt (by decide)⟩

private theorem small (n : Fin (2 ^ 128)) : n.val < Field.modulus :=
  Nat.lt_trans n.isLt (by decide)

theorem amount128 {name : String} (modulus : ctx.modulus = Field.modulus)
    (n : Fin (2 ^ 128)) (found : env.lookup name = some (.uint uint128Max n.val)) :
    (Expr.ref name : Expr (.uint uint128Max)).eval ctx env = .ok n.val :=
  number modulus (by decide) (Nat.le_sub_one_of_lt n.isLt) (small n) found

theorem balance248 {name : String} (modulus : ctx.modulus = Field.modulus)
    (n : Fin (2 ^ 128)) (found : env.lookup name = some (.uint (2 ^ 248 - 1) n.val)) :
    (Expr.ref name : Expr (.uint (2 ^ 248 - 1))).eval ctx env = .ok n.val :=
  number modulus (by decide) (Nat.le_sub_one_of_lt (Nat.lt_trans n.isLt (by decide)))
    (small n) found

theorem narrowed (modulus : ctx.modulus = Field.modulus) (n : Fin (2 ^ 128))
    (found : env.lookup "$helper19" = some (.uint (2 ^ 248 - 1) n.val)) :
    (Expr.cast (.uint uint128Max) (.ref "$helper19" : Expr (.uint (2 ^ 248 - 1)))).eval
      ctx env = .ok n.val := by
  rw [Expr.eval.eq_72]
  simp only [Ty.isBytes, Ty.isJubjub, Ty.isForeign, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  rw [balance248 modulus n found]
  exact fits128 modulus n

private theorem subtract (modulus : ctx.modulus = Field.modulus)
    (enough : a.input.amount.val ≤ a.input.balance.val)
    (funds : env.lookup "$helper20" = some (.uint uint128Max a.input.balance.val))
    (amount : env.lookup "$helper2" = some (.uint uint128Max a.input.amount.val)) :
    (Expr.usub (m := uint128Max) (n := uint128Max) (.ref "$helper20") (.ref "$helper2")).eval
      ctx env = .ok (remaining a) := by
  rw [Expr.eval.eq_71, amount128 modulus _ funds, amount128 modulus _ amount]
  simp only [Bind.bind, Except.bind, Nat.not_lt.mpr enough, ↓reduceIte]
  exact fits128 modulus ⟨_, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.input.balance.isLt⟩

theorem generator {e : Expr .jubjubScalar} {n : Nat} {p : Nat × Nat}
    (modulus : ctx.modulus = Field.modulus) (value : e.eval ctx env = .ok n)
    (gen : ctx.jubjub.mulGenerator n = .ok p) (vp : ValidPoint ctx p) :
    (Expr.jubjubMulGenerator e).eval ctx env = .ok p := by
  rw [Expr.eval.eq_26, value]
  simp only [Bind.bind, Except.bind, gen]
  exact checked_point modulus vp

private theorem multiply {l : Expr .jubjubPoint} {r : Expr .jubjubScalar}
    {x p : Nat × Nat} {n : Nat} (modulus : ctx.modulus = Field.modulus)
    (point : l.eval ctx env = .ok x) (value : r.eval ctx env = .ok n)
    (mul : ctx.jubjub.mul x n = .ok p) (vp : ValidPoint ctx p) :
    (Expr.jubjubMul l r).eval ctx env = .ok p := by
  rw [Expr.eval.eq_27, point, value]
  simp only [Bind.bind, Except.bind, mul]
  exact checked_point modulus vp

private theorem negate {e : Expr .jubjubPoint} {x p : Nat × Nat}
    (modulus : ctx.modulus = Field.modulus) (point : e.eval ctx env = .ok x)
    (neg : ctx.jubjub.neg x = .ok p) (vp : ValidPoint ctx p) :
    (Expr.jubjubNeg e).eval ctx env = .ok p := by
  rw [Expr.eval.eq_29, point]
  simp only [Bind.bind, Except.bind, neg]
  exact checked_point modulus vp

private theorem sum {l r : Expr .jubjubPoint} {x y p : Nat × Nat}
    (modulus : ctx.modulus = Field.modulus) (left : l.eval ctx env = .ok x)
    (right : r.eval ctx env = .ok y) (add : ctx.jubjub.add x y = .ok p)
    (vp : ValidPoint ctx p) : (Expr.jubjubAdd l r).eval ctx env = .ok p := by
  rw [Expr.eval.eq_28, left, right]
  simp only [Bind.bind, Except.bind, add]
  exact checked_point modulus vp

/-- Both decryptions in the circuit use the stored opening scalar. -/
theorem decrypt (modulus : ctx.modulus = Field.modulus) {l r : String}
    {one two shared inverse p : Nat × Nat} {secret : Fin Jubjub.scalarOrder}
    (oneAt : env.lookup l = some (pointAt one)) (twoAt : env.lookup r = some (pointAt two))
    (secretAt : env.lookup "$helper14" = some (.jubjubScalar secret.val))
    (mul : ctx.jubjub.mul one secret.val = .ok shared)
    (neg : ctx.jubjub.neg shared = .ok inverse) (add : ctx.jubjub.add two inverse = .ok p)
    (v1 : ValidPoint ctx one) (v2 : ValidPoint ctx two) (vs : ValidPoint ctx shared)
    (vi : ValidPoint ctx inverse) (vp : ValidPoint ctx p) :
    (decryptExpr l r).eval ctx env = .ok p :=
  sum modulus (point_ref modulus v2 twoAt)
    (negate modulus (multiply modulus (point_ref modulus v1 oneAt) (scalar_ref secretAt)
      mul vs) neg vi) add vp

theorem encode (modulus : ctx.modulus = Field.modulus) {name : String} (n : Fin (2 ^ 128))
    {p : Nat × Nat} (found : env.lookup name = some (.uint uint128Max n.val))
    (gen : ctx.jubjub.mulGenerator (exponent n.val).val = .ok p) (vp : ValidPoint ctx p) :
    (encodingExpr name).eval ctx env = .ok p := by
  refine generator modulus ?_ gen vp
  rw [Expr.eval.eq_24, cast_field (maximum := uint128Max) modulus (by decide)
    (Nat.le_sub_one_of_lt n.isLt) (small n) found]
  rfl

theorem caller (ready : CallerWitness.Ready ctx a.input a.digests)
    (found : env.lookup "$helper10" = some (.bytes 32 (bytesOf a.input.identity))) :
    (Expr.persistentHash32 (.ref "$helper10")).eval ctx env = .ok a.digests.caller := by
  rw [Expr.eval.eq_43, eval_bytes_ref found (digest _)]
  exact hash_ok ready.identityHash ready.validCaller

private def tag : List Nat :=
  [69,108,71,97,109,97,108,58,115,101,99,114,101,116,84,111,83,99,97,108,97,114] ++
    List.replicate 10 0

theorem secret (modulus : ctx.modulus = Field.modulus)
    (ready : CallerWitness.Ready ctx a.input a.digests)
    (found : env.lookup "$helper12" = some (.bytes 32 (bytesOf a.input.opening))) :
    (encryptionScalarExpr "$helper12").eval ctx env =
      .ok (maskScalar a.digests.opening).val := by
  have hashed : (Expr.persistentHashVector32 [.bytes32Literal tag, .ref "$helper12"]).eval
      ctx env = .ok a.digests.opening := by
    have literal : (Expr.bytes32Literal tag).eval ctx env = .ok tag := by
      rw [Expr.eval.eq_12]; rfl
    simp only [Expr.eval.eq_44, List.length_cons, List.length_nil, show
      (decide (2 < 1) || decide (2 > 32)) = Bool.false by decide,
      Bool.false_eq_true, ite_false, List.forIn_cons, List.forIn_nil, literal,
      eval_bytes_ref found (digest _), Bind.bind, Except.bind, Pure.pure, Except.pure,
      List.nil_append]
    exact hash_ok ready.openingHash ready.validOpening
  change (Expr.jubjubScalarFromNative (.bytesField
    (.persistentHashVector32 [.bytes32Literal tag, .ref "$helper12"]) 1)).eval ctx env = _
  rw [Expr.eval.eq_24, Expr.eval.eq_7, hashed]
  have fits := (ConfidentialTokenMintInputCompleteness.packed ready.validOpening).1
  simp only [Bind.bind, Except.bind,
    (ConfidentialTokenMintInputCompleteness.chunks ready.validOpening).2,
    modulus, ite_eq_left (Nat.lt_trans fits (by decide : 2 ^ 248 < Field.modulus))]
  rfl

private theorem epoch_bytes (modulus : ctx.modulus = Field.modulus)
    (n : EpochWitness.Epoch) (found : env.lookup "$helper8" = some (.uint (2 ^ 64 - 1) n.val)) :
    SourceSeed.epochExpr.eval ctx env = .ok (littleEndian n.val 32) := by
  unfold SourceSeed.epochExpr
  rw [Expr.eval, cast_field modulus (by decide) (Nat.le_sub_one_of_lt n.isLt)
    (Nat.lt_trans n.isLt (by decide)) found]
  rfl

theorem key (modulus : ctx.modulus = Field.modulus) (ready : Randomizers.Ready ctx a)
    (found : env.lookup "$helper14" =
      some (.jubjubScalar (maskScalar a.digests.opening).val)) :
    (Expr.jubjubMulGenerator (.ref "$helper14")).eval ctx env =
      .ok (point a.record.spenderKey) :=
  generator modulus (scalar_ref found) ready.record.key ready.record.valid

/-- The circuit inputs, read back from any environment that contains them. -/
structure Given (env : EvalEnv) (a : Params) : Prop where
  owner : env.lookup "fromAddress" = some (.bytes 32 a.owner)
  caller : env.lookup "spenderId" = some (.bytes 32 a.digests.caller)
  pk : env.lookup "ownerPk" = some (pointAt (point a.record.ownerKey))
  s1 : env.lookup "spenderC1" = some (pointAt (point a.record.s1))
  s2 : env.lookup "spenderC2" = some (pointAt (point a.record.s2))
  o1 : env.lookup "ownerC1" = some (pointAt (point a.record.o1))
  o2 : env.lookup "ownerC2" = some (pointAt (point a.record.o2))
  epoch : env.lookup "spendEpoch" = some (.uint (2 ^ 64 - 1) a.req.val)
  value : env.lookup "value" = some (.uint uint128Max a.input.amount.val)
  identity : env.lookup "$helper9" = some (.bytes 32 (bytesOf a.input.identity))
  opening : env.lookup "$helper11" = some (.bytes 32 (bytesOf a.input.opening))
  balance : env.lookup "$helper18" = some (.uint (2 ^ 248 - 1) a.input.balance.val)
  seed : env.lookup "$helper21" = some (.bytes 32 (bytesOf a.input.randomness))

theorem given (a : Params) : Given (SourceArguments.bindings a) a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem start_run (modulus : ctx.modulus = Field.modulus)
    (ready : Randomizers.Ready ctx a) (curve : CurveWitness.Calls ctx a out.hashes out.curve)
    (cost : ValidPoint ctx out.curve.amount)
    (enough : a.input.amount.val ≤ a.input.balance.val) (g : Given env a) :
    extend ctx startSteps env = .ok (start a out.curve.amount env) := by
  unfold startSteps
  refine extend_step (eval_bytes_ref g.owner ready.valid) ?_
  refine extend_step (eval_bytes_ref (bs := a.digests.caller) g.caller
    ready.digests.validCaller) ?_
  refine extend_step (amount128 modulus a.input.amount g.value) ?_
  refine extend_step (point_ref (q := point a.record.ownerKey) modulus
    ready.record.ownerKey.2 g.pk) ?_
  refine extend_step (point_ref (q := point a.record.s1) modulus ready.record.s1.2 g.s1) ?_
  refine extend_step (point_ref (q := point a.record.s2) modulus ready.record.s2.2 g.s2) ?_
  refine extend_step (point_ref (q := point a.record.o1) modulus ready.record.o1.2 g.o1) ?_
  refine extend_step (point_ref (q := point a.record.o2) modulus ready.record.o2.2 g.o2) ?_
  refine extend_step (number (n := a.req.val) modulus (by decide)
    (Nat.le_sub_one_of_lt a.req.isLt) (Nat.lt_trans a.req.isLt (by decide)) g.epoch) ?_
  refine extend_step (eval_bytes_ref (bs := bytesOf a.input.identity) g.identity (digest _)) ?_
  refine extend_step (eval_bytes_ref (bs := bytesOf a.input.opening) g.opening (digest _)) ?_
  refine extend_step (caller ready.digests rfl) ?_
  refine extend_step (secret modulus ready.digests rfl) ?_
  refine extend_step (key modulus ready rfl) ?_
  refine extend_step (balance248 modulus a.input.balance g.balance) ?_
  refine extend_step (narrowed modulus a.input.balance rfl) ?_
  refine extend_step (eval_bytes_ref (bs := bytesOf a.input.randomness) g.seed (digest _)) ?_
  refine extend_step (subtract modulus enough rfl rfl) ?_
  refine extend_step (cast_field (maximum := uint128Max) (n := a.input.amount.val) modulus
    (by decide) (Nat.le_sub_one_of_lt a.input.amount.isLt) (small _) rfl) ?_
  refine extend_step (generator modulus ?_ curve.amount cost) ?_
  · rw [Expr.eval.eq_24, native_ref (v := ⟨a.input.amount.val, small _⟩) modulus rfl]
    rfl
  refine extend_step (epoch_bytes modulus a.req rfl) ?_
  rfl

private def pads (h : Hashes) (tail : EvalEnv) : EvalEnv :=
  [("$helper29", .jubjubScalar (maskScalar h.memo).val),
   ("$helper28", .jubjubScalar (maskScalar h.owner).val),
   ("$helper27", .jubjubScalar (maskScalar h.spender).val)] ++ tail

set_option maxRecDepth 4096 in
private theorem pads_run (modulus : ctx.modulus = Field.modulus)
    (ready : Randomizers.Ready ctx a) (ok : prepare ctx a = some out)
    (inputs : SourceScalars.Inputs env a) :
    extend ctx SourceScalars.steps env = .ok (pads out.hashes env) := by
  obtain ⟨resolved, valid, _⟩ := CompleteWitness.prepared ok
  obtain ⟨sp, ow, me⟩ := Randomizers.resolved resolved
  have derive {e : EvalEnv} {label : String} {bs : List Nat}
      (i : SourceScalars.Inputs e a)
      (hash : ctx.persistentHash32 (Randomizers.message a label) = .ok bs) (v : ValidDigest bs)
      (tag : ValidDigest (NativeDerivation.domain label)) :=
    SourceScalars.evaluate_hash modulus i (digest _) ready.valid ready.digests.validCaller
      (SourceScalars.validEpoch _) tag hash v
  unfold SourceScalars.steps
  refine extend_step (derive inputs sp valid.spender
    (CompleteWitness.digest_iff.mp (by decide))) ?_
  refine extend_step (derive ⟨inputs.seed, inputs.owner, inputs.spender, inputs.epoch⟩ ow
    valid.owner (CompleteWitness.digest_iff.mp (by decide))) ?_
  refine extend_step (derive ⟨inputs.seed, inputs.owner, inputs.spender, inputs.epoch⟩ me
    valid.memo (CompleteWitness.digest_iff.mp (by decide))) ?_
  rfl

private theorem shared_hash {name : String} {p : Nat × Nat} {bs : List Nat}
    (modulus : ctx.modulus = Field.modulus) (vp : ValidPoint ctx p)
    (found : env.lookup name = some (pointAt p))
    (hashed : ctx.persistentHash32 (ConfidentialTokenMintNativeMemo.pointBytes p) = .ok bs)
    (valid : ValidDigest bs) :
    (Expr.persistentHashNativeVector [.jubjubCoordinate (.ref name) 0,
      .jubjubCoordinate (.ref name) 1]).eval ctx env = .ok bs := by
  simp [Expr.eval.eq_46, List.forIn_cons, Expr.eval.eq_30, point_ref modulus vp found,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  exact hash_ok hashed valid

private theorem pad_field {name : String} {bs ds : List Nat}
    (modulus : ctx.modulus = Field.modulus) (vb : ValidDigest bs)
    (found : env.lookup name = some (.bytes 32 bs))
    (hashed : ctx.persistentHash32 (bs ++ ConfidentialTokenEscrowMemo.domain) = .ok ds)
    (valid : ValidDigest ds) :
    (Expr.bytesField (.persistentHashVector32
      [.ref name, .bytes32Literal ConfidentialTokenEscrowMemo.domain]) 1).eval ctx env =
        .ok (low ds) := by
  have literal : (Expr.bytes32Literal ConfidentialTokenEscrowMemo.domain).eval ctx env =
      .ok ConfidentialTokenEscrowMemo.domain := by rw [Expr.eval.eq_12]; rfl
  have digested : (Expr.persistentHashVector32
      [.ref name, .bytes32Literal ConfidentialTokenEscrowMemo.domain]).eval ctx env = .ok ds := by
    simp only [Expr.eval.eq_44, List.length_cons, List.length_nil, show
      (decide (2 < 1) || decide (2 > 32)) = Bool.false by decide,
      Bool.false_eq_true, ite_false, List.forIn_cons, List.forIn_nil, literal,
      eval_bytes_ref found vb, Bind.bind, Except.bind, Pure.pure, Except.pure, List.nil_append]
    exact hash_ok hashed valid
  rw [Expr.eval.eq_7, digested]
  have fits := (ConfidentialTokenMintInputCompleteness.packed valid).1
  simp only [Bind.bind, Except.bind, (ConfidentialTokenMintInputCompleteness.chunks valid).2,
    modulus, ite_eq_left (Nat.lt_trans fits (by decide : 2 ^ 248 < Field.modulus))]
  rfl

theorem memo_hashes {c : CurveWitness.Curve} {m : CurveWitness.Memo}
    (ok : CurveWitness.memo ctx c = .ok m) :
    ctx.persistentHash32 (ConfidentialTokenMintNativeMemo.pointBytes c.shared) = .ok m.first ∧
    ctx.persistentHash32 (m.first ++ NativeMemo.domain) = .ok m.mask := by
  unfold CurveWitness.memo at ok
  obtain ⟨_, first, ok⟩ := bind_ok ok
  obtain ⟨_, mask, ok⟩ := bind_ok ok
  cases ok
  exact ⟨first, mask⟩

private abbrev commonSteps : List Step := startSteps ++
  (SourceScalars.steps ++ (SourceCurve.steps ++ SourceCurve.memo))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem common_run (modulus : ctx.modulus = Field.modulus)
    (ready : Randomizers.Ready ctx a) (ok : prepare ctx a = some out)
    (enough : a.input.amount.val ≤ a.input.balance.val) (g : Given env a) :
    extend ctx commonSteps env = .ok (common a out env) := by
  obtain ⟨_, _, curve⟩ := CompleteWitness.prepared ok
  have calls := CurveWitness.calls curve.computed
  have points := (CurveWitness.validated curve.validated).1
  simp only [CurveWitness.points, List.forall_mem_cons] at points
  obtain ⟨_, _, _, _, cost, sm, si, sf, ss, sd, sn, s2, om, oi, o1, os, od, on, o2, eph, sh, _⟩ :=
    points
  obtain ⟨hash1, hash2⟩ := memo_hashes curve.hashed
  rw [commonSteps, extend_append, start_run modulus ready calls cost enough g]
  change extend ctx _ (start a out.curve.amount env) = _
  rw [extend_append, pads_run modulus ready ok ⟨rfl, rfl, rfl, rfl⟩]
  change extend ctx _ (pads out.hashes (start a out.curve.amount env)) = _
  unfold SourceCurve.steps SourceCurve.memo ConfidentialTokenEscrowMemo.memoSteps
  simp only [List.cons_append, List.nil_append]
  refine extend_step (sum modulus (point_ref (q := point a.record.s1) modulus ready.record.s1.2 rfl)
    (negate modulus (generator modulus (scalar_ref (k := maskScalar out.hashes.spender) rfl)
      calls.spenderMask sm) calls.spenderInverse si) calls.spenderFirst sf) ?_
  refine extend_step (sum modulus (point_ref (q := point a.record.s2) modulus ready.record.s2.2 rfl)
    (negate modulus (sum modulus (point_ref (q := out.curve.amount) modulus cost rfl)
      (multiply modulus (point_ref (q := point a.record.spenderKey) modulus ready.record.valid rfl)
        (scalar_ref (k := maskScalar out.hashes.spender) rfl) calls.spenderShared ss)
      calls.spenderMasked sd) calls.spenderNegative sn) calls.spenderSecond s2) ?_
  refine extend_step (sum modulus (point_ref (q := point a.record.o1) modulus ready.record.o1.2 rfl)
    (negate modulus (generator modulus (scalar_ref (k := maskScalar out.hashes.owner) rfl)
      calls.ownerMask om) calls.ownerInverse oi) calls.ownerFirst o1) ?_
  refine extend_step (sum modulus (point_ref (q := point a.record.o2) modulus ready.record.o2.2 rfl)
    (negate modulus (sum modulus (point_ref (q := out.curve.amount) modulus cost rfl)
      (multiply modulus
        (point_ref (q := point a.record.ownerKey) modulus ready.record.ownerKey.2 rfl)
        (scalar_ref (k := maskScalar out.hashes.owner) rfl) calls.ownerShared os)
      calls.ownerMasked od) calls.ownerNegative on) calls.ownerSecond o2) ?_
  refine extend_step (generator modulus (scalar_ref (k := maskScalar out.hashes.memo) rfl)
    calls.ephemeral eph) ?_
  refine extend_step (multiply modulus
    (point_ref (q := point a.record.ownerKey) modulus ready.record.ownerKey.2 rfl)
    (scalar_ref (k := maskScalar out.hashes.memo) rfl) calls.shared sh) ?_
  refine extend_step (shared_hash modulus sh rfl hash1 curve.first) ?_
  refine extend_step (pad_field modulus curve.first rfl hash2 curve.mask) ?_
  rfl

/-- The common part of every output trace succeeds for prepared inputs. -/
theorem common_steps (modulus : ctx.modulus = Field.modulus)
    (ready : Randomizers.Ready ctx a) (ok : prepare ctx a = some out)
    (enough : a.input.amount.val ≤ a.input.balance.val) (g : Given env a) :
    extend ctx (limitSteps.take 32) env = .ok (common a out env) := by
  have shape : limitSteps.take 32 = commonSteps := by
    rw [SourceCurve.shape, SourceScalars.shape, SourcePrepare.start_shape, commonSteps,
      List.append_assoc]
  rw [shape]
  exact common_run modulus ready ok enough g

/-- The closing decryption and encoding read only four earlier values. -/
theorem finish_steps (modulus : ctx.modulus = Field.modulus) (ok : prepare ctx a = some out)
    (first : env.lookup "$helper30" = some (pointAt out.curve.spenderFirst))
    (second : env.lookup "$helper31" = some (pointAt out.curve.spenderSecond))
    (secretAt : env.lookup "$helper14" =
      some (.jubjubScalar (maskScalar a.digests.opening).val))
    (left : env.lookup "$helper23" = some (.uint uint128Max (remaining a))) :
    extend ctx finish env = .ok ([("$helper40", pointAt out.curve.nextAmount),
      ("$helper39", pointAt out.curve.nextPlain)] ++ env) := by
  obtain ⟨_, _, curve⟩ := CompleteWitness.prepared ok
  have calls := CurveWitness.calls curve.computed
  have valid := (CurveWitness.validated curve.validated).1
  have at_ (name : String) (p : Nat × Nat) (mem : (name, p) ∈ CurveWitness.points out.curve) :
      ValidPoint ctx p := valid _ mem
  unfold finish
  refine extend_step (decrypt (one := out.curve.spenderFirst) (two := out.curve.spenderSecond)
    (secret := maskScalar a.digests.opening) modulus first second secretAt
    calls.nextShared calls.nextInverse calls.nextPlain
    (at_ "%v235" _ (by simp [CurveWitness.points])) (at_ "%v239" _ (by simp [CurveWitness.points]))
    (at_ "%v257" _ (by simp [CurveWitness.points])) (at_ "%v258" _ (by simp [CurveWitness.points]))
    (at_ "%v259" _ (by simp [CurveWitness.points]))) ?_
  refine extend_step (encode modulus
    ⟨remaining a, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.input.balance.isLt⟩ left calls.nextAmount
    (at_ "%v261" _ (by simp [CurveWitness.points]))) ?_
  rfl

theorem limit_split : limitSteps = limitSteps.take 32 ++ finish := by
  conv => lhs; rw [SourcePrepare.rest_shape.1]
  rw [SourceCurve.shape, SourceScalars.shape]
  simp only [List.append_assoc]

/-- Prepared inputs with enough balance run every step of the third constraint. -/
theorem steps (modulus : ctx.modulus = Field.modulus)
    (ready : Randomizers.Ready ctx a) (ok : prepare ctx a = some out)
    (enough : a.input.amount.val ≤ a.input.balance.val) (g : Given env a) :
    extend ctx limitSteps env = .ok (full a out env) := by
  rw [limit_split, extend_append, common_steps modulus ready ok enough g]
  exact finish_steps (env := common a out env) modulus ok rfl rfl rfl rfl

end OpenZeppelinPort.ConfidentialTokenBurnFrom.TotalSteps
