import proofs.ConfidentialTokenMintSourceInputs
import proofs.ConfidentialTokenMintNativeSeed
import proofs.ConfidentialTokenMintNativeCredit
import proofs.ConfidentialTokenMintFrame

namespace OpenZeppelinPort.ConfidentialTokenMintBalanceConstruction

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintSupply ConfidentialTokenMintSupply.MintTrace
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintNativeCredit ConfidentialTokenMintNativeSeed
open ConfidentialTokenMintSourceInputs (environment Canonical)

variable {ctx : EvalContext} {hash : Hash} {p : MintProgram} {w : Witness}
    {args : List Scalar} {streams : InputStreams} {groups : List (List Scalar)}
    {bytes : ArtifactBytes.Bytes} {env : EvalEnv}

private def accumulate (bytes : List Nat) (offset acc : Nat) : Nat := Id.run do
  let mut result := acc
  for (value, index) in bytes.zipIdx offset do
    result := result + value * 256 ^ index
  return result

private theorem reassemble (n k offset acc : Nat) (bounded : n < 256 ^ k) :
    accumulate (littleEndian n k) offset acc = acc + n * 256 ^ offset := by
  induction k generalizing n offset acc with
  | zero =>
    have small : n = 0 := by simpa using bounded
    rw [small, Nat.zero_mul, Nat.add_zero]
    rfl
  | succ k ih =>
    have smaller : n / 256 < 256 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa only [Nat.pow_succ] using bounded
    unfold accumulate
    simp only [littleEndian, List.zipIdx_cons, List.forIn_cons]
    change accumulate (littleEndian (n / 256) k) (offset + 1)
      (acc + n % 256 * 256 ^ offset) = _
    rw [ih _ _ _ smaller, Nat.add_assoc, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm (n / 256),
      Nat.mul_comm (n / 256) 256, ← Nat.add_mul, Nat.mod_add_div]

/-- Source packing of chunk one recovers the low 31 bytes in the decoded
hash relation. No field reduction is needed for this chunk. -/
theorem source_low31 (bytes : List Nat) (n : Nat) (small : n < 2 ^ 248)
    (low : bytes.take 31 = littleEndian n 31) :
    (mint_semantics_helper% bytesFieldChunk) 32 1 bytes = n := by
  change accumulate (bytes.take 31) 0 0 = n
  rw [low, reassemble _ _ _ _ small, Nat.zero_add, Nat.pow_zero, Nat.mul_one]

theorem source_field_bytes (n : Nat) :
    (mint_semantics_helper% nativeFieldBytesLE) n = littleEndian n 32 := by
  rfl

theorem extend_step {name : String} {ty : Ty} {term : Expr ty} {v : ty.Denote}
    {rest : List Step} {result : EvalEnv}
    (evaluated : term.eval ctx env = .ok v)
    (continued : extend ctx rest ((name, Value.pack ty v) :: env) = .ok result) :
    extend ctx (⟨name, ty, term⟩ :: rest) env = .ok result := by
  rw [extend]
  simp only [evaluated]
  exact continued

theorem point_ref {name : String} {q : Nat × Nat} (modulus : ctx.modulus = Field.modulus)
    (valid : ValidPoint ctx q) (found : env.lookup name = some (.jubjubPoint q.1 q.2)) :
    (Expr.ref name : Expr .jubjubPoint).eval ctx env = .ok q := by
  simp [Expr.eval.eq_65, found, Value.as, canonical_eq, modulus, valid.1, valid.2.1, valid.2.2]
  rfl

theorem scalar_ref {name : String} {k : Fin Jubjub.scalarOrder}
    (found : env.lookup name = some (.jubjubScalar k.val)) :
    (Expr.ref name : Expr .jubjubScalar).eval ctx env = .ok k.val := by
  simp [Expr.eval.eq_65, found, Value.as, canonical_eq, k.isLt]
  rfl

theorem native_ref {name : String} {v : Scalar}
    (modulus : ctx.modulus = Field.modulus) (found : env.lookup name = some (.native v.val)) :
    (Expr.ref name : Expr .native).eval ctx env = .ok v.val := by
  simp [Expr.eval.eq_65, found, Value.as, canonical_eq, modulus, v.isLt]
  rfl

theorem checked_point {q : Nat × Nat} (modulus : ctx.modulus = Field.modulus)
    (valid : ValidPoint ctx q) :
    (do
      if q.1 >= ctx.modulus || q.2 >= ctx.modulus then throw "noncanonical Jubjub coordinate"
      ctx.jubjub.pointValid q
      pure q : Except String (Nat × Nat)) = .ok q := by
  simp [modulus, Nat.not_le_of_gt valid.1, Nat.not_le_of_gt valid.2.1, valid.2.2]
  rfl

theorem valid_digest {bs : List Nat} (valid : ValidDigest bs) :
    (bs.length == 32 && bs.all (· ≤ 255)) = Bool.true := by
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  exact ⟨valid.1, fun b h => decide_eq_true (Nat.le_of_lt_succ (valid.2 b h))⟩

theorem hash_ok {input outputBytes : List Nat}
    (hashed : ctx.persistentHash32 input = .ok outputBytes) (valid : ValidDigest outputBytes) :
    (do
      let result ← ctx.persistentHash32 input
      if result.length != 32 || !result.all (· ≤ 255) then
        throw "persistent-hash oracle returned a malformed Bytes32 digest"
      pure result : Except String (List Nat)) = .ok outputBytes := by
  have ⟨lengthEq, bound⟩ := Bool.and_eq_true_iff.mp (valid_digest valid)
  simp [hashed, valid.1, bound, Bind.bind, Except.bind]
  rfl

theorem eval_bytes_ref {name : String} {bs : List Nat}
    (found : env.lookup name = some (.bytes 32 bs)) (valid : ValidDigest bs) :
    (Expr.ref name : Expr (.bytes 32)).eval ctx env = .ok bs := by
  simp only [Expr.eval.eq_65, found, Value.as, beq_self_eq_true, Bool.true_and,
    canonical_eq, valid_digest valid, ↓reduceIte]
  rfl

private theorem uint_ref {name : String} {n : Scalar} {maximum : Nat}
    (modulus : ctx.modulus = Field.modulus) (supported : maximum ≤ ScalarPolicy.maxUint)
    (bound : n.val ≤ maximum) (found : env.lookup name = some (.uint maximum n.val)) :
    (Expr.ref name : Expr (.uint maximum)).eval ctx env = .ok n.val := by
  simp [Expr.eval.eq_65, found, Value.as, canonical_eq, modulus, n.isLt, supported, bound]
  rfl

private theorem cast_ref {name : String} {n : Scalar} {maximum : Nat}
    (modulus : ctx.modulus = Field.modulus) (supported : maximum ≤ ScalarPolicy.maxUint)
    (bound : n.val ≤ maximum) (found : env.lookup name = some (.uint maximum n.val)) :
    (Expr.cast .native (.ref name : Expr (.uint maximum))).eval ctx env = .ok n.val := by
  rw [Expr.eval.eq_72]
  simp only [Ty.isBytes, Ty.isJubjub, Ty.isForeign, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, uint_ref modulus supported bound found]
  change (if n.val < ctx.modulus then Except.ok n.val else .error "noncanonical scalar conversion") = _
  rw [modulus, ite_eq_left n.isLt]

private theorem from_coordinates {x y : String} {a b : Scalar} {q : Nat × Nat}
    (modulus : ctx.modulus = Field.modulus) (valid : ValidPoint ctx q)
    (computed : ctx.jubjub.fromCoordinates a.val b.val = .ok q)
    (left : env.lookup x = some (.native a.val)) (right : env.lookup y = some (.native b.val)) :
    (Expr.jubjubFromCoordinates (.ref x) (.ref y)).eval ctx env = .ok q := by
  rw [Expr.eval.eq_31]
  simp only [native_ref modulus left, native_ref modulus right, Bind.bind, Except.bind, computed]
  exact checked_point modulus valid

private theorem generator {n : Scalar} {q : Nat × Nat}
    (modulus : ctx.modulus = Field.modulus) (valid : ValidPoint ctx q)
    (computed : ctx.jubjub.mulGenerator (n.val % Jubjub.scalarOrder) = .ok q)
    (found : env.lookup "$helper13" = some (.native n.val)) :
    (Expr.jubjubMulGenerator (.jubjubScalarFromNative (.ref "$helper13"))).eval ctx env =
      .ok q := by
  rw [Expr.eval.eq_26, Expr.eval.eq_24]
  simp only [native_ref modulus found, Bind.bind, Except.bind, Pure.pure, Except.pure, computed]
  exact checked_point modulus valid

private theorem epoch_eval {n : Scalar} {digest : List Nat}
    (modulus : ctx.modulus = Field.modulus) (valid : ValidDigest digest)
    (computed : ctx.persistentHash32 (littleEndian n.val 32) = .ok digest)
    (bound : n.val ≤ 2^64-1) (found : env.lookup "$helper7" = some (.uint (2^64-1) n.val)) :
    (Expr.persistentHashNative (.cast .native (.ref "$helper7" : Expr (.uint (2^64-1))))).eval
      ctx env = .ok digest := by
  rw [Expr.eval.eq_45, cast_ref modulus (by decide) bound found]
  exact hash_ok computed valid
private theorem eval_mask {domain : List Nat} {digest exponent : String}
    (modulus : ctx.modulus = Field.modulus)
    (derived : Derived ctx w streams domain digest exponent)
    (seedValid : ValidDigest (streams.privateValues.map Fin.val))
    (recipientValid : ValidDigest (recipientBytes w))
    (epochValid : ValidDigest (w.digest "%v11"))
    (domainValid : ValidDigest domain)
    (seed : env.lookup "$helper9" = some (.bytes 32 (streams.privateValues.map Fin.val)))
    (address : env.lookup "$helper0" = some (.bytes 32 (recipientBytes w)))
    (epoch : env.lookup "$helper15" = some (.bytes 32 (w.digest "%v11"))) :
    (scalarHash domain).eval ctx env = .ok (w.exponent exponent).val := by
  obtain ⟨hashed, valid, small, low⟩ := derived
  have bytes : (Expr.persistentHashVector32 [.ref "$helper9", .bytes32Literal domain,
      .ref "$helper0", .ref "$helper15"]).eval ctx env = .ok (w.digest digest) := by
    have domainEval : (Expr.bytes32Literal domain).eval ctx env = .ok domain := by
      rw [Expr.eval.eq_12, valid_digest domainValid, ite_eq_left rfl]
      rfl
    simp only [Expr.eval.eq_44, List.length_cons, List.length_nil, show
      (decide (4 < 1) || decide (4 > 32)) = Bool.false by decide,
      Bool.false_eq_true, ite_false, List.forIn_cons, List.forIn_nil,
      eval_bytes_ref seed seedValid, eval_bytes_ref address recipientValid, domainEval,
      eval_bytes_ref epoch epochValid, Bind.bind, Except.bind, Pure.pure, Except.pure]
    exact hash_ok hashed valid
  have fits : (w.exponent exponent).val < ctx.modulus := by
    rw [modulus]
    exact Nat.lt_trans small (by decide)
  rw [scalarHash, Expr.eval.eq_24, Expr.eval.eq_7, bytes]
  simp only [Bind.bind, Except.bind, source_low31 _ _ small low, ite_eq_left fits,
    Pure.pure, Except.pure, Nat.mod_eq_of_lt (w.exponent exponent).isLt]

theorem at_row {offset count : Nat} {rows : List Row}
    (slice : (p.rows.drop offset).take count = rows)
    (sat : Satisfies ctx hash p w args streams groups)
    (i : Nat) (h : i < rows.length) : Holds ctx hash w rows[i] := by
  have mem : rows[i] ∈ (p.rows.drop offset).take count := by
    rw [slice]
    exact List.getElem_mem h
  exact sat.constraints _ (List.mem_of_mem_drop (List.mem_of_mem_take mem))

/-- Native row facts needed to evaluate the source lets, including the
point validity checks performed after each call to the curve oracle. -/
private structure Facts (ctx : EvalContext) (w : Witness) (streams : InputStreams) : Prop where
  modulus : ctx.modulus = Field.modulus
  recipient : ValidDigest (recipientBytes w)
  seed : ValidDigest (streams.privateValues.map Fin.val)
  epochBound : (w.native "%input_epoch").val ≤ 2^64-1
  amountBound : (w.native "%input_value").val ≤ uint128Max
  epoch : ctx.persistentHash32 (littleEndian (w.native "%input_epoch").val 32) = .ok (w.digest "%v11")
  epochDigest : ValidDigest (w.digest "%v11")
  balance : Derived ctx w streams balanceDomain "%v74" "%v77"
  memo : Derived ctx w streams memoDomain "%v78" "%v81"
  key : ValidPoint ctx (publicKey w)
  base1 : ctx.jubjub.fromCoordinates (w.native "%input_previousC1X").val
    (w.native "%input_previousC1Y").val = .ok (w.point "%v3")
  base1Valid : ValidPoint ctx (w.point "%v3")
  base2 : ctx.jubjub.fromCoordinates (w.native "%input_previousC2X").val
    (w.native "%input_previousC2Y").val = .ok (w.point "%v6")
  base2Valid : ValidPoint ctx (w.point "%v6")
  amount : ctx.jubjub.mulGenerator ((w.native "%input_value").val % Jubjub.scalarOrder)
    = .ok (w.point "%v10")
  amountValid : ValidPoint ctx (w.point "%v10")
  mask : ctx.jubjub.mulGenerator (w.exponent "%v77").val = .ok (w.point "%v95")
  maskValid : ValidPoint ctx (w.point "%v95")
  left : ctx.jubjub.add (w.point "%v3") (w.point "%v95") = .ok (next1 w)
  leftValid : ValidPoint ctx (next1 w)
  credited : ctx.jubjub.add (w.point "%v6") (w.point "%v10") = .ok (w.point "%v97")
  creditedValid : ValidPoint ctx (w.point "%v97")
  shared : ctx.jubjub.mul (publicKey w) (w.exponent "%v77").val = .ok (w.point "%v98")
  sharedValid : ValidPoint ctx (w.point "%v98")
  right : ctx.jubjub.add (w.point "%v97") (w.point "%v98") = .ok (next2 w)
  rightValid : ValidPoint ctx (next2 w)

private theorem facts
    (seedOk : ConfidentialTokenMintNativeSeed.check bytes = Bool.true)
    (creditOk : ConfidentialTokenMintNativeCredit.check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) : Facts ctx w streams := by
  obtain ⟨_, program, hp, inputs, prior, rows⟩ := ConfidentialTokenMintNativeCredit.check_sound creditOk
  rw [decoded] at hp
  cases Except.ok.inj hp
  obtain ⟨_, layout, seed⟩ := ConfidentialTokenMintNativeSeed.check_sound seedOk decoded
  obtain ⟨_, _, tape, width, _⟩ := typed_inputs layout sat
  have seedValid : ValidDigest (streams.privateValues.map Fin.val) := by
    refine ⟨by rw [List.length_map, tape, List.length_map]; rfl, ?_⟩
    intro b mem
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem
    exact width v hv
  have epochBound : (w.native "%input_epoch").val < 2^64 := at_row inputs sat 11 (by decide)
  have pk : w.point "%v0" = publicKey w := (at_row inputs sat 2 (by decide)).1
  have k : (w.exponent "%v9").val = (w.native "%input_value").val % Jubjub.scalarOrder :=
    at_row prior sat 8 (by decide)
  have n1 : next1 w = w.point "%v96" := (at_row rows sat 34 (by decide)).2
  have n2 : next2 w = w.point "%v99" := (at_row rows sat 35 (by decide)).2
  have hashed := epoch_hash seed sat
  have derived := checked_derivations seedOk decoded sat
  refine ⟨sat.modulus, ConfidentialTokenMintNativeReads.recipient_valid layout sat, seedValid,
    Nat.le_sub_one_of_lt epochBound, (checked_mint_credit creditOk decoded sat).1, hashed.1,
    hashed.2.1, derived.1, derived.2, ?_, (at_row prior sat 0 (by decide)).2.1,
    (at_row prior sat 0 (by decide)).2.2, (at_row prior sat 4 (by decide)).2.1,
    (at_row prior sat 4 (by decide)).2.2, ?_, (at_row prior sat 9 (by decide)).2,
    (at_row rows sat 22 (by decide)).1, (at_row rows sat 22 (by decide)).2, ?_, ?_,
    (at_row rows sat 24 (by decide)).2.2.1, (at_row rows sat 24 (by decide)).2.2.2,
    ?_, (at_row rows sat 25 (by decide)).2.2, ?_, ?_⟩
  · rw [← pk]
    exact (at_row inputs sat 2 (by decide)).2.2
  · rw [← k]
    exact (at_row prior sat 9 (by decide)).1
  · rw [n1]
    exact (at_row rows sat 23 (by decide)).2.2.1
  · rw [n1]
    exact (at_row rows sat 23 (by decide)).2.2.2
  · rw [← pk]
    exact (at_row rows sat 25 (by decide)).2.1
  · rw [n2]
    exact (at_row rows sat 26 (by decide)).2.2.1
  · rw [n2]
    exact (at_row rows sat 26 (by decide)).2.2.2

private theorem advance {name : String} {ty : Ty} {term : Expr ty} {v : ty.Denote}
    {rest : List Step} {post : EvalEnv → Prop}
    (evaluated : term.eval ctx env = .ok v)
    (continued : ∃ result,
      extend ctx rest ((name, Value.pack ty v) :: env) = .ok result ∧ post result) :
    ∃ result, extend ctx (⟨name, ty, term⟩ :: rest) env = .ok result ∧ post result := by
  obtain ⟨result, tail, holds⟩ := continued
  exact ⟨result, extend_step evaluated tail, holds⟩

private def maskSteps (useKey : _root_.Bool) :=
  if useKey then creditSteps.take 17 else
    (creditSteps.take 17).filter (fun step => step.name != "$helper2" && step.name != "$helper10")

private structure Ready (useKey : _root_.Bool) (w : Witness) (base : EvalEnv) : Prop where
  address : base.lookup "$helper0" = some (.bytes 32 (recipientBytes w))
  key : useKey = Bool.true →
    base.lookup "$helper10" = some (.jubjubPoint (publicKey w).1 (publicKey w).2)
  first : base.lookup "$helper11" = some (.jubjubPoint (w.point "%v3").1 (w.point "%v3").2)
  second : base.lookup "$helper12" = some (.jubjubPoint (w.point "%v6").1 (w.point "%v6").2)
  amount : base.lookup "$helper13" = some (.native (w.native "%input_value").val)
  credit : base.lookup "$helper14" = some (.jubjubPoint (w.point "%v10").1 (w.point "%v10").2)
  mask : base.lookup "$helper16" = some (.jubjubScalar (w.exponent "%v77").val)
  memo : base.lookup "$helper17" = some (.jubjubScalar (w.exponent "%v81").val)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem build_masks (f : Facts ctx w streams) (useKey : _root_.Bool) :
    ∃ base, extend ctx (maskSteps useKey) (environment w streams) = .ok base ∧
      Ready useKey w base := by
  have amount := f.amountBound
  have epoch := f.epochBound
  have bit64 : 2^64-1 ≤ ScalarPolicy.maxUint := by decide
  have bit128 := uint128_model_bounds.1
  have balValid : ValidDigest balanceDomain := by unfold ValidDigest; decide
  have memoValid : ValidDigest memoDomain := by unfold ValidDigest; decide
  cases useKey
  all_goals
    refine advance (eval_bytes_ref rfl f.recipient) ?_
    refine advance (uint_ref f.modulus bit128 amount rfl) ?_
    try refine advance (point_ref f.modulus f.key rfl) ?_
    refine advance (native_ref (v := w.native "%input_previousC1X") f.modulus rfl) ?_
    refine advance (native_ref (v := w.native "%input_previousC1Y") f.modulus rfl) ?_
    refine advance (native_ref (v := w.native "%input_previousC2X") f.modulus rfl) ?_
    refine advance (native_ref (v := w.native "%input_previousC2Y") f.modulus rfl) ?_
    refine advance (uint_ref f.modulus bit64 epoch rfl) ?_
    refine advance (eval_bytes_ref rfl f.seed) ?_
    try refine advance (point_ref f.modulus f.key rfl) ?_
    refine advance (from_coordinates f.modulus f.base1Valid f.base1 rfl rfl) ?_
    refine advance (from_coordinates f.modulus f.base2Valid f.base2 rfl rfl) ?_
    refine advance (cast_ref f.modulus bit128 amount rfl) ?_
    refine advance (generator f.modulus f.amountValid f.amount rfl) ?_
    refine advance (epoch_eval f.modulus f.epochDigest f.epoch epoch rfl) ?_
    refine advance (eval_mask f.modulus f.balance f.seed f.recipient f.epochDigest balValid
      rfl rfl rfl) ?_
    refine advance (eval_mask f.modulus f.memo f.seed f.recipient f.epochDigest memoValid
      rfl rfl rfl) ?_
    exact ⟨_, rfl, rfl, by intro h; cases h <;> rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The constraint expression omits the two key aliases that occur in the
output expression. Both paths construct the same two masking scalars. -/
theorem checked_constraint_steps
    (seedOk : ConfidentialTokenMintNativeSeed.check bytes = Bool.true)
    (creditOk : ConfidentialTokenMintNativeCredit.check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    ∃ base, extend ctx ((creditSteps.take 17).filter fun step =>
      step.name != "$helper2" && step.name != "$helper10") (environment w streams) = .ok base ∧
      base.lookup "$helper0" = some (.bytes 32 (recipientBytes w)) ∧
      base.lookup "$helper16" = some (.jubjubScalar (w.exponent "%v77").val) ∧
      base.lookup "$helper17" = some (.jubjubScalar (w.exponent "%v81").val) := by
  obtain ⟨base, evaluated, ready⟩ :=
    build_masks (facts seedOk creditOk decoded sat) Bool.false
  exact ⟨base, evaluated, ready.address, ready.mask, ready.memo⟩

theorem extend_append (ctx : EvalContext) (xs ys : List Step) (env : EvalEnv) :
    extend ctx (xs ++ ys) env = (extend ctx xs env >>= extend ctx ys) := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, extend, bind_assoc, ih]

private theorem first_eval (f : Facts ctx w streams) (ready : Ready Bool.true w env) :
    (Expr.jubjubAdd (.ref "$helper11") (.jubjubMulGenerator (.ref "$helper16"))).eval ctx env =
      .ok (next1 w) := by
  have mask : (Expr.jubjubMulGenerator (.ref "$helper16")).eval ctx env = .ok (w.point "%v95") := by
    rw [Expr.eval.eq_26, scalar_ref ready.mask]
    simp only [Bind.bind, Except.bind, f.mask]
    exact checked_point f.modulus f.maskValid
  rw [Expr.eval.eq_28, point_ref f.modulus f.base1Valid ready.first]
  simp only [Bind.bind, Except.bind, mask, f.left]
  exact checked_point f.modulus f.leftValid

private theorem second_eval (f : Facts ctx w streams) (ready : Ready Bool.true w env) :
    let after := ("$helper18", Value.jubjubPoint (next1 w).1 (next1 w).2) :: env
    (Expr.jubjubAdd (.jubjubAdd (.ref "$helper12") (.ref "$helper14"))
      (.jubjubMul (.ref "$helper10") (.ref "$helper16"))).eval ctx after = .ok (next2 w) := by
  let after := ("$helper18", Value.jubjubPoint (next1 w).1 (next1 w).2) :: env
  have credited : (Expr.jubjubAdd (.ref "$helper12") (.ref "$helper14")).eval ctx after =
      .ok (w.point "%v97") := by
    rw [Expr.eval.eq_28, point_ref (name := "$helper12") f.modulus f.base2Valid
      (env := after) ready.second]
    simp only [Bind.bind, Except.bind, point_ref (env := after) (name := "$helper14")
      f.modulus f.amountValid ready.credit, f.credited]
    exact checked_point f.modulus f.creditedValid
  have shared : (Expr.jubjubMul (.ref "$helper10") (.ref "$helper16")).eval ctx after =
      .ok (w.point "%v98") := by
    rw [Expr.eval.eq_27, point_ref (env := after) (name := "$helper10") f.modulus f.key
      (ready.key rfl)]
    simp only [Bind.bind, Except.bind, scalar_ref (env := after) (name := "$helper16")
      (k := w.exponent "%v77") ready.mask, f.shared]
    exact checked_point f.modulus f.sharedValid
  dsimp only [after] at shared
  dsimp only
  rw [Expr.eval.eq_28, credited]
  simp only [Bind.bind, Except.bind, shared, f.right]
  exact checked_point f.modulus f.rightValid

/-- Starting only from the decoded satisfying assignment, evaluate the
production lets through both ciphertext components. The retained key,
amount and memo scalar are the inputs of the remaining memo expressions. -/
theorem checked_balance_steps
    (seedOk : ConfidentialTokenMintNativeSeed.check bytes = Bool.true)
    (creditOk : ConfidentialTokenMintNativeCredit.check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    ∃ base, extend ctx (creditSteps.take 19) (environment w streams) = .ok base ∧
      base.lookup "$helper10" = some (.jubjubPoint (publicKey w).1 (publicKey w).2) ∧
      base.lookup "$helper13" = some (.native (w.native "%input_value").val) ∧
      base.lookup "$helper17" = some (.jubjubScalar (w.exponent "%v81").val) ∧
      base.lookup "$helper18" = some (.jubjubPoint (next1 w).1 (next1 w).2) ∧
      base.lookup "$helper19" = some (.jubjubPoint (next2 w).1 (next2 w).2) := by
  have f := facts seedOk creditOk decoded sat
  obtain ⟨base, evaluated, ready⟩ := build_masks f Bool.true
  change extend ctx (creditSteps.take 17) (environment w streams) = .ok base at evaluated
  refine ⟨("$helper19", .jubjubPoint (next2 w).1 (next2 w).2) ::
      ("$helper18", .jubjubPoint (next1 w).1 (next1 w).2) :: base,
    ?_, ready.key rfl, ready.amount, ready.memo, rfl, rfl⟩
  rw [show creditSteps.take 19 = creditSteps.take 17 ++ (creditSteps.drop 17).take 2 by rfl,
    extend_append, evaluated]
  simp only [Bind.bind, Except.bind]
  exact extend_step (first_eval f ready) (extend_step (second_eval f ready) rfl)

end OpenZeppelinPort.ConfidentialTokenMintBalanceConstruction
