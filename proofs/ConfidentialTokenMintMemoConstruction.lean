import proofs.ConfidentialTokenMintNativeMemo
import proofs.ConfidentialTokenMintBalanceConstruction

namespace OpenZeppelinPort.ConfidentialTokenMintMemoConstruction

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintSupply ConfidentialTokenMintSupply.MintTrace
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintNativeCredit ConfidentialTokenMintNativeMemo
open ConfidentialTokenMintBalanceConstruction
open ConfidentialTokenMintSourceInputs (environment)

variable {ctx : EvalContext} {hash : Hash} {p : MintProgram} {w : Witness}
    {args : List Scalar} {streams : InputStreams} {groups : List (List Scalar)}
    {bytes : ArtifactBytes.Bytes} {env base : EvalEnv}

private def sharedHash : Expr (.bytes 32) :=
  .persistentHashNativeVector [
    .jubjubCoordinate (.ref "$helper21") 0, .jubjubCoordinate (.ref "$helper21") 1]

private def maskHash : Expr (.bytes 32) :=
  .persistentHashVector32 [.ref "$helper22", .bytes32Literal memoDomain]

private theorem shared_eval (modulus : ctx.modulus = Field.modulus)
    (memo : MemoCiphertext ctx w) (point : ValidPoint ctx (w.point "%v101"))
    (value : env.lookup "$helper21" =
      some (.jubjubPoint (w.point "%v101").1 (w.point "%v101").2)) :
    sharedHash.eval ctx env = .ok (w.digest "%v104") := by
  have coord := point_ref modulus point value
  simp [sharedHash, Expr.eval.eq_46, List.forIn_cons, Expr.eval.eq_30, coord,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  exact hash_ok memo.pointHash memo.pointDigest

private theorem mask_eval (memo : MemoCiphertext ctx w)
    (value : env.lookup "$helper22" = some (.bytes 32 (w.digest "%v104"))) :
    maskHash.eval ctx env = .ok (w.digest "%v107") := by
  have input := eval_bytes_ref (ctx := ctx) value memo.pointDigest
  have tag : (Expr.bytes32Literal memoDomain).eval ctx env = .ok memoDomain := by
    rw [Expr.eval.eq_12]
    rfl
  simp [maskHash, Expr.eval.eq_44, List.forIn_cons, input, tag,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  exact hash_ok memo.maskHash memo.maskDigest

private theorem native_memo_facts (checked : ConfidentialTokenMintNativeCredit.check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    ValidPoint ctx (w.point "%v101") ∧
    (mint_semantics_helper% bytesFieldChunk) 32 1 (w.digest "%v107") = (w.native "%v108").val := by
  obtain ⟨_, actual, parsed, _, _, slice⟩ := ConfidentialTokenMintNativeCredit.check_sound checked
  rw [decoded] at parsed
  cases Except.ok.inj parsed
  obtain ⟨_, small, _, chunks⟩ := at_row slice sat 33 (by decide)
  refine ⟨(at_row slice sat 28 (by decide)).2.2, source_low31 _ _ small ?_⟩
  rw [chunks]
  exact List.take_left' (by rfl)

/-- Facts needed by the coordinate projections and by the shared-key product. -/
private structure Points (ctx : EvalContext) (w : Witness) : Prop where
  key : ValidPoint ctx (publicKey w)
  first : ValidPoint ctx (next1 w)
  second : ValidPoint ctx (next2 w)
  memo : ValidPoint ctx (memoPoint w)

private theorem points (credit : ConfidentialTokenMintNativeCredit.check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) : Points ctx w := by
  obtain ⟨_, actual, parsed, keyRows, _, rows⟩ := ConfidentialTokenMintNativeCredit.check_sound credit
  rw [decoded] at parsed
  cases Except.ok.inj parsed
  have key : w.point "%v0" = publicKey w := (at_row keyRows sat 2 (by decide)).1
  have first : next1 w = w.point "%v96" := (at_row rows sat 34 (by decide)).2
  have second : next2 w = w.point "%v99" := (at_row rows sat 35 (by decide)).2
  have memo : memoPoint w = w.point "%v100" := (at_row rows sat 36 (by decide)).2
  constructor
  · rw [← key]
    exact (at_row keyRows sat 2 (by decide)).2.2
  · rw [first]
    exact (at_row rows sat 34 (by decide)).1
  · rw [second]
    exact (at_row rows sat 35 (by decide)).1
  · rw [memo]
    exact (at_row rows sat 36 (by decide)).1

private theorem ephemeral_eval (modulus : ctx.modulus = Field.modulus)
    (valid : ValidPoint ctx (memoPoint w)) (memo : MemoCiphertext ctx w)
    (exponent : env.lookup "$helper17" = some (.jubjubScalar (w.exponent "%v81").val)) :
    (Expr.jubjubMulGenerator (.ref "$helper17")).eval ctx env = .ok (memoPoint w) := by
  rw [Expr.eval.eq_26, scalar_ref exponent]
  simp only [Bind.bind, Except.bind, memo.ephemeral]
  exact checked_point modulus valid

private theorem shared_point_eval (modulus : ctx.modulus = Field.modulus)
    (keyValid : ValidPoint ctx (publicKey w)) (valid : ValidPoint ctx (w.point "%v101"))
    (memo : MemoCiphertext ctx w)
    (key : env.lookup "$helper10" = some (.jubjubPoint (publicKey w).1 (publicKey w).2))
    (exponent : env.lookup "$helper17" = some (.jubjubScalar (w.exponent "%v81").val)) :
    (Expr.jubjubMul (.ref "$helper10") (.ref "$helper17")).eval ctx env = .ok (w.point "%v101") := by
  rw [Expr.eval.eq_27, point_ref modulus keyValid key]
  simp only [Bind.bind, Except.bind, scalar_ref exponent, memo.shared]
  exact checked_point modulus valid

private theorem mask_field_eval (modulus : ctx.modulus = Field.modulus)
    (memo : MemoCiphertext ctx w)
    (low : (mint_semantics_helper% bytesFieldChunk) 32 1 (w.digest "%v107") =
      (w.native "%v108").val)
    (digest : env.lookup "$helper22" = some (.bytes 32 (w.digest "%v104"))) :
    (Expr.bytesField maskHash 1).eval ctx env = .ok (w.native "%v108").val := by
  rw [Expr.eval.eq_7, mask_eval memo digest]
  simp only [Bind.bind, Except.bind, low, modulus, (w.native "%v108").isLt, ↓reduceIte]
  rfl

private def memoEnv (w : Witness) (env : EvalEnv) : EvalEnv :=
  [("$helper23", .native (w.native "%v108").val),
   ("$helper22", .bytes 32 (w.digest "%v104")),
   ("$helper21", .jubjubPoint (w.point "%v101").1 (w.point "%v101").2),
   ("$helper20", .jubjubPoint (memoPoint w).1 (memoPoint w).2)] ++ env

private theorem finish_memo (credit : ConfidentialTokenMintNativeCredit.check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups)
    (key : base.lookup "$helper10" = some (.jubjubPoint (publicKey w).1 (publicKey w).2))
    (exponent : base.lookup "$helper17" = some (.jubjubScalar (w.exponent "%v81").val)) :
    extend ctx (creditSteps.drop 19) base = .ok (memoEnv w base) := by
  have valid := points credit decoded sat
  have memo := checked_memo credit decoded sat
  obtain ⟨shared, low⟩ := native_memo_facts credit decoded sat
  change extend ctx [
    ⟨"$helper20", .jubjubPoint, .jubjubMulGenerator (.ref "$helper17")⟩,
    ⟨"$helper21", .jubjubPoint, .jubjubMul (.ref "$helper10") (.ref "$helper17")⟩,
    ⟨"$helper22", .bytes 32, sharedHash⟩,
    ⟨"$helper23", .native, .bytesField maskHash 1⟩] base = _
  apply extend_step (ephemeral_eval sat.modulus valid.memo memo exponent)
  refine extend_step (shared_point_eval sat.modulus valid.key shared memo ?_ ?_) ?_
  · exact key
  · exact exponent
  refine extend_step (shared_eval sat.modulus memo shared ?_) ?_
  · rfl
  refine extend_step (mask_field_eval sat.modulus memo low ?_) ?_
  · rfl
  rfl

private def projectionEnv (w : Witness) (env : EvalEnv) : EvalEnv :=
  [("$helper30", .native (w.native "%v115").val), ("$helper29", .native (w.native "%v114").val),
   ("$helper28", .native (w.native "%v113").val), ("$helper27", .native (w.native "%v112").val),
   ("$helper26", .native (w.native "%v111").val), ("$helper25", .native (w.native "%v110").val)] ++ env

private theorem reveal_x {q : Nat × Nat} {name : String} (line column : Nat)
    (modulus : ctx.modulus = Field.modulus) (valid : ValidPoint ctx q)
    (found : env.lookup name = some (.jubjubPoint q.1 q.2)) :
    (reveal line column (.jubjubCoordinate (.ref name) 0)).eval ctx env = .ok q.1 := by
  rw [reveal, disclose_evaluation, Expr.eval.eq_30, point_ref modulus valid found]
  rfl

private theorem reveal_y {q : Nat × Nat} {name : String} (line column : Nat)
    (modulus : ctx.modulus = Field.modulus) (valid : ValidPoint ctx q)
    (found : env.lookup name = some (.jubjubPoint q.1 q.2)) :
    (reveal line column (.jubjubCoordinate (.ref name) 1)).eval ctx env = .ok q.2 := by
  rw [reveal, disclose_evaluation, Expr.eval.eq_30, point_ref modulus valid found]
  rfl

private theorem project_points (modulus : ctx.modulus = Field.modulus) (valid : Points ctx w)
    (first : env.lookup "$helper18" = some (.jubjubPoint (next1 w).1 (next1 w).2))
    (second : env.lookup "$helper19" = some (.jubjubPoint (next2 w).1 (next2 w).2))
    (memo : env.lookup "$helper20" = some (.jubjubPoint (memoPoint w).1 (memoPoint w).2)) :
    extend ctx projections env = .ok (projectionEnv w env) := by
  unfold projections
  apply extend_step (reveal_x _ _ modulus valid.first first)
  refine extend_step (reveal_y _ _ modulus valid.first ?_) ?_
  · exact first
  refine extend_step (reveal_x _ _ modulus valid.second ?_) ?_
  · exact second
  refine extend_step (reveal_y _ _ modulus valid.second ?_) ?_
  · exact second
  refine extend_step (reveal_x _ _ modulus valid.memo ?_) ?_
  · exact memo
  refine extend_step (reveal_y _ _ modulus valid.memo ?_) ?_
  · exact memo
  rfl

private theorem memo_sum (modulus : ctx.modulus = Field.modulus) (memo : MemoCiphertext ctx w)
    (value : env.lookup "$helper13" = some (.native (w.native "%input_value").val))
    (mask : env.lookup "$helper23" = some (.native (w.native "%v108").val)) :
    (Expr.add (.ref "$helper13") (.ref "$helper23")).eval ctx env = .ok (w.native "%v116").val := by
  rw [Expr.eval.eq_66]
  simp only [native_ref modulus value, native_ref modulus mask, modulus,
    show (Field.modulus == 0) = Bool.false by decide, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, memo.mask, ← memo.amount, Nat.mod_eq_of_lt (w.native "%v116").isLt]
  rfl

private theorem memo_amount (modulus : ctx.modulus = Field.modulus)
    (memo : MemoCiphertext ctx w) (valid : Points ctx w)
    (run : extend ctx creditSteps env = .ok base)
    (value : base.lookup "$helper13" = some (.native (w.native "%input_value").val))
    (first : base.lookup "$helper18" = some (.jubjubPoint (next1 w).1 (next1 w).2))
    (second : base.lookup "$helper19" = some (.jubjubPoint (next2 w).1 (next2 w).2))
    (point : base.lookup "$helper20" = some (.jubjubPoint (memoPoint w).1 (memoPoint w).2))
    (mask : base.lookup "$helper23" = some (.native (w.native "%v108").val)) :
    (wrap memoSteps (.ref "$helper31")).eval ctx env = .ok (w.native "%v116").val := by
  let before := ("$helper24", Value.native (w.native "%v116").val) :: base
  have pointsRun : extend ctx projections before = .ok (projectionEnv w before) :=
    project_points modulus valid (by exact first) (by exact second) (by exact point)
  have amount : (reveal 74 33 (.ref "$helper24")).eval ctx (projectionEnv w before) =
      .ok (w.native "%v116").val := by
    rw [reveal, disclose_evaluation]
    exact native_ref modulus rfl
  have complete : extend ctx memoSteps env =
      .ok (("$helper31", .native (w.native "%v116").val) :: projectionEnv w before) := by
    rw [memoSteps, List.append_assoc, List.append_assoc, extend_append, run]
    change extend ctx
      (Step.mk "$helper24" .native (.add (.ref "$helper13") (.ref "$helper23")) ::
        (projections ++ [Step.mk "$helper31" .native (reveal 74 33 (.ref "$helper24"))])) base = _
    apply extend_step (memo_sum modulus memo value mask)
    rw [extend_append]
    change (extend ctx projections before >>= _) = _
    rw [pointsRun]
    exact extend_step amount rfl
  rw [evalWrap, complete]
  exact native_ref modulus rfl

private theorem cons_output {name : String} {term : Expr .native} {v : Nat}
    {tail : List Output} {out : EvalEnv} (value : term.eval ctx env = .ok v)
    (rest : evalOutputs ctx env tail = .ok out) :
    evalOutputs ctx env (single name term :: tail) = .ok ((name, .native v) :: out) := by
  unfold evalOutputs at rest ⊢
  rw [List.mapM_cons]
  simp only [single, value, rest]
  rfl

private theorem wire_output {v : Scalar} {name : String}
    (modulus : ctx.modulus = Field.modulus) (run : extend ctx coords env = .ok base)
    (found : base.lookup name = some (.native v.val)) :
    (wrap coords (.ref name)).eval ctx env = .ok v.val := by
  rw [evalWrap, run]
  exact native_ref modulus found

/-- Construct all the output expressions from the shared let-prefix through
the pending ciphertext. Each of the seven evaluations includes the real
source lets. No successful output or source circuit is a premise. -/
theorem outputs_from_prefix (credit : ConfidentialTokenMintNativeCredit.check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups)
    (prefixRun : extend ctx (creditSteps.take 19) env = .ok base)
    (key : base.lookup "$helper10" = some (.jubjubPoint (publicKey w).1 (publicKey w).2))
    (value : base.lookup "$helper13" = some (.native (w.native "%input_value").val))
    (exponent : base.lookup "$helper17" = some (.jubjubScalar (w.exponent "%v81").val))
    (first : base.lookup "$helper18" = some (.jubjubPoint (next1 w).1 (next1 w).2))
    (second : base.lookup "$helper19" = some (.jubjubPoint (next2 w).1 (next2 w).2)) :
    evalOutputs ctx env mintEntry.circuit.outputs =
      .ok (mintCircuitOutputs (next1 w) (next2 w) (memoPoint w) (w.native "%v116").val) := by
  have valid := points credit decoded sat
  have memo := checked_memo credit decoded sat
  have ran : extend ctx creditSteps env = .ok (memoEnv w base) := by
    rw [← List.take_append_drop 19 creditSteps, extend_append, prefixRun]
    exact finish_memo credit decoded sat key exponent
  have projected : extend ctx coords env = .ok (projectionEnv w (memoEnv w base)) := by
    rw [coords, extend_append, ran]
    exact project_points (env := memoEnv w base) sat.modulus valid first second rfl
  have total := memo_amount sat.modulus memo valid ran value first second rfl rfl
  rw [actual_outputs, outputShape]
  apply cons_output (wire_output (name := "$helper25") (v := w.native "%v110") sat.modulus projected rfl)
  apply cons_output (wire_output (name := "$helper26") (v := w.native "%v111") sat.modulus projected rfl)
  apply cons_output (wire_output (name := "$helper27") (v := w.native "%v112") sat.modulus projected rfl)
  apply cons_output (wire_output (name := "$helper28") (v := w.native "%v113") sat.modulus projected rfl)
  apply cons_output (wire_output (name := "$helper29") (v := w.native "%v114") sat.modulus projected rfl)
  apply cons_output (wire_output (name := "$helper30") (v := w.native "%v115") sat.modulus projected rfl)
  apply cons_output total
  rfl

/-- A satisfying assignment constructs the seven actual source outputs in the
environment recovered from the tapes. -/
theorem checked_outputs (seedOk : ConfidentialTokenMintNativeSeed.check bytes = Bool.true)
    (creditOk : ConfidentialTokenMintNativeCredit.check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    evalOutputs ctx (environment w streams) mintEntry.circuit.outputs =
      .ok (mintCircuitOutputs (next1 w) (next2 w) (memoPoint w) (w.native "%v116").val) := by
  obtain ⟨before, extended, key, value, exponent, first, second⟩ :=
    checked_balance_steps seedOk creditOk decoded sat
  exact outputs_from_prefix creditOk decoded sat extended key value exponent first second

end OpenZeppelinPort.ConfidentialTokenMintMemoConstruction
