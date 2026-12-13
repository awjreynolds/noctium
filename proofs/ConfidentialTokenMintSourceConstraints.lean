import proofs.ConfidentialTokenMintBalanceConstruction

namespace OpenZeppelinPort.ConfidentialTokenMintSourceConstraints

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintSupply ConfidentialTokenMintSupply.MintTrace
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintNativeSeed (recipientBytes)
open ConfidentialTokenMintSourceInputs (environment)

private def steps := (creditSteps.take 17).filter fun step =>
  step.name != "$helper2" && step.name != "$helper10"

private def wrapCheck : List Step → Expr .bool → Expr .bool
  | [], e => e
  | step :: rest, e => .letE step.name step.term (wrapCheck rest e)

private def required (test : Expr .bool) : Expr .bool :=
  .eq (.eq test (.bool Bool.false)) (.bool Bool.true)

private def maskZero (name : String) : Expr .bool :=
  .eq (.jubjubScalarToNative (.ref name)) (.native 0)

private def chunkZero (index : Nat) : Expr .bool :=
  .eq (.bytesField (length := 32) (.ref "$helper0") index)
      (.bytesField (.bytes32Literal (List.replicate 32 0)) index)

private def addressZero : Expr .bool :=
  .select (chunkZero 0) (chunkZero 1) (.bool Bool.false)

/-- The constraint prefix has no use for the recipient point alias or its
copy. The full output prefix includes both. -/
private theorem actual_constraints : mintEntry.circuit.constraints =
    [wrapCheck steps (required (maskZero "$helper16")),
     wrapCheck steps (required (maskZero "$helper17")),
     wrapCheck steps (required addressZero)] := by
  with_unfolding_all rfl

private theorem eval_check (ctx : EvalContext) (env : EvalEnv) (bs : List Step) (e : Expr .bool) :
    (wrapCheck bs e).eval ctx env = (extend ctx bs env >>= fun next => e.eval ctx next) := by
  induction bs generalizing env with
  | nil => rfl
  | cons b bs ih =>
    rw [wrapCheck, Expr.eval.eq_73, extend, bind_assoc]
    simp only [ih]

variable {ctx : EvalContext} {hash : Hash} {p : MintProgram} {w : Witness}
    {args : List Scalar} {streams : InputStreams} {groups : List (List Scalar)}
    {bytes : ArtifactBytes.Bytes}

theorem recipient_nonzero (checked : ConfidentialTokenMintNativeCredit.check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    ¬ ((w.native "%input_recipient_call_chunk_0").val = 0 ∧
       (w.native "%input_recipient_call_chunk_1").val = 0) := by
  obtain ⟨_, actual, parsed, _, _, slice⟩ := ConfidentialTokenMintNativeCredit.check_sound checked
  rw [decoded] at parsed
  cases Except.ok.inj parsed
  have row : ∀ (i : Nat) r, ((p.rows.drop 151).take 38)[i]? = some r → Holds ctx hash w r := by
    intro i r found
    exact sat.constraints _ (List.mem_of_mem_drop (List.mem_of_mem_take
      (List.mem_of_getElem? found)))
  rw [slice] at row
  have high := row 16 (.scalar (.testEq (.reference "%input_recipient_call_chunk_0")
    (.immediate zero) "%v90")) rfl
  have low := row 17 (.scalar (.testEq (.reference "%input_recipient_call_chunk_1")
    (.immediate zero) "%v91")) rfl
  have sel := row 18 (.scalar (.select (.reference "%v90") (.reference "%v91")
    (.immediate zero) "%v92")) rfl
  have test := row 19 (.scalar (.testEq (.reference "%v92") (.immediate zero) "%v93")) rfl
  have last := row 20 (.scalar (.testEq (.reference "%v93") (.immediate one) "%v94")) rfl
  have asserted := row 21 (.scalar (.assert (.reference "%v94"))) rfl
  simp only [Holds, Instruction.Holds, Operand.read] at high low sel test last asserted
  rintro ⟨hi, lo⟩
  have h : w.native "%input_recipient_call_chunk_0" = zero := Fin.ext hi
  have l : w.native "%input_recipient_call_chunk_1" = zero := Fin.ext lo
  apply asserted
  simp only [last, test, sel.2, high, low, h, l]
  decide


private theorem require_not {env : EvalEnv} {test : Expr .bool}
    (ok : test.eval ctx env = .ok Bool.false) :
    (required test).eval ctx env = .ok Bool.true := by
  unfold required
  simp only [Expr.eval, ok]
  rfl

private theorem mask_not_zero {env : EvalEnv} {name : String} (s : Fin Jubjub.scalarOrder)
    (found : env.lookup name = some (.jubjubScalar s.val))
    (modulus : ctx.modulus = Field.modulus) (nz : s.val ≠ 0) :
    (maskZero name).eval ctx env = .ok Bool.false := by
  have fit : s.val < Field.modulus := Nat.lt_trans s.isLt (by decide)
  have pos : 0 < Field.modulus := by decide
  simp [maskZero, Expr.eval, found, Value.as, canonical_eq, s.isLt, modulus, fit, pos,
    Bind.bind, Except.bind, Pure.pure, Except.pure, sameValue_native_eq, nz]

private theorem address_parts (layout : Layout p)
    (sat : Satisfies ctx hash p w args streams groups) :
    (mint_semantics_helper% bytesFieldChunk) 32 0 (recipientBytes w) =
        (w.native "%input_recipient_call_chunk_0").val ∧
    (mint_semantics_helper% bytesFieldChunk) 32 1 (recipientBytes w) =
        (w.native "%input_recipient_call_chunk_1").val := by
  have low := (typed_inputs layout sat).2.1
  have size : (littleEndian (w.native "%input_recipient_call_chunk_1").val 31).length = 31 := by
    rfl
  constructor
  · let hi := (w.native "%input_recipient_call_chunk_0").val
    have drop : (recipientBytes w).drop 31 = [hi] := by
      unfold recipientBytes
      exact List.drop_left' size
    change (Id.run do
      let mut result := 0
      for (value, index) in ((recipientBytes w).drop 31 |>.take 1).zipIdx do
        result := result + value * 256 ^ index
      return result) = hi
    rw [drop]
    change 0 + hi * 1 = hi
    simp
  · apply ConfidentialTokenMintBalanceConstruction.source_low31 _ _ low
    unfold recipientBytes
    exact List.take_left' size

private theorem chunk_zero {env : EvalEnv} {raw : List Nat} {index : Nat} {value : Scalar}
    (modulus : ctx.modulus = Field.modulus)
    (parsedBytes : (Expr.ref "$helper0" : Expr (.bytes 32)).eval ctx env = .ok raw)
    (part : (mint_semantics_helper% bytesFieldChunk) 32 index raw = value.val)
    (blank : (mint_semantics_helper% bytesFieldChunk) 32 index (List.replicate 32 0) = 0) :
    (chunkZero index).eval ctx env = .ok (decide (value.val = 0)) := by
  have pos : 0 < Field.modulus := by decide
  have literal : (Expr.bytes32Literal (List.replicate 32 0)).eval ctx env =
      .ok (List.replicate 32 0) := by rw [Expr.eval]; rfl
  unfold chunkZero
  rw [Expr.eval, Expr.eval.eq_7, Expr.eval.eq_7, parsedBytes, literal]
  simp only [part, blank, modulus, ite_eq_left value.isLt, ite_eq_left pos,
    Bind.bind, Except.bind, Pure.pure, Except.pure, sameValue_native_eq]
  by_cases h : value.val = 0 <;> simp [h]

private theorem address_not_zero {env : EvalEnv}
    (layout : Layout p) (sat : Satisfies ctx hash p w args streams groups)
    (address : env.lookup "$helper0" = some (.bytes 32 (recipientBytes w)))
    (nz : ¬ ((w.native "%input_recipient_call_chunk_0").val = 0 ∧
      (w.native "%input_recipient_call_chunk_1").val = 0)) :
    addressZero.eval ctx env = .ok Bool.false := by
  have valid : ValidDigest (recipientBytes w) :=
    ConfidentialTokenMintNativeReads.recipient_valid layout sat
  have parsedBytes : (Expr.ref "$helper0" : Expr (.bytes 32)).eval ctx env =
      .ok (recipientBytes w) := by
    exact ConfidentialTokenMintBalanceConstruction.eval_bytes_ref address valid
  obtain ⟨high, low⟩ := address_parts layout sat
  have hi := chunk_zero sat.modulus parsedBytes high (by rfl)
  have lo := chunk_zero sat.modulus parsedBytes low (by rfl)
  unfold addressZero
  rw [Expr.eval, hi, lo, Expr.eval]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  by_cases h : (w.native "%input_recipient_call_chunk_0").val = 0
  · have l : (w.native "%input_recipient_call_chunk_1").val ≠ 0 := fun a => nz ⟨h, a⟩
    simp [h, l] <;> rfl
  · simp [h] <;> rfl

/-- The two derived masks are nonzero and the packed recipient is not the
zero address. The actual constraint prefix evaluates from the native inputs
without assuming successful source execution. -/
theorem checked_constraints
    (seedOk : ConfidentialTokenMintNativeSeed.check bytes = Bool.true)
    (creditOk : ConfidentialTokenMintNativeCredit.check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    runConstraints ctx (environment w streams) mintEntry.circuit.constraints = .ok () := by
  obtain ⟨meaning, _⟩ := ConfidentialTokenMintNativeCredit.check_sound creditOk
  obtain ⟨_, actual, parsed, _, _, _, layout⟩ := ConfidentialTokenMintNativeMeaning.check_sound meaning
  rw [decoded] at parsed
  cases Except.ok.inj parsed
  obtain ⟨base, extended, address, balance, memo⟩ :=
    ConfidentialTokenMintBalanceConstruction.checked_constraint_steps seedOk creditOk decoded sat
  change extend ctx steps (environment w streams) = .ok base at extended
  obtain ⟨b, m⟩ := ConfidentialTokenMintNativeCredit.checked_credit_masks creditOk decoded sat
  have bOk := require_not (mask_not_zero _ balance sat.modulus b)
  have mOk := require_not (mask_not_zero _ memo sat.modulus m)
  have aOk := require_not (address_not_zero layout sat address
    (recipient_nonzero creditOk decoded sat))
  rw [actual_constraints]
  simp only [runConstraints, eval_check, extended, Bind.bind, Except.bind, bOk, mOk, aOk]

end OpenZeppelinPort.ConfidentialTokenMintSourceConstraints
