import proofs.ConfidentialTokenBurnFromTotalSteps

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.TotalChecks

open Noctium Verification NativeRelation
open ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenMintBalanceConstruction
open ConfidentialTokenMintNativeMeaning (ValidPoint ValidDigest)
open ConfidentialTokenMintCreditCompleteness (maskScalar)
open ConfidentialTokenMintInputCompleteness (chunks packed)
open CompleteWitness (prepare Result)
open Randomizers (Params)
open RecordInputs (point)
open SourcePrepare (openingSteps openingCheck samePoints)
open TotalInputs (digest)
open TotalSteps (Given bytesOf pointAt balance248 narrowed secret caller key decrypt encode)

private def chunk (index : Nat) : Expr .bool :=
  .eq (.bytesField (.ref "$helper1" : Expr (.bytes 32)) index)
    (.bytesField (.ref "$helper13" : Expr (.bytes 32)) index)

private def identityCheck : Expr .bool :=
  .eq (.select (chunk 0) (chunk 1) (.bool Bool.false)) (.bool Bool.true)

private def identitySteps : List Step := [
  ⟨"$helper1", .bytes 32, .ref "spenderId"⟩,
  ⟨"$helper10", .bytes 32, .ref "$helper9"⟩,
  ⟨"$helper12", .bytes 32, .ref "$helper11"⟩,
  ⟨"$helper13", .bytes 32, .persistentHash32 (.ref "$helper10")⟩,
  ⟨"$helper14", .jubjubScalar, encryptionScalarExpr "$helper12"⟩,
  ⟨"$helper15", .jubjubPoint, .jubjubMulGenerator (.ref "$helper14")⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem shape : burnFromEntry.circuit.constraints =
    [wrapTrace identitySteps identityCheck, wrapTrace openingSteps openingCheck,
      wrapTrace limitSteps limitTail] := by
  with_unfolding_all rfl

variable {ctx : EvalContext} {env : EvalEnv} {a : Params} {out : Result}

private theorem yes {x : Expr .bool} (ok : x.eval ctx env = .ok Bool.true) :
    (x.eq (.bool Bool.true)).eval ctx env = .ok Bool.true := by
  rw [Expr.eval, ok, Expr.eval]
  rfl

private theorem same {x y : Expr .jubjubPoint} {p : Nat × Nat}
    (left : x.eval ctx env = .ok p) (right : y.eval ctx env = .ok p) :
    (Expr.eq x y).eval ctx env = .ok Bool.true := by
  rw [Expr.eval, left, right]
  change (.ok (p == p) : Except String _root_.Bool) = _
  rw [beq_self_eq_true]

private theorem chunk_ok {bs : List Nat} {index : Nat}
    (modulus : ctx.modulus = Field.modulus) (valid : ValidDigest bs)
    (l : env.lookup "$helper1" = some (.bytes 32 bs))
    (r : env.lookup "$helper13" = some (.bytes 32 bs))
    (small : (mint_semantics_helper% bytesFieldChunk) 32 index bs < Field.modulus) :
    (chunk index).eval ctx env = .ok Bool.true := by
  unfold chunk
  rw [Expr.eval, Expr.eval.eq_7, Expr.eval.eq_7, eval_bytes_ref l valid, eval_bytes_ref r valid]
  simp only [modulus, ite_eq_left small, Bind.bind, Except.bind, Pure.pure, Except.pure,
    sameValue_native_eq, beq_self_eq_true]

private theorem identity_ok {bs : List Nat} (modulus : ctx.modulus = Field.modulus)
    (valid : ValidDigest bs) (l : env.lookup "$helper1" = some (.bytes 32 bs))
    (r : env.lookup "$helper13" = some (.bytes 32 bs)) :
    identityCheck.eval ctx env = .ok Bool.true := by
  have hi := chunk_ok (index := 0) modulus valid l r (by
    rw [(chunks valid).1]; exact Nat.lt_trans (packed valid).2.1 (by decide))
  have lo := chunk_ok (index := 1) modulus valid l r (by
    rw [(chunks valid).2]; exact Nat.lt_trans (packed valid).1 (by decide))
  unfold identityCheck
  apply yes
  rw [Expr.eval, hi, lo, Expr.eval]
  rfl

private theorem identity (modulus : ctx.modulus = Field.modulus)
    (ready : Randomizers.Ready ctx a) (g : Given env a) :
    (wrapTrace identitySteps identityCheck).eval ctx env = .ok Bool.true := by
  rw [eval_wrap]
  have steps : extend ctx identitySteps env = .ok
      ([("$helper15", pointAt (point a.record.spenderKey)),
        ("$helper14", .jubjubScalar (maskScalar a.digests.opening).val),
        ("$helper13", .bytes 32 a.digests.caller),
        ("$helper12", .bytes 32 (bytesOf a.input.opening)),
        ("$helper10", .bytes 32 (bytesOf a.input.identity)),
        ("$helper1", .bytes 32 a.digests.caller)] ++ env) := by
    unfold identitySteps
    refine extend_step (eval_bytes_ref g.caller ready.digests.validCaller) ?_
    refine extend_step (eval_bytes_ref (bs := bytesOf a.input.identity) g.identity (digest _)) ?_
    refine extend_step (eval_bytes_ref (bs := bytesOf a.input.opening) g.opening (digest _)) ?_
    refine extend_step (caller ready.digests rfl) ?_
    refine extend_step (secret modulus ready.digests rfl) ?_
    refine extend_step (key modulus ready rfl) ?_
    rfl
  rw [steps]
  exact identity_ok modulus ready.digests.validCaller rfl rfl

/-- The entering ciphertext opens to the supplied balance. -/
private theorem opening (modulus : ctx.modulus = Field.modulus)
    (ready : Randomizers.Ready ctx a) (ok : prepare ctx a = some out) (g : Given env a) :
    (wrapTrace openingSteps openingCheck).eval ctx env = .ok Bool.true := by
  obtain ⟨_, _, curve⟩ := CompleteWitness.prepared ok
  have calls := CurveWitness.calls curve.computed
  obtain ⟨valid, entering, _⟩ := CurveWitness.validated curve.validated
  rw [eval_wrap]
  have steps : extend ctx openingSteps env = .ok
      ([("$helper20", .uint uint128Max a.input.balance.val),
        ("$helper19", .uint (2 ^ 248 - 1) a.input.balance.val),
        ("$helper15", pointAt (point a.record.spenderKey)),
        ("$helper14", .jubjubScalar (maskScalar a.digests.opening).val),
        ("$helper13", .bytes 32 a.digests.caller),
        ("$helper12", .bytes 32 (bytesOf a.input.opening)),
        ("$helper10", .bytes 32 (bytesOf a.input.identity)),
        ("$helper5", pointAt (point a.record.s2)),
        ("$helper4", pointAt (point a.record.s1))] ++ env) := by
    unfold openingSteps
    refine extend_step (point_ref (q := point a.record.s1) modulus ready.record.s1.2 g.s1) ?_
    refine extend_step (point_ref (q := point a.record.s2) modulus ready.record.s2.2 g.s2) ?_
    refine extend_step (eval_bytes_ref (bs := bytesOf a.input.identity) g.identity (digest _)) ?_
    refine extend_step (eval_bytes_ref (bs := bytesOf a.input.opening) g.opening (digest _)) ?_
    refine extend_step (caller ready.digests rfl) ?_
    refine extend_step (secret modulus ready.digests rfl) ?_
    refine extend_step (key modulus ready rfl) ?_
    refine extend_step (balance248 modulus a.input.balance g.balance) ?_
    refine extend_step (narrowed modulus a.input.balance rfl) ?_
    rfl
  rw [steps]
  apply yes
  refine same (p := out.curve.oldPlain)
    (decrypt (one := point a.record.s1) (two := point a.record.s2)
      (secret := maskScalar a.digests.opening) modulus rfl rfl rfl calls.oldShared calls.oldInverse
      calls.oldPlain ready.record.s1.2 ready.record.s2.2
      (valid ("%v147", _) (by simp [CurveWitness.points]))
      (valid ("%v148", _) (by simp [CurveWitness.points]))
      (valid ("%v149", _) (by simp [CurveWitness.points])))
    (encode modulus a.input.balance rfl (entering ▸ calls.oldAmount)
      (valid ("%v149", _) (by simp [CurveWitness.points])))

private theorem final (modulus : ctx.modulus = Field.modulus)
    (ready : Randomizers.Ready ctx a) (ok : prepare ctx a = some out)
    (enough : a.input.amount.val ≤ a.input.balance.val) (g : Given env a) :
    (wrapTrace limitSteps limitTail).eval ctx env = .ok Bool.true := by
  obtain ⟨_, _, curve⟩ := CompleteWitness.prepared ok
  obtain ⟨valid, _, leaving⟩ := CurveWitness.validated curve.validated
  have recovered : ValidPoint ctx out.curve.nextPlain :=
    valid ("%v259", _) (by simp [CurveWitness.points])
  rw [eval_wrap, TotalSteps.steps modulus ready ok enough g, SourcePrepare.rest_shape.2]
  apply yes
  exact same (point_ref modulus recovered rfl)
    (leaving ▸ point_ref (q := out.curve.nextAmount) modulus (leaving ▸ recovered) rfl)

/-- All three circuit constraints hold for prepared inputs. The balance
check is needed because the circuit subtracts without wrapping. -/
theorem constraints (modulus : ctx.modulus = Field.modulus)
    (ready : Randomizers.Ready ctx a) (ok : prepare ctx a = some out)
    (enough : a.input.amount.val ≤ a.input.balance.val) (g : Given env a) :
    runConstraints ctx env burnFromEntry.circuit.constraints = .ok () := by
  rw [shape]
  simp only [runConstraints, identity modulus ready g, opening modulus ready ok g,
    final modulus ready ok enough g]

end OpenZeppelinPort.ConfidentialTokenBurnFrom.TotalChecks
