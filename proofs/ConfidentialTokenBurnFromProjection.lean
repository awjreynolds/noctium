import proofs.ConfidentialTokenBurnFromIdentity

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenMintBalanceConstruction (extend_append eval_bytes_ref)

private def keyTrace : List Step :=
  stepsFuel 128 (burnFromEscrow.outputs[0]'(by decide)).value

private def beforeSecret := keyTrace.take 10
private def afterKey := (keyTrace.drop 14).take 20
private def afterCoordinates := keyTrace.drop 36

private def deriveKey : List Step := [
  ⟨"$helper12", .bytes 32, .ref "$helper11"⟩,
  ⟨"$helper13", .bytes 32, .persistentHash32 (.ref "$helper10")⟩,
  ⟨"$helper14", .jubjubScalar, encryptionScalarExpr "$helper12"⟩,
  ⟨"$helper15", .jubjubPoint, .jubjubMulGenerator (.ref "$helper14")⟩]

private def coordinates : List Step := [
  ⟨"$helper41", .native, reveal 478 34 (.jubjubCoordinate (.ref "$helper15") 0)⟩,
  ⟨"$helper42", .native, reveal 479 34 (.jubjubCoordinate (.ref "$helper15") 1)⟩]

private def keySteps : List Step :=
  beforeSecret ++ (deriveKey ++ (afterKey ++ (coordinates ++ afterCoordinates)))

private def projected (name slot : String) : Output :=
  ⟨name, .native, wrapTrace keySteps (.ref slot),
    ⟨"examples/openzeppelin/ConfidentialToken.lean", 423, 1⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem output_shape : burnFromEntry.circuit.outputs =
    projected "result.spenderKeyX" "$helper41" :: projected "result.spenderKeyY" "$helper42" ::
    burnFromEntry.circuit.outputs.drop 2 := by
  have source : burnFromEntry.circuit = burnFromEscrow := by
    unfold burnFromEntry
    with_unfolding_all rfl
  rw [source]
  unfold projected keySteps beforeSecret deriveKey afterKey coordinates afterCoordinates
    keyTrace burnFromEscrow encryptionScalarExpr reveal
  with_unfolding_all rfl

private theorem unshadowed {ctx : EvalContext} {steps : List Step}
    {env final : EvalEnv} (name : String)
    (fresh : steps.all (fun step => step.name != name) = Bool.true)
    (run : extend ctx steps env = .ok final) :
    final.lookup name = env.lookup name := by
  induction steps generalizing env with
  | nil => cases run; rfl
  | cons step rest ih =>
    obtain ⟨value, _, tail⟩ := extendCons run
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at fresh
    have missingName : (name == step.name) = Bool.false := by simp [Ne.symm fresh.1]
    simpa [List.lookup_cons, missingName] using ih fresh.2 tail

private theorem scalar_lookup {ctx : EvalContext} {env base : EvalEnv} {secret : List Nat}
    {digest : List Nat}
    (input : base.lookup "$helper11" = env.lookup "$helper11")
    (href : (Expr.ref "$helper11" : Expr (.bytes 32)).eval ctx base = .ok secret) :
    (encryptionScalarExpr "$helper12").eval ctx
      (("$helper13", .bytes 32 digest) :: ("$helper12", .bytes 32 secret) :: base) =
      (encryptionScalarExpr "$helper11").eval ctx env := by
  obtain ⟨found, valid⟩ := bytes_read href
  have outer : (Expr.ref "$helper11" : Expr (.bytes 32)).eval ctx env = .ok secret :=
    eval_bytes_ref (input.symm.trans found) valid
  have inner : (Expr.ref "$helper12" : Expr (.bytes 32)).eval ctx
      (("$helper13", .bytes 32 digest) :: ("$helper12", .bytes 32 secret) :: base) =
      .ok secret := eval_bytes_ref (by rfl) valid
  simp only [encryptionScalarExpr, Expr.eval.eq_24, Expr.eval.eq_7, Expr.eval.eq_44,
    List.length_cons, List.length_nil, List.forIn_cons, List.forIn_nil, Expr.eval.eq_12,
    inner, outer]

private theorem key_value {ctx : EvalContext} {env base result : EvalEnv}
    (input : base.lookup "$helper11" = env.lookup "$helper11")
    (run : extend ctx deriveKey base = .ok result) :
    ∃ (scalar : Nat) (key : Nat × Nat),
      (encryptionScalarExpr "$helper11").eval ctx env = .ok scalar ∧
      ctx.jubjub.mulGenerator scalar = .ok key ∧
      result.lookup "$helper15" = some (.jubjubPoint key.1 key.2) := by
  unfold deriveKey at run
  obtain ⟨secret, href, run⟩ := extendCons run
  obtain ⟨digest, _, run⟩ := extendCons run
  obtain ⟨scalar, derived, run⟩ := extendCons run
  obtain ⟨key, generator, run⟩ := extendCons run
  obtain ⟨s, scalarRead, generated⟩ := mulGen_ok generator
  have eq : s = scalar := refScalar scalarRead rfl
  subst s
  rw [extend] at run
  cases run
  exact ⟨scalar, key, (scalar_lookup (digest := digest) input href).symm.trans derived,
    generated, rfl⟩

private theorem projected_values {ctx : EvalContext} {env result : EvalEnv}
    (key : Nat × Nat)
    (keyAt : env.lookup "$helper15" = some (.jubjubPoint key.1 key.2))
    (run : extend ctx coordinates env = .ok result) :
    result.lookup "$helper41" = some (.native key.1) ∧
    result.lookup "$helper42" = some (.native key.2) := by
  unfold coordinates at run
  obtain ⟨x, hx, run⟩ := extendCons run
  obtain ⟨y, hy, run⟩ := extendCons run
  have xEq := coord_ok hx keyAt
  have yEq := coord_ok (p := key) hy (by simpa [List.lookup_cons] using keyAt)
  simp at xEq yEq
  rw [extend] at run
  cases run
  simp [List.lookup_cons, Value.pack, xEq, yEq]

private theorem key_trace_values {ctx : EvalContext} {env result : EvalEnv}
    (run : extend ctx keySteps env = .ok result) :
    ∃ (scalar : Nat) (key : Nat × Nat),
      (encryptionScalarExpr "$helper11").eval ctx env = .ok scalar ∧
      ctx.jubjub.mulGenerator scalar = .ok key ∧
      result.lookup "$helper41" = some (.native key.1) ∧
      result.lookup "$helper42" = some (.native key.2) := by
  unfold keySteps at run
  rw [extend_append] at run
  obtain ⟨base, before, run⟩ := bind_ok run
  rw [extend_append] at run
  obtain ⟨derived, computed, run⟩ := bind_ok run
  rw [extend_append] at run
  obtain ⟨middle, unchanged, run⟩ := bind_ok run
  rw [extend_append] at run
  obtain ⟨projectedEnv, revealed, finish⟩ := bind_ok run
  have input := unshadowed "$helper11" (by with_unfolding_all rfl) before
  obtain ⟨scalar, key, hashEval, generator, found⟩ := key_value input computed
  have middleKey := (unshadowed "$helper15" (by with_unfolding_all rfl) unchanged).trans found
  obtain ⟨x, y⟩ := projected_values key middleKey revealed
  exact ⟨scalar, key, hashEval, generator,
    (unshadowed "$helper41" (by with_unfolding_all rfl) finish).trans x,
    (unshadowed "$helper42" (by with_unfolding_all rfl) finish).trans y⟩

/-- Both public coordinates come from multiplying the generator by the
encryption scalar computed from the original private encryption input. -/
theorem burnFrom_encryption_key (ctx : EvalContext) (env values : EvalEnv)
    (run : burnFromEntry.circuit.run ctx env = .ok values) :
    ∃ (scalar : Nat) (key : Nat × Nat),
      (encryptionScalarExpr "$helper11").eval ctx env = .ok scalar ∧
      ctx.jubjub.mulGenerator scalar = .ok key ∧
      values.lookup "result.spenderKeyX" = some (.native key.1) ∧
      values.lookup "result.spenderKeyY" = some (.native key.2) := by
  have evaluated := outputs_ok run
  rw [output_shape] at evaluated
  obtain ⟨x, _, hx, tail, rfl⟩ := head_ok evaluated
  obtain ⟨y, _, hy, _, rfl⟩ := head_ok tail
  change (wrapTrace keySteps (.ref "$helper41" : Expr .native)).eval ctx env = .ok x at hx
  change (wrapTrace keySteps (.ref "$helper42" : Expr .native)).eval ctx env = .ok y at hy
  rw [eval_wrap] at hx hy
  obtain ⟨result, traceRun, xRead⟩ := bind_ok hx
  rw [traceRun] at hy
  obtain ⟨scalar, key, derived, generated, first, second⟩ := key_trace_values traceRun
  have xEq := refNative xRead first
  have yEq := refNative hy second
  subst x y
  exact ⟨scalar, key, derived, generated, rfl, rfl⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom
