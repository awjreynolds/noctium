import proofs.ConfidentialTokenBurnFromDecrypt

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation TransferTrace

private def openingSteps : List Step := [
  ⟨"$helper4", .jubjubPoint, .ref "spenderC1"⟩,
  ⟨"$helper5", .jubjubPoint, .ref "spenderC2"⟩,
  ⟨"$helper10", .bytes 32, .ref "$helper9"⟩,
  ⟨"$helper12", .bytes 32, .ref "$helper11"⟩,
  ⟨"$helper13", .bytes 32, .persistentHash32 (.ref "$helper10")⟩,
  ⟨"$helper14", .jubjubScalar, encryptionScalarExpr "$helper12"⟩,
  ⟨"$helper15", .jubjubPoint, .jubjubMulGenerator (.ref "$helper14")⟩,
  ⟨"$helper19", .uint (2 ^ 248 - 1), .ref "$helper18"⟩,
  ⟨"$helper20", .uint uint128Max, .cast (.uint uint128Max)
    (.ref "$helper19" : Expr (.uint (2 ^ 248 - 1)))⟩]

private def openingCheck : Expr .bool :=
  .eq (.eq (decryptExpr "$helper4" "$helper5") (encodingExpr "$helper20")) (.bool Bool.true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem opening_shape : burnFromEntry.circuit.constraints.drop 1 =
    wrapTrace openingSteps openingCheck :: burnFromEntry.circuit.constraints.drop 2 := by
  have source : burnFromEntry.circuit = burnFromEscrow := by
    unfold burnFromEntry
    with_unfolding_all rfl
  rw [source]
  unfold openingSteps openingCheck decryptExpr encodingExpr encryptionScalarExpr burnFromEscrow
  with_unfolding_all rfl

variable {G : Type} {ctx : EvalContext}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- A successful second constraint reads both original points and the wide
witness, checks the UInt128 narrowing and opens the ciphertext with the
scalar derived from the original private encryption input. -/
theorem burnFrom_opening_inputs (model : TransferJubjubModel ctx G) (env values : EvalEnv)
    (run : burnFromEntry.circuit.run ctx env = .ok values) :
    ∃ (one two : Nat × Nat) (amount scalar : Nat),
      env.lookup "spenderC1" = some (.jubjubPoint one.1 one.2) ∧
      env.lookup "spenderC2" = some (.jubjubPoint two.1 two.2) ∧
      env.lookup "$helper18" = some (.uint (2 ^ 248 - 1) amount) ∧
      amount ≤ uint128Max ∧ scalar < Jubjub.scalarOrder ∧
      (encryptionScalarExpr "$helper11").eval ctx env = .ok scalar ∧
      model.base.decrypt scalar one two = model.base.encode amount := by
  have checks := constraints_drop _ 1 (constraints_run run)
  rw [opening_shape] at checks
  have checked := (constraint_cons checks).1
  rw [eval_wrap] at checked
  obtain ⟨base, steps, checkEval⟩ := bind_ok checked
  unfold openingCheck at checkEval
  obtain ⟨point, _, opened, encoded, rfl⟩ := point_eq_true (bool_eq_true checkEval)
  unfold openingSteps at steps
  obtain ⟨one, oneRead, steps⟩ := extendCons steps
  obtain ⟨two, twoRead, steps⟩ := extendCons steps
  obtain ⟨account, _, steps⟩ := extendCons steps
  obtain ⟨secret, secretRead, steps⟩ := extendCons steps
  obtain ⟨digest, _, steps⟩ := extendCons steps
  obtain ⟨scalar, derived, steps⟩ := extendCons steps
  obtain ⟨key, _, steps⟩ := extendCons steps
  obtain ⟨amount, amountRead, steps⟩ := extendCons steps
  obtain ⟨bounded, converted, steps⟩ := extendCons steps
  rw [extend] at steps
  cases steps
  obtain ⟨same, bound⟩ := narrow (amount := amount) rfl converted
  subst bounded
  obtain ⟨raw, _, reduced⟩ := scalar_ok derived
  have small : scalar < Jubjub.scalarOrder := by
    rw [reduced]
    exact Nat.mod_lt _ (by decide)
  have original := (scalar_lookup (env := env) (digest := digest) (by rfl) secretRead).symm.trans derived
  have equality := decrypt_equality model _ _ "$helper4" "$helper5" "$helper20" one two
    scalar amount small bound rfl rfl rfl rfl point opened encoded
  exact ⟨one, two, amount, scalar, ref_ok oneRead,
    by simpa [List.lookup_cons, Value.pack] using ref_ok twoRead,
    by simpa [List.lookup_cons] using ref_wide_ok amountRead,
    bound, small, original, equality⟩

theorem burnFrom_opening (model : TransferJubjubModel ctx G) (env values : EvalEnv)
    (one two : Nat × Nat) (amount scalar : Nat)
    (oneAt : env.lookup "spenderC1" = some (.jubjubPoint one.1 one.2))
    (twoAt : env.lookup "spenderC2" = some (.jubjubPoint two.1 two.2))
    (amountAt : env.lookup "$helper18" = some (.uint (2 ^ 248 - 1) amount))
    (derived : (encryptionScalarExpr "$helper11").eval ctx env = .ok scalar)
    (run : burnFromEntry.circuit.run ctx env = .ok values) :
    model.base.decrypt scalar one two = model.base.encode amount := by
  obtain ⟨a, b, value, secret, aAt, bAt, valueAt, _, _, source, result⟩ :=
    burnFrom_opening_inputs model env values run
  have first : a = one := by
    simpa [Prod.ext_iff] using Option.some.inj (aAt.symm.trans oneAt)
  have second : b = two := by
    simpa [Prod.ext_iff] using Option.some.inj (bAt.symm.trans twoAt)
  cases Option.some.inj (valueAt.symm.trans amountAt)
  cases Except.ok.inj (source.symm.trans derived)
  exact first ▸ second ▸ result

end OpenZeppelinPort.ConfidentialTokenBurnFrom
