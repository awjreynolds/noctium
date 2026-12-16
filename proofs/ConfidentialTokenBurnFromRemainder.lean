import proofs.ConfidentialTokenBurnFromDecrypt

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation TransferTrace
open ConfidentialTokenMintBalanceConstruction (extend_append)

private def secretSteps : List Step := [
  ⟨"$helper12", .bytes 32, .ref "$helper11"⟩,
  ⟨"$helper13", .bytes 32, .persistentHash32 (.ref "$helper10")⟩,
  ⟨"$helper14", .jubjubScalar, encryptionScalarExpr "$helper12"⟩]

private def finalCheck : List Step := [
  ⟨"$helper39", .jubjubPoint, decryptExpr "$helper30" "$helper31"⟩,
  ⟨"$helper40", .jubjubPoint, encodingExpr "$helper23"⟩]

private def samePoints : Expr .bool :=
  .eq (.eq (.ref "$helper39" : Expr .jubjubPoint) (.ref "$helper40")) (.bool Bool.true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem remainder_shape :
    limitSteps = limitSteps.take 10 ++ (secretSteps ++
      ((limitSteps.drop 13).take 19 ++ finalCheck)) ∧ limitTail = samePoints := by
  constructor <;> with_unfolding_all rfl

private theorem checked_points {ctx : EvalContext} {env : EvalEnv}
    {p : Nat × Nat} (run : (decryptExpr "$helper30" "$helper31").eval ctx env = .ok p) :
    ∃ one two : Nat × Nat,
      env.lookup "$helper30" = some (.jubjubPoint one.1 one.2) ∧
      env.lookup "$helper31" = some (.jubjubPoint two.1 two.2) := by
  unfold decryptExpr at run
  obtain ⟨q, _, qRead, negRead, _⟩ := add_ok run
  obtain ⟨_, mulRead, _⟩ := neg_ok negRead
  obtain ⟨r, _, rRead, _, _⟩ := mul_ok mulRead
  exact ⟨r, q, ref_ok rRead, ref_ok qRead⟩

variable {G : Type} {ctx : EvalContext}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
/-- Decryption of the computed spender points gives the checked remainder
under the key derived from the original encryption input. -/
theorem burnFrom_remainder (model : TransferJubjubModel ctx G)
    (env finalEnv : EvalEnv) (scalar remaining : Nat)
    (derived : (encryptionScalarExpr "$helper11").eval ctx env = .ok scalar)
    (bound : remaining ≤ uint128Max)
    (trace : extend ctx limitSteps env = .ok finalEnv)
    (stored : finalEnv.lookup "$helper23" = some (.uint uint128Max remaining))
    (satisfied : limitTail.eval ctx finalEnv = .ok Bool.true) :
    ∃ one two : Nat × Nat,
      finalEnv.lookup "$helper30" = some (.jubjubPoint one.1 one.2) ∧
      finalEnv.lookup "$helper31" = some (.jubjubPoint two.1 two.2) ∧
      model.base.decrypt scalar one two = model.base.encode remaining := by
  rw [remainder_shape.1, extend_append] at trace
  obtain ⟨base, before, trace⟩ := bind_ok trace
  rw [extend_append] at trace
  obtain ⟨keyEnv, secretRun, trace⟩ := bind_ok trace
  rw [extend_append] at trace
  obtain ⟨pointsEnv, middle, endRun⟩ := bind_ok trace
  have sameInput := unshadowed "$helper11" (by with_unfolding_all rfl) before
  unfold secretSteps at secretRun
  obtain ⟨secret, href, secretRun⟩ := extendCons secretRun
  obtain ⟨digest, _, secretRun⟩ := extendCons secretRun
  obtain ⟨k, kEval, secretRun⟩ := extendCons secretRun
  have same := (scalar_lookup (digest := digest) sameInput href).symm.trans kEval
  cases Except.ok.inj (derived.symm.trans same)
  obtain ⟨n, _, reduced⟩ := scalar_ok derived
  have small : scalar < Jubjub.scalarOrder := by
    rw [reduced]; exact Nat.mod_lt _ (by decide)
  have keyAt : pointsEnv.lookup "$helper14" = some (.jubjubScalar scalar) := by
    rw [unshadowed "$helper14" (by with_unfolding_all rfl) middle]
    cases secretRun
    rfl
  unfold finalCheck at endRun
  obtain ⟨p, decrypted, endRun⟩ := extendCons endRun
  obtain ⟨q, encoded, endRun⟩ := extendCons endRun
  rw [extend] at endRun
  cases endRun
  rw [remainder_shape.2] at satisfied
  unfold samePoints at satisfied
  obtain ⟨x, y, hx, hy, eq⟩ := point_eq_true (bool_eq_true satisfied)
  have xp : x = p := refPoint hx rfl
  have yq : y = q := refPoint hy rfl
  subst x y q
  obtain ⟨one, two, fstAt, sndAt⟩ := checked_points decrypted
  refine ⟨one, two, ?_, ?_, ?_⟩
  · exact fstAt
  · exact sndAt
  · exact decrypt_equality model pointsEnv (("$helper39", Value.pack .jubjubPoint p) :: pointsEnv)
      "$helper30" "$helper31" "$helper23"
      one two scalar remaining small bound fstAt sndAt keyAt stored p decrypted encoded

end OpenZeppelinPort.ConfidentialTokenBurnFrom
