import proofs.ConfidentialTokenApproveMemoLedger
import proofs.ConfidentialTokenApproveMemoOutputs
import proofs.ConfidentialTokenApproveOperation
import proofs.ConfidentialTokenEscrowMemo

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenMintOracles (Laws)
open ConfidentialTokenBurnFrom (OwnerEscrow unshadowed)
open ConfidentialTokenEscrowMemo (MemoWitness memo_trace)

variable {G : Type} {ctx : EvalContext}

private theorem approved_value_field {env finalEnv : EvalEnv} {value : Nat}
    (request : env.lookup "value" = some (.uint uint128Max value))
    (trace : extend ctx approvalSteps env = .ok finalEnv) :
    finalEnv.lookup "$helper23" = some (.native value) := by
  have first := trace
  rw [show approvalSteps = ⟨"$helper2", .uint uint128Max, .ref "value"⟩ ::
    approvalSteps.drop 1 by with_unfolding_all rfl] at first
  obtain ⟨requested, input, rest⟩ := extendCons first
  have equal := (Value.uint.inj (Option.some.inj ((ref_ok input).symm.trans request))).2
  subst requested
  have stored : finalEnv.lookup "$helper2" = some (.uint uint128Max value) :=
    (unshadowed "$helper2" (by with_unfolding_all rfl) rest).trans rfl
  obtain ⟨_, _, work, before, after⟩ := interval 16
    [⟨"$helper23", .native, .cast .native (.ref "$helper2" : Expr (.uint uint128Max))⟩]
    (by with_unfolding_all rfl) trace
  obtain ⟨field, castRun, work⟩ := extendCons work
  rw [extend] at work
  cases work
  have same := valueCast castRun ((before "$helper2" (by with_unfolding_all rfl)).trans stored)
  subst field
  exact (after "$helper23" (by with_unfolding_all rfl)).trans rfl

private theorem approved_memo_trace (laws : Laws ctx) {env finalEnv : EvalEnv} {pk : Nat × Nat}
    (key : finalEnv.lookup "$helper15" = some (.jubjubPoint pk.1 pk.2))
    (trace : extend ctx approvalSteps env = .ok finalEnv) :
    ∃ p pad, finalEnv.lookup "$helper39" = some (.jubjubPoint p.1 p.2) ∧
      finalEnv.lookup "$helper42" = some (.native pad) ∧ MemoWitness ctx pk p pad := by
  obtain ⟨_, _, work, before, after⟩ := interval 31
    (ConfidentialTokenEscrowMemo.memoSteps "$helper15" "$helper30" "$helper39"
      "$helper40" "$helper41" "$helper42") (by with_unfolding_all rfl) trace
  obtain ⟨p, pad, pointAt, maskAt, memoProof⟩ := memo_trace laws
    "$helper15" "$helper30" "$helper39" "$helper40" "$helper41" "$helper42"
    (by decide) ((before "$helper15" (by with_unfolding_all rfl)).trans key) work
  exact ⟨p, pad, (after "$helper39" (by with_unfolding_all rfl)).trans pointAt,
    (after "$helper42" (by with_unfolding_all rfl)).trans maskAt, memoProof⟩

/-- The memo and owner ciphertext written for the input pair carry the same
requested amount under the owner's registered key. -/
theorem approve_memo_agreement (model : MintJubjubModel ctx G) (laws : Laws ctx)
    (env outputs : EvalEnv) (state next : LedgerState)
    (run : approveEntry.run ctx env state = .ok (outputs, next)) :
    ∃ owner spender value secret pk p pad cipher o1 o2,
      env.lookup "accountId" = some (.bytes 32 owner) ∧
      env.lookup "spender" = some (.bytes 32 spender) ∧
      env.lookup "value" = some (.uint uint128Max value) ∧ value ≤ uint128Max ∧
      OwnerRegistration ctx state owner secret ∧ secret < Jubjub.scalarOrder ∧
      ctx.jubjub.mulGenerator secret = .ok pk ∧ model.point pk = model.encode secret ∧
      OwnerMemo next owner spender p cipher ∧ MemoWitness ctx pk p pad ∧
      cipher = (value + pad) % ctx.modulus ∧ OwnerEscrow next owner spender o1 o2 ∧
      model.decrypt secret o1 o2 = model.encode value := by
  obtain ⟨owner, spender, value, pk, _, secret, _, _, o1, o2, entries, ownerAt, spenderAt,
    request, bound, keys, registered, _, small, generated, matchesKey, ⟨finalEnv, trace, scalarAt⟩,
    _, written, opens, _, _⟩ := approve_establishes_agreement model env outputs state next run
  obtain ⟨values, _, _, circuit, _⟩ := approve_checks_from_run ctx env outputs state next run
  obtain ⟨computed, scalar, key, stored, _, gen, _⟩ :=
    approval_owner_key_exists model env finalEnv trace
  have sameScalar := Value.jubjubScalar.inj (Option.some.inj (stored.symm.trans scalarAt))
  subst scalar
  have sameKey := Except.ok.inj (gen.symm.trans generated)
  subst computed
  obtain ⟨p, pad, pointAt, maskAt, memoProof⟩ := approved_memo_trace laws key trace
  obtain ⟨x, y, amount⟩ := approval_memo_outputs ctx env values finalEnv p value pad
    circuit trace pointAt (approved_value_field request trace) maskAt
  have memo := approve_written_memo ctx env values outputs state next owner spender p
    ((value + pad) % ctx.modulus) ownerAt spenderAt x y amount circuit run
  exact ⟨owner, spender, value, secret, pk, p, pad, _, o1, o2, ownerAt, spenderAt, request,
    bound, ⟨entries, pk, keys, registered, generated⟩, small, generated, matchesKey, memo,
    memoProof, rfl, written, opens⟩

end OpenZeppelinPort.ConfidentialTokenApprove
