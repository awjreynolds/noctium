import proofs.ConfidentialTokenMintNativeImpact

namespace OpenZeppelinPort.ConfidentialTokenMintNativeBridge

open Noctium Noctium.Verification NativeRelation NativeState
open ConfidentialTokenMintSupply ConfidentialTokenMintNativeSupply
open ConfidentialTokenMintNativeImpact

/-! The two byte checks select the arithmetic rows and six final scalar
operations. The call amount and the two entering supply representations
are shared. Prefix execution and the rest of the native circuit are outside
this result. -/

private theorem decoded_call {bytes : ArtifactBytes.Bytes} {call : NativeRelationJson.ScalarCall}
    (checked : check bytes = Bool.true)
    (decoded : (ArtifactBytes.parse bytes).bind project = .ok call) :
    call = supplyCall := by
  obtain ⟨parsed, projected⟩ := check_sound checked
  rw [parsed] at decoded
  exact Except.ok.inj (decoded.symm.trans projected)

/-- Every satisfying assignment to the decoded supply projection fixes the
source successor and the complete aligned read and write transcript of the
decoded Impact suffix. No source success or witness construction is assumed. -/
theorem checked_pair_sound {zkir impact : ArtifactBytes.Bytes}
    (zkirOk : check zkir = Bool.true) (impactOk : checkImpact impact = Bool.true)
    {call : NativeRelationJson.ScalarCall} {plan : Lean.Json}
    (callDecoded : (ArtifactBytes.parse zkir).bind project = .ok call)
    (planDecoded : (ArtifactBytes.parse impact).bind projectImpact = .ok plan)
    {hash : Hash} {old value : Scalar} {w : Assignment} {publicGroups : List (List Scalar)}
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max old.val))
    (amount : env.lookup "value" = some (.uint uint128Max value.val))
    (targetUnbound : totalSupplyTargetUnbound ctx)
    (bound : w "%input_value" = value)
    (sat : CircuitSatisfies hash call.body ⟨[old], []⟩ w publicGroups)
    (slots : List Slot) (stack : List Node) (reads : List Cell)
    (found : slots[6]? = some (.cell (field old))) :
    let afterRead := ("oldSupply", Value.uint uint128Max old.val) :: env
    let total := old.val + value.val
    let ops := supplyOps old (scalar total)
    ImpactPlanAgreement.evaluatePlan 4 ctx afterRead plan = some ops ∧
      publicGroups = NativeState.groups ops ∧
      runEffectsWithEnv ctx mintSupplySuffix env state =
        .ok (afterRead, supplyUpdatedState state total) ∧
      NativeState.Trace ops ⟨.vector slots :: stack, reads⟩
        (successor slots stack reads old (scalar total)) := by
  rw [decoded_call zkirOk callDecoded] at sat
  obtain ⟨actual, ops, parsed, evaluated, rfl, transcript, source, executed⟩ :=
    checked_supply_trace impactOk ctx env state modulus supplyCell amount targetUnbound bound sat
      slots stack reads found
  have same := Except.ok.inj (parsed.symm.trans planDecoded)
  subst actual
  exact ⟨evaluated, transcript, source, executed⟩

/-- For admitted inputs, a source suffix succeeds exactly when both decoded
artifacts agree on the transcript and the VM succeeds. This includes rejection
of overflow at the final narrowing cast. -/
theorem checked_pair_equivalence {zkir impact : ArtifactBytes.Bytes}
    (zkirOk : check zkir = Bool.true) (impactOk : checkImpact impact = Bool.true)
    (hash : Hash) (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (old value : Scalar)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max old.val))
    (amount : env.lookup "value" = some (.uint uint128Max value.val))
    (targetUnbound : totalSupplyTargetUnbound ctx)
    (oldBound : old.val ≤ uint128Max) (valueBound : value.val ≤ uint128Max)
    (slots : List Slot) (stack : List Node) (reads : List Cell)
    (found : slots[6]? = some (.cell (field old))) :
    let afterRead := ("oldSupply", Value.uint uint128Max old.val) :: env
    ∃ call plan, (ArtifactBytes.parse zkir).bind project = .ok call ∧
      (ArtifactBytes.parse impact).bind projectImpact = .ok plan ∧
      ((∃ result, runEffectsWithEnv ctx mintSupplySuffix env state = .ok result) ↔
        ∃ w ops, w "%input_value" = value ∧
          CircuitSatisfies hash call.body ⟨[old], []⟩ w (NativeState.groups ops) ∧
          ImpactPlanAgreement.evaluatePlan 4 ctx afterRead plan = some ops ∧
          NativeState.Trace ops ⟨.vector slots :: stack, reads⟩
            (successor slots stack reads old (scalar (old.val + value.val)))) := by
  obtain ⟨call, callDecoded, equivalent⟩ := checked_supply_equivalence zkirOk hash ctx env state
    old value modulus supplyCell amount targetUnbound oldBound valueBound
  obtain ⟨plan, planDecoded, _⟩ := check_impact_sound impactOk
  refine ⟨call, plan, callDecoded, planDecoded, ?_⟩
  constructor
  · intro accepted
    obtain ⟨w, publicGroups, bound, sat⟩ := equivalent.mp accepted
    obtain ⟨evaluated, transcript, _, executed⟩ := checked_pair_sound zkirOk impactOk
      callDecoded planDecoded ctx env state modulus supplyCell amount targetUnbound bound sat
      slots stack reads found
    rw [transcript] at sat
    exact ⟨w, _, bound, sat, evaluated, executed⟩
  · rintro ⟨w, ops, bound, sat, _, _⟩
    exact equivalent.mpr ⟨w, _, bound, sat⟩

end OpenZeppelinPort.ConfidentialTokenMintNativeBridge
