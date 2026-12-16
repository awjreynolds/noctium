import proofs.ConfidentialTokenMintNativeMeaning
import proofs.ConfidentialTokenMintNativeBridge
import proofs.ConfidentialTokenMintRun

namespace OpenZeppelinPort.ConfidentialTokenMintAgreement

open Noctium Noctium.Verification NativeRelation NativeState
open ConfidentialTokenMintSupply ConfidentialTokenMintRelation
open ConfidentialTokenMintNativeSupply ConfidentialTokenMintNativeImpact
open ConfidentialTokenMintNativeMeaning

/-- Given a successful source circuit and guarded prefix, use an arbitrary
full native assignment to finish the actual source entrypoint. The binding
to the committed amount, entering supply and post-prefix VM root is explicit.
No source supply success, candidate sum or transcript suffix is assumed. -/
theorem finish_from_native {zkir impact : ArtifactBytes.Bytes}
    (zkirOk : ConfidentialTokenMintNativeMeaning.check zkir = Bool.true)
    (impactOk : checkImpact impact = Bool.true)
    {p : MintProgram} (decoded : decode (ArtifactBytes.tree zkir) = .ok p)
    {ctx : EvalContext} {hash : Hash} {w : Witness} {args : List Scalar}
    {streams : InputStreams} {groups : List (List Scalar)}
    (sat : Satisfies ctx hash p w args streams groups)
    (env outputs prefEnv : EvalEnv) (state prefState : LedgerState)
    (disclosure : Disclosure.entrypoint mintEntry = .ok ())
    (circuit : mintEntry.circuit.run ctx env = .ok outputs)
    (prefixRun : runMintPrefix (mintEffectContext ctx) (outputs ++ env)
      (mintInitial state) = .ok (prefEnv, prefState))
    (supplyCell : state.cells.lookup "totalSupply" =
      some (.uint uint128Max (w.native "%input_oldSupply").val))
    (amount : env.lookup "value" = some (.uint uint128Max (w.native "%input_value").val))
    (slots : List Slot) (stack : List Node) (reads : List Cell)
    (found : slots[6]? = some (.cell (field (w.native "%input_oldSupply")))) :
    let old := w.native "%input_oldSupply"
    let total := old.val + (w.native "%input_value").val
    let ops := supplyOps old (scalar total)
    mintEntry.run ctx env state = .ok (outputs, supplyUpdatedState prefState total) ∧
      (w.native "%v137").val = total ∧ total ≤ uint128Max ∧
      (∃ earlier, earlier.length = 69 ∧ groups = earlier ++ NativeState.groups ops) ∧
      (∃ plan, (ArtifactBytes.parse impact).bind projectImpact = .ok plan ∧
        ImpactPlanAgreement.evaluatePlan 4 (mintEffectContext ctx)
          (("oldSupply", .uint uint128Max old.val) :: prefEnv)
          plan = some ops) ∧
      NativeState.Trace ops ⟨.vector slots :: stack, reads⟩
        (successor slots stack reads old (scalar total)) := by
  obtain ⟨_, program, hp, _, _, selected, layout⟩ :=
    ConfidentialTokenMintNativeMeaning.check_sound zkirOk
  rw [decoded] at hp
  cases Except.ok.inj hp
  have proj := supply_projection selected sat
  obtain ⟨_, _, _, _, sum, fits, _⟩ := supply_sound proj
  obtain ⟨supplyEq, valueEq⟩ := mint_prefix_preserves (mintEffectContext ctx)
    _ _ _ _ prefixRun
  have input := (mint_output_fresh ctx env outputs circuit "value" (by decide)).trans amount
  have effectModulus : (mintEffectContext ctx).modulus = Field.modulus := by
    simpa [mintEffectContext] using sat.modulus
  have targetUnbound : totalSupplyTargetUnbound (mintEffectContext ctx) := by
    simp [mintEffectContext, totalSupplyTargetUnbound]
  obtain ⟨plan, ops, parsed, evaluated, rfl, transcript, source, executed⟩ :=
    checked_supply_trace impactOk (mintEffectContext ctx) prefEnv prefState effectModulus
      (supplyEq.trans supplyCell) (valueEq.trans input) targetUnbound rfl proj
      slots stack reads found
  obtain ⟨earlier, size, endGroups⟩ := supply_transcript layout sat
  rw [transcript] at endGroups
  refine ⟨?_, sum, fits, ⟨earlier, size, endGroups⟩, ⟨plan, parsed, evaluated⟩, executed⟩
  have effects := mint_guarded_split (mintEffectContext ctx)
    (outputs ++ env) (mintInitial state)
  rw [prefixRun] at effects
  simp only [Except.bind, source] at effects
  unfold Entrypoint.run Entrypoint.evalReturns
  rw [mint_returns_empty, disclosure]
  simp only [Bind.bind, Except.bind, circuit]
  change (runMintEffects (mintEffectContext ctx) (outputs ++ env) (mintInitial state) >>= fun frame =>
    Except.ok (outputs ++ [], frame.2)) = _
  rw [effects, List.append_nil]
  rfl

end OpenZeppelinPort.ConfidentialTokenMintAgreement
