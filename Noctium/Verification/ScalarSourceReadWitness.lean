import Noctium.Verification.ScalarCellReadDecoding
import Noctium.Verification.ScalarGuardedReadAdmission
import Noctium.Verification.ScalarSourceReadTape
import Noctium.Verification.ScalarLedgerWitnessSource

namespace Noctium.Verification.ScalarSourceReadWitness

open Backend NativeRelation
open GenericStateCheckedReadTrace (readMetadata)
open ScalarGuardedPlanAdmission (ScalarEffect)
open ScalarCellWitnessReadSeed (seedReadValues)

private def entryEffectContext (ctx : EvalContext) (entry : Entrypoint) : EvalContext :=
  {({ctx with pagedBindings := entry.pagedBindings}) with
    pagedBindingsV2 := entry.pagedBindingsV2}

private theorem forIn_agree_on {α β ε : Type} (items : List α) (current : β)
    (left right : α → β → Except ε (ForInStep β))
    (same : ∀ item ∈ items, ∀ frame, left item frame = right item frame) :
    forIn items current left = forIn items current right := by
  induction items generalizing current with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.forIn_cons, same head (by simp)]
    congr 1
    funext step
    cases step with
    | done frame => rfl
    | yield frame => exact ih frame (fun item member => same item (by simp [member]))

private def actualGuardedPreflightCallback (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) :
    (Effect × Nat) → PUnit → Except String (ForInStep PUnit) := fun item _ => do
  if (guards[item.2]?.getD none).isSome then
    match item.1 with
    | .beginPagedOpaqueV2 .. | .stagePagedOpaqueV2 .. | .finalizePagedOpaqueV2 .. =>
      throw "paged OpaqueBytes V2 effects cannot have scalar guards"
    | _ => pure ()
    if let some target := item.1.writeTarget then
      if ctx.pagedBindings.any (fun binding => binding.pages == target) then
        throw "guarded paged OpaqueBytes Map writes unsupported"
  pure (.yield ())

private def actualGuardedPreflight (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (items : List (Effect × Nat)) :
    Except String PUnit :=
  forIn items PUnit.unit (actualGuardedPreflightCallback ctx guards)

private theorem actualGuardedPreflightCallback_eq_pageWriteCallback (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (item : Effect × Nat)
    (scope : GenericStateCheckedReadTrace.GuardedScalarReadEffect
      (guards[item.2]?.getD none) item.1) :
    actualGuardedPreflightCallback ctx guards item PUnit.unit =
      GuardedSourceEffects.guardedPageWritePreflightCallback ctx guards item PUnit.unit := by
  rcases item with ⟨effect, index⟩
  have admitted := scope
  generalize gateAt : guards[index]?.getD none = gate at admitted ⊢
  cases admitted with
  | unguarded scalar =>
    cases scalar <;>
      simp [actualGuardedPreflightCallback,
        GuardedSourceEffects.guardedPageWritePreflightCallback,
        gateAt, Effect.writeTarget, Bind.bind, Except.bind, Pure.pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw]
  | require condition required =>
    simp [actualGuardedPreflightCallback,
      GuardedSourceEffects.guardedPageWritePreflightCallback,
      gateAt, Effect.writeTarget, Bind.bind, Except.bind, Pure.pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw]
  | readCell condition name destination ty =>
    simp [actualGuardedPreflightCallback,
      GuardedSourceEffects.guardedPageWritePreflightCallback,
      gateAt, Effect.writeTarget, Bind.bind, Except.bind, Pure.pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw]
  | readMap condition name destination keyTy valueTy key =>
    simp [actualGuardedPreflightCallback,
      GuardedSourceEffects.guardedPageWritePreflightCallback,
      gateAt, Effect.writeTarget, Bind.bind, Except.bind, Pure.pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw]
  | writeCell condition name ty value =>
    simp [actualGuardedPreflightCallback,
      GuardedSourceEffects.guardedPageWritePreflightCallback,
      gateAt, Effect.writeTarget, Bind.bind, Except.bind, Pure.pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw]
  | writeMap condition name keyTy valueTy key value =>
    simp [actualGuardedPreflightCallback,
      GuardedSourceEffects.guardedPageWritePreflightCallback,
      gateAt, Effect.writeTarget, Bind.bind, Except.bind, Pure.pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw]

private theorem actualGuardedPreflight_eq_pageWritePreflight (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (items : List (Effect × Nat))
    (scope : GenericStateCheckedReadTrace.GuardedScalarReadEffects guards items) :
    actualGuardedPreflight ctx guards items =
      GuardedSourceEffects.guardedPageWritePreflight ctx guards items := by
  unfold actualGuardedPreflight GuardedSourceEffects.guardedPageWritePreflight
  apply forIn_agree_on
  intro item member unit
  cases unit
  exact actualGuardedPreflightCallback_eq_pageWriteCallback ctx guards item
    (scope item member)

private theorem guardedPageWritePreflight_of_run_success (ctx : EvalContext)
    (effects : List Effect) (guards : List (Option (Expr .bool)))
    (env : EvalEnv) (state : LedgerState) (final : EvalEnv × LedgerState)
    (scope : GenericStateCheckedReadTrace.GuardedScalarReadEffects guards effects.zipIdx)
    (success : runEffectsWithGuardsAndEnv ctx effects guards env state = .ok final) :
    GuardedSourceEffects.guardedPageWritePreflight ctx guards (effects.zipIdx) = .ok () := by
  by_cases metadataValid : guards.isEmpty ∨ guards.length = effects.length
  · have valid : (guards.isEmpty || guards.length == effects.length) = true := by
      rcases metadataValid with empty | lengths
      · simp [empty]
      · simp [lengths]
    have success' := success
    unfold runEffectsWithGuardsAndEnv at success'
    change (do
      unless guards.isEmpty || guards.length == effects.length do
        throw "effect guard metadata length mismatch"
      let _ ← actualGuardedPreflight ctx guards effects.zipIdx
      if guards.all Option.isNone then
        runEffectsWithEnv ctx effects env state
      else
        (show Except String (EvalEnv × LedgerState) from _)) = .ok final at success'
    rw [valid] at success'
    cases preflight : actualGuardedPreflight ctx guards effects.zipIdx with
    | error message => simp [preflight, Bind.bind, Except.bind] at success'
    | ok unit =>
      cases unit
      have pagePreflight := actualGuardedPreflight_eq_pageWritePreflight ctx guards
        effects.zipIdx scope
      rw [pagePreflight] at preflight
      exact preflight
  · have success' := success
    unfold runEffectsWithGuardsAndEnv at success'
    have invalid : (guards.isEmpty || guards.length == effects.length) = false := by
      have notEmpty : guards.isEmpty = false := by
        cases h : guards.isEmpty with
        | false => rfl
        | true => exact False.elim (metadataValid (Or.inl h))
      have notLength : guards.length ≠ effects.length := by
        intro lengths
        exact metadataValid (Or.inr lengths)
      simp [notEmpty, notLength]
    rw [invalid] at success'
    simp [Bind.bind, Except.bind, throw] at success'

private theorem guardedPageWritePreflight_of_fold_success (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (items : List (Effect × Nat))
    (initial final : SourceEffects.Frame)
    (scope : GenericStateCheckedReadTrace.GuardedScalarReadEffects guards items)
    (success : GuardedSourceEffects.fold ctx guards items initial = .ok final) :
    GuardedSourceEffects.guardedPageWritePreflight ctx guards items = .ok () := by
  induction items generalizing initial final with
  | nil => rfl
  | cons item rest ih =>
    rw [GuardedSourceEffects.fold_cons] at success
    have tailScope : GenericStateCheckedReadTrace.GuardedScalarReadEffects guards rest := by
      intro target member
      exact scope target (by simp [member])
    cases stepSuccess : GuardedSourceEffects.step ctx
        (guards[item.2]?.getD none) item.1 initial with
    | error message => simp [stepSuccess, Except.bind] at success
    | ok middle =>
      have restSuccess : GuardedSourceEffects.fold ctx guards rest middle = .ok final := by
        simpa [stepSuccess, Except.bind] using success
      have tailPreflight := ih (initial := middle) (final := final) tailScope restSuccess
      have tailSafe := GuardedSourceEffects.guardedPageWritePreflight_ok_implies_targetSafe
        ctx guards rest tailPreflight
      have headPreflight : GuardedSourceEffects.guardedPageWritePreflight ctx
          [guards[item.2]?.getD none] [(item.1, 0)] = .ok () := by
        exact guardedPageWritePreflight_of_run_success ctx [item.1]
          [guards[item.2]?.getD none] initial.1 initial.2 middle
          (by
            intro candidate member
            have candidateEq : candidate = (item.1, 0) := by simpa using member
            cases candidateEq
            exact scope item (by simp))
          (by simpa [GuardedSourceEffects.step] using stepSuccess)
      have headSafe := GuardedSourceEffects.guardedPageWritePreflight_ok_implies_targetSafe
        ctx [guards[item.2]?.getD none] [(item.1, 0)] headPreflight
      have targetsSafe : GuardedSourceEffects.GuardedPageWritePreflightTargetSafe
          ctx guards (item :: rest) := by
        intro candidate member active
        rcases List.mem_cons.mp member with same | later
        · cases same
          exact headSafe (item.1, 0) (by simp) (by simpa using active)
        · exact tailSafe candidate later active
      exact GuardedSourceEffects.guardedPageWritePreflight_ok_of_targetSafe
        ctx guards (item :: rest) targetsSafe

/-- A successful source call exposes the guarded fold scheduled by its
accepted plan, using the entrypoint's reset frame and actual circuit outputs. -/
theorem accepted_entrypoint_source_fold (state : List StateDecl) (entry : Entrypoint)
    (plan : Impact.Plan) (ctx : EvalContext) (values result : EvalEnv)
    (initial next : LedgerState)
    (lowered : Impact.lower state (Passes.pruneEntrypoint entry) = .ok plan)
    (effects : ∀ effect ∈ entry.effects, ScalarEffect state effect)
    (success : entry.run ctx values initial = .ok (result, next)) :
    ∃ outputs finalEnv returned,
      entry.circuit.run ctx values = .ok outputs ∧
      GuardedSourceEffects.fold (entryEffectContext ctx entry)
        entry.effectGuards entry.effects.zipIdx
        (outputs ++ values,
          {initial with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []}) =
        .ok (finalEnv, next) ∧
      entry.evalReturns (entryEffectContext ctx entry) finalEnv =
        .ok returned ∧ result = outputs ++ returned := by
  obtain ⟨outputs, finalEnv, returned, circuit, runEffects, returns, resultEq⟩ :=
    ScalarLedgerWitnessSource.entrypoint_run_steps ctx entry values result initial next success
  let ep := Passes.pruneEntrypoint entry
  have scope := ScalarGuardedActivityAdmission.lower_guarded_scalar_read_scope
    state ep plan lowered effects
  have guardMetadata := GenericStateEffectValidation.lower_guard_metadata_valid
    state ep plan lowered
  have entryScope : GenericStateCheckedReadTrace.GuardedScalarReadEffects
      entry.effectGuards entry.effects.zipIdx := by
    simpa [ep, Passes.pruneEntrypoint] using scope
  have pagePreflight := guardedPageWritePreflight_of_run_success
    (entryEffectContext ctx entry) entry.effects entry.effectGuards
    (outputs ++ values)
    {initial with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []}
    (finalEnv, next) entryScope runEffects
  have prunedPagePreflight :
      GuardedSourceEffects.guardedPageWritePreflight
        (entryEffectContext ctx ep) ep.effectGuards
          (ep.effects.zipIdx) = .ok () := by
    simpa [entryEffectContext, ep, Passes.pruneEntrypoint] using pagePreflight
  let frame : SourceEffects.Frame :=
    (outputs ++ values,
      {initial with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []})
  have exactFold := GuardedSourceEffects.runEffectsWithGuardsAndEnv_eq_fold
    (entryEffectContext ctx ep) ep.effects ep.effectGuards frame
    (by simpa using guardMetadata) scope prunedPagePreflight
  have runEffectsContext := runEffects
  change runEffectsWithGuardsAndEnv (entryEffectContext ctx entry)
      entry.effects entry.effectGuards frame.fst frame.snd = .ok (finalEnv, next)
    at runEffectsContext
  have folded := exactFold.symm.trans
    (by simpa [entryEffectContext, ep, Passes.pruneEntrypoint] using runEffectsContext)
  exact ⟨outputs, finalEnv, returned, circuit, folded, returns, resultEq⟩

/-- Seed the witness bindings for the accepted plan with the reads recorded
from source execution. The production descriptors fix the order and types.
Circuit inputs remain separate from the recorded ledger reads. -/
theorem lower_source_read_witness (state : List StateDecl) (ep : Entrypoint)
    (plan : Impact.Plan) (ctx : EvalContext) (inputs : Assignment)
    (initial final : SourceEffects.Frame) (records : List (Impact.Read × Scalar))
    (lowered : Impact.lower state ep = .ok plan)
    (effects : ∀ effect ∈ ep.effects, ScalarEffect state effect)
    (recorded : ScalarSourceReadTape.sourceReadInputsWithPagedMarkers
      (entryEffectContext ctx ep) ep.effectGuards ep.pagedBindings
      ep.effects.zipIdx (Impact.publicInputReadCount ep.circuit.inputs) initial =
        .ok (records, final)) :
    let reads := plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)
    runEffectsWithGuardsAndEnv (entryEffectContext ctx ep)
      ep.effects ep.effectGuards initial.1 initial.2 = .ok final ∧
    reads.map readMetadata = (records.map Prod.fst).map readMetadata ∧
    (∀ input ∈ ep.circuit.inputs,
      seedReadValues inputs records ("%input_" ++ input.name) = inputs ("%input_" ++ input.name)) ∧
    ∃ readValues,
      GenericStateInputValues.decodeReads reads (seedReadValues inputs records) = .ok readValues ∧
      readValues.map Prod.fst = records.map (fun record => record.1.name) ∧
      ∀ record ∈ records, ∃ support : ScalarNormalization.ScalarType record.1.ty,
        ScalarNormalization.Canonical record.1.ty
          (GenericStateInputValues.sourceValue support record.2) ∧
        readValues.lookup record.1.name =
          some (Value.pack record.1.ty (GenericStateInputValues.sourceValue support record.2)) := by
  let ordinal := Impact.publicInputReadCount ep.circuit.inputs
  let reads := plan.reads.drop ordinal
  let sourceCtx := entryEffectContext ctx ep
  have scope := ScalarGuardedActivityAdmission.lower_guarded_scalar_read_scope
    state ep plan lowered effects
  obtain ⟨folded, order, canonical⟩ := ScalarSourceReadTape.sourceReadInputsWithPagedMarkers_sound
    sourceCtx ep.effectGuards ep.pagedBindings ep.effects.zipIdx ordinal initial final records recorded
  have loweredOrder := ScalarEffectReadFacts.lower_postPublic_read_metadata
    state ep plan lowered scope
  obtain ⟨inputPlan, prefixAccepted, planMetadata⟩ := loweredOrder
  have inputReadCount := GenericStateAdmissionPrefix.publicInputPlan_readCount_from
    ep.circuit.inputs {pagedBindings := ep.pagedBindings} inputPlan rfl prefixAccepted
  have inputBindings : inputPlan.pagedBindings = ep.pagedBindings :=
    Impact.publicInputPlan_pagedBindings ep.circuit.inputs
      {pagedBindings := ep.pagedBindings} inputPlan prefixAccepted
  have planMarkerMetadata : reads.map readMetadata =
      (ScalarSourceReadTape.readChunksWithPagedMarkers ep.pagedBindings ep.effects
        ordinal).flatten := by
    dsimp [reads, ordinal]
    rw [planMetadata, inputReadCount, inputBindings]
  have sourceMarkerMetadata :
      (records.map Prod.fst).map readMetadata =
        (ScalarSourceReadTape.readChunksWithPagedMarkers ep.pagedBindings
          (ep.effects.zipIdx.map Prod.fst) ordinal).flatten := by
    exact order
  have metadata : reads.map readMetadata = (records.map Prod.fst).map readMetadata := by
    rw [planMarkerMetadata, sourceMarkerMetadata]
    simp only [List.zipIdx_map_fst]
  obtain ⟨_, fresh, distinct⟩ :=
    ScalarGuardedReadAdmission.lower_read_admission state ep plan lowered effects
  have unique : (reads.map (·.name)).Nodup :=
    List.nodup_iff_pairwise_ne.mpr
      (List.Pairwise.map (fun descriptor : Impact.Read => descriptor.name)
        (fun _ _ different => different) distinct)
  have preserved := ScalarCellWitnessReadSeed.seedReadValues_preserves_lowered_inputs
    inputs ep plan records metadata
    (fun descriptor present collision => fresh descriptor present (List.mem_append_left _ collision))
  have effectGuardsValid := GenericStateEffectValidation.lower_guard_metadata_valid state ep plan lowered
  have pagePreflight := guardedPageWritePreflight_of_fold_success
    sourceCtx ep.effectGuards ep.effects.zipIdx initial final scope folded
  rw [GuardedSourceEffects.runEffectsWithGuardsAndEnv_eq_fold sourceCtx ep.effects ep.effectGuards
    initial (by simpa using effectGuardsValid) scope pagePreflight]
  exact ⟨folded, metadata, preserved, ScalarCellReadDecoding.decode_seeded_source_cell_reads
    reads inputs records metadata canonical unique⟩

/-- A successful admitted source call supplies the witness's ordered read
values when the reached scalar read bindings are canonical. -/
theorem accepted_entrypoint_source_read_witness (state : List StateDecl) (entry : Entrypoint)
    (plan : Impact.Plan) (ctx : EvalContext) (inputs : Assignment) (values result : EvalEnv)
    (initial next : LedgerState)
    (lowered : Impact.lower state (Passes.pruneEntrypoint entry) = .ok plan)
    (effects : ∀ effect ∈ entry.effects, ScalarEffect state effect)
    (success : entry.run ctx values initial = .ok (result, next))
    (canonicalReads : ∀ outputs, entry.circuit.run ctx values = .ok outputs →
      ScalarSourceReadTape.sourceReadValuesCanonical
        (entryEffectContext ctx entry)
        entry.effectGuards entry.effects.zipIdx
        (outputs ++ values,
          {initial with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []})) :
    let cutoff := Impact.publicInputReadCount entry.circuit.inputs
    let reads := plan.reads.drop cutoff
    ∃ outputs finalEnv returned records readValues,
      entry.circuit.run ctx values = .ok outputs ∧
      entry.evalReturns (entryEffectContext ctx entry) finalEnv =
        .ok returned ∧ result = outputs ++ returned ∧
      ScalarSourceReadTape.sourceReadInputsWithPagedMarkers
        (entryEffectContext ctx entry)
        entry.effectGuards entry.pagedBindings entry.effects.zipIdx cutoff
        (outputs ++ values,
          {initial with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []}) =
        .ok (records, (finalEnv, next)) ∧
      reads.map readMetadata = (records.map Prod.fst).map readMetadata ∧
      (∀ input ∈ entry.circuit.inputs,
        seedReadValues inputs records ("%input_" ++ input.name) = inputs ("%input_" ++ input.name)) ∧
      GenericStateInputValues.decodeReads reads (seedReadValues inputs records) = .ok readValues ∧
      readValues.map Prod.fst = records.map (fun record => record.1.name) := by
  obtain ⟨outputs, finalEnv, returned, circuit, folded, returns, resultEq⟩ :=
    accepted_entrypoint_source_fold state entry plan ctx values result initial next
      lowered effects success
  let ep := Passes.pruneEntrypoint entry
  let frame : SourceEffects.Frame :=
    (outputs ++ values,
      {initial with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []})
  have scope := ScalarGuardedActivityAdmission.lower_guarded_scalar_read_scope
    state ep plan lowered effects
  have reached := canonicalReads outputs circuit
  let sourceCtx := entryEffectContext ctx entry
  have pagePreflight := guardedPageWritePreflight_of_fold_success
    sourceCtx entry.effectGuards entry.effects.zipIdx frame (finalEnv, next)
    (by simpa [ep, Passes.pruneEntrypoint] using scope) folded
  obtain ⟨records, recorded, _, _⟩ :=
    ScalarSourceReadTape.sourceReadInputsWithPagedMarkers_complete sourceCtx
      entry.effectGuards entry.pagedBindings entry.effects.zipIdx
      (Impact.publicInputReadCount entry.circuit.inputs) frame (finalEnv, next)
      (by simpa [ep, Passes.pruneEntrypoint] using scope)
      (by simpa [ep, Passes.pruneEntrypoint] using folded) reached pagePreflight rfl
  have inputCutoff : Impact.publicInputReadCount
      (Passes.pruneCircuit entry.circuit).inputs =
      Impact.publicInputReadCount entry.circuit.inputs := by
    rfl
  obtain ⟨_, metadata, preserved, readValues, decoded, order, _⟩ :=
    lower_source_read_witness state ep plan
      sourceCtx inputs frame (finalEnv, next) records lowered effects
      (by simpa only [sourceCtx, entryEffectContext, ep, Passes.pruneEntrypoint, inputCutoff]
        using recorded)
  exact ⟨outputs, finalEnv, returned, records, readValues, circuit, returns, resultEq,
    recorded, metadata, preserved, decoded, order⟩

end Noctium.Verification.ScalarSourceReadWitness
