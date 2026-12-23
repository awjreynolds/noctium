import Noctium.Verification.GenericStateLedgerAllocation
import Noctium.Verification.GuardedReadDefaultSemantics
import Noctium.Verification.ShippedGuarded
import Noctium.Verification.ShippedGuardedEffects
import Noctium.Verification.ShippedGuardedRows

/-! Witness construction for shipped artifacts whose effects run under guards.
A successful source call gives an assignment that satisfies every ordinary row
of the artifact and names the VM run of the effects that were active. -/

namespace Noctium.Verification.ShippedGuardedWitness

open Lean Backend NativeRelation ScalarNormalization
open GenericStateCheckedReadTrace
open GenericStateEffectValidation (effectTypeBindings initialEffectTypeEnv)
open GuardedImpactTranscript (ordinaryHolds)
open GuardedReadDefaultSemantics
open NativeRelationJson (validIdentifier)
open ScalarCellWitnessReadSeed (seedReadValues)
open ScalarGuardedPlanAdmission (ScalarEffect)
open ScalarWitnessConstruction
open ShippedGuarded (planOperations)
open ShippedGuardedEffects (GuardMeaning)
open ShippedRewrites (defaultRewrites rewrittenRows)

/-- Every raw input name that the relation gives to a circuit input or a
ledger read is a valid 3.2.1 identifier. It depends only on the program. -/
def ValidNames (ep : Entrypoint) (plan : Impact.Plan) : Prop :=
  (∀ input ∈ ep.circuit.inputs, validIdentifier ("%input_" ++ input.name) = _root_.Bool.true) ∧
  ∀ descriptor ∈ plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs),
    validIdentifier ("%input_" ++ descriptor.name) = _root_.Bool.true

private theorem scalarType_unique {ty : Ty} (left right : ScalarType ty) : left = right := by
  cases left <;> cases right <;> rfl

private theorem default_valid {types : TypeEnv} {name : String} {ty : Ty} {guard : Expr .bool}
    (scalarType : ScalarType ty) {candidate : ty.Denote} (canonical : Canonical ty candidate)
    (declared : types.lookup name = some ty)
    (guardValid : guard.validate Capabilities.crypto types = .ok ()) :
    (inactiveReadDefaultConstraint name guard scalarType).validate Capabilities.crypto types =
      .ok () := by
  cases scalarType with
  | native | bool =>
    simp only [inactiveReadDefaultConstraint, scalarDefaultExpr, Expr.validate, declared,
      guardValid]
    rfl
  | uint maximum =>
    have bounded : maximum ≤ ScalarPolicy.maxUint := canonical.2.1
    have fits : maximum < Capabilities.crypto.nativeModulus :=
      Nat.lt_of_le_of_lt bounded (by decide)
    have typeValid : (Ty.uint maximum).validate Capabilities.crypto = .ok () := by
      simp only [Ty.validate, Ty.scalarKind, ScalarPolicy.validate, bounded, fits, ite_true]
      rfl
    have same : (Ty.uint maximum == Ty.uint maximum) = _root_.Bool.true := by
      change (maximum == maximum) = _root_.Bool.true
      simp
    simp only [inactiveReadDefaultConstraint, scalarDefaultExpr, Expr.validate, declared,
      guardValid, typeValid, same, Nat.zero_le, ite_true]
    rfl

private theorem default_holds {ctx : EvalContext} {complete : EvalEnv} {name : String} {ty : Ty}
    {guard : Expr .bool} (scalarType : ScalarType ty) {candidate : ty.Denote}
    (lookup : complete.lookup name = some (Value.pack ty candidate))
    (canonical : Canonical ty candidate) (modulus : ctx.modulus = Field.modulus)
    {active : _root_.Bool}
    (evaluated : guard.eval ctx complete = .ok active)
    (skipped : active = _root_.Bool.false → candidate = scalarDefaultValue scalarType) :
    (inactiveReadDefaultConstraint name guard scalarType).eval ctx complete =
      .ok _root_.Bool.true := by
  cases active with
  | «false» =>
    obtain ⟨result, same, meaning⟩ := inactiveReadDefaultConstraint_eval ctx complete name guard
      scalarType candidate lookup canonical modulus evaluated
    rw [same, meaning.mpr (skipped rfl)]
  | «true» =>
    have found := GenericStateReadCellEvaluation.canonical_ref_eval ctx complete name ty candidate
      lookup modulus canonical
    have modulusPos : 0 < Field.modulus := by decide
    cases scalarType with
    | native =>
      simp only [inactiveReadDefaultConstraint, scalarDefaultExpr, Expr.eval, evaluated, found,
        modulus, modulusPos, ite_true]
      change Except.ok (candidate == candidate) = _
      simp
    | bool =>
      simp only [inactiveReadDefaultConstraint, scalarDefaultExpr, Expr.eval, evaluated, found]
      change Except.ok (candidate == candidate) = _
      simp
    | uint maximum =>
      have bounded : maximum ≤ ScalarPolicy.maxUint := canonical.2.1
      simp only [inactiveReadDefaultConstraint, scalarDefaultExpr, Expr.eval, evaluated, found,
        canonical_eq, modulus, modulusPos, bounded, Nat.zero_le]
      change Except.ok (candidate == candidate) = _
      simp

private theorem guard_used (state : List StateDecl) (ep : Entrypoint) (plan : Impact.Plan)
    (planAccepted : Impact.lower state ep = .ok plan) {guard : Expr .bool}
    (listed : some guard ∈ ep.effectGuards) :
    ∃ item ∈ ep.effects.zipIdx, ep.effectGuardAt item.2 = some guard := by
  obtain ⟨index, inside, found⟩ := List.mem_iff_getElem.mp listed
  have lengths := GenericStateEffectValidation.lower_guard_metadata_valid state ep plan
    planAccepted
  have fits : index < ep.effects.length := by
    simp only [Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq] at lengths
    rcases lengths with empty | same
    · simp [empty] at inside
    · omega
  refine ⟨(ep.effects[index], index), ?_, ?_⟩
  · exact List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem fits)
  · simp [Entrypoint.effectGuardAt, List.getElem?_eq_getElem inside, found]

private theorem mapM_source {α β : Type} {evaluate : α → Except String β}
    {items : List α} {results : List β} (accepted : items.mapM evaluate = .ok results) :
    ∀ result ∈ results, ∃ item ∈ items, evaluate item = .ok result := by
  induction items generalizing results with
  | nil => cases accepted; simp
  | cons first rest ih =>
    rw [List.mapM_cons] at accepted
    cases head : evaluate first with
    | error message => simp [head, Bind.bind, Except.bind] at accepted
    | ok value =>
      cases tail : rest.mapM evaluate with
      | error message => simp [head, tail, Bind.bind, Except.bind] at accepted
      | ok later =>
        have shape : results = value :: later := by
          simpa [head, tail, Bind.bind, Except.bind, Pure.pure, Except.pure] using accepted.symm
        subst results
        intro result inside
        rcases List.mem_cons.mp inside with rfl | inside
        · exact ⟨first, List.mem_cons_self, head⟩
        · obtain ⟨item, listed, same⟩ := ih tail result inside
          exact ⟨item, List.mem_cons_of_mem _ listed, same⟩

/-- Every row the default rewrites keep was already in the rows they read. -/
private theorem rewrittenRows_sublist (rows : Array Json) :
    (rewrittenRows rows).toList.Sublist rows.toList :=
  (RangeDedup.removeDuplicateAssertions_sublist _).trans (RangeDedup.sublist rows)

/-- The facts about seeded reads that `guarded_body_complete` asks for. -/
private theorem read_facts (state : List StateDecl) (ep : Entrypoint) (plan : Impact.Plan)
    (ctx : EvalContext) (complete readValues base : EvalEnv) (seed : NativeRelation.Assignment)
    (records : List (Impact.Read × Scalar))
    (planAccepted : Impact.lower state ep = .ok plan)
    (effects : ∀ effect ∈ ep.effects, ScalarEffect state effect)
    (modulus : ctx.modulus = Field.modulus)
    (shape : complete = base ++ readValues)
    (fresh : ∀ descriptor ∈ plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs),
      base.lookup descriptor.name = none)
    (decoded : GenericStateInputValues.decodeReads
      (plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)) seed = .ok readValues)
    (names : ∀ descriptor ∈ plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs),
      validIdentifier ("%input_" ++ descriptor.name) = _root_.Bool.true)
    (seeded : ∀ descriptor ∈ plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs),
      ∃ (value : descriptor.ty.Denote) (scalarType : ScalarType descriptor.ty),
        Canonical descriptor.ty value ∧
        seed ("%input_" ++ descriptor.name) = scalar (number scalarType value))
    (recorded : ∀ record ∈ records, seed ("%input_" ++ record.1.name) = record.2)
    (meanings : ∀ descriptor ∈ plan.reads.drop
        (Impact.publicInputReadCount ep.circuit.inputs),
      GuardMeaning ctx complete Capabilities.crypto (plan.typeEnvironment ep) records
        descriptor.guard [readMetadata descriptor]) :
    ∀ descriptor ∈ plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs),
      descriptor.components = [] ∧
      validIdentifier ("%input_" ++ descriptor.name) = _root_.Bool.true ∧
      (∃ (value : descriptor.ty.Denote) (scalarType : ScalarType descriptor.ty),
        Canonical descriptor.ty value ∧
        seed ("%input_" ++ descriptor.name) = scalar (number scalarType value)) ∧
      (∀ guard, descriptor.guard = some guard →
        guard.validate Capabilities.crypto (plan.typeEnvironment ep) = .ok () ∧
        ∃ active, guard.eval ctx complete = .ok active) ∧
      ∀ condition ∈ descriptor.inactiveDefaultConstraints,
        condition.validate Capabilities.crypto (plan.typeEnvironment ep) = .ok () ∧
        condition.eval ctx complete = .ok _root_.Bool.true := by
  obtain ⟨plain, _, distinct⟩ :=
    ScalarGuardedReadAdmission.lower_read_admission state ep plan planAccepted effects
  intro descriptor inside
  obtain ⟨value, scalarType, canonical, field⟩ := seeded descriptor inside
  refine ⟨(plain descriptor inside).1, names descriptor inside,
    ⟨value, scalarType, canonical, field⟩, fun guard selected => ?_, fun condition listed => ?_⟩
  · obtain ⟨valid, active, evaluated, _⟩ := meanings descriptor inside guard selected
    exact ⟨valid, active, evaluated⟩
  · cases selected : descriptor.guard with
    | none =>
      obtain ⟨name, ty, components, schema, guard, rootCellRead⟩ := descriptor
      cases (plain _ inside).1
      cases selected
      cases scalarType <;> cases listed
    | some guard =>
      rw [inactiveDefaultConstraints_plain_scalar descriptor guard scalarType
        (plain descriptor inside).1 selected] at listed
      cases List.mem_singleton.mp listed
      obtain ⟨valid, active, evaluated, skipped⟩ := meanings descriptor inside guard selected
      have lookup : complete.lookup descriptor.name = some (Value.pack descriptor.ty value) := by
        obtain ⟨supported, found⟩ := GenericStateInputValues.decodeReads_lookup _ seed readValues
          decoded distinct descriptor inside
        rw [shape, List.lookup_append, fresh descriptor inside, Option.none_or, found, field,
          scalarType_unique supported scalarType, round_trip_scalar_read scalarType value canonical]
      refine ⟨default_valid scalarType canonical
        (GuardedReturnTypeFrame.read_type_in_plan state ep plan planAccepted effects descriptor
          inside) valid,
        default_holds scalarType lookup canonical modulus evaluated fun inactive => ?_⟩
      obtain ⟨record, present, same, zeroValue⟩ :=
        skipped inactive (readMetadata descriptor) (by simp)
      have name : record.1.name = descriptor.name := congrArg Prod.fst same
      rw [scalarDefaultValue_source_zero scalarType value canonical, sourceScalar_number scalarType,
        ← field, ← name, recorded record present, zeroValue]

/-- Every successful source run has an assignment for the shipped artifact. It
carries the source inputs, satisfies each row outside the transcript, and
names VM operations that run from `slots` to the encoded successor. `names`
says the input names are valid identifiers, and `rewritesOff` that the build
with rewrites off is accepted. Both depend only on the program. -/
theorem guarded_run_complete (state : List StateDecl) (sourceEntry : Entrypoint)
    (baseline shipped : Json) (bytes : ArtifactBytes.Bytes)
    (rows : List GuardedScalarRows.Row) (plan : Impact.Plan)
    (ctx : EvalContext) (hash : Hash) (implementation : HashAgreement ctx hash)
    (values result : EvalEnv) (inputs : NativeRelation.Assignment)
    (initial next : LedgerState) (slots : List NativeState.Slot)
    (admittedInputs : CanonicalInputs sourceEntry.circuit values inputs)
    (admittedState : GenericStateEncoding.AdmittedState state initial slots)
    (circuitScope : ScalarCircuitAdmission sourceEntry.circuit)
    (effects : ∀ effect ∈ sourceEntry.effects, ScalarEffect state effect)
    (guardScope : ∀ condition, some condition ∈ sourceEntry.effectGuards →
      ScalarExpression condition)
    (returnScope : ∀ item ∈ sourceEntry.returns,
      ∃ _ : ScalarType item.ty, ScalarExpression item.value)
    (planAccepted : Impact.lower state (Passes.pruneEntrypoint sourceEntry) = .ok plan)
    (names : ValidNames (Passes.pruneEntrypoint sourceEntry) plan)
    (rewritesOff : Zkir.lowerEntrypoint state sourceEntry = .ok baseline)
    (lowered : Zkir.lowerEntrypoint state sourceEntry defaultRewrites = .ok shipped)
    (artifact : GuardedZkirArtifact.check bytes shipped = .ok rows)
    (source : sourceEntry.run ctx values initial = .ok (result, next)) :
    ∃ assignment operations finalSlots finalReads,
      CanonicalInputs sourceEntry.circuit values assignment ∧
      (∀ row ∈ rows, ordinaryHolds hash assignment row) ∧
      planOperations sourceEntry plan ctx values assignment = .ok operations ∧
      NativeState.run operations (GenericStateEncoding.initial slots) =
        some ⟨[.vector finalSlots], finalReads⟩ ∧
      GenericStateEncoding.encodeState state next = some finalSlots := by
  let ep := Passes.pruneEntrypoint sourceEntry
  let reads := plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)
  let effectCtx := {ctx with
    pagedBindings := ep.pagedBindings, pagedBindingsV2 := ep.pagedBindingsV2}
  have noBindings : ep.pagedBindings = [] :=
    GenericStateAcceptedSoundness.lower_no_paged_bindings state ep plan planAccepted
  have implementationE : HashAgreement effectCtx hash :=
    ⟨implementation.modulus, implementation.calls⟩
  have noPagedWrites : MapWriteItemsDisjoint ep.pagedBindings ep.effects.zipIdx := by
    rw [noBindings]
    intro effect _
    cases effect <;> simp [MapWriteTargetDisjoint, GuardedEffectPrefix.ReadTraceNoPagedMapWrite]
  obtain ⟨outputs, finalEnv, _, records, readValues, finalSlots, finalReads, circuit, _, _, tape,
    metadata, canonical, preserved, readDecoded, checked, encoded, _⟩ :=
    GenericStateConverseNativeTrace.source_call_native_trace state sourceEntry plan ctx values
      result inputs initial next slots admittedInputs admittedState planAccepted effects
      implementation.modulus source
  rw [admittedState.unshielded_frame] at tape
  let seed := seedReadValues inputs records
  let complete := (outputs ++ values) ++ readValues
  have admittedSeed : CanonicalInputs ep.circuit values seed := by
    refine ⟨admittedInputs.unique, admittedInputs.declared, admittedInputs.complete, ?_⟩
    intro input inside value found typed
    exact (preserved input inside).trans (admittedInputs.binding input inside value found typed)
  have prunedCircuit : ep.circuit.run ctx values = .ok outputs := by
    simpa only [ep, Passes.pruneEntrypoint, Passes.pruneCircuit_run] using circuit
  have circuitE : ep.circuit.run effectCtx values = .ok outputs := by
    simpa only [effectCtx, ShippedWitness.circuit_run_bindings] using prunedCircuit
  have compatible := ScalarCellPublicFields.canonical_inputs_scalar_compatible
    ep.circuit values seed admittedSeed
  obtain ⟨planNames, fresh⟩ := GenericStateNativeReadNames.lower_native_read_names
    state ep plan planAccepted compatible effects
  have distinctNames : (reads.map (·.name)).Nodup := by
    change ((plan.reads.drop _).map (·.name)).Nodup
    rw [List.map_drop]
    exact planNames.sublist (List.drop_sublist _ _)
  obtain ⟨_, seeded⟩ := ScalarCellWitnessReadSeed.seed_source_cell_read_assignment inputs ep plan
    records metadata canonical distinctNames (fun descriptor inside input => fresh descriptor inside
      (List.mem_append_left _ input))
  have recorded : ∀ record ∈ records, seed ("%input_" ++ record.1.name) = record.2 := by
    have sameNames : reads.map (·.name) = records.map (·.1.name) := by
      have projected := congrArg (List.map Prod.fst) metadata
      simp only [readMetadata, List.map_map, Function.comp_def] at projected
      exact projected
    refine fun record inside => ScalarCellWitnessReadSeed.seedReadValues_member inputs records ?_
      record.1 record.2 inside
    rw [sameNames] at distinctNames
    change (records.map fun item => "%input_" ++ item.1.name).Nodup
    simpa only [List.map_map, Function.comp_def] using
      List.nodup_iff_pairwise_ne.mpr (List.Pairwise.map ("%input_" ++ ·)
        (fun _ _ different same => different ((String.append_right_inj "%input_").mp same))
        (List.nodup_iff_pairwise_ne.mp distinctNames))
  obtain ⟨operations, evaluated, vm⟩ :=
    GuardedScalarCandidateState.run_of_checked_candidates effectCtx ep plan values seed slots
      outputs readValues ⟨[.vector finalSlots], finalReads⟩ circuitE readDecoded checked
  obtain ⟨assertions, ⟨total, planE⟩, effectMeanings, readMeanings⟩ :=
    ShippedGuardedEffects.guarded_plan_total state effectCtx hash implementationE ep plan values
      outputs readValues inputs records initial (finalEnv, next) slots operations _ planAccepted
      effects guardScope (circuitScope.pruneCircuit sourceEntry.circuit) noBindings
      ⟨admittedInputs.unique, admittedInputs.declared, admittedInputs.complete,
        admittedInputs.binding⟩ admittedState circuitE
      (by
        rw [show (Passes.pruneEntrypoint sourceEntry).pagedBindings = [] from noBindings] at tape
        exact tape)
      metadata readDecoded evaluated vm
  obtain ⟨evaluatedFields, _⟩ :=
    GenericStateAdmissionBridge.lower_evaluated_plan_groups state ep plan effectCtx complete total
      planAccepted implementationE.modulus planE
  have baseTypes := ShippedWitness.base_types ep plan ctx values outputs readValues inputs records
    ⟨admittedInputs.unique, admittedInputs.declared, admittedInputs.complete,
      admittedInputs.binding⟩ planAccepted prunedCircuit metadata canonical distinctNames fresh
    readDecoded
  obtain ⟨sourceOutputs, sourceEnv, returned, sourceCircuit, ran, returns, _⟩ :=
    ScalarLedgerWitnessSource.entrypoint_run_steps ctx sourceEntry values result initial next source
  cases Except.ok.inj (sourceCircuit.symm.trans circuit)
  rw [admittedState.unshielded_frame] at ran
  obtain ⟨returnsValid, returnsEvaluated⟩ :=
    ShippedReturns.returns_in_plan state ep plan ctx (outputs ++ values) readValues sourceEnv
      returned seed initial next slots operations _ planAccepted effects
      (fun item inside => let ⟨_, admitted⟩ := returnScope item inside; admitted)
      implementation.modulus compatible admittedState baseTypes.1 baseTypes.2 seeded readDecoded
      (by
        intro item inside condition selected inactive
        obtain ⟨_, active, found, skipped⟩ := effectMeanings item inside condition selected
        cases Except.ok.inj (found.symm.trans inactive)
        have zeroRead {destination : String} {ty : Ty}
            (declared : (destination, ty) ∈ effectTypeBindings item.1) :
            seed ("%input_" ++ destination) = zero := by
          obtain ⟨record, present, same, zeroValue⟩ := skipped rfl _ declared
          rw [← zeroValue, ← recorded record present, show record.1.name = destination from
            congrArg Prod.fst same]
        obtain ⟨effect, index⟩ := item
        cases effect with
        | readCell | readMap => exact zeroRead (List.mem_singleton.mpr rfl)
        | _ => trivial)
      assertions evaluated vm ran returns
  have planAdmission := ShippedWitness.plan_admission state ep plan planAccepted effects
    compatible guardScope noPagedWrites returnScope
  have admittedReads := (ScalarGuardedReadAdmission.lower_read_admission
    state ep plan planAccepted effects).1
  obtain ⟨_, expected, _, expectedAccepted, _⟩ :=
    Zkir.lowerEntrypoint_validation_and_instructions state sourceEntry baseline rewritesOff
  obtain ⟨expectedPlan, outputFrame, _, _, _, _, _, _, _, _, _, samePlan, normalized, _⟩ :=
    GenericStateCircuitParts.expectedEntrypoint_parts state ep expected expectedAccepted
  cases Except.ok.inj (samePlan.symm.trans planAccepted)
  have aliases := ScalarEntrypointSeedFrame.normalized_read_lookup ep plan outputFrame values seed
    admittedSeed normalized
    (fun descriptor inside => GenericStateCheckedReadDecode.supported_plain_read_bindings
      descriptor (admittedReads descriptor inside).1 (admittedReads descriptor inside).2.1)
    (fun descriptor inside => by
      simpa only [initialEffectTypeEnv, List.map_append, List.map_map, Function.comp_def] using
        fresh descriptor inside)
  obtain ⟨readValues', reading, readFacts⟩ := decode_seeded_scalar_reads reads seed seeded
  cases Except.ok.inj (reading.symm.trans readDecoded)
  obtain ⟨_, budgetPlan, capacity⟩ :=
    GenericStateLedgerAllocation.lowerEntrypoint_budget state sourceEntry baseline rewritesOff
  cases Except.ok.inj (budgetPlan.symm.trans planAccepted)
  obtain ⟨assignment, frame, meaning⟩ := ShippedGuardedRows.guarded_body_complete effectCtx hash
    implementationE state ep plan values outputs readValues seed outputFrame planAccepted
    admittedSeed (circuitScope.pruneCircuit sourceEntry.circuit) planAdmission circuitE normalized
    names.1
    (by
      intro pair inside
      obtain ⟨descriptor, present, value, rfl, typed, field⟩ := readFacts pair inside
      exact ⟨aliases descriptor present,
        fun carried => fresh descriptor present (List.mem_append_right _ carried),
        names.2 descriptor present, descriptor.ty, value, rfl, typed, field⟩)
    (read_facts state ep plan effectCtx complete readValues (outputs ++ values) seed records
      planAccepted effects implementationE.modulus rfl baseTypes.2 readDecoded names.2 seeded
      recorded readMeanings)
    assertions (ShippedWitness.fields_evaluate evaluatedFields)
    (by
      intro guard listed
      obtain ⟨item, present, selected⟩ := guard_used state ep plan planAccepted
        (ScalarGuardedActivityAdmission.lower_activity_guard_mem state ep plan planAccepted
          effects guard listed)
      obtain ⟨valid, active, found, _⟩ := effectMeanings item present guard selected
      exact ⟨valid, active, found⟩)
    returnsValid ⟨returned, returnsEvaluated⟩ capacity
  have decodedWitness : GenericStateInputValues.decodeReads reads assignment = .ok readValues :=
    (GenericStateInputValues.decodeReads_agree_on reads seed assignment
      (fun descriptor _ => frame descriptor.name)).trans readDecoded
  refine ⟨assignment, operations, finalSlots, finalReads, ⟨admittedInputs.unique,
    admittedInputs.declared, admittedInputs.complete, ?_⟩, ?_, ?_, vm, encoded⟩
  · intro input inside value found typed
    exact (frame input.name).trans (admittedSeed.binding input inside value found typed)
  · obtain ⟨_, _, _, rowPlan, _, _, _, baselineRows, shippedRows⟩ :=
      ShippedRewrites.lowerEntrypoint_shipped_rows rewritesOff lowered
    obtain ⟨_, _, bodyPlan, _, _, bodyRows⟩ :=
      Zkir.lowerEntrypoint_validation_and_instructions state sourceEntry baseline rewritesOff
    cases Except.ok.inj (bodyPlan.symm.trans planAccepted)
    cases Except.ok.inj (baselineRows.symm.trans bodyRows)
    obtain ⟨_, _, parsedRows, decodedRows⟩ := GuardedZkirArtifact.check_sound artifact
    cases Except.ok.inj (parsedRows.symm.trans shippedRows)
    intro row inside
    obtain ⟨raw, listed, decodedRow⟩ := mapM_source decodedRows row inside
    exact meaning.ordinaryHolds
      (Array.mem_toList_iff.mp ((rewrittenRows_sublist _).subset listed)) decodedRow
  · simp only [planOperations, (circuit_run_steps ctx sourceEntry.circuit values outputs circuit).2]
    change (GenericStateInputValues.decodeReads reads assignment >>= _) = _
    rw [decodedWitness]
    exact (ShippedGuarded.evalPlan_bindings ctx complete plan ep.pagedBindings
      ep.pagedBindingsV2).symm.trans evaluated

end Noctium.Verification.ShippedGuardedWitness
