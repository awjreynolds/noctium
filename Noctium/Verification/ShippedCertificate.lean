import Noctium.Verification.ScalarCellZkirByteBinding
import Noctium.Verification.ScalarExpressionAdmission
import Noctium.Verification.ShippedCircuit
import Noctium.Verification.ShippedEntrypoint

/-! An executable check for the program-only premises of the shipped
entrypoint theorems. It runs on the bytes a build wrote, and `check_sound`
turns success into those premises for the call decoded from the same bytes.
Running the check trusts compiled Lean evaluation. The theorems do not. -/

namespace Noctium.Verification.ShippedCertificate

open Lean Backend NativeRelation NativeRelationJson ScalarNormalization NativeState
open ScalarLedgerWitnessPreflight ShippedRewrites
open GenericStateCellAdmission (ScalarCellType ScalarCellDeclaration)
open ScalarExpressionAdmission (certify type?)
open ScalarGuardedPlanAdmission (ScalarEffect)
open ScalarCellZkirByteBinding (decodeScalarCallBytes)
open ScalarValidationOpcodeProfile (checkedScalarOpcodeProfile)

private theorem ok_of_toOption {ε α : Type} {result : Except ε α} {value : α}
    (found : result.toOption = some value) : result = .ok value := by
  cases result <;> simp_all [Except.toOption]

private def cellType? : (ty : Ty) → Option (ScalarCellType ty)
  | .native => some .native
  | .bool => some .bool
  | .uint maximum =>
    if valid : maximum ≤ ScalarPolicy.maxUint then some (.uint maximum valid) else none
  | _ => none

private def declaration? (state : List StateDecl) (name : String) (ty : Ty) :
    Option (PLift (ScalarCellDeclaration state name ty)) :=
  match found : state.find? (·.name == name) with
  | none => none
  | some value =>
    if shape : value.kind = .cell ty ∧ value.cellAlignment? = none then
      some ⟨⟨value, found, shape.1, shape.2⟩⟩
    else none

/-- Build the effect premise of the state theorems, or refuse the effect. -/
def effect? (state : List StateDecl) :
    (effect : Effect) → Option (PLift (ScalarEffect state effect))
  | .readCell name destination ty => do
    let ⟨declared⟩ ← declaration? state name ty
    pure ⟨.cell _ (.readCell name destination ty (← cellType? ty) declared) trivial⟩
  | .writeCell name ty value => do
    let ⟨declared⟩ ← declaration? state name ty
    let ⟨admitted⟩ ← certify value
    pure ⟨.cell _ (.writeCell name ty value (← cellType? ty) declared) admitted⟩
  | .readMap name destination keyTy valueTy key => do
    let ⟨admitted⟩ ← certify key
    pure ⟨.readMap name destination keyTy valueTy key (← cellType? keyTy) (← cellType? valueTy)
      admitted⟩
  | .writeMap name keyTy valueTy key value => do
    let ⟨keyAdmitted⟩ ← certify key
    let ⟨valueAdmitted⟩ ← certify value
    pure ⟨.writeMap name keyTy valueTy key value (← cellType? keyTy) (← cellType? valueTy)
      keyAdmitted valueAdmitted⟩
  | .require condition => do
    let ⟨admitted⟩ ← certify condition
    pure ⟨.require condition admitted⟩
  | .requireAbsent name keyTy key => do
    let ⟨admitted⟩ ← certify key
    pure ⟨.requireAbsent name keyTy key (← cellType? keyTy) admitted⟩
  | _ => none

private def scalarOutput (outputItem : Output) : _root_.Bool :=
  (type? outputItem.ty).isSome && (certify outputItem.value).isSome

private theorem scalarOutput_sound {outputItem : Output}
    (accepted : scalarOutput outputItem = _root_.Bool.true) :
    ∃ _ : ScalarType outputItem.ty, ScalarExpression outputItem.value := by
  simp only [scalarOutput, Bool.and_eq_true, Option.isSome_iff_exists] at accepted
  obtain ⟨⟨scalarType, _⟩, ⟨admitted, _⟩⟩ := accepted
  exact ⟨scalarType, admitted.down⟩

/-- Every premise of the shipped theorems that depends only on the program,
its state declaration and the emitted bytes. -/
structure Certified (state : List StateDecl) (sourceEntry : Entrypoint)
    (bytes : ArtifactBytes.Bytes) (shipped baseline : Json) (call baselineCall : ScalarCall)
    (rows : Array Json) (plan : Impact.Plan) : Prop where
  circuitScope : ScalarCircuitAdmission sourceEntry.circuit
  effects : ∀ effect ∈ sourceEntry.effects, ScalarEffect state effect
  alwaysActive : sourceEntry.effectGuards.all Option.isNone = _root_.Bool.true
  returnScope : ∀ outputItem ∈ sourceEntry.returns,
    ∃ _ : ScalarType outputItem.ty, ScalarExpression outputItem.value
  lowered : Zkir.lowerEntrypoint state sourceEntry defaultRewrites = .ok shipped
  emitted : bytes = (shipped.pretty ++ "\n").toUTF8.data.toList
  parsed : decodeScalarCallBytes bytes = .ok call
  decoded : decodeScalarCall shipped = .ok call
  rowsParsed : Native.arrayField shipped "instructions" = .ok rows
  profile : checkedScalarOpcodeProfile rows.toList.zipIdx call.body.instructions =
    _root_.Bool.true
  planAccepted : Impact.lower state (Passes.pruneEntrypoint sourceEntry) = .ok plan
  scalarSchema : ∀ expected,
    Native.expectedEntrypoint state (Passes.pruneEntrypoint sourceEntry) = .ok expected →
    (∀ required ∈ expected.rawInputs ++ expected.inputs,
      required.ty.isForeign = _root_.Bool.false) ∧
    (∀ required ∈ expected.inputs, required.activityGuard = none)
  activeGroups : ∀ expected,
    Native.expectedEntrypoint state (Passes.pruneEntrypoint sourceEntry) = .ok expected →
    expected.groupGuards = List.replicate expected.groups.length (.constant 1)
  rewritesOff : Zkir.lowerEntrypoint state sourceEntry = .ok baseline
  baselineDecoded : decodeScalarCall baseline = .ok baselineCall
  baselineProfile : checkedScalarOpcodeProfile
    (defaultEntrypointRows sourceEntry plan).toList.zipIdx baselineCall.body.instructions =
      _root_.Bool.true

private def decodesTo (result : Except String ScalarCall) (call : ScalarCall) : _root_.Bool :=
  result.toOption == some call

private theorem decodesTo_sound {result : Except String ScalarCall} {call : ScalarCall}
    (accepted : decodesTo result call = _root_.Bool.true) : result = .ok call := by
  exact ok_of_toOption (beq_iff_eq.mp accepted)

private def sourceChecks (state : List StateDecl) (sourceEntry : Entrypoint) : _root_.Bool :=
  sourceEntry.circuit.constraints.all (fun condition => (certify condition).isSome) &&
  sourceEntry.circuit.outputs.all scalarOutput &&
  sourceEntry.effects.all (fun effect => (effect? state effect).isSome) &&
  sourceEntry.effectGuards.all Option.isNone &&
  sourceEntry.returns.all scalarOutput

private def schemaCheck (expected : Native.Expected) : _root_.Bool :=
  (expected.rawInputs ++ expected.inputs).all (fun required => !required.ty.isForeign) &&
  expected.inputs.all (fun required => required.activityGuard.isNone) &&
  expected.groupGuards == List.replicate expected.groups.length (.constant 1)

/-- Decide `Certified` for the ledger relation file of one entrypoint. -/
def check (state : List StateDecl) (sourceEntry : Entrypoint) (bytes : ArtifactBytes.Bytes) :
    _root_.Bool :=
  sourceChecks state sourceEntry &&
  match Zkir.lowerEntrypoint state sourceEntry defaultRewrites,
      Zkir.lowerEntrypoint state sourceEntry,
      Impact.lower state (Passes.pruneEntrypoint sourceEntry),
      Native.expectedEntrypoint state (Passes.pruneEntrypoint sourceEntry) with
  | .ok shipped, .ok baseline, .ok plan, .ok expected =>
    match decodeScalarCallBytes bytes, decodeScalarCall baseline,
        Native.arrayField shipped "instructions" with
    | .ok call, .ok baselineCall, .ok rows =>
      (bytes == (shipped.pretty ++ "\n").toUTF8.data.toList) &&
      decodesTo (decodeScalarCall shipped) call &&
      checkedScalarOpcodeProfile rows.toList.zipIdx call.body.instructions &&
      checkedScalarOpcodeProfile (defaultEntrypointRows sourceEntry plan).toList.zipIdx
        baselineCall.body.instructions &&
      schemaCheck expected
    | _, _, _ => _root_.Bool.false
  | _, _, _, _ => _root_.Bool.false

theorem check_sound {state : List StateDecl} {sourceEntry : Entrypoint}
    {bytes : ArtifactBytes.Bytes}
    (accepted : check state sourceEntry bytes = _root_.Bool.true) :
    ∃ shipped baseline call baselineCall rows plan,
      Certified state sourceEntry bytes shipped baseline call baselineCall rows plan := by
  obtain ⟨source, artifact⟩ := Bool.and_eq_true_iff.mp accepted
  simp only [sourceChecks, Bool.and_eq_true, List.all_eq_true] at source
  obtain ⟨⟨⟨⟨constraints, outputs⟩, effects⟩, active⟩, returns⟩ := source
  split at artifact <;> try contradiction
  next shipped baseline plan expected lowered rewritesOff planned schedule =>
    split at artifact <;> try contradiction
    next call baselineCall rows parsed baselineDecoded rowsParsed =>
      simp only [Bool.and_eq_true, beq_iff_eq] at artifact
      obtain ⟨⟨⟨⟨emitted, decoded⟩, profile⟩, baselineProfile⟩, schema⟩ := artifact
      refine ⟨shipped, baseline, call, baselineCall, rows, plan,
        ⟨?_, fun outputItem inside => scalarOutput_sound (outputs outputItem inside)⟩,
        ?_, List.all_eq_true.mpr active,
        fun outputItem inside => scalarOutput_sound (returns outputItem inside),
        lowered, emitted, parsed, decodesTo_sound decoded, rowsParsed, profile, planned, ?_, ?_,
        rewritesOff, baselineDecoded, baselineProfile⟩
      · intro condition inside
        obtain ⟨admitted, _⟩ := Option.isSome_iff_exists.mp (constraints condition inside)
        exact admitted.down
      · intro effect inside
        obtain ⟨admitted, _⟩ := Option.isSome_iff_exists.mp (effects effect inside)
        exact admitted.down
      · intro actual found
        cases Except.ok.inj (schedule.symm.trans found)
        simp only [schemaCheck, Bool.and_eq_true] at schema
        simpa [List.all_eq_true, or_imp, forall_and] using schema.1
      · intro actual found
        cases Except.ok.inj (schedule.symm.trans found)
        simp only [schemaCheck, Bool.and_eq_true] at schema
        exact beq_iff_eq.mp schema.2

variable {state : List StateDecl} {sourceEntry : Entrypoint} {bytes : ArtifactBytes.Bytes}
  {shipped baseline : Json} {call baselineCall : ScalarCall} {rows : Array Json}
  {plan : Impact.Plan}

/-- The VM operations that the compiled plan names on one assignment. Values
of cells read by the call come from the assignment. This evaluates the output
expressions, but none of the circuit constraints or effect conditions. -/
def planOperations (sourceEntry : Entrypoint) (plan : Impact.Plan) (ctx : EvalContext)
    (values : EvalEnv) (assignment : NativeRelation.Assignment) :
    Except String (List NativeState.Op) := do
  let outputs ← sourceEntry.circuit.outputs.mapM (evalOutput ctx values)
  let reads ← GenericStateInputValues.decodeReads
    (plan.reads.drop (Impact.publicInputReadCount sourceEntry.circuit.inputs)) assignment
  GenericStateOps.evalPlan ctx ((outputs ++ values) ++ reads) plan

/-- A checked plan run supplies the evaluated operations that `sound` reads. -/
private theorem Certified.evaluated_of_checked
    (cert : Certified state sourceEntry bytes shipped baseline call baselineCall rows plan)
    {ctx : EvalContext} {values : EvalEnv} {assignment : NativeRelation.Assignment}
    {slots : List Slot} {final : Machine}
    (canonical : CanonicalInputs sourceEntry.circuit values assignment)
    (checked : GenericStateCheckedSchedule.CheckedPlan
      {ctx with
        pagedBindings := (Passes.pruneEntrypoint sourceEntry).pagedBindings
        pagedBindingsV2 := (Passes.pruneEntrypoint sourceEntry).pagedBindingsV2}
      (Passes.pruneEntrypoint sourceEntry) plan values assignment slots final) :
    ∃ native, planOperations sourceEntry plan ctx values assignment = .ok native ∧
      NativeState.run native (GenericStateEncoding.initial slots) = some final := by
  let ep := Passes.pruneEntrypoint sourceEntry
  have guardScope : ∀ condition, some condition ∈ ep.effectGuards → ScalarExpression condition := by
    intro condition inside
    simpa using List.all_eq_true.mp cert.alwaysActive (some condition) inside
  have admitted := ScalarGuardedPlanAdmission.lower_admitted_ops state ep plan cert.planAccepted
    (ScalarCellPublicFields.canonical_inputs_scalar_compatible sourceEntry.circuit values
      assignment canonical) cert.effects guardScope
  have unguarded := GuardedPlanActivity.lower_operationGuards_all_none state ep plan
    cert.planAccepted (ScalarGuardedActivityAdmission.lower_guarded_scalar_read_scope state ep
      plan cert.planAccepted cert.effects) cert.alwaysActive
  unfold GenericStateCheckedSchedule.CheckedPlan
    GuardedScalarCandidateState.runCheckedCandidates at checked
  simp only [ShippedEntrypoint.circuit_run_bindings,
    GuardedPlanExecution.evalPlan_eq_scalar_of_unguarded _ _ plan unguarded,
    GenericStateAcceptedSoundness.evalPlan_pagedBindings ctx _ _ _ plan admitted] at checked
  obtain ⟨outputs, ran, candidates, decoded, native, evaluated, final⟩ := by
    simpa only [Option.bind_eq_bind, Option.bind_eq_some_iff] using checked
  have source : sourceEntry.circuit.run ctx values = .ok outputs := by
    rw [← Passes.pruneCircuit_run]
    exact ok_of_toOption ran
  have reads := ok_of_toOption decoded
  refine ⟨native, ?_, final⟩
  unfold planOperations
  rw [(circuit_run_steps ctx sourceEntry.circuit values outputs source).2]
  change (GenericStateInputValues.decodeReads _ assignment >>= _) = _
  rw [show GenericStateInputValues.decodeReads (plan.reads.drop
    (Impact.publicInputReadCount sourceEntry.circuit.inputs)) assignment = .ok candidates
      from reads]
  exact ok_of_toOption evaluated

/-- An accepted execution of the certified bytes is a source execution. -/
theorem Certified.sound
    (cert : Certified state sourceEntry bytes shipped baseline call baselineCall rows plan)
    (ctx : EvalContext) (hash : Hash) (implementation : HashAgreement ctx hash)
    (values : EvalEnv) (assignment : NativeRelation.Assignment) (streams : InputStreams)
    (publicGroups : List (List Scalar)) (initial : LedgerState) (slots : List Slot)
    (native : List NativeState.Op) (final : Machine)
    (admittedInputs : CanonicalInputs sourceEntry.circuit values assignment)
    (admittedState : GenericStateEncoding.AdmittedState state initial slots)
    (satisfies : CircuitSatisfies hash call.body streams assignment publicGroups)
    (evaluated : planOperations sourceEntry plan ctx values assignment = .ok native)
    (checked : NativeState.run native (GenericStateEncoding.initial slots) = some final) :
    ∃ outputs returned next nextSlots finalReads,
      sourceEntry.run ctx values initial = .ok (outputs ++ returned, next) ∧
      GenericStateEncoding.encodeState state next = some nextSlots ∧
      final = ⟨[.vector nextSlots], finalReads⟩ ∧
      call.body.returns assignment =
        returned.map (fun binding => scalar (valueNumber binding.2)) := by
  obtain ⟨outputs, returned, next, nextSlots, finalReads, source, encoded, layout, _, _, _, _,
    returns⟩ :=
    ShippedEntrypoint.shipped_entrypoint_run_sound state sourceEntry shipped call ctx hash
      implementation values assignment streams publicGroups admittedInputs cert.circuitScope
      cert.effects cert.alwaysActive cert.returnScope cert.lowered cert.decoded rows
      cert.rowsParsed cert.profile satisfies initial slots admittedState plan cert.planAccepted
      cert.scalarSchema native final evaluated checked
  exact ⟨outputs, returned, next, nextSlots, finalReads, source, encoded, layout, returns⟩

/-- With every group active, the payloads that the relation publishes are the
interpreted source groups. -/
private theorem active_payloads (hash : Hash) (assignment : NativeRelation.Assignment)
    (expected : Native.Expected)
    (active : expected.groupGuards = List.replicate expected.groups.length (.constant 1)) :
    ∀ (count ordinal : Nat) (published native : List (List Scalar)),
      ordinal + count = expected.groups.length →
      (expected.groups.drop ordinal).map (List.map (interpret hash assignment)) =
        native.map (List.map some) →
      RangeDedupAcceptedArray.expectedImpactPayloadsFrom hash assignment expected ordinal count =
        some published →
      published = native := by
  intro count
  induction count with
  | zero =>
    intro ordinal published native range meaning observed
    have done : ordinal = expected.groups.length := by omega
    simp only [RangeDedupAcceptedArray.expectedImpactPayloadsFrom, Option.some.injEq] at observed
    simp only [done, List.drop_length, List.map_nil] at meaning
    rw [← observed, List.map_eq_nil_iff.mp meaning.symm]
  | succ count ih =>
    intro ordinal published native range meaning observed
    have inside : ordinal < expected.groups.length := by omega
    rw [List.drop_eq_getElem_cons inside] at meaning
    cases native with
    | nil => exact absurd (by simpa using meaning) (Nat.not_le.mpr inside)
    | cons first later =>
      simp only [List.map_cons, List.cons.injEq] at meaning
      have selected : ScalarValidationOutputMeaning.sourceImpactGuard expected
          {groupCount := ordinal} = some (.constant 1) := by
        simp [ScalarValidationOutputMeaning.sourceImpactGuard, active, inside]
      have payload : expected.groups[ordinal].mapM (interpret hash assignment) = some first := by
        have mapped := congrArg (List.mapM id) meaning.1
        simp only [List.mapM_map, Function.comp_def, id_eq] at mapped
        exact mapped.trans (by simpa using List.mapM_pure (m := Option) (l := first) (f := id))
      simp only [RangeDedupAcceptedArray.expectedImpactPayloadsFrom,
        RangeDedupAcceptedArray.expectedImpactObservationAt, selected,
        List.getElem?_eq_getElem inside, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff] at observed
      obtain ⟨observation, seen, rest, tail, shape⟩ := observed
      simp [GuardedImpactObservation.sourceObservation, payload, interpret,
        GuardedImpactObservation.observeImpact] at seen
      cases Option.some.inj shape
      rw [ih (ordinal + 1) rest later (by omega) meaning.2 tail, ← seen]

/-- One accepted ledger call over the certified bytes. A single assignment
carries the source inputs, names the VM operations and satisfies the shipped
relation for the public groups of those operations. The operations run from
`slots` to `nextSlots`. No clause runs the source or checks its conditions. -/
def Accepted (sourceEntry : Entrypoint) (call : ScalarCall) (plan : Impact.Plan)
    (ctx : EvalContext) (hash : Hash) (values : EvalEnv)
    (slots nextSlots : List Slot) : Prop :=
  ∃ assignment streams operations finalReads,
    CanonicalInputs sourceEntry.circuit values assignment ∧
    planOperations sourceEntry plan ctx values assignment = .ok operations ∧
    CircuitSatisfies hash call.body streams assignment (NativeState.groups operations) ∧
    NativeState.run operations (GenericStateEncoding.initial slots) =
      some ⟨[.vector nextSlots], finalReads⟩

/-- For an entrypoint without returns, the shipped bytes accept a call from
`slots` to `nextSlots` exactly when the source runs to that successor. -/
theorem Certified.accepted_iff
    (cert : Certified state sourceEntry bytes shipped baseline call baselineCall rows plan)
    (noReturns : sourceEntry.returns = [])
    (ctx : EvalContext) (hash : Hash) (implementation : HashAgreement ctx hash)
    (values : EvalEnv) (inputs : NativeRelation.Assignment)
    (initial : LedgerState) (slots nextSlots : List Slot)
    (admittedInputs : CanonicalInputs sourceEntry.circuit values inputs)
    (admittedState : GenericStateEncoding.AdmittedState state initial slots) :
    Accepted sourceEntry call plan ctx hash values slots nextSlots ↔
      ∃ result next, sourceEntry.run ctx values initial = .ok (result, next) ∧
        GenericStateEncoding.encodeState state next = some nextSlots := by
  constructor
  · rintro ⟨assignment, streams, native, finalReads, canonical, evaluated, satisfies, ran⟩
    obtain ⟨outputs, returned, next, finalSlots, reads, source, encoded, layout, _⟩ :=
      cert.sound ctx hash implementation values assignment streams _ initial slots native _
        canonical admittedState satisfies evaluated ran
    injection layout with stack _
    injection stack with root _
    injection root with same
    exact ⟨_, next, source, same ▸ encoded⟩
  · rintro ⟨result, next, source, encoded⟩
    obtain ⟨_, _, _, _, assignment, operations, finalSlots, finalReads, streams, _, _, _, _,
      canonical, _, satisfies, _, checked, finalEncoded⟩ :=
      ShippedEntrypoint.shipped_entrypoint_run_complete state sourceEntry baseline shipped
        baselineCall call ctx hash implementation values result inputs initial next slots
        admittedInputs admittedState cert.circuitScope cert.effects cert.alwaysActive noReturns
        plan cert.planAccepted cert.rewritesOff cert.baselineDecoded cert.baselineProfile
        cert.lowered cert.decoded source
    cases Option.some.inj (finalEncoded.symm.trans encoded)
    obtain ⟨native, evaluated, ran⟩ := cert.evaluated_of_checked canonical checked
    obtain ⟨_, _, _, _, _, _, _, _, expected, schedule, published, groups, _⟩ :=
      ShippedEntrypoint.shipped_entrypoint_run_sound state sourceEntry shipped call ctx hash
        implementation values assignment streams _ canonical cert.circuitScope
        cert.effects cert.alwaysActive cert.returnScope cert.lowered cert.decoded rows
        cert.rowsParsed cert.profile satisfies initial slots admittedState plan cert.planAccepted
        cert.scalarSchema native _ evaluated ran
    have same : NativeState.groups operations = NativeState.groups native :=
      active_payloads hash assignment expected (cert.activeGroups expected schedule) _ 0 _ _
        (Nat.zero_add _) (by simpa using groups) published
    exact ⟨assignment, streams, native, finalReads, canonical, evaluated, same ▸ satisfies, ran⟩

/-- Bytes that pass the check decode to one call whose accepted executions are
exactly the source executions, for every input, state and hash agreement. -/
theorem checked_bytes_accepted_iff
    (accepted : check state sourceEntry bytes = _root_.Bool.true)
    (noReturns : sourceEntry.returns = []) :
    ∃ call plan,
      Impact.lower state (Passes.pruneEntrypoint sourceEntry) = .ok plan ∧
      decodeScalarCallBytes bytes = .ok call ∧
      ∀ (ctx : EvalContext) (hash : Hash), HashAgreement ctx hash →
        ∀ (values : EvalEnv) (inputs : NativeRelation.Assignment) (initial : LedgerState)
          (slots nextSlots : List Slot),
          CanonicalInputs sourceEntry.circuit values inputs →
          GenericStateEncoding.AdmittedState state initial slots →
          (Accepted sourceEntry call plan ctx hash values slots nextSlots ↔
            ∃ result next, sourceEntry.run ctx values initial = .ok (result, next) ∧
              GenericStateEncoding.encodeState state next = some nextSlots) := by
  obtain ⟨_, _, call, _, _, plan, cert⟩ := check_sound accepted
  exact ⟨call, plan, cert.planAccepted, cert.parsed,
    fun ctx hash implementation values inputs initial slots nextSlots admittedInputs
      admittedState => cert.accepted_iff noReturns ctx hash implementation values inputs initial
        slots nextSlots admittedInputs admittedState⟩

/-- Decide the premises of the standalone theorems for one relation file. -/
def checkCircuit (circuit : Circuit) (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  circuit.constraints.all (fun condition => (certify condition).isSome) &&
  circuit.outputs.all scalarOutput &&
  match Zkir.lowerCircuit circuit defaultRewrites, Zkir.lowerCircuit circuit,
      (ArtifactBytes.parse bytes).bind decode with
  | .ok shipped, .ok baseline, .ok relation =>
    (bytes == (shipped.pretty ++ "\n").toUTF8.data.toList) &&
    (decode shipped).toOption == some relation &&
    (decode baseline).isOk
  | _, _, _ => _root_.Bool.false

theorem checkCircuit_sound {circuit : Circuit} {bytes : ArtifactBytes.Bytes}
    (accepted : checkCircuit circuit bytes = _root_.Bool.true) :
    ∃ shipped baseline baselineRelation relation,
      ScalarCircuitAdmission circuit ∧
      Zkir.lowerCircuit circuit defaultRewrites = .ok shipped ∧
      Zkir.lowerCircuit circuit = .ok baseline ∧
      bytes = (shipped.pretty ++ "\n").toUTF8.data.toList ∧
      (ArtifactBytes.parse bytes).bind decode = .ok relation ∧
      decode shipped = .ok relation ∧
      decode baseline = .ok baselineRelation := by
  simp only [checkCircuit, Bool.and_eq_true, List.all_eq_true] at accepted
  obtain ⟨⟨constraints, outputs⟩, artifact⟩ := accepted
  split at artifact <;> try contradiction
  next shipped baseline relation lowered rewritesOff parsed =>
    simp only [Bool.and_eq_true, beq_iff_eq] at artifact
    obtain ⟨⟨emitted, decoded⟩, baselineDecoded⟩ := artifact
    cases found : decode baseline with
    | error => simp [found, Except.isOk, Except.toBool] at baselineDecoded
    | ok baselineRelation =>
      refine ⟨shipped, baseline, baselineRelation, relation, ⟨?_, fun outputItem inside =>
        scalarOutput_sound (outputs outputItem inside)⟩, lowered, rewritesOff, emitted, parsed,
        ok_of_toOption decoded, found⟩
      intro condition inside
      obtain ⟨admitted, _⟩ := Option.isSome_iff_exists.mp (constraints condition inside)
      exact admitted.down

/-- Standalone bytes that pass the check decode to a relation which publishes
`returns` exactly when the circuit runs and returns those values. -/
theorem checked_circuit_accepted_iff {circuit : Circuit} {bytes : ArtifactBytes.Bytes}
    (accepted : checkCircuit circuit bytes = _root_.Bool.true) :
    ∃ relation, (ArtifactBytes.parse bytes).bind decode = .ok relation ∧
      ∀ (ctx : EvalContext) (hash : Hash), HashAgreement ctx hash →
        ∀ (values : EvalEnv) (inputs : NativeRelation.Assignment) (returns : List Scalar),
          CanonicalInputs circuit values inputs →
          ((∃ assignment streams groups, CanonicalInputs circuit values assignment ∧
              Satisfies hash relation streams assignment groups returns) ↔
            ∃ result, circuit.run ctx values = .ok result ∧
              returns = result.map (fun binding => scalar (valueNumber binding.2))) := by
  obtain ⟨shipped, baseline, baselineRelation, relation, admission, lowered, rewritesOff, _,
    parsed, decoded, baselineDecoded⟩ := checkCircuit_sound accepted
  refine ⟨relation, parsed, fun ctx hash implementation values inputs returns canonical => ?_⟩
  constructor
  · rintro ⟨assignment, streams, groups, admitted, satisfies⟩
    obtain ⟨result, source, _, same, _⟩ :=
      ShippedCircuit.shipped_circuit_run_sound ctx hash implementation circuit values baseline
        shipped baselineRelation relation streams assignment groups admitted admission rewritesOff
        baselineDecoded lowered decoded satisfies.circuit
    exact ⟨result, source, satisfies.outputs.symm.trans same⟩
  · rintro ⟨result, source, rfl⟩
    obtain ⟨assignment, frame, satisfies⟩ :=
      ShippedCircuit.shipped_circuit_run_complete ctx hash implementation circuit values result
        inputs baseline shipped baselineRelation relation canonical admission rewritesOff
        baselineDecoded lowered decoded source
    refine ⟨assignment, _, _, ⟨canonical.unique, canonical.declared, canonical.complete, ?_⟩,
      satisfies⟩
    intro input inside value found typed
    exact (frame input.name).trans (canonical.binding input inside value found typed)

end Noctium.Verification.ShippedCertificate
