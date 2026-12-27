import Noctium.Verification.ScalarCellZkirByteBinding
import Noctium.Verification.ScalarExpressionAdmission
import Noctium.Verification.ShippedApplicability
import Noctium.Verification.ShippedCircuit
import Noctium.Verification.ShippedEntrypoint
import Noctium.Verification.ShippedTranscript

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
open ShippedApplicability
open ShippedTranscript (Fits planFits)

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
    if kind : value.kind = .cell ty then
      some ⟨⟨value, found, kind⟩⟩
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

/-- Whether an output has a scalar type and an admitted scalar expression. -/
def scalarOutput (outputItem : Output) : _root_.Bool :=
  (type? outputItem.ty).isSome && (certify outputItem.value).isSome

theorem scalarOutput_sound {outputItem : Output}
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
  applicable : inputsApplicable sourceEntry.circuit = _root_.Bool.true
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
  fitting : plan.operations.all planFits = _root_.Bool.true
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

/-- Decide `Certified` for the ledger relation file of one entrypoint. The
check also refuses a program whose declarations or inputs no admitted state or
canonical assignment can have, including parts that the entrypoint never uses. -/
def check (state : List StateDecl) (sourceEntry : Entrypoint) (bytes : ArtifactBytes.Bytes) :
    _root_.Bool :=
  stateApplicable state && inputsApplicable sourceEntry.circuit &&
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
      schemaCheck expected && plan.operations.all planFits
    | _, _, _ => _root_.Bool.false
  | _, _, _, _ => _root_.Bool.false

theorem check_sound {state : List StateDecl} {sourceEntry : Entrypoint}
    {bytes : ArtifactBytes.Bytes}
    (accepted : check state sourceEntry bytes = _root_.Bool.true) :
    ∃ shipped baseline call baselineCall rows plan,
      Certified state sourceEntry bytes shipped baseline call baselineCall rows plan := by
  obtain ⟨gate, artifact⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨domain, source⟩ := Bool.and_eq_true_iff.mp gate
  simp only [sourceChecks, Bool.and_eq_true, List.all_eq_true] at source
  obtain ⟨⟨⟨⟨constraints, outputs⟩, effects⟩, active⟩, returns⟩ := source
  split at artifact <;> try contradiction
  next shipped baseline plan expected lowered rewritesOff planned schedule =>
    split at artifact <;> try contradiction
    next call baselineCall rows parsed baselineDecoded rowsParsed =>
      simp only [Bool.and_eq_true, beq_iff_eq] at artifact
      obtain ⟨⟨⟨⟨⟨emitted, decoded⟩, profile⟩, baselineProfile⟩, schema⟩, fitting⟩ := artifact
      refine ⟨shipped, baseline, call, baselineCall, rows, plan,
        (Bool.and_eq_true_iff.mp domain).2,
        ⟨?_, fun outputItem inside => scalarOutput_sound (outputs outputItem inside)⟩,
        ?_, List.all_eq_true.mpr active,
        fun outputItem inside => scalarOutput_sound (returns outputItem inside),
        lowered, emitted, parsed, decodesTo_sound decoded, rowsParsed, profile, planned, fitting,
        ?_, ?_,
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

/-- Checked bytes come from a program to which the theorems below apply: some
state is admitted and some assignment carries canonical inputs. -/
theorem check_applicable {state : List StateDecl} {sourceEntry : Entrypoint}
    {bytes : ArtifactBytes.Bytes}
    (accepted : check state sourceEntry bytes = _root_.Bool.true) :
    (∃ source slots, GenericStateEncoding.AdmittedState state source slots) ∧
      ∃ values assignment, CanonicalInputs sourceEntry.circuit values assignment := by
  have gate := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).1
  obtain ⟨declarations, inputs⟩ := Bool.and_eq_true_iff.mp gate
  exact ⟨applicable_state declarations, applicable_inputs inputs⟩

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

private theorem planOperations_fits (fitting : plan.operations.all planFits = _root_.Bool.true)
    {ctx : EvalContext} {values : EvalEnv} {assignment : NativeRelation.Assignment}
    {native : List NativeState.Op}
    (evaluated : planOperations sourceEntry plan ctx values assignment = .ok native) :
    ∀ op ∈ native, Fits op := by
  unfold planOperations at evaluated
  cases outputs : sourceEntry.circuit.outputs.mapM (evalOutput ctx values) with
  | error message => simp [outputs, Bind.bind, Except.bind] at evaluated
  | ok outputs' =>
    cases reads : GenericStateInputValues.decodeReads (plan.reads.drop
        (Impact.publicInputReadCount sourceEntry.circuit.inputs)) assignment with
    | error message => simp [outputs, reads, Bind.bind, Except.bind] at evaluated
    | ok reads' =>
      simp only [outputs, reads, Bind.bind, Except.bind] at evaluated
      exact ShippedTranscript.evaluated_fits fitting evaluated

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
      sourceEntry.circuit.run ctx values = .ok outputs ∧
      sourceEntry.run ctx values initial = .ok (outputs ++ returned, next) ∧
      GenericStateEncoding.encodeState state next = some nextSlots ∧
      final = ⟨[.vector nextSlots], finalReads⟩ ∧
      call.body.returns assignment =
        returned.map (fun binding => scalar (valueNumber binding.2)) := by
  obtain ⟨outputs, returned, next, nextSlots, finalReads, circuit, source, encoded, layout, _, _, _,
    _, returns⟩ :=
    ShippedEntrypoint.shipped_entrypoint_run_sound state sourceEntry shipped call ctx hash
      implementation values assignment streams publicGroups admittedInputs cert.circuitScope
      cert.effects cert.alwaysActive cert.returnScope cert.lowered cert.decoded rows
      cert.rowsParsed cert.profile satisfies initial slots admittedState plan cert.planAccepted
      cert.scalarSchema native final evaluated checked
  exact ⟨outputs, returned, next, nextSlots, finalReads, circuit, source, encoded, layout, returns⟩

/-- The values a source call returns, as the field elements the relation
publishes. `Entrypoint.run` lists the circuit outputs first. -/
def returnedValues (sourceEntry : Entrypoint) (result : EvalEnv) : List Scalar :=
  (result.drop sourceEntry.circuit.outputs.length).map fun binding =>
    scalar (valueNumber binding.2)

/-- `returnedValues` skips exactly the circuit outputs of a successful run. -/
theorem returnedValues_append {ctx : EvalContext} {values outputs returned : EvalEnv}
    (circuit : sourceEntry.circuit.run ctx values = .ok outputs) :
    returnedValues sourceEntry (outputs ++ returned) =
      returned.map (fun binding => scalar (valueNumber binding.2)) := by
  have length := congrArg List.length (ScalarWitnessConstruction.evalOutputs_names ctx values
    sourceEntry.circuit.outputs outputs
    (circuit_run_steps ctx sourceEntry.circuit values outputs circuit).2)
  simp only [List.length_map] at length
  simp [returnedValues, ← length]

/-- One ledger call that the certified bytes accept with a given assignment. The
assignment satisfies the shipped relation, the relation publishes `returned`, and
the operations run from `slots` to `nextSlots`. The operations are whatever the
transcript holds. Only their fields in order have to be those that the relation
publishes, because the ledger checks one flat vector. Neither this nor `Accepted`
runs the source, checks its conditions or mentions the compiled plan. -/
def AcceptedBy (call : ScalarCall) (hash : Hash) (assignment : NativeRelation.Assignment)
    (slots nextSlots : List Slot) (returned : List Scalar) : Prop :=
  ∃ streams publicGroups operations finalReads,
    CircuitSatisfies hash call.body streams assignment publicGroups ∧
    publicGroups.flatten = (NativeState.groups operations).flatten ∧
    (∀ op ∈ operations, Fits op) ∧
    call.body.returns assignment = returned ∧
    NativeState.run operations (GenericStateEncoding.initial slots) =
      some ⟨[.vector nextSlots], finalReads⟩

/-- One accepted ledger call for the source inputs in `values`. -/
def Accepted (sourceEntry : Entrypoint) (call : ScalarCall) (hash : Hash) (values : EvalEnv)
    (slots nextSlots : List Slot) (returned : List Scalar) : Prop :=
  ∃ assignment, CanonicalInputs sourceEntry.circuit values assignment ∧
    AcceptedBy call hash assignment slots nextSlots returned

/-- The certified relation admits no operations but those of the compiled plan.
A host that publishes others has a transcript that no proof fits. -/
theorem Certified.operations_planned [FlatRoot state]
    (cert : Certified state sourceEntry bytes shipped baseline call baselineCall rows plan)
    (ctx : EvalContext) (hash : Hash) (implementation : HashAgreement ctx hash)
    (values : EvalEnv) (assignment : NativeRelation.Assignment) (streams : InputStreams)
    (publicGroups : List (List Scalar)) (operations : List NativeState.Op)
    (admittedInputs : CanonicalInputs sourceEntry.circuit values assignment)
    (satisfies : CircuitSatisfies hash call.body streams assignment publicGroups)
    (published : publicGroups.flatten = (NativeState.groups operations).flatten)
    (fits : ∀ op ∈ operations, Fits op) :
    planOperations sourceEntry plan ctx values assignment = .ok operations := by
  obtain ⟨native, evaluated, rfl⟩ := ShippedTranscript.satisfied_operations state sourceEntry
    shipped call ctx hash implementation values assignment streams _ admittedInputs
    cert.circuitScope cert.effects cert.alwaysActive cert.lowered cert.decoded rows cert.rowsParsed
    cert.profile satisfies plan cert.planAccepted cert.scalarSchema cert.activeGroups
  cases ShippedTranscript.flat_inj (planOperations_fits cert.fitting evaluated) fits published
  exact evaluated

/-- The certified bytes accept a call from `slots` to `nextSlots` that returns
`returned` exactly when the source runs to that successor with those values.

`cert` holds the facts about the program and its bytes that `check` decides.
`implementation` says the relation and the source use the same hash.
`admittedInputs` says some assignment carries `values` within their declared
types, and `admittedState` that `slots` encodes the initial source state. -/
theorem Certified.accepted_iff
    (cert : Certified state sourceEntry bytes shipped baseline call baselineCall rows plan)
    (ctx : EvalContext) (hash : Hash) (implementation : HashAgreement ctx hash)
    (values : EvalEnv) (inputs : NativeRelation.Assignment)
    (initial : LedgerState) (slots nextSlots : List Slot) (returned : List Scalar)
    (admittedInputs : CanonicalInputs sourceEntry.circuit values inputs)
    (admittedState : GenericStateEncoding.AdmittedState state initial slots) :
    Accepted sourceEntry call hash values slots nextSlots returned ↔
      ∃ result next, sourceEntry.run ctx values initial = .ok (result, next) ∧
        GenericStateEncoding.encodeState state next = some nextSlots ∧
        returned = returnedValues sourceEntry result := by
  have : FlatRoot state := ⟨admittedState.slotBound⟩
  constructor
  · rintro ⟨assignment, canonical, streams, groups, native, finalReads, satisfies, published, fits,
      rfl, ran⟩
    have evaluated := cert.operations_planned ctx hash implementation values assignment streams
      groups native canonical satisfies published fits
    obtain ⟨outputs, carried, next, finalSlots, reads, circuit, source, encoded, layout, returns⟩ :=
      cert.sound ctx hash implementation values assignment streams _ initial slots native _
        canonical admittedState satisfies evaluated ran
    injection layout with stack _
    injection stack with root _
    injection root with same
    exact ⟨_, next, source, same ▸ encoded, returns.trans (returnedValues_append circuit).symm⟩
  · rintro ⟨result, next, source, encoded, rfl⟩
    obtain ⟨_, _, _, _, assignment, operations, finalSlots, finalReads, streams, _, _, _, _,
      canonical, _, satisfies, ran, _, evaluated, finalEncoded⟩ :=
      ShippedEntrypoint.shipped_entrypoint_run_complete state sourceEntry baseline shipped
        baselineCall call ctx hash implementation values result inputs initial next slots
        admittedInputs admittedState cert.circuitScope cert.effects cert.alwaysActive
        cert.returnScope plan cert.planAccepted cert.rewritesOff cert.baselineDecoded
        cert.baselineProfile cert.activeGroups cert.lowered cert.decoded source
    cases Option.some.inj (finalEncoded.symm.trans encoded)
    obtain ⟨_, _, _, _, _, circuit, same, _, _, returns⟩ :=
      cert.sound ctx hash implementation values assignment streams _ initial slots operations _
        canonical admittedState satisfies evaluated ran
    cases Except.ok.inj (same.symm.trans source)
    exact ⟨assignment, canonical, streams, _, operations, finalReads, satisfies, rfl,
      planOperations_fits cert.fitting evaluated,
      returns.trans (returnedValues_append circuit).symm, ran⟩

/-- The certified relation keeps its own inputs within their source types, so
every accepted assignment carries canonical inputs. -/
theorem Certified.assignment_canonical [FlatRoot state]
    (cert : Certified state sourceEntry bytes shipped baseline call baselineCall rows plan)
    {hash : Hash} {assignment : NativeRelation.Assignment} {slots nextSlots : List Slot}
    {returned : List Scalar} (accepted : AcceptedBy call hash assignment slots nextSlots returned) :
    CanonicalInputs sourceEntry.circuit (assignedInputs sourceEntry.circuit assignment)
      assignment := by
  have ⟨_, _, _, _, satisfies, _⟩ := accepted
  exact assigned_canonical cert.applicable
    (ShippedTranscript.satisfied_ranges cert.applicable cert.lowered cert.decoded cert.rowsParsed
      cert.profile (fun expected found => (cert.scalarSchema expected found).1) satisfies)

/-- Bytes that pass the check decode to one call whose accepted executions are
exactly the source executions, returned values included. `accepted`, the result
of the executable check, is the only premise that names the program alone. The
quantified premises say that the hash agrees with the source context, that the
inputs are canonical and that `slots` encodes the initial state. The last two
also restrict the program: every input must be scalar and every declaration
must be a scalar cell or map, whether or not the entrypoint uses it. The
contract has at most 15 ledger fields, since a larger root is nested. `check`
decides these restrictions, `stateRefusal` names the one that a state breaks,
and `check_applicable` shows that they can hold. -/
theorem checked_bytes_accepted_iff
    (accepted : check state sourceEntry bytes = _root_.Bool.true) :
    ∃ call, decodeScalarCallBytes bytes = .ok call ∧
      ∀ (ctx : EvalContext) (hash : Hash), HashAgreement ctx hash →
        ∀ (values : EvalEnv) (inputs : NativeRelation.Assignment) (initial : LedgerState)
          (slots nextSlots : List Slot) (returned : List Scalar),
          CanonicalInputs sourceEntry.circuit values inputs →
          GenericStateEncoding.AdmittedState state initial slots →
          (Accepted sourceEntry call hash values slots nextSlots returned ↔
            ∃ result next, sourceEntry.run ctx values initial = .ok (result, next) ∧
              GenericStateEncoding.encodeState state next = some nextSlots ∧
              returned = returnedValues sourceEntry result) := by
  obtain ⟨_, _, call, _, _, _, cert⟩ := check_sound accepted
  exact ⟨call, cert.parsed,
    fun ctx hash implementation values inputs initial slots nextSlots returned admittedInputs
      admittedState => cert.accepted_iff ctx hash implementation values inputs initial slots
        nextSlots returned admittedInputs admittedState⟩

/-- Whatever assignment a prover chose, checked bytes accept it only if it carries
canonical inputs. The accepted call is then a source run of those inputs. -/
theorem checked_bytes_canonical {call : ScalarCall}
    (accepted : check state sourceEntry bytes = _root_.Bool.true)
    (decoded : decodeScalarCallBytes bytes = .ok call) {hash : Hash}
    {assignment : NativeRelation.Assignment} {slots nextSlots : List Slot}
    {returned : List Scalar} (ran : AcceptedBy call hash assignment slots nextSlots returned) :
    CanonicalInputs sourceEntry.circuit (assignedInputs sourceEntry.circuit assignment)
      assignment := by
  obtain ⟨⟨_, _, admittedState⟩, _⟩ := check_applicable accepted
  have : FlatRoot state := ⟨admittedState.slotBound⟩
  obtain ⟨_, _, _, _, _, _, cert⟩ := check_sound accepted
  cases Except.ok.inj (decoded.symm.trans cert.parsed)
  exact cert.assignment_canonical ran

/-- Decide the premises of the standalone theorems for one relation file. -/
def checkCircuit (circuit : Circuit) (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  inputsApplicable circuit &&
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
  obtain ⟨⟨⟨_, constraints⟩, outputs⟩, artifact⟩ := accepted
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

/-- Some assignment carries canonical inputs of a checked standalone circuit. -/
theorem checkCircuit_applicable {circuit : Circuit} {bytes : ArtifactBytes.Bytes}
    (accepted : checkCircuit circuit bytes = _root_.Bool.true) :
    ∃ values assignment, CanonicalInputs circuit values assignment := by
  simp only [checkCircuit, Bool.and_eq_true] at accepted
  exact applicable_inputs accepted.1.1.1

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
