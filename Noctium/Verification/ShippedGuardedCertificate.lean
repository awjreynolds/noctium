import Noctium.Verification.ShippedCertificate
import Noctium.Verification.ShippedGuardedTranscript
import Noctium.Verification.ShippedGuardedWitness

/-! An executable check for shipped entrypoints whose effects run under
guards, and the source correspondence it gives. The strict call decoder has no
meaning for guarded transcript rows, so acceptance here is stated over the
guarded row view and the public transcript the artifact consumes. -/

namespace Noctium.Verification.ShippedGuardedCertificate

open Lean Backend NativeRelation ScalarNormalization NativeState
open GuardedImpactTranscript (ordinaryHolds)
open GuardedOutputRows (emittedReturnValues)
open GuardedStatementConsumption (consumeArtifact)
open ScalarExpressionAdmission (certify)
open ScalarGuardedPlanAdmission (ScalarEffect)
open ShippedCertificate (effect? returnedValues returnedValues_append scalarOutput
  scalarOutput_sound)
open ShippedApplicability
open ShippedGuarded (planOperations)
open ShippedTranscript (Fits planFits)
open ShippedGuardedWitness (ValidNames)
open ShippedRewrites (defaultRewrites)

/-- Every premise of the guarded shipped theorems that depends only on the
program, its state declaration and the emitted bytes. -/
structure Certified (state : List StateDecl) (sourceEntry : Entrypoint)
    (bytes : ArtifactBytes.Bytes) (shipped baseline : Json) (rows : List GuardedScalarRows.Row)
    (plan : Impact.Plan) : Prop where
  applicable : inputsApplicable sourceEntry.circuit = _root_.Bool.true
  circuitScope : ScalarCircuitAdmission sourceEntry.circuit
  effects : ∀ effect ∈ sourceEntry.effects, ScalarEffect state effect
  guardScope : ∀ condition, some condition ∈ sourceEntry.effectGuards → ScalarExpression condition
  returnScope : ∀ item ∈ sourceEntry.returns,
    ∃ _ : ScalarType item.ty, ScalarExpression item.value
  lowered : Zkir.lowerEntrypoint state sourceEntry defaultRewrites = .ok shipped
  emitted : bytes = (shipped.pretty ++ "\n").toUTF8.data.toList
  artifact : GuardedZkirArtifact.check bytes shipped = .ok rows
  planAccepted : Impact.lower state (Passes.pruneEntrypoint sourceEntry) = .ok plan
  fitting : plan.operations.all planFits = _root_.Bool.true
  names : ValidNames (Passes.pruneEntrypoint sourceEntry) plan
  rewritesOff : Zkir.lowerEntrypoint state sourceEntry = .ok baseline

private def sourceChecks (state : List StateDecl) (sourceEntry : Entrypoint) : _root_.Bool :=
  sourceEntry.circuit.constraints.all (fun condition => (certify condition).isSome) &&
  sourceEntry.circuit.outputs.all scalarOutput &&
  sourceEntry.effects.all (fun effect => (effect? state effect).isSome) &&
  sourceEntry.effectGuards.all (Option.all fun condition => (certify condition).isSome) &&
  sourceEntry.returns.all scalarOutput

private def namesCheck (ep : Entrypoint) (plan : Impact.Plan) : _root_.Bool :=
  (ep.circuit.inputs.map (·.name) ++
    (plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)).map (·.name)).all
      fun name => NativeRelationJson.validIdentifier ("%input_" ++ name)

/-- Decide `Certified` for the ledger relation file of one entrypoint. As in
the unguarded check, unused declarations and inputs must also be scalar. -/
def check (state : List StateDecl) (sourceEntry : Entrypoint) (bytes : ArtifactBytes.Bytes) :
    _root_.Bool :=
  stateApplicable state && inputsApplicable sourceEntry.circuit &&
  sourceChecks state sourceEntry &&
  match Zkir.lowerEntrypoint state sourceEntry defaultRewrites,
      Zkir.lowerEntrypoint state sourceEntry,
      Impact.lower state (Passes.pruneEntrypoint sourceEntry) with
  | .ok shipped, .ok _, .ok plan =>
    (bytes == (shipped.pretty ++ "\n").toUTF8.data.toList) &&
    (GuardedZkirArtifact.check bytes shipped).isOk &&
    plan.operations.all planFits &&
    namesCheck (Passes.pruneEntrypoint sourceEntry) plan
  | _, _, _ => _root_.Bool.false

theorem check_sound {state : List StateDecl} {sourceEntry : Entrypoint}
    {bytes : ArtifactBytes.Bytes}
    (accepted : check state sourceEntry bytes = _root_.Bool.true) :
    ∃ shipped baseline rows plan,
      Certified state sourceEntry bytes shipped baseline rows plan := by
  obtain ⟨gate, artifact⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨domain, source⟩ := Bool.and_eq_true_iff.mp gate
  simp only [sourceChecks, Bool.and_eq_true, List.all_eq_true] at source
  obtain ⟨⟨⟨⟨constraints, outputs⟩, effects⟩, guards⟩, returns⟩ := source
  split at artifact <;> try contradiction
  next shipped baseline plan lowered rewritesOff planned =>
    simp only [Bool.and_eq_true, beq_iff_eq] at artifact
    obtain ⟨⟨⟨emitted, decoded⟩, fitting⟩, names⟩ := artifact
    cases rowsDecoded : GuardedZkirArtifact.check bytes shipped with
    | error => simp [rowsDecoded, Except.isOk, Except.toBool] at decoded
    | ok rows =>
      simp only [namesCheck, List.all_append, Bool.and_eq_true, List.all_map, List.all_eq_true,
        Function.comp_apply] at names
      refine ⟨shipped, baseline, rows, plan,
        (Bool.and_eq_true_iff.mp domain).2,
        ⟨?_, fun item inside => scalarOutput_sound (outputs item inside)⟩, ?_, ?_,
        fun item inside => scalarOutput_sound (returns item inside), lowered, emitted, rowsDecoded,
        planned, fitting, names, rewritesOff⟩
      · intro condition inside
        obtain ⟨admitted, _⟩ := Option.isSome_iff_exists.mp (constraints condition inside)
        exact admitted.down
      · intro effect inside
        obtain ⟨admitted, _⟩ := Option.isSome_iff_exists.mp (effects effect inside)
        exact admitted.down
      · intro condition inside
        obtain ⟨admitted, _⟩ := Option.isSome_iff_exists.mp (guards (some condition) inside)
        exact admitted.down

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
  {shipped baseline : Json} {rows : List GuardedScalarRows.Row} {plan : Impact.Plan}

/-- One ledger call that certified guarded bytes accept with a given assignment.
The assignment satisfies every row outside the transcript. The artifact consumes
the fields of `operations` and the cells they read, so it skips every group whose
guard is false. It publishes `returned`, and the operations run from `slots` to
`nextSlots`. The operations are whatever the transcript holds. Neither this nor
`Accepted` runs the source, checks its conditions or mentions the compiled plan. -/
def AcceptedBy (bytes : ArtifactBytes.Bytes) (rows : List GuardedScalarRows.Row) (hash : Hash)
    (assignment : NativeRelation.Assignment) (slots nextSlots : List Slot)
    (returned : List Scalar) : Prop :=
  ∃ operations finalReads observations,
    (∀ row ∈ rows, ordinaryHolds hash assignment row) ∧
    consumeArtifact bytes assignment ⟨operations.flatMap ImpactStatementScalar.opFields,
      finalReads.map Cell.value⟩ = some observations ∧
    (∀ op ∈ operations, Fits op) ∧
    emittedReturnValues assignment rows = returned ∧
    NativeState.run operations (GenericStateEncoding.initial slots) =
      some ⟨[.vector nextSlots], finalReads⟩

/-- One accepted ledger call for the source inputs in `values`. -/
def Accepted (sourceEntry : Entrypoint) (bytes : ArtifactBytes.Bytes)
    (rows : List GuardedScalarRows.Row) (hash : Hash) (values : EvalEnv)
    (slots nextSlots : List Slot) (returned : List Scalar) : Prop :=
  ∃ assignment, CanonicalInputs sourceEntry.circuit values assignment ∧
    AcceptedBy bytes rows hash assignment slots nextSlots returned

/-- The certified guarded bytes accept a call from `slots` to `nextSlots` that
returns `returned` exactly when the source runs to that successor with those
values.

`cert` holds the facts about the program and its bytes that `check` decides.
`implementation` says the relation and the source use the same hash.
`admittedInputs` says some assignment carries `values` within their declared
types, and `admittedState` that `slots` encodes the initial source state. -/
theorem Certified.accepted_iff
    (cert : Certified state sourceEntry bytes shipped baseline rows plan)
    (ctx : EvalContext) (hash : Hash) (implementation : HashAgreement ctx hash)
    (values : EvalEnv) (inputs : NativeRelation.Assignment)
    (initial : LedgerState) (slots nextSlots : List Slot) (returned : List Scalar)
    (admittedInputs : CanonicalInputs sourceEntry.circuit values inputs)
    (admittedState : GenericStateEncoding.AdmittedState state initial slots) :
    Accepted sourceEntry bytes rows hash values slots nextSlots returned ↔
      ∃ result next, sourceEntry.run ctx values initial = .ok (result, next) ∧
        GenericStateEncoding.encodeState state next = some nextSlots ∧
        returned = returnedValues sourceEntry result := by
  have : FlatRoot state := ⟨admittedState.slotBound⟩
  have sound (assignment : NativeRelation.Assignment) (native : List NativeState.Op)
      (final : Machine) (canonical : CanonicalInputs sourceEntry.circuit values assignment)
      (ordinary : ∀ row ∈ rows, ordinaryHolds hash assignment row) :=
    ShippedGuarded.guarded_entrypoint_run_sound state sourceEntry defaultRewrites plan ctx hash
      implementation values assignment bytes shipped rows initial slots native final cert.lowered
      cert.artifact ordinary cert.planAccepted canonical cert.circuitScope cert.effects
      cert.guardScope cert.returnScope admittedState
  constructor
  · rintro ⟨assignment, canonical, native, finalReads, _, ordinary, consumed, fits, rfl, ran⟩
    have evaluated := ShippedGuardedTranscript.consumed_operations implementation cert.lowered
      cert.artifact ordinary cert.planAccepted canonical cert.circuitScope cert.effects
      cert.guardScope cert.fitting fits consumed
    obtain ⟨outputs, carried, next, finalSlots, reads, _, circuit, source, encoded, layout, _,
      returns⟩ := sound assignment native _ canonical ordinary evaluated ran
    injection layout with stack _
    injection stack with root _
    injection root with same
    exact ⟨_, next, source, same ▸ encoded, returns.trans (returnedValues_append circuit).symm⟩
  · rintro ⟨result, next, source, encoded, rfl⟩
    obtain ⟨assignment, operations, finalSlots, finalReads, canonical, ordinary, evaluated, ran,
      finalEncoded⟩ :=
      ShippedGuardedWitness.guarded_run_complete state sourceEntry baseline shipped bytes rows plan
        ctx hash implementation values result inputs initial next slots admittedInputs
        admittedState cert.circuitScope cert.effects cert.guardScope cert.returnScope
        cert.planAccepted cert.names cert.rewritesOff cert.lowered cert.artifact source
    cases Option.some.inj (finalEncoded.symm.trans encoded)
    obtain ⟨_, _, _, _, reads, observations, circuit, same, _, layout, consumed, returns⟩ :=
      sound assignment operations _ canonical ordinary evaluated ran
    cases Except.ok.inj (same.symm.trans source)
    injection layout with _ sameReads
    subst sameReads
    exact ⟨assignment, canonical, operations, finalReads, observations, ordinary, consumed,
      ShippedGuardedTranscript.planOperations_fits cert.fitting evaluated,
      returns.trans (returnedValues_append circuit).symm, ran⟩

/-- The certified rows keep the inputs within their source types, so every accepted
assignment carries canonical inputs. -/
theorem Certified.assignment_canonical [FlatRoot state]
    (cert : Certified state sourceEntry bytes shipped baseline rows plan) {hash : Hash}
    {assignment : NativeRelation.Assignment} {slots nextSlots : List Slot}
    {returned : List Scalar}
    (accepted : AcceptedBy bytes rows hash assignment slots nextSlots returned) :
    CanonicalInputs sourceEntry.circuit (assignedInputs sourceEntry.circuit assignment)
      assignment := by
  have ⟨_, _, _, ordinary, _⟩ := accepted
  exact assigned_canonical cert.applicable
    (ShippedGuardedTranscript.ordinary_ranges cert.applicable cert.lowered cert.artifact
      cert.planAccepted cert.effects ordinary)

/-- Bytes that pass the guarded check decode to rows whose accepted executions
are exactly the source executions, returned values included. Guards may be
false, in which case the effect is skipped on both sides. `accepted`, the
result of the executable check, is the only premise that names the program
alone. The quantified premises say that the hash agrees with the source
context, that the inputs are canonical and that `slots` encodes the initial
state. The last two also restrict the program: every input must be scalar and
every declaration must be a scalar cell or map, whether or not the entrypoint
uses it. The contract has at most 15 ledger fields, since a larger root is
nested. `check` decides these restrictions, `stateRefusal` names the one that a
state breaks, and `check_applicable` shows that they can hold. -/
theorem checked_bytes_accepted_iff
    (accepted : check state sourceEntry bytes = _root_.Bool.true) :
    ∃ rows,
      (GuardedZkirArtifact.decodeBytes bytes).map GuardedZkirArtifact.View.rows = .ok rows ∧
      ∀ (ctx : EvalContext) (hash : Hash), HashAgreement ctx hash →
        ∀ (values : EvalEnv) (inputs : NativeRelation.Assignment) (initial : LedgerState)
          (slots nextSlots : List Slot) (returned : List Scalar),
          CanonicalInputs sourceEntry.circuit values inputs →
          GenericStateEncoding.AdmittedState state initial slots →
          (Accepted sourceEntry bytes rows hash values slots nextSlots returned ↔
            ∃ result next, sourceEntry.run ctx values initial = .ok (result, next) ∧
              GenericStateEncoding.encodeState state next = some nextSlots ∧
              returned = returnedValues sourceEntry result) := by
  obtain ⟨_, _, rows, _, cert⟩ := check_sound accepted
  exact ⟨rows, (GuardedZkirArtifact.check_sound cert.artifact).1,
    fun ctx hash implementation values inputs initial slots nextSlots returned admittedInputs
      admittedState => cert.accepted_iff ctx hash implementation values inputs initial slots
        nextSlots returned admittedInputs admittedState⟩

/-- Whatever assignment a prover chose, checked guarded bytes accept it only if it
carries canonical inputs. The accepted call is then a source run of those inputs. -/
theorem checked_bytes_canonical
    (accepted : check state sourceEntry bytes = _root_.Bool.true)
    (decoded : (GuardedZkirArtifact.decodeBytes bytes).map GuardedZkirArtifact.View.rows =
      .ok rows) {hash : Hash} {assignment : NativeRelation.Assignment}
    {slots nextSlots : List Slot} {returned : List Scalar}
    (ran : AcceptedBy bytes rows hash assignment slots nextSlots returned) :
    CanonicalInputs sourceEntry.circuit (assignedInputs sourceEntry.circuit assignment)
      assignment := by
  obtain ⟨⟨_, _, admittedState⟩, _⟩ := check_applicable accepted
  have : FlatRoot state := ⟨admittedState.slotBound⟩
  obtain ⟨_, _, _, _, cert⟩ := check_sound accepted
  cases Except.ok.inj (decoded.symm.trans (GuardedZkirArtifact.check_sound cert.artifact).1)
  exact cert.assignment_canonical ran

end Noctium.Verification.ShippedGuardedCertificate
