import Noctium.Verification.ShippedCertificate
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
open ShippedGuarded (planOperations)
open ShippedGuardedWitness (ValidNames)
open ShippedRewrites (defaultRewrites)

/-- Every premise of the guarded shipped theorems that depends only on the
program, its state declaration and the emitted bytes. -/
structure Certified (state : List StateDecl) (sourceEntry : Entrypoint)
    (bytes : ArtifactBytes.Bytes) (shipped baseline : Json) (rows : List GuardedScalarRows.Row)
    (plan : Impact.Plan) : Prop where
  circuitScope : ScalarCircuitAdmission sourceEntry.circuit
  effects : ∀ effect ∈ sourceEntry.effects, ScalarEffect state effect
  guardScope : ∀ condition, some condition ∈ sourceEntry.effectGuards → ScalarExpression condition
  returnScope : ∀ item ∈ sourceEntry.returns,
    ∃ _ : ScalarType item.ty, ScalarExpression item.value
  lowered : Zkir.lowerEntrypoint state sourceEntry defaultRewrites = .ok shipped
  emitted : bytes = (shipped.pretty ++ "\n").toUTF8.data.toList
  artifact : GuardedZkirArtifact.check bytes shipped = .ok rows
  planAccepted : Impact.lower state (Passes.pruneEntrypoint sourceEntry) = .ok plan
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

/-- Decide `Certified` for the ledger relation file of one entrypoint. -/
def check (state : List StateDecl) (sourceEntry : Entrypoint) (bytes : ArtifactBytes.Bytes) :
    _root_.Bool :=
  sourceChecks state sourceEntry &&
  match Zkir.lowerEntrypoint state sourceEntry defaultRewrites,
      Zkir.lowerEntrypoint state sourceEntry,
      Impact.lower state (Passes.pruneEntrypoint sourceEntry) with
  | .ok shipped, .ok _, .ok plan =>
    (bytes == (shipped.pretty ++ "\n").toUTF8.data.toList) &&
    (GuardedZkirArtifact.check bytes shipped).isOk &&
    namesCheck (Passes.pruneEntrypoint sourceEntry) plan
  | _, _, _ => _root_.Bool.false

theorem check_sound {state : List StateDecl} {sourceEntry : Entrypoint}
    {bytes : ArtifactBytes.Bytes}
    (accepted : check state sourceEntry bytes = _root_.Bool.true) :
    ∃ shipped baseline rows plan,
      Certified state sourceEntry bytes shipped baseline rows plan := by
  obtain ⟨source, artifact⟩ := Bool.and_eq_true_iff.mp accepted
  simp only [sourceChecks, Bool.and_eq_true, List.all_eq_true] at source
  obtain ⟨⟨⟨⟨constraints, outputs⟩, effects⟩, guards⟩, returns⟩ := source
  split at artifact <;> try contradiction
  next shipped baseline plan lowered rewritesOff planned =>
    simp only [Bool.and_eq_true, beq_iff_eq] at artifact
    obtain ⟨⟨emitted, decoded⟩, names⟩ := artifact
    cases rowsDecoded : GuardedZkirArtifact.check bytes shipped with
    | error => simp [rowsDecoded, Except.isOk, Except.toBool] at decoded
    | ok rows =>
      simp only [namesCheck, List.all_append, Bool.and_eq_true, List.all_map, List.all_eq_true,
        Function.comp_apply] at names
      refine ⟨shipped, baseline, rows, plan,
        ⟨?_, fun item inside => scalarOutput_sound (outputs item inside)⟩, ?_, ?_,
        fun item inside => scalarOutput_sound (returns item inside), lowered, emitted, rowsDecoded,
        planned, names, rewritesOff⟩
      · intro condition inside
        obtain ⟨admitted, _⟩ := Option.isSome_iff_exists.mp (constraints condition inside)
        exact admitted.down
      · intro effect inside
        obtain ⟨admitted, _⟩ := Option.isSome_iff_exists.mp (effects effect inside)
        exact admitted.down
      · intro condition inside
        obtain ⟨admitted, _⟩ := Option.isSome_iff_exists.mp (guards (some condition) inside)
        exact admitted.down

variable {state : List StateDecl} {sourceEntry : Entrypoint} {bytes : ArtifactBytes.Bytes}
  {shipped baseline : Json} {rows : List GuardedScalarRows.Row} {plan : Impact.Plan}

/-- One accepted ledger call over certified guarded bytes. A single assignment
carries the source inputs, satisfies every row outside the transcript and
names the VM operations, which leave out the groups whose guard is false. The
artifact consumes the public transcript of exactly those operations and the
cells they read. It publishes `returned`, and the operations run from `slots`
to `nextSlots`. No clause runs the source or checks its conditions. -/
def Accepted (sourceEntry : Entrypoint) (bytes : ArtifactBytes.Bytes)
    (rows : List GuardedScalarRows.Row) (plan : Impact.Plan) (ctx : EvalContext) (hash : Hash)
    (values : EvalEnv) (slots nextSlots : List Slot) (returned : List Scalar) : Prop :=
  ∃ assignment operations finalReads observations,
    CanonicalInputs sourceEntry.circuit values assignment ∧
    planOperations sourceEntry plan ctx values assignment = .ok operations ∧
    (∀ row ∈ rows, ordinaryHolds hash assignment row) ∧
    consumeArtifact bytes assignment ⟨operations.flatMap ImpactStatementScalar.opFields,
      finalReads.map Cell.value⟩ = some observations ∧
    emittedReturnValues assignment rows = returned ∧
    NativeState.run operations (GenericStateEncoding.initial slots) =
      some ⟨[.vector nextSlots], finalReads⟩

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
    Accepted sourceEntry bytes rows plan ctx hash values slots nextSlots returned ↔
      ∃ result next, sourceEntry.run ctx values initial = .ok (result, next) ∧
        GenericStateEncoding.encodeState state next = some nextSlots ∧
        returned = returnedValues sourceEntry result := by
  have sound (assignment : NativeRelation.Assignment) (native : List NativeState.Op)
      (final : Machine) (canonical : CanonicalInputs sourceEntry.circuit values assignment)
      (ordinary : ∀ row ∈ rows, ordinaryHolds hash assignment row) :=
    ShippedGuarded.guarded_entrypoint_run_sound state sourceEntry defaultRewrites plan ctx hash
      implementation values assignment bytes shipped rows initial slots native final cert.lowered
      cert.artifact ordinary cert.planAccepted canonical cert.circuitScope cert.effects
      cert.guardScope cert.returnScope admittedState
  constructor
  · rintro ⟨assignment, native, finalReads, _, canonical, evaluated, ordinary, _, rfl, ran⟩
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
    exact ⟨assignment, operations, finalReads, observations, canonical, evaluated, ordinary,
      consumed, returns.trans (returnedValues_append circuit).symm, ran⟩

/-- Bytes that pass the guarded check decode to rows whose accepted executions
are exactly the source executions, returned values included. Guards may be
false, in which case the effect is skipped on both sides. The only premise on
the program is `accepted`, the result of the executable check. The quantified
premises say that the hash agrees with the source context, that the inputs are
canonical and that `slots` encodes the initial state. -/
theorem checked_bytes_accepted_iff
    (accepted : check state sourceEntry bytes = _root_.Bool.true) :
    ∃ rows plan,
      Impact.lower state (Passes.pruneEntrypoint sourceEntry) = .ok plan ∧
      (GuardedZkirArtifact.decodeBytes bytes).map GuardedZkirArtifact.View.rows = .ok rows ∧
      ∀ (ctx : EvalContext) (hash : Hash), HashAgreement ctx hash →
        ∀ (values : EvalEnv) (inputs : NativeRelation.Assignment) (initial : LedgerState)
          (slots nextSlots : List Slot) (returned : List Scalar),
          CanonicalInputs sourceEntry.circuit values inputs →
          GenericStateEncoding.AdmittedState state initial slots →
          (Accepted sourceEntry bytes rows plan ctx hash values slots nextSlots returned ↔
            ∃ result next, sourceEntry.run ctx values initial = .ok (result, next) ∧
              GenericStateEncoding.encodeState state next = some nextSlots ∧
              returned = returnedValues sourceEntry result) := by
  obtain ⟨_, _, rows, plan, cert⟩ := check_sound accepted
  exact ⟨rows, plan, cert.planAccepted, (GuardedZkirArtifact.check_sound cert.artifact).1,
    fun ctx hash implementation values inputs initial slots nextSlots returned admittedInputs
      admittedState => cert.accepted_iff ctx hash implementation values inputs initial slots
        nextSlots returned admittedInputs admittedState⟩

end Noctium.Verification.ShippedGuardedCertificate
