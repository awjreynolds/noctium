import Noctium.Verification.GenericStateReadCellEvaluation
import Noctium.Verification.GenericStateInputValues
import Noctium.Verification.GenericStateSchemaSpans
import Noctium.Verification.ScalarValidationMeaning
import Noctium.Verification.GuardedScalarInput

namespace Noctium.Verification.GenericStateReadAuthentication
open Backend NativeRelation ScalarNormalization NativeState
open GenericStateCellAdmission GenericStateInputValues

private theorem sourceCanonical (ctx : EvalContext) (ty : Ty)
    (value : ty.Denote) (modulus : ctx.modulus = Field.modulus)
    (canonical : Canonical ty value) :
    SourceEffects.canonicalValue ctx ty value = true := by
  cases ty with
  | native =>
    simpa [SourceEffects.canonicalValue, Canonical, sourceNumber?, modulus] using canonical.1
  | bool => rfl
  | uint maximum =>
    rcases canonical with ⟨bound, maximumBound, valueBound⟩
    have fieldBound : value < Field.modulus := by simpa [number] using bound
    simp [SourceEffects.canonicalValue, modulus, fieldBound,
      maximumBound, valueBound]
  | _ => simp [Canonical, sourceNumber?] at canonical

private theorem sourceStep_eq_runEffectWithEnv (ctx : EvalContext)
    (effect : Effect) (env : EvalEnv) (state : LedgerState)
    (noWriteTarget : effect.writeTarget = none) :
    SourceEffects.step ctx effect (env, state) = runEffectWithEnv ctx effect env state := by
  unfold SourceEffects.step
  exact runEffectsWithEnv_singleton_no_writeTarget ctx effect env state noWriteTarget

/-- A successful ordinary cell read excludes a currently published paged root
from its target. Callers use this exact fact to establish read availability. -/
theorem runEffectWithEnv_readCell_available (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name destination : String) (ty : Ty)
    (after : EvalEnv × LedgerState)
    (success : runEffectWithEnv ctx (.readCell name destination ty) env state = .ok after) :
    ¬ (name ∈ state.pagedPublished ∧
      ((∃ binding, binding ∈ ctx.pagedBindings ∧ binding.root = name) ∨
       (∃ binding, binding ∈ ctx.pagedBindingsV2 ∧ binding.root = name))) := by
  intro blocked
  rcases blocked with ⟨published, bound⟩
  rcases bound with legacy | fullWidth
  · have blockedLegacy : name ∈ state.pagedPublished ∧
        ∃ binding, binding ∈ ctx.pagedBindings ∧ binding.root = name :=
      ⟨published, legacy⟩
    simp [runEffectWithEnv, blockedLegacy,
      bind, Except.bind, throw, throwThe] at success
  · have blockedV2 : name ∈ state.pagedPublished ∧
        ∃ binding, binding ∈ ctx.pagedBindingsV2 ∧ binding.root = name :=
      ⟨published, fullWidth⟩
    simp [runEffectWithEnv, blockedV2,
      bind, Except.bind, throw, throwThe] at success

/-- Source-step spelling of `runEffectWithEnv_readCell_available`. -/
theorem sourceStep_readCell_available (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name destination : String) (ty : Ty)
    (after : SourceEffects.Frame)
    (success : SourceEffects.step ctx (.readCell name destination ty) (env, state) = .ok after) :
    ¬ (name ∈ state.pagedPublished ∧
      ((∃ binding, binding ∈ ctx.pagedBindings ∧ binding.root = name) ∨
       (∃ binding, binding ∈ ctx.pagedBindingsV2 ∧ binding.root = name))) := by
  rw [sourceStep_eq_runEffectWithEnv ctx (.readCell name destination ty) env state rfl] at success
  exact runEffectWithEnv_readCell_available ctx env state name destination ty after success

/-- A checked production cell-read segment authenticates the typed relation
candidate against the current source ledger slot. Earlier writes are allowed,
since the premise encodes the current tentative source state. -/
theorem readCell_candidate_source_step (ctx : EvalContext)
    (sourceEnv candidateEnv : EvalEnv) (state : List StateDecl)
    (current : LedgerState) (slots : List NativeState.Slot)
    (name destination : String) (ty : Ty)
    (base : Impact.Plan) (segment : List NativeState.Op)
    (slot : Nat) (candidate : ty.Denote)
    (reads : List NativeState.Cell) (after : NativeState.Machine)
    (compiled : Impact.appendEffect state (.readCell name destination ty) {} = .ok base)
    (found : state.findIdx? (·.name == name) = some slot)
    (declaration : StateDecl)
    (declarationAt : state[slot]? = some declaration)
    (named : declaration.name = name)
    (kind : declaration.kind = .cell ty)
    (encoded : GenericStateEncoding.encodeState state current = some slots)
    (readAvailable : ¬ (name ∈ current.pagedPublished ∧
      ((∃ binding, binding ∈ ctx.pagedBindings ∧ binding.root = name) ∨
       (∃ binding, binding ∈ ctx.pagedBindingsV2 ∧ binding.root = name))))
    (lookup : candidateEnv.lookup destination = some (Value.pack ty candidate))
    (canonical : Canonical ty candidate)
    (modulus : ctx.modulus = Field.modulus)
    (evaluated : base.operations.mapM (GenericStateOps.evalOp ctx candidateEnv) =
      .ok segment)
    (checked : NativeState.run segment ⟨[.vector slots], reads⟩ = some after) :
    SourceEffects.step ctx (.readCell name destination ty) (sourceEnv, current) =
      .ok ((destination, Value.pack ty candidate) :: sourceEnv, current) ∧
    after = ⟨[.vector slots], reads ++
      [NativeState.field (scalar (GenericStateEncoding.number ty candidate))]⟩ := by
  let scalarType := GenericStateReadCellEvaluation.scalarCellTypeOfCanonical canonical
  have alignment := GenericStateSchemaSpans.encoded_cell_alignment_none state current slots
    slot declaration ty declarationAt kind encoded
  have sourceFound : state.find? (·.name == name) = some declaration := by
    rw [List.find?_eq_bind_findIdx?_getElem?, found]
    exact declarationAt
  have scalarDeclaration : ScalarCellDeclaration state name ty :=
    ⟨declaration, sourceFound, kind, alignment⟩
  obtain ⟨actualSlot, actualFound, actualEval⟩ :=
    GenericStateReadCellEvaluation.readCell_candidate_eval state name destination
      ty base ctx candidateEnv candidate scalarType scalarDeclaration compiled lookup modulus canonical
  rw [found] at actualFound
  have sameSlot : actualSlot = slot := (Option.some.inj actualFound).symm
  subst actualSlot
  rw [actualEval] at evaluated
  cases evaluated
  obtain ⟨value, sourceLookup, sourceCanonicalValue, sameCell, final⟩ :=
    GenericStateSchemaSpans.readCell_source_typed state current slots slot
      declaration name ty
      (NativeState.field (scalar (GenericStateEncoding.number ty candidate))) reads after
      declarationAt named kind encoded checked
  have sameEncoding :
      GenericStateEncoding.encodeValue ty (Value.pack ty candidate) =
        GenericStateEncoding.encodeValue ty (Value.pack ty value) := by
    rw [GenericStateEncoding.encodeValue_pack ty candidate canonical,
      GenericStateEncoding.encodeValue_pack ty value sourceCanonicalValue]
    exact congrArg some sameCell
  have equal := GenericStateEncoding.encodeValue_pack_injective ty
    candidate value canonical sourceCanonicalValue sameEncoding
  subst value
  have checkedCanonical := sourceCanonical ctx ty candidate modulus canonical
  unfold SourceEffects.canonicalValue at checkedCanonical
  constructor
  · have noWriteTarget : (Effect.readCell name destination ty).writeTarget = none := rfl
    rw [sourceStep_eq_runEffectWithEnv ctx (.readCell name destination ty)
      sourceEnv current noWriteTarget]
    cases scalarType <;>
      simp [runEffectWithEnv, sourceLookup,
        number_pack_as _ candidate canonical, canonical_eq, checkedCanonical,
        readAvailable] <;> rfl
  · exact final

private theorem append_readCell_readIdentity (state : List StateDecl)
    (name destination : String) (ty : Ty) (base : Impact.Plan)
    (compiled : Impact.appendEffect state (.readCell name destination ty) {} = .ok base) :
    ∃ read, base.reads = [read] ∧ read.name = destination ∧ read.ty = ty := by
  simp only [Impact.appendEffect, ScalarValidationMeaning.bind_ok] at compiled
  rcases compiled with ⟨slot, _, value, _, result⟩
  have same := Except.ok.inj result
  subst base
  exact ⟨_, rfl, rfl, rfl⟩

/-- The read segment authenticates the exact witness scalar decoded from its
sole produced read descriptor. The VM consumes the current ledger encoding,
so this result also applies after an earlier source effect changes the cell. -/
theorem readCell_decoded_source_step (ctx : EvalContext)
    (sourceEnv candidateEnv : EvalEnv) (state : List StateDecl)
    (current : LedgerState) (slots : List NativeState.Slot)
    (name destination : String) (ty : Ty) (base : Impact.Plan)
    (segment : List NativeState.Op) (slot : Nat)
    (reads : List NativeState.Cell) (after : NativeState.Machine)
    (witness : Assignment)
    (compiled : Impact.appendEffect state (.readCell name destination ty) {} = .ok base)
    (found : state.findIdx? (·.name == name) = some slot)
    (declaration : StateDecl)
    (declarationAt : state[slot]? = some declaration)
    (named : declaration.name = name)
    (kind : declaration.kind = .cell ty)
    (encoded : GenericStateEncoding.encodeState state current = some slots)
    (readAvailable : ¬ (name ∈ current.pagedPublished ∧
      ((∃ binding, binding ∈ ctx.pagedBindings ∧ binding.root = name) ∨
       (∃ binding, binding ∈ ctx.pagedBindingsV2 ∧ binding.root = name))))
    (decoded : decodeReads base.reads witness = .ok candidateEnv)
    (typed : ty.validate {poseidon2 := true, stateCells := true, stateMaps := true} = .ok ())
    (bounded : (witness ("%input_" ++ destination)).val ≤ Native.sourceMaximum ty)
    (modulus : ctx.modulus = Field.modulus)
    (evaluated : base.operations.mapM (GenericStateOps.evalOp ctx candidateEnv) = .ok segment)
    (checked : NativeState.run segment ⟨[.vector slots], reads⟩ = some after) :
    ∃ candidate : ty.Denote,
      SourceEffects.step ctx (.readCell name destination ty) (sourceEnv, current) =
        .ok ((destination, Value.pack ty candidate) :: sourceEnv, current) ∧
      sourceScalar? ty candidate = some (witness ("%input_" ++ destination)) ∧
      after = ⟨[.vector slots], reads ++ [field (witness ("%input_" ++ destination))]⟩ := by
  obtain ⟨read, singleton, readName, readType⟩ :=
    append_readCell_readIdentity state name destination ty base compiled
  subst destination
  subst ty
  rw [singleton] at decoded
  obtain ⟨scalarType, environment⟩ :=
    decodeReads_singleton_success read witness candidateEnv decoded
  let input := witness ("%input_" ++ read.name)
  let candidate := sourceValue scalarType input
  have lookup : candidateEnv.lookup read.name = some (Value.pack read.ty candidate) := by
    rw [environment]
    simp [candidate, input]
  obtain ⟨canonical, exactValue⟩ := sourceValue_canonical scalarType input typed bounded
  obtain ⟨sourceStep, final⟩ := readCell_candidate_source_step ctx sourceEnv candidateEnv state
    current slots name read.name read.ty base segment slot candidate reads after compiled
    found declaration declarationAt named kind encoded readAvailable lookup canonical modulus evaluated checked
  have numberMatches := Option.some.inj
    ((GenericStateEncoding.sourceScalar_eq_field scalarType candidate).symm.trans exactValue)
  exact ⟨candidate, sourceStep, exactValue, by rw [final, numberMatches]⟩

/-- Authenticate the candidate decoded from the actual guarded read suffix.
When the source guard is active, the checked Impact suffix reads the same cell
into the source environment and appends that exact scalar to the read tape. -/
theorem active_guardedCell_read_decoded_source_step (ctx : EvalContext)
    (sourceEnv candidateEnv : EvalEnv) (state : List StateDecl)
    (current : LedgerState) (slots : List NativeState.Slot)
    (name destination : String) (ty : Ty) (condition : Expr .bool)
    (before plan base : Impact.Plan) (segment : List NativeState.Op) (slot : Nat)
    (reads : List NativeState.Cell) (after : NativeState.Machine) (witness : Assignment)
    (lowered : Impact.appendEffectWithActivity state (.readCell name destination ty)
      (some condition) before = .ok plan)
    (compiled : Impact.appendEffect state (.readCell name destination ty) {} = .ok base)
    (found : state.findIdx? (·.name == name) = some slot)
    (declaration : StateDecl)
    (declarationAt : state[slot]? = some declaration)
    (named : declaration.name = name)
    (kind : declaration.kind = .cell ty)
    (encoded : GenericStateEncoding.encodeState state current = some slots)
    (readAvailable : ¬ (name ∈ current.pagedPublished ∧
      ((∃ binding, binding ∈ ctx.pagedBindings ∧ binding.root = name) ∨
       (∃ binding, binding ∈ ctx.pagedBindingsV2 ∧ binding.root = name))))
    (decoded : decodeReads (plan.reads.drop before.reads.length) witness = .ok candidateEnv)
    (typed : ty.validate {poseidon2 := true, stateCells := true, stateMaps := true} = .ok ())
    (bounded : (witness ("%input_" ++ destination)).val ≤ Native.sourceMaximum ty)
    (modulus : ctx.modulus = Field.modulus)
    (active : condition.eval ctx sourceEnv = .ok true)
    (evaluated : (plan.operations.drop before.operations.length).mapM
      (GenericStateOps.evalOp ctx candidateEnv) = .ok segment)
    (checked : NativeState.run segment ⟨[.vector slots], reads⟩ = some after) :
    ∃ candidate : ty.Denote,
      runEffectsWithGuardsAndEnv ctx [.readCell name destination ty] [some condition]
          sourceEnv current = .ok ((destination, Value.pack ty candidate) :: sourceEnv, current) ∧
      sourceScalar? ty candidate = some (witness ("%input_" ++ destination)) ∧
      after = ⟨[.vector slots], reads ++ [field (witness ("%input_" ++ destination))]⟩ := by
  obtain ⟨operations, descriptors⟩ := GuardedEffectPrefix.appendEffectWithActivity_readCell_empty_chunk
    state name destination ty condition before plan base lowered compiled
  obtain ⟨read, singleton, _, readType⟩ :=
    append_readCell_readIdentity state name destination ty base compiled
  have readSuffix : plan.reads.drop before.reads.length = [{read with guard := some condition}] := by
    rw [descriptors, singleton]
    simp
  have baseDecoded : decodeReads base.reads witness = .ok candidateEnv := by
    rw [readSuffix] at decoded
    rw [singleton]
    have decoder : decodeRead {read with guard := some condition} witness =
        decodeRead read witness := by
      unfold decodeRead
      dsimp only []
      cases scalarType? read.ty <;> rfl
    simpa only [decodeReads, List.mapM_cons, decoder] using decoded
  have baseEvaluated : base.operations.mapM (GenericStateOps.evalOp ctx candidateEnv) =
      .ok segment := by
    simpa [operations] using evaluated
  obtain ⟨candidate, sourceStep, exactScalar, tape⟩ := readCell_decoded_source_step
    ctx sourceEnv candidateEnv state current slots name destination ty base segment slot
    reads after witness compiled found declaration declarationAt named kind encoded readAvailable
    baseDecoded typed bounded modulus baseEvaluated checked
  rw [singleton] at baseDecoded
  obtain ⟨first, _, firstDecoded, _, _⟩ :=
    decodeReads_cons_success read [] witness candidateEnv baseDecoded
  obtain ⟨support, _⟩ := decodeRead_success read witness first firstDecoded
  rw [readType] at support
  rw [GuardedScalarInput.run_active_scalarCell_read ctx sourceEnv current name destination
    support condition active]
  have sourceStepRun : runEffectWithEnv ctx (.readCell name destination ty) sourceEnv current =
      .ok ((destination, Value.pack ty candidate) :: sourceEnv, current) := by
    rw [← sourceStep_eq_runEffectWithEnv ctx (.readCell name destination ty)
      sourceEnv current (by rfl)]
    exact sourceStep
  exact ⟨candidate, sourceStepRun, exactScalar, tape⟩

end Noctium.Verification.GenericStateReadAuthentication
