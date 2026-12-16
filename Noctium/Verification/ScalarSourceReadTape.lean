import Noctium.Verification.GuardedSourceEffects
import Noctium.Verification.ImpactTypedEnvironment
import Noctium.Verification.GenericStateEncoding
import Noctium.Verification.GenericStateGuardTape
import Noctium.Verification.GenericStateInputValues
import Noctium.Verification.GenericStateReadCellEvaluation
import Noctium.Verification.ScalarCellSourceReads

namespace Noctium.Verification.ScalarSourceReadTape

open Backend NativeRelation ScalarNormalization

private def checkedScalarValue (ty : Ty) (raw : Option Value) :
    Except String NativeRelation.Scalar :=
  match raw with
  | none => .error "missing scalar source read value"
  | some raw =>
    match raw.as ty with
    | none => .error "mismatched scalar source read value"
    | some value =>
      if (ImpactTypedEnvironment.packedCanonical? ty raw).isSome then
        .ok (NativeRelation.scalar (GenericStateEncoding.number ty value))
      else .error "noncanonical scalar source read value"

private theorem packedCanonical_sound {ty : Ty} {raw : Value}
    (accepted : (ImpactTypedEnvironment.packedCanonical? ty raw).isSome = true) :
    ∃ value : ty.Denote,
      raw = Value.pack ty value ∧ Canonical ty value := by
  cases result : ImpactTypedEnvironment.packedCanonical? ty raw with
  | none => simp [result] at accepted
  | some packed =>
    simp [result] at accepted
    rcases packed with ⟨value, evidence⟩
    rcases evidence with ⟨packedValue, canonical⟩
    exact ⟨value, packedValue, canonical⟩

private theorem checkedScalarValue_sound {ty : Ty} {raw : Option Value}
    {scalarValue : NativeRelation.Scalar}
    (success : checkedScalarValue ty raw = .ok scalarValue) :
    ∃ value : ty.Denote,
      raw = some (Value.pack ty value) ∧ Canonical ty value ∧
      scalarValue = NativeRelation.scalar (GenericStateEncoding.number ty value) := by
  cases raw with
  | none => simp [checkedScalarValue] at success
  | some raw =>
    cases typed : raw.as ty with
    | none => simp [checkedScalarValue, typed] at success
    | some value =>
      cases accepted : (ImpactTypedEnvironment.packedCanonical? ty raw).isSome with
      | false => simp [checkedScalarValue, typed, accepted] at success
      | true =>
        simp only [checkedScalarValue, typed, accepted, ite_true,
          Except.ok.injEq] at success
        cases success
        obtain ⟨canonicalValue, packedRaw, canonical⟩ := packedCanonical_sound accepted
        have packedAs : (Value.pack ty canonicalValue).as ty = some value := by
          rw [← packedRaw]
          exact typed
        have sameValue : canonicalValue = value := by
          rw [ScalarNormalization.number_pack_as ty canonicalValue canonical] at packedAs
          exact Option.some.inj packedAs
        subst value
        exact ⟨canonicalValue, by simpa using packedRaw, canonical, rfl⟩

private theorem checkedScalarValue_complete {ty : Ty} {value : ty.Denote}
    (canonical : Canonical ty value) :
    checkedScalarValue ty (some (Value.pack ty value)) =
      .ok (NativeRelation.scalar (GenericStateEncoding.number ty value)) := by
  have typed : (Value.pack ty value).as ty = some value :=
    ScalarNormalization.number_pack_as ty value canonical
  have packed : (ImpactTypedEnvironment.packedCanonical? ty
      (Value.pack ty value)).isSome = true := by
    have scalarType : ScalarNormalization.ScalarType ty := by
      cases ty with
      | native => exact .native
      | bool => exact .bool
      | uint maximum => exact .uint maximum
      | bytes length => simp [ScalarNormalization.Canonical,
          ScalarNormalization.sourceNumber?] at canonical
      | opaqueBytes => simp [ScalarNormalization.Canonical,
          ScalarNormalization.sourceNumber?] at canonical
      | opaqueString => simp [ScalarNormalization.Canonical,
          ScalarNormalization.sourceNumber?] at canonical
      | jubjubScalar => simp [ScalarNormalization.Canonical,
          ScalarNormalization.sourceNumber?] at canonical
      | jubjubPoint => simp [ScalarNormalization.Canonical,
          ScalarNormalization.sourceNumber?] at canonical
      | foreign kind => simp [ScalarNormalization.Canonical,
          ScalarNormalization.sourceNumber?] at canonical
    cases scalarType with
    | native =>
      have valueBound : value < Field.modulus := by
        simpa [ScalarNormalization.Canonical,
          ScalarNormalization.sourceNumber?] using canonical
      simp [ImpactTypedEnvironment.packedCanonical?, Value.pack, valueBound]
    | bool => simp [ImpactTypedEnvironment.packedCanonical?, Value.pack]
    | uint maximum =>
      have bounds : value < Field.modulus ∧
          maximum ≤ ScalarPolicy.maxUint ∧ value ≤ maximum := by
        simpa [ScalarNormalization.Canonical,
          ScalarNormalization.sourceNumber?] using canonical
      simp [ImpactTypedEnvironment.packedCanonical?, Value.pack, bounds.1,
        bounds.2.1, bounds.2.2]
  simp [checkedScalarValue, typed, packed]

/-- A read's value evidence is attached to the destination in the frame
reached after that guarded source step. Non-read effects need no value claim. -/
def CanonicalReadAt (effect : Effect) (after : SourceEffects.Frame) : Prop :=
  match effect with
  | .readCell _ destination ty | .readMap _ destination _ ty _ =>
    ∃ value : ty.Denote,
      after.1.lookup destination = some (Value.pack ty value) ∧ Canonical ty value
  | _ => True

/-- Canonical-value evidence along the actual successful guarded steps. An
error contributes no later frame; fold success is supplied independently to
the completeness theorem. -/
def sourceReadValuesCanonical (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) :
    List (Effect × Nat) → SourceEffects.Frame → Prop
  | [], _ => True
  | item :: rest, before =>
    match GuardedSourceEffects.step ctx (guards[item.2]?.getD none) item.1 before with
    | .error _ => True
    | .ok middle =>
      CanonicalReadAt item.1 middle ∧
        sourceReadValuesCanonical ctx guards rest middle

/-- Read inputs recorded from the frame produced by one guarded source step.
Cell and map values must have the declared scalar type and be canonical.
Absence reads are accepted only without a guard. -/
private def effectEntries (guard : Option (Expr .bool)) (effect : Effect)
    (ordinal : Nat) (after : SourceEffects.Frame) :
    Except String (List (Impact.Read × NativeRelation.Scalar)) :=
  match effect with
  | .readCell _ destination ty =>
    match checkedScalarValue ty (after.1.lookup destination) with
    | .error message => .error message
    | .ok value => .ok [({name := destination, ty}, value)]
  | .readMap _ destination _ ty _ =>
    match checkedScalarValue ty (after.1.lookup destination) with
    | .error message => .error message
    | .ok value => .ok [({name := destination, ty}, value)]
  | .requireAbsent _ _ _ =>
    match guard with
    | none => .ok [({name := "_noctium_absence_" ++ toString ordinal, ty := .bool}, zero)]
    | some _ => .error "guarded requireAbsent is not supported by the scalar source read tape"
  | .require _ | .writeCell .. | .writeMap .. => .ok []
  | _ => .error "unsupported effect in the scalar source read tape"

private theorem effectEntries_complete (guard : Option (Expr .bool))
    (effect : Effect) (ordinal : Nat) (after : SourceEffects.Frame)
    (scope : GenericStateCheckedReadTrace.GuardedScalarReadEffect guard effect)
    (canonical : CanonicalReadAt effect after) :
    ∃ entries, effectEntries guard effect ordinal after = .ok entries := by
  cases scope with
  | unguarded scalarScope =>
    cases scalarScope with
    | readCell name destination ty =>
      obtain ⟨value, lookup, valueCanonical⟩ := canonical
      refine ⟨[({name := destination, ty},
        NativeRelation.scalar (GenericStateEncoding.number ty value))], ?_⟩
      simp [effectEntries, lookup, checkedScalarValue_complete valueCanonical]
    | readMap name destination keyTy valueTy key =>
      obtain ⟨value, lookup, valueCanonical⟩ := canonical
      refine ⟨[({name := destination, ty := valueTy},
        NativeRelation.scalar (GenericStateEncoding.number valueTy value))], ?_⟩
      simp [effectEntries, lookup, checkedScalarValue_complete valueCanonical]
    | requireAbsent name keyTy key =>
      let read : Impact.Read :=
        {name := "_noctium_absence_" ++ toString ordinal, ty := .bool}
      refine ⟨[(read, NativeRelation.zero)], ?_⟩
      simp [effectEntries, read]
    | require condition => exact ⟨[], by simp [effectEntries]⟩
    | writeCell name ty value => exact ⟨[], by simp [effectEntries]⟩
    | writeMap name keyTy valueTy key value => exact ⟨[], by simp [effectEntries]⟩
  | require condition => exact ⟨[], by simp [effectEntries]⟩
  | readCell condition name destination ty =>
    obtain ⟨value, lookup, valueCanonical⟩ := canonical
    refine ⟨[({name := destination, ty},
      NativeRelation.scalar (GenericStateEncoding.number ty value))], ?_⟩
    simp [effectEntries, lookup, checkedScalarValue_complete valueCanonical]
  | readMap condition name destination keyTy valueTy key =>
    obtain ⟨value, lookup, valueCanonical⟩ := canonical
    refine ⟨[({name := destination, ty := valueTy},
      NativeRelation.scalar (GenericStateEncoding.number valueTy value))], ?_⟩
    simp [effectEntries, lookup, checkedScalarValue_complete valueCanonical]
  | writeCell condition name ty value => exact ⟨[], by simp [effectEntries]⟩
  | writeMap condition name keyTy valueTy key value => exact ⟨[], by simp [effectEntries]⟩

private theorem effectEntries_properties (guard : Option (Expr .bool))
    (effect : Effect) (ordinal : Nat) (after : SourceEffects.Frame)
    (entries : List (Impact.Read × NativeRelation.Scalar))
    (success : effectEntries guard effect ordinal after = .ok entries) :
    ((entries.map Prod.fst).map GenericStateCheckedReadTrace.readMetadata =
      GenericStateCheckedReadTrace.effectReadChunk effect ordinal) ∧
    (∀ record ∈ entries, ScalarCellSourceReads.CanonicalReadRecord record) := by
  cases effect with
  | readCell name destination ty =>
    cases checked : checkedScalarValue ty (after.1.lookup destination) with
    | error message => simp [effectEntries, checked] at success
    | ok value =>
      simp only [effectEntries, checked, Except.ok.injEq] at success
      cases success
      have checkedCanonical := checkedScalarValue_sound checked
      constructor
      · simp [GenericStateCheckedReadTrace.effectReadChunk,
          GenericStateCheckedReadTrace.readMetadata]
      · intro record member
        simp only [List.mem_singleton] at member
        subst record
        obtain ⟨typedValue, _, canonical, scalarValue⟩ := checkedCanonical
        exact ⟨typedValue, canonical, scalarValue⟩
  | readMap name destination keyTy valueTy key =>
    cases checked : checkedScalarValue valueTy (after.1.lookup destination) with
    | error message => simp [effectEntries, checked] at success
    | ok value =>
      simp only [effectEntries, checked, Except.ok.injEq] at success
      cases success
      have checkedCanonical := checkedScalarValue_sound checked
      constructor
      · simp [GenericStateCheckedReadTrace.effectReadChunk,
          GenericStateCheckedReadTrace.readMetadata]
      · intro record member
        simp only [List.mem_singleton] at member
        subst record
        obtain ⟨typedValue, _, canonical, scalarValue⟩ := checkedCanonical
        exact ⟨typedValue, canonical, scalarValue⟩
  | requireAbsent name keyTy key =>
    cases guard with
    | none =>
      simp only [effectEntries, Except.ok.injEq] at success
      cases success
      constructor
      · simp [GenericStateCheckedReadTrace.effectReadChunk,
          GenericStateCheckedReadTrace.readMetadata]
      · intro record member
        simp only [List.mem_singleton] at member
        subst record
        refine ⟨false, ?_, ?_⟩
        · change ScalarNormalization.Canonical .bool false
          change 0 < Field.modulus ∧ True
          exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le ScalarPolicy.maxUint)
            ScalarPolicy.maxUint_lt_native, trivial⟩
        · simp [NativeRelation.zero, NativeRelation.scalar, GenericStateEncoding.number]
    | some condition => simp [effectEntries] at success
  | require condition =>
    simp [effectEntries] at success
    subst entries
    constructor
    · rfl
    · intro record member
      simp at member
  | writeCell name ty value =>
    simp [effectEntries] at success
    subst entries
    constructor
    · rfl
    · intro record member
      simp at member
  | writeMap name keyTy valueTy key value =>
    simp [effectEntries] at success
    subst entries
    constructor
    · rfl
    · intro record member
      simp at member
  | _ => simp [effectEntries] at success

/-- Exact value recorded for a scalar cell or map read. The value comes from
the destination in the frame after the guarded source step. Other effects do
not produce a scalar value claim. -/
def SourceReadHeadValue (effect : Effect) (after : SourceEffects.Frame)
    (head : List (Impact.Read × NativeRelation.Scalar)) : Prop :=
  match effect with
  | .readCell _ destination ty =>
    ∃ value : ty.Denote,
      after.1.lookup destination = some (Value.pack ty value) ∧
      Canonical ty value ∧ CanonicalReadAt effect after ∧
      head = [({name := destination, ty},
        NativeRelation.scalar (GenericStateEncoding.number ty value))]
  | .readMap _ destination _ ty _ =>
    ∃ value : ty.Denote,
      after.1.lookup destination = some (Value.pack ty value) ∧
      Canonical ty value ∧ CanonicalReadAt effect after ∧
      head = [({name := destination, ty},
        NativeRelation.scalar (GenericStateEncoding.number ty value))]
  | _ => True

private theorem effectEntries_sourceReadHeadValue (guard : Option (Expr .bool))
    (effect : Effect) (ordinal : Nat) (after : SourceEffects.Frame)
    (head : List (Impact.Read × NativeRelation.Scalar))
    (success : effectEntries guard effect ordinal after = .ok head) :
    SourceReadHeadValue effect after head := by
  cases effect with
  | readCell name destination ty =>
    cases checked : checkedScalarValue ty (after.1.lookup destination) with
    | error message => simp [effectEntries, checked] at success
    | ok scalarValue =>
      simp only [effectEntries, checked, Except.ok.injEq] at success
      cases success
      obtain ⟨value, lookup, canonical, recordedScalar⟩ :=
        checkedScalarValue_sound checked
      refine ⟨value, lookup, canonical, ⟨value, lookup, canonical⟩, ?_⟩
      simp [recordedScalar]
  | readMap name destination keyTy valueTy key =>
    cases checked : checkedScalarValue valueTy (after.1.lookup destination) with
    | error message => simp [effectEntries, checked] at success
    | ok scalarValue =>
      simp only [effectEntries, checked, Except.ok.injEq] at success
      cases success
      obtain ⟨value, lookup, canonical, recordedScalar⟩ :=
        checkedScalarValue_sound checked
      refine ⟨value, lookup, canonical, ⟨value, lookup, canonical⟩, ?_⟩
      simp [recordedScalar]
  | _ => simp [SourceReadHeadValue]

/-- Run each indexed singleton source step before recording its read values.
The guard lookup matches the production guarded fold, including out-of-range
indices. -/
def sourceReadInputs (ctx : EvalContext) (guards : List (Option (Expr .bool))) :
    List (Effect × Nat) → Nat → SourceEffects.Frame →
      Except String (List (Impact.Read × NativeRelation.Scalar) × SourceEffects.Frame)
  | [], _, frame => .ok ([], frame)
  | item :: rest, ordinal, before => do
      let guard := guards[item.2]?.getD none
      let middle ← GuardedSourceEffects.step ctx guard item.1 before
      let head ← effectEntries guard item.1 ordinal middle
      let (tail, final) ← sourceReadInputs ctx guards rest (ordinal + head.length) middle
      pure (head ++ tail, final)

def boundPagedMarkerName (ordinal : Nat) : String :=
  toString "_noctium_paged_marker_" ++ ordinal.repr

private def samePagedOpaqueBinding (left right : PagedOpaqueBinding) : Bool :=
  left.root == right.root && left.pages == right.pages && left.marker == right.marker

/-- The source metadata chunk with the extra marker descriptor used by a
bound paged Map write. Marker names use the live read count after the ordinary
source chunk. -/
def boundPagedMarkerMetadataChunk (bindings : List PagedOpaqueBinding)
    (effect : Effect) (ordinal : Nat) : List GenericStateCheckedReadTrace.ReadMetadata :=
  match effect with
    | .writeMap name .. =>
      if (bindings.find? (fun binding => binding.pages == name)).isSome then
        [(boundPagedMarkerName ordinal, .bool)]
      else []
    | _ => []

def effectReadChunkWithPagedMarkers (bindings : List PagedOpaqueBinding)
    (effect : Effect) (ordinal : Nat) : List GenericStateCheckedReadTrace.ReadMetadata :=
  (GenericStateGuardTape.effectReadChunkWithPagedMarkers bindings effect ordinal).map
    GenericStateCheckedReadTrace.readMetadata

private theorem effectReadChunkWithPagedMarkers_split (bindings : List PagedOpaqueBinding)
    (effect : Effect) (ordinal : Nat) :
    effectReadChunkWithPagedMarkers bindings effect ordinal =
      GenericStateCheckedReadTrace.effectReadChunk effect ordinal ++
        boundPagedMarkerMetadataChunk bindings effect
          (ordinal + (GenericStateCheckedReadTrace.effectReadChunk effect ordinal).length) := by
  cases effect with
  | writeMap name keyTy valueTy key value =>
    cases present : (bindings.find? (fun binding => binding.pages == name)).isSome with
    | false =>
      simp [effectReadChunkWithPagedMarkers,
        GenericStateGuardTape.effectReadChunkWithPagedMarkers,
        GenericStateGuardTape.boundPagedMarkerReadChunk, boundPagedMarkerMetadataChunk,
        boundPagedMarkerName, GenericStateGuardTape.pagedMarkerName,
        GenericStateCheckedReadTrace.effectReadChunk,
        GenericStateCheckedReadTrace.readMetadata, present]
    | true =>
      simp [effectReadChunkWithPagedMarkers,
        GenericStateGuardTape.effectReadChunkWithPagedMarkers,
        GenericStateGuardTape.boundPagedMarkerReadChunk, boundPagedMarkerMetadataChunk,
        boundPagedMarkerName, GenericStateGuardTape.pagedMarkerName,
        GenericStateCheckedReadTrace.effectReadChunk,
        GenericStateCheckedReadTrace.readMetadata, present]
  | _ =>
    simp [effectReadChunkWithPagedMarkers,
      GenericStateGuardTape.effectReadChunkWithPagedMarkers,
      GenericStateGuardTape.boundPagedMarkerReadChunk, boundPagedMarkerMetadataChunk,
      boundPagedMarkerName, GenericStateGuardTape.pagedMarkerName,
      GenericStateCheckedReadTrace.effectReadChunk,
      GenericStateCheckedReadTrace.readMetadata]

/-- Record the extra descriptor emitted by production for a bound paged Map
write. The source evaluator checks the marker for an unguarded write, so this
recorder rejects activity-guarded page writes until their skipped-write
semantics have a separate proof. -/
private def boundPagedMarkerEntries (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (guard : Option (Expr .bool))
    (effect : Effect) (ordinal : Nat) :
    Except String (List (Impact.Read × NativeRelation.Scalar)) :=
  match effect with
  | .writeMap name .. =>
    match bindings.find? (fun binding => binding.pages == name) with
    | none => .ok []
    | some binding =>
      if ctx.pagedBindings.any (fun candidate => samePagedOpaqueBinding candidate binding) then
        match guard with
        | none => .ok [({name := boundPagedMarkerName ordinal, ty := .bool}, zero)]
        | some _ => .error "activity-guarded paged Map marker reads are unsupported"
      else .error "paged Map marker binding differs from source context"
  | _ => .ok []

/-- Run each indexed source step and record its scalar values plus the marker
read for any unguarded write to a bound paged Map. The marker record advances
the next source absence ordinal exactly as the production read list does. -/
def sourceReadInputsWithPagedMarkers (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (bindings : List PagedOpaqueBinding) :
    List (Effect × Nat) → Nat → SourceEffects.Frame →
      Except String (List (Impact.Read × NativeRelation.Scalar) × SourceEffects.Frame)
  | [], _, frame => .ok ([], frame)
  | item :: rest, ordinal, before => do
      let guard := guards[item.2]?.getD none
      let middle ← GuardedSourceEffects.step ctx guard item.1 before
      let head ← effectEntries guard item.1 ordinal middle
      let marker ← boundPagedMarkerEntries ctx bindings guard item.1
        (ordinal + head.length)
      let (tail, final) ← sourceReadInputsWithPagedMarkers ctx guards bindings rest
        (ordinal + head.length + marker.length) middle
      pure (head ++ marker ++ tail, final)

private theorem boundPagedMarkerEntries_noBindings (ctx : EvalContext)
    (guard : Option (Expr .bool)) (effect : Effect) (ordinal : Nat) :
    boundPagedMarkerEntries ctx [] guard effect ordinal = .ok [] := by
  cases effect <;> simp [boundPagedMarkerEntries, List.find?]

/-- With no paged bindings, the marker-aware recorder is exactly the existing
source recorder, including its error and frame behavior. -/
theorem sourceReadInputsWithPagedMarkers_noBindings (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (items : List (Effect × Nat))
    (ordinal : Nat) (before : SourceEffects.Frame) :
    sourceReadInputsWithPagedMarkers ctx guards [] items ordinal before =
      sourceReadInputs ctx guards items ordinal before := by
  induction items generalizing ordinal before with
  | nil => rfl
  | cons item rest ih =>
    rcases item with ⟨effect, index⟩
    cases effect <;>
      simp [sourceReadInputsWithPagedMarkers, sourceReadInputs,
        boundPagedMarkerEntries_noBindings, ih,
        Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem boundPagedMarkerEntries_noPagedWrite (ctx : EvalContext)
    (bindings : List PagedOpaqueBinding) (guard : Option (Expr .bool))
    (effect : Effect) (ordinal : Nat)
    (noPagedWrite : GenericStateCheckedReadTrace.MapWriteTargetDisjoint bindings effect) :
    boundPagedMarkerEntries ctx bindings guard effect ordinal = .ok [] := by
  cases effect with
  | writeMap name keyTy valueTy key value =>
    have noBinding : bindings.find? (fun binding => binding.pages == name) = none := by
      simpa [GenericStateCheckedReadTrace.MapWriteTargetDisjoint,
        GuardedEffectPrefix.ReadTraceNoPagedMapWrite] using noPagedWrite
    simp [boundPagedMarkerEntries, noBinding]
  | _ => simp [boundPagedMarkerEntries]

/-- Without writes to bound pages, marker-aware recording reduces to the
ordinary source recorder, even when the entry carries unrelated bindings. -/
theorem sourceReadInputsWithPagedMarkers_noPagedWrites (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (bindings : List PagedOpaqueBinding)
    (items : List (Effect × Nat)) (ordinal : Nat) (before : SourceEffects.Frame)
    (noPagedWrites : GenericStateCheckedReadTrace.MapWriteItemsDisjoint bindings items) :
    sourceReadInputsWithPagedMarkers ctx guards bindings items ordinal before =
      sourceReadInputs ctx guards items ordinal before := by
  induction items generalizing ordinal before with
  | nil => rfl
  | cons item rest ih =>
    rcases item with ⟨effect, index⟩
    have noHead : GenericStateCheckedReadTrace.MapWriteTargetDisjoint bindings effect :=
      noPagedWrites effect (by simp)
    have noTail : GenericStateCheckedReadTrace.MapWriteItemsDisjoint bindings rest := by
      intro found member
      exact noPagedWrites found (by simp [member])
    cases first : GuardedSourceEffects.step ctx (guards[index]?.getD none) effect before with
    | error message =>
      simp [sourceReadInputsWithPagedMarkers, sourceReadInputs, first,
        Bind.bind, Except.bind]
    | ok middle =>
      cases head : effectEntries (guards[index]?.getD none) effect ordinal middle with
      | error message =>
        simp [sourceReadInputsWithPagedMarkers, sourceReadInputs, first, head,
          Bind.bind, Except.bind]
      | ok records =>
        have markerEmpty := boundPagedMarkerEntries_noPagedWrite ctx bindings
          (guards[index]?.getD none) effect (ordinal + records.length) noHead
        have tailEq := ih noTail (ordinal := ordinal + records.length) (before := middle)
        simp [sourceReadInputsWithPagedMarkers, sourceReadInputs, first, head, markerEmpty,
          tailEq, Bind.bind, Except.bind]

private theorem pagedMarkerZero_canonical (ordinal : Nat) :
    ScalarCellSourceReads.CanonicalReadRecord
      ({name := boundPagedMarkerName ordinal, ty := .bool}, zero) := by
  refine ⟨false, ?_, ?_⟩
  · change ScalarNormalization.Canonical .bool false
    change 0 < Field.modulus ∧ True
    exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le ScalarPolicy.maxUint)
      ScalarPolicy.maxUint_lt_native, trivial⟩
  · simp [NativeRelation.zero, NativeRelation.scalar, GenericStateEncoding.number]

private theorem boundPagedMarkerEntries_properties
    (ctx : EvalContext) (bindings : List PagedOpaqueBinding)
    (guard : Option (Expr .bool))
    (effect : Effect) (ordinal : Nat)
    (entries : List (Impact.Read × NativeRelation.Scalar))
    (success : boundPagedMarkerEntries ctx bindings guard effect ordinal = .ok entries) :
    (entries.map Prod.fst).map GenericStateCheckedReadTrace.readMetadata =
      boundPagedMarkerMetadataChunk bindings effect ordinal ∧
    (∀ record ∈ entries, ScalarCellSourceReads.CanonicalReadRecord record) := by
  cases effect with
  | writeMap name keyTy valueTy key value =>
    cases bound : bindings.find? (fun binding => binding.pages == name) with
    | none =>
      simp [boundPagedMarkerEntries, boundPagedMarkerMetadataChunk, bound] at success ⊢
      cases success
      constructor
      · rfl
      · simp
    | some found =>
      cases contextBound : ctx.pagedBindings.any
          (fun candidate => samePagedOpaqueBinding candidate found) with
      | false => simp [boundPagedMarkerEntries, bound, contextBound] at success
      | true =>
        cases guard with
        | none =>
          simp only [boundPagedMarkerEntries, bound, contextBound,
            ↓reduceIte, Except.ok.injEq] at success
          cases success
          constructor
          · simp [boundPagedMarkerMetadataChunk, bound, boundPagedMarkerName,
              GenericStateCheckedReadTrace.readMetadata]
          · intro record member
            simp only [List.mem_singleton] at member
            subst record
            exact pagedMarkerZero_canonical ordinal
        | some condition =>
          simp [boundPagedMarkerEntries, bound, contextBound] at success
  | _ =>
    simp [boundPagedMarkerEntries, boundPagedMarkerMetadataChunk] at success ⊢
    cases success
    constructor
    · rfl
    · simp

private theorem sourceReadInputsWithPagedMarkers_cons
    (ctx : EvalContext) (guards : List (Option (Expr .bool)))
    (bindings : List PagedOpaqueBinding) (item : Effect × Nat)
    (rest : List (Effect × Nat)) (ordinal : Nat)
    (before after : SourceEffects.Frame)
    (entries : List (Impact.Read × NativeRelation.Scalar))
    (success : sourceReadInputsWithPagedMarkers ctx guards bindings
      (item :: rest) ordinal before = .ok (entries, after)) :
    ∃ middle head marker tail,
      GuardedSourceEffects.step ctx (guards[item.2]?.getD none) item.1 before =
        .ok middle ∧
      effectEntries (guards[item.2]?.getD none) item.1 ordinal middle = .ok head ∧
      boundPagedMarkerEntries ctx bindings (guards[item.2]?.getD none) item.1
        (ordinal + head.length) = .ok marker ∧
      sourceReadInputsWithPagedMarkers ctx guards bindings rest
        (ordinal + head.length + marker.length) middle = .ok (tail, after) ∧
      entries = (head ++ marker) ++ tail := by
  cases first : GuardedSourceEffects.step ctx
      (guards[item.2]?.getD none) item.1 before with
  | error message =>
    simp [sourceReadInputsWithPagedMarkers, first, Bind.bind, Except.bind] at success
  | ok middle =>
    cases recorded : effectEntries (guards[item.2]?.getD none) item.1 ordinal middle with
    | error message =>
      simp [sourceReadInputsWithPagedMarkers, first, recorded,
        Bind.bind, Except.bind] at success
    | ok head =>
      cases markerRecorded : boundPagedMarkerEntries ctx bindings
          (guards[item.2]?.getD none) item.1 (ordinal + head.length) with
      | error message =>
        simp [sourceReadInputsWithPagedMarkers, first, recorded, markerRecorded,
          Bind.bind, Except.bind] at success
      | ok marker =>
        cases later : sourceReadInputsWithPagedMarkers ctx guards bindings rest
            (ordinal + head.length + marker.length) middle with
        | error message =>
          simp [sourceReadInputsWithPagedMarkers, first, recorded, markerRecorded,
            later, Bind.bind, Except.bind] at success
        | ok pair =>
          rcases pair with ⟨tail, final⟩
          simp only [sourceReadInputsWithPagedMarkers, first, recorded, markerRecorded,
            later, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
          cases success
          exact ⟨middle, head, marker, tail, rfl, recorded, markerRecorded,
            later, rfl⟩

/-- Invert one marker-aware recorder step. Ordinary source reads keep their
existing chunk, while a matching unguarded page write adds one canonical
Boolean record before the tail and advances the exact successor ordinal. -/
theorem sourceReadInputsWithPagedMarkers_cons_inversion (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (bindings : List PagedOpaqueBinding)
    (item : Effect × Nat) (rest : List (Effect × Nat)) (ordinal : Nat)
    (before after : SourceEffects.Frame)
    (entries : List (Impact.Read × NativeRelation.Scalar))
    (success : sourceReadInputsWithPagedMarkers ctx guards bindings
      (item :: rest) ordinal before = .ok (entries, after)) :
    ∃ middle head tail nextOrdinal,
      GuardedSourceEffects.step ctx (guards[item.2]?.getD none) item.1 before =
        .ok middle ∧
      nextOrdinal = ordinal + head.length ∧
      sourceReadInputsWithPagedMarkers ctx guards bindings rest nextOrdinal middle =
        .ok (tail, after) ∧
      entries = head ++ tail ∧
      (head.map Prod.fst).map GenericStateCheckedReadTrace.readMetadata =
        effectReadChunkWithPagedMarkers bindings item.1 ordinal ∧
      (∀ record ∈ head, ScalarCellSourceReads.CanonicalReadRecord record) ∧
      SourceReadHeadValue item.1 middle head := by
  obtain ⟨middle, sourceHead, markerHead, tail, first, recorded, markerRecorded,
    later, entriesShape⟩ := sourceReadInputsWithPagedMarkers_cons ctx guards
      bindings item rest ordinal before after entries success
  have sourceProperties := effectEntries_properties
    (guards[item.2]?.getD none) item.1 ordinal middle sourceHead recorded
  have sourceValue := effectEntries_sourceReadHeadValue
    (guards[item.2]?.getD none) item.1 ordinal middle sourceHead recorded
  have markerProperties := boundPagedMarkerEntries_properties ctx bindings
    (guards[item.2]?.getD none) item.1 (ordinal + sourceHead.length)
    markerHead markerRecorded
  have sourceLength : sourceHead.length =
      (GenericStateCheckedReadTrace.effectReadChunk item.1 ordinal).length := by
    have lengthEquality := congrArg List.length sourceProperties.1
    simpa only [List.length_map] using lengthEquality
  let head := sourceHead ++ markerHead
  let nextOrdinal := ordinal + head.length
  have later' : sourceReadInputsWithPagedMarkers ctx guards bindings rest nextOrdinal middle =
      .ok (tail, after) := by
    simpa [nextOrdinal, head, List.length_append, Nat.add_assoc] using later
  have entriesShape' : entries = head ++ tail := by
    simpa [head, List.append_assoc] using entriesShape
  have metadata : (head.map Prod.fst).map GenericStateCheckedReadTrace.readMetadata =
      effectReadChunkWithPagedMarkers bindings item.1 ordinal := by
    simp only [head, List.map_append]
    rw [sourceProperties.1, markerProperties.1, sourceLength]
    exact (effectReadChunkWithPagedMarkers_split bindings item.1 ordinal).symm
  have canonical : ∀ record ∈ head, ScalarCellSourceReads.CanonicalReadRecord record := by
    intro record member
    simp only [head, List.mem_append] at member
    rcases member with sourceMember | markerMember
    · exact sourceProperties.2 record sourceMember
    · exact markerProperties.2 record markerMember
  have headValue : SourceReadHeadValue item.1 middle head := by
    cases effect : item.1 with
    | readCell name destination ty =>
      have markerAccepted : boundPagedMarkerEntries ctx bindings
          (guards[item.2]?.getD none) (.readCell name destination ty)
          (ordinal + sourceHead.length) = .ok markerHead := by
        simpa [effect] using markerRecorded
      have markerEmpty : markerHead = [] := by
        simpa [boundPagedMarkerEntries] using (Except.ok.inj markerAccepted).symm
      simpa [effect, head, markerEmpty] using sourceValue
    | readMap name destination keyTy valueTy key =>
      have markerAccepted : boundPagedMarkerEntries ctx bindings
          (guards[item.2]?.getD none) (.readMap name destination keyTy valueTy key)
          (ordinal + sourceHead.length) = .ok markerHead := by
        simpa [effect] using markerRecorded
      have markerEmpty : markerHead = [] := by
        simpa [boundPagedMarkerEntries] using (Except.ok.inj markerAccepted).symm
      simpa [effect, head, markerEmpty] using sourceValue
    | _ => simp [SourceReadHeadValue, effect]
  refine ⟨middle, head, tail, nextOrdinal, first, ?_, later', entriesShape', metadata,
    canonical, headValue⟩
  rfl

/-- The marker-aware recorder retains the generated false-valued Boolean for
an unguarded absence check. A page marker cannot be attached to this effect. -/
theorem sourceReadInputsWithPagedMarkers_cons_absence (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (bindings : List PagedOpaqueBinding)
    (name : String) (keyTy : Ty) (key : Expr keyTy) (index ordinal : Nat)
    (rest : List (Effect × Nat)) (before after : SourceEffects.Frame)
    (entries : List (Impact.Read × NativeRelation.Scalar))
    (unguarded : guards[index]?.getD none = none)
    (success : sourceReadInputsWithPagedMarkers ctx guards bindings
      ((.requireAbsent name keyTy key, index) :: rest) ordinal before =
        .ok (entries, after)) :
    ({name := "_noctium_absence_" ++ toString ordinal, ty := .bool}, zero) ∈ entries := by
  obtain ⟨middle, head, marker, tail, _, recorded, markerRecorded, _, entriesShape⟩ :=
    sourceReadInputsWithPagedMarkers_cons ctx guards bindings
      (.requireAbsent name keyTy key, index) rest ordinal before after entries success
  have sourceHead : head =
      [({name := "_noctium_absence_" ++ toString ordinal, ty := .bool}, zero)] := by
    have recorded' : (Except.ok
        [({name := "_noctium_absence_" ++ toString ordinal, ty := .bool}, zero)] :
          Except String (List (Impact.Read × NativeRelation.Scalar))) =
          Except.ok head := by
      simpa [effectEntries, unguarded] using recorded
    exact (Except.ok.inj recorded').symm
  have markerEmpty : marker = [] := by
    have markerRecorded' : (.ok [] : Except String (List (Impact.Read × NativeRelation.Scalar))) =
        .ok marker := by
      simpa [boundPagedMarkerEntries] using markerRecorded
    exact (Except.ok.inj markerRecorded').symm
  rw [entriesShape, sourceHead, markerEmpty]
  simp

/-- One metadata chunk per source effect, including a bound page marker read
when production emits one. Later source ordinals use the expanded chunk size. -/
def readChunksWithPagedMarkers (bindings : List PagedOpaqueBinding) :
    List Effect → Nat → List (List GenericStateCheckedReadTrace.ReadMetadata) :=
  GenericStateGuardTape.readChunksWithPagedMarkers bindings

/-- Accepted source lowering exposes the public-input prefix followed by the
ordered metadata chunks, including bound page marker reads. -/
theorem lower_read_metadata_with_paged_markers (state : List StateDecl)
    (entry : Entrypoint) (plan : Impact.Plan)
    (accepted : Impact.lower state entry = .ok plan)
    (scope : GenericStateCheckedReadTrace.GuardedScalarReadEffects
      entry.effectGuards entry.effects.zipIdx) :
    ∃ inputPlan,
      Impact.publicInputPlan entry.circuit.inputs
        {pagedBindings := entry.pagedBindings} = .ok inputPlan ∧
      GenericStateCheckedReadTrace.planReadMetadata plan =
        GenericStateCheckedReadTrace.planReadMetadata inputPlan ++
          (readChunksWithPagedMarkers inputPlan.pagedBindings entry.effects
            inputPlan.reads.length).flatten := by
  obtain ⟨inputPlan, prefixAccepted, metadata⟩ :=
    GenericStateGuardTape.lower_read_metadata_with_paged_markers
      state entry plan accepted scope
  exact ⟨inputPlan, prefixAccepted, by simpa [readChunksWithPagedMarkers] using metadata⟩

/-- Every marker-aware source read pair occurs in the actual post-public read
suffix of the accepted plan. -/
theorem lower_read_metadata_with_paged_markers_source_member
    (state : List StateDecl) (entry : Entrypoint) (plan : Impact.Plan)
    (accepted : Impact.lower state entry = .ok plan)
    (scope : GenericStateCheckedReadTrace.GuardedScalarReadEffects
      entry.effectGuards entry.effects.zipIdx) :
    ∃ inputPlan,
      Impact.publicInputPlan entry.circuit.inputs
        {pagedBindings := entry.pagedBindings} = .ok inputPlan ∧
      ∀ name ty,
        (name, ty) ∈
          (readChunksWithPagedMarkers inputPlan.pagedBindings entry.effects
            inputPlan.reads.length).flatten →
        ∃ read,
          read ∈ plan.reads.drop inputPlan.reads.length ∧
          read.name = name ∧ read.ty = ty := by
  obtain ⟨inputPlan, prefixAccepted, metadata⟩ :=
    lower_read_metadata_with_paged_markers state entry plan accepted scope
  have suffixMetadata :
      (plan.reads.drop inputPlan.reads.length).map
        GenericStateCheckedReadTrace.readMetadata =
        (readChunksWithPagedMarkers inputPlan.pagedBindings entry.effects
          inputPlan.reads.length).flatten := by
    rw [List.map_drop]
    change (GenericStateCheckedReadTrace.planReadMetadata plan).drop
      inputPlan.reads.length = _
    rw [metadata]
    have prefixLength :
        (GenericStateCheckedReadTrace.planReadMetadata inputPlan).length =
          inputPlan.reads.length := by
      simp [GenericStateCheckedReadTrace.planReadMetadata]
    rw [← prefixLength, List.drop_append_length]
  refine ⟨inputPlan, prefixAccepted, ?_⟩
  intro name ty member
  have readMetadataMember :
      (name, ty) ∈ (plan.reads.drop inputPlan.reads.length).map
        GenericStateCheckedReadTrace.readMetadata := by
    rw [suffixMetadata]
    exact member
  obtain ⟨read, readMember, metadataEq⟩ := List.mem_map.mp readMetadataMember
  refine ⟨read, readMember, ?_, ?_⟩
  · simpa [GenericStateCheckedReadTrace.readMetadata] using congrArg Prod.fst metadataEq
  · simpa [GenericStateCheckedReadTrace.readMetadata] using congrArg Prod.snd metadataEq

/-- Successful marker-aware source recording follows the guarded source fold,
matches the production read metadata including page markers, and retains a
canonical typed scalar value for every record. -/
theorem sourceReadInputsWithPagedMarkers_sound (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (bindings : List PagedOpaqueBinding)
    (items : List (Effect × Nat)) (ordinal : Nat)
    (initial final : SourceEffects.Frame)
    (entries : List (Impact.Read × NativeRelation.Scalar))
    (success : sourceReadInputsWithPagedMarkers ctx guards bindings
      items ordinal initial = .ok (entries, final)) :
    GuardedSourceEffects.fold ctx guards items initial = .ok final ∧
      (entries.map Prod.fst).map GenericStateCheckedReadTrace.readMetadata =
        (readChunksWithPagedMarkers bindings (items.map Prod.fst) ordinal).flatten ∧
      (∀ record ∈ entries, ScalarCellSourceReads.CanonicalReadRecord record) := by
  induction items generalizing ordinal initial final entries with
  | nil =>
    simp only [sourceReadInputsWithPagedMarkers] at success
    cases success
    constructor
    · rfl
    constructor
    · rfl
    · intro record member
      simp at member
  | cons item rest ih =>
    obtain ⟨middle, head, tail, nextOrdinal, first, ordinalEq, later,
      entriesShape, headMetadata, headCanonical, _⟩ :=
      sourceReadInputsWithPagedMarkers_cons_inversion ctx guards bindings item rest
        ordinal initial final entries success
    obtain ⟨foldLater, metadataLater, canonicalLater⟩ :=
      ih nextOrdinal middle final tail later
    have headLength : head.length =
        (effectReadChunkWithPagedMarkers bindings item.1 ordinal).length := by
      have lengthEquality := congrArg List.length headMetadata
      simpa only [List.length_map] using lengthEquality
    have chunkLength : (effectReadChunkWithPagedMarkers bindings item.1 ordinal).length =
        (GenericStateGuardTape.effectReadChunkWithPagedMarkers bindings item.1 ordinal).length := by
      simp [effectReadChunkWithPagedMarkers]
    have nextOrdinalExact : nextOrdinal = ordinal +
        (GenericStateGuardTape.effectReadChunkWithPagedMarkers bindings item.1 ordinal).length := by
      calc
        nextOrdinal = ordinal + head.length := ordinalEq
        _ = ordinal + (effectReadChunkWithPagedMarkers bindings item.1 ordinal).length := by
          rw [headLength]
        _ = ordinal +
            (GenericStateGuardTape.effectReadChunkWithPagedMarkers bindings item.1 ordinal).length := by
          rw [chunkLength]
    constructor
    · rw [GuardedSourceEffects.fold_cons, first]
      exact foldLater
    constructor
    · simp only [entriesShape, List.map_append]
      rw [headMetadata, metadataLater]
      simp only [effectReadChunkWithPagedMarkers, readChunksWithPagedMarkers,
        GenericStateGuardTape.readChunksWithPagedMarkers, List.flatten_cons]
      rw [nextOrdinalExact]
      rfl
    · intro record member
      rw [entriesShape] at member
      rcases List.mem_append.mp member with headMember | tailMember
      · exact headCanonical record headMember
      · exact canonicalLater record tailMember

private theorem pagedBinding_matches_of_mem (binding : PagedOpaqueBinding) :
    ∀ bindings : List PagedOpaqueBinding, binding ∈ bindings →
      bindings.any (fun candidate => samePagedOpaqueBinding candidate binding) = true
  | [], member => by simp at member
  | head :: rest, member => by
      simp only [List.any_cons]
      rcases List.mem_cons.mp member with equal | inRest
      · subst head
        cases binding with
        | mk root pages marker => simp [samePagedOpaqueBinding]
      · rw [pagedBinding_matches_of_mem binding rest inRest]
        simp

private theorem pagedBinding_pages_match_of_mem (binding : PagedOpaqueBinding)
    (name : String) :
    ∀ bindings : List PagedOpaqueBinding, binding ∈ bindings → binding.pages = name →
      bindings.any (fun candidate => candidate.pages == name) = true
  | [], member, _ => by simp at member
  | head :: rest, member, pagesMatch => by
      simp only [List.any_cons]
      rcases List.mem_cons.mp member with same | later
      · subst head
        simp [pagesMatch]
      · rw [pagedBinding_pages_match_of_mem binding name rest later pagesMatch]
        simp

private theorem boundPagedMarkerEntries_complete (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (bindings : List PagedOpaqueBinding)
    (item : Effect × Nat) (ordinal : Nat) (items : List (Effect × Nat))
    (itemMember : item ∈ items)
    (preflight : GuardedSourceEffects.guardedPageWritePreflight ctx guards items = .ok ())
    (bindingsStable : ctx.pagedBindings = bindings) :
    ∃ entries,
      boundPagedMarkerEntries ctx bindings (guards[item.2]?.getD none) item.1 ordinal =
        .ok entries := by
  rcases item with ⟨effect, index⟩
  cases effect with
  | writeMap name keyTy valueTy key value =>
    cases bound : bindings.find? (fun binding => binding.pages == name) with
    | none =>
      exact ⟨[], by simp [boundPagedMarkerEntries, bound]⟩
    | some binding =>
      have bindingMember : binding ∈ bindings := List.mem_of_find?_eq_some bound
      have contextMember : binding ∈ ctx.pagedBindings := by
        rw [bindingsStable]
        exact bindingMember
      have contextBinding : ctx.pagedBindings.any
          (fun candidate => samePagedOpaqueBinding candidate binding) = true :=
        pagedBinding_matches_of_mem binding ctx.pagedBindings contextMember
      have pagesMatch : binding.pages = name :=
        beq_iff_eq.mp
          (List.find?_some (p := fun candidate : PagedOpaqueBinding =>
            candidate.pages == name) bound)
      cases guard : guards[index]?.getD none with
      | none =>
        refine ⟨[({name := boundPagedMarkerName ordinal, ty := .bool}, zero)], ?_⟩
        simp [boundPagedMarkerEntries, bound, contextBinding, guard]
      | some condition =>
        have pageIsBound : ctx.pagedBindings.any
            (fun candidate => candidate.pages == name) = true :=
          pagedBinding_pages_match_of_mem binding name ctx.pagedBindings
            contextMember pagesMatch
        have safe := GuardedSourceEffects.guardedPageWritePreflight_ok_implies_targetSafe
          ctx guards items preflight (.writeMap name keyTy valueTy key value, index)
          itemMember (by simp [guard])
        have safeFalse : ctx.pagedBindings.any
            (fun candidate => candidate.pages == name) = false := by
          simpa [GuardedSourceEffects.PagedPageWriteTargetSafe, Effect.writeTarget]
            using safe
        rw [pageIsBound] at safeFalse
        simp at safeFalse
  | _ =>
    exact ⟨[], by simp [boundPagedMarkerEntries]⟩

/-- A bound page write contributes exactly its generated marker read. This
specialized inversion is the ordinal bridge used by later absence effects. -/
theorem sourceReadInputsWithPagedMarkers_boundPagedMapWrite_cons_inversion
    (ctx : EvalContext) (guards : List (Option (Expr .bool)))
    (bindings : List PagedOpaqueBinding) (binding : PagedOpaqueBinding)
    (name : String) (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (index ordinal : Nat) (rest : List (Effect × Nat))
    (before after : SourceEffects.Frame)
    (entries : List (Impact.Read × NativeRelation.Scalar))
    (bindingFound : bindings.find? (fun candidate => candidate.pages == name) =
      some binding)
    (contextBindingMember : binding ∈ ctx.pagedBindings)
    (pagesMatch : binding.pages = name)
    (unguarded : guards[index]?.getD none = none)
    (success : sourceReadInputsWithPagedMarkers ctx guards bindings
      ((.writeMap name keyTy valueTy key value, index) :: rest) ordinal before =
        .ok (entries, after)) :
    ∃ middle tail,
      GuardedSourceEffects.step ctx none
        (.writeMap name keyTy valueTy key value) before = .ok middle ∧
      sourceReadInputsWithPagedMarkers ctx guards bindings rest (ordinal + 1) middle =
        .ok (tail, after) ∧
      entries = [({name := boundPagedMarkerName ordinal, ty := .bool}, zero)] ++ tail ∧
      before.2.cells.lookup binding.marker = some (.bool false) := by
  have bound : bindings.find? (fun candidate => candidate.pages == name) =
      some binding := bindingFound
  obtain ⟨middle, sourceHead, markerHead, tail, first, recorded, markerRecorded,
    later, entriesShape⟩ := sourceReadInputsWithPagedMarkers_cons ctx guards
      bindings (.writeMap name keyTy valueTy key value, index) rest ordinal before after
      entries success
  have sourceHeadEmpty : sourceHead = [] := by
    simp [effectEntries] at recorded
    exact recorded
  have markerHeadExact : markerHead =
      [({name := boundPagedMarkerName ordinal, ty := .bool}, zero)] := by
    rw [sourceHeadEmpty] at markerRecorded
    have contextBound : ctx.pagedBindings.any
        (fun candidate => samePagedOpaqueBinding candidate binding) = true :=
      pagedBinding_matches_of_mem binding ctx.pagedBindings contextBindingMember
    have emitted : boundPagedMarkerEntries ctx bindings none
        (.writeMap name keyTy valueTy key value) ordinal =
        .ok [({name := boundPagedMarkerName ordinal, ty := .bool}, zero)] := by
      simp [boundPagedMarkerEntries, bound, contextBound]
    have markerEquation : (Except.ok
        [({name := boundPagedMarkerName ordinal, ty := .bool}, zero)] :
          Except String (List (Impact.Read × NativeRelation.Scalar))) =
        .ok markerHead := by
      calc
        .ok [({name := boundPagedMarkerName ordinal, ty := .bool}, zero)] =
            boundPagedMarkerEntries ctx bindings none
              (.writeMap name keyTy valueTy key value) ordinal := emitted.symm
        _ = .ok markerHead := by simpa [sourceHeadEmpty, unguarded] using markerRecorded
    exact (Except.ok.inj markerEquation).symm
  have later' : sourceReadInputsWithPagedMarkers ctx guards bindings rest
      (ordinal + 1) middle = .ok (tail, after) := by
    simpa [sourceHeadEmpty, markerHeadExact, List.length_singleton] using later
  have entriesShape' : entries =
      [({name := boundPagedMarkerName ordinal, ty := .bool}, zero)] ++ tail := by
    simpa [sourceHeadEmpty, markerHeadExact] using entriesShape
  have sourceStep : SourceEffects.step ctx
      (.writeMap name keyTy valueTy key value) before = .ok middle := by
    calc
      SourceEffects.step ctx (.writeMap name keyTy valueTy key value) before =
          GuardedSourceEffects.step ctx none
            (.writeMap name keyTy valueTy key value) before :=
        (GuardedSourceEffects.step_unguarded ctx
          (.writeMap name keyTy valueTy key value) before).symm
      _ = GuardedSourceEffects.step ctx (guards[index]?.getD none)
          (.writeMap name keyTy valueTy key value) before := by rw [unguarded]
      _ = .ok middle := first
  rcases middle with ⟨finalEnv, finalState⟩
  have sourceTarget : ∃ finalEnv finalState,
      runEffectsWithEnv ctx [.writeMap name keyTy valueTy key value]
        before.1 before.2 = .ok (finalEnv, finalState) :=
    ⟨finalEnv, finalState, by simpa [SourceEffects.step] using sourceStep⟩
  have allowed := runEffectsWithEnv_singleton_writeMap_success_sourceTargetAllowed
    ctx before.1 before.2 name keyTy valueTy key value sourceTarget binding
    contextBindingMember
  have markerFalse : before.2.cells.lookup binding.marker = some (.bool false) := by
    rcases allowed with ⟨_, _, pageAllowed⟩
    rcases pageAllowed with pageNe | ⟨falseMarker, _⟩
    · exact False.elim (pageNe pagesMatch.symm)
    · exact falseMarker
  refine ⟨(finalEnv, finalState), tail, ?_, later', entriesShape', markerFalse⟩
  simpa [unguarded] using first

/-- A successful marker-aware recorder rejects an activity-guarded write to
one of its bound pages. -/
theorem sourceReadInputsWithPagedMarkers_boundPagedMapWrite_unguarded
    (ctx : EvalContext) (guards : List (Option (Expr .bool)))
    (bindings : List PagedOpaqueBinding) (binding : PagedOpaqueBinding)
    (name : String) (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (index ordinal : Nat) (rest : List (Effect × Nat))
    (before after : SourceEffects.Frame)
    (entries : List (Impact.Read × NativeRelation.Scalar))
    (bindingFound : bindings.find? (fun candidate => candidate.pages == name) =
      some binding)
    (contextBindingMember : binding ∈ ctx.pagedBindings)
    (success : sourceReadInputsWithPagedMarkers ctx guards bindings
      ((.writeMap name keyTy valueTy key value, index) :: rest) ordinal before =
        .ok (entries, after)) :
    guards[index]?.getD none = none := by
  obtain ⟨_, sourceHead, markerHead, _, _, sourceRecorded, markerRecorded, _, _⟩ :=
    sourceReadInputsWithPagedMarkers_cons ctx guards bindings
      (.writeMap name keyTy valueTy key value, index) rest ordinal before after entries success
  have sourceHeadEmpty : sourceHead = [] := by
    simp [effectEntries] at sourceRecorded
    exact sourceRecorded
  have contextBound : ctx.pagedBindings.any
      (fun candidate => samePagedOpaqueBinding candidate binding) = true :=
    pagedBinding_matches_of_mem binding ctx.pagedBindings contextBindingMember
  cases guard : guards[index]?.getD none with
  | none => rfl
  | some condition =>
    have impossible : boundPagedMarkerEntries ctx bindings (some condition)
        (.writeMap name keyTy valueTy key value) ordinal = .ok markerHead := by
      rw [sourceHeadEmpty] at markerRecorded
      simpa [guard, bindingFound] using markerRecorded
    simp [boundPagedMarkerEntries, bindingFound, contextBound] at impossible

/-- A candidate supplied for the generated page-marker read evaluates to the
native zero consumed by the bound Map write operation. -/
theorem boundPagedMarker_candidate_eval (ctx : EvalContext) (candidateEnv : EvalEnv)
    (entries : List (Impact.Read × NativeRelation.Scalar)) (ordinal : Nat)
    (candidates : ∀ record ∈ entries, ∃ support : ScalarNormalization.ScalarType record.1.ty,
      candidateEnv.lookup record.1.name = some (Value.pack record.1.ty
        (GenericStateInputValues.sourceValue support record.2)))
    (member : ({name := boundPagedMarkerName ordinal, ty := .bool}, zero) ∈ entries)
    (modulus : ctx.modulus = Field.modulus) :
    (Expr.cast .native
      (.ref (boundPagedMarkerName ordinal) : Expr .bool) : Expr .native).eval ctx candidateEnv =
        .ok 0 := by
  obtain ⟨support, lookup⟩ := candidates
    ({name := boundPagedMarkerName ordinal, ty := .bool}, zero) member
  have markerLookup : candidateEnv.lookup (boundPagedMarkerName ordinal) =
      some (.bool false) := by
    cases support with
    | bool =>
      simpa [GenericStateInputValues.sourceValue, NativeRelation.zero, Value.pack] using lookup
  have canonical : ScalarNormalization.Canonical .bool false := by
    change 0 < Field.modulus ∧ True
    exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le ScalarPolicy.maxUint)
      ScalarPolicy.maxUint_lt_native, trivial⟩
  have reference := GenericStateReadCellEvaluation.canonical_ref_eval ctx candidateEnv
    (boundPagedMarkerName ordinal) .bool false markerLookup modulus canonical
  have casted := ScalarNormalization.eval_cast_scalar ctx candidateEnv
    (.ref (boundPagedMarkerName ordinal) : Expr .bool) .bool .native false reference
  have zeroLtModulus : 0 < ctx.modulus := by
    rw [modulus]
    exact Nat.lt_of_le_of_lt (Nat.zero_le ScalarPolicy.maxUint)
      ScalarPolicy.maxUint_lt_native
  simpa [ScalarNormalization.scalarCast, ScalarNormalization.number, zeroLtModulus]
    using casted

/-- Completeness for one reached guarded step. Scalar cell and map reads need
their canonical destination value. Requirements and writes need no value
evidence. Absence recording is available only through the unguarded scope
constructor. -/
theorem sourceReadInputs_step_complete (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (effect : Effect) (index ordinal : Nat)
    (before after : SourceEffects.Frame)
    (scope : GenericStateCheckedReadTrace.GuardedScalarReadEffect
      (guards[index]?.getD none) effect)
    (stepSuccess : GuardedSourceEffects.step ctx (guards[index]?.getD none)
      effect before = .ok after)
    (canonical : CanonicalReadAt effect after) :
    ∃ entries,
      sourceReadInputs ctx guards [(effect, index)] ordinal before =
        .ok (entries, after) := by
  obtain ⟨entries, recorded⟩ := effectEntries_complete
    (guards[index]?.getD none) effect ordinal after scope canonical
  refine ⟨entries, ?_⟩
  simp only [sourceReadInputs, stepSuccess, recorded, bind, Except.bind,
    Pure.pure, Except.pure, List.append_nil]

private theorem sourceReadInputs_cons (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (item : Effect × Nat)
    (rest : List (Effect × Nat)) (ordinal : Nat) (before after : SourceEffects.Frame)
    (entries : List (Impact.Read × NativeRelation.Scalar))
    (success : sourceReadInputs ctx guards (item :: rest) ordinal before =
      .ok (entries, after)) :
    ∃ middle head tail,
      GuardedSourceEffects.step ctx (guards[item.2]?.getD none) item.1 before = .ok middle ∧
      effectEntries (guards[item.2]?.getD none) item.1 ordinal middle = .ok head ∧
      sourceReadInputs ctx guards rest (ordinal + head.length) middle = .ok (tail, after) ∧
      entries = head ++ tail := by
  cases first : GuardedSourceEffects.step ctx (guards[item.2]?.getD none) item.1 before with
  | error message => simp [sourceReadInputs, first, bind, Except.bind] at success
  | ok middle =>
    cases recorded : effectEntries (guards[item.2]?.getD none) item.1 ordinal middle with
    | error message => simp [sourceReadInputs, first, recorded, bind, Except.bind] at success
    | ok head =>
      cases later : sourceReadInputs ctx guards rest (ordinal + head.length) middle with
      | error message => simp [sourceReadInputs, first, recorded, later, bind, Except.bind] at success
      | ok pair =>
        rcases pair with ⟨tail, final⟩
        simp only [sourceReadInputs, first, recorded, later, bind, Except.bind,
          Pure.pure, Except.pure] at success
        cases success
        exact ⟨middle, head, tail, rfl, recorded, later, rfl⟩

/-- Invert one successful recorder cons. The returned successor ordinal is
the exact ordinal used for the tail fold. For cell and map reads, the head
record names the canonical packed value at the destination in the frame
returned by the successful guarded step. -/
theorem sourceReadInputs_cons_inversion (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (item : Effect × Nat)
    (rest : List (Effect × Nat)) (ordinal : Nat) (before after : SourceEffects.Frame)
    (entries : List (Impact.Read × NativeRelation.Scalar))
    (success : sourceReadInputs ctx guards (item :: rest) ordinal before =
      .ok (entries, after)) :
    ∃ middle head tail nextOrdinal,
      GuardedSourceEffects.step ctx (guards[item.2]?.getD none) item.1 before =
        .ok middle ∧
      nextOrdinal = ordinal + head.length ∧
      sourceReadInputs ctx guards rest nextOrdinal middle = .ok (tail, after) ∧
      entries = head ++ tail ∧
      (head.map Prod.fst).map GenericStateCheckedReadTrace.readMetadata =
        GenericStateCheckedReadTrace.effectReadChunk item.1 ordinal ∧
      (∀ record ∈ head, ScalarCellSourceReads.CanonicalReadRecord record) ∧
      SourceReadHeadValue item.1 middle head := by
  obtain ⟨middle, head, tail, first, recorded, later, entriesShape⟩ :=
    sourceReadInputs_cons ctx guards item rest ordinal before after entries success
  have ⟨headMetadata, headCanonical⟩ := effectEntries_properties
    (guards[item.2]?.getD none) item.1 ordinal middle head recorded
  have headValue := effectEntries_sourceReadHeadValue
    (guards[item.2]?.getD none) item.1 ordinal middle head recorded
  refine ⟨middle, head, tail, ordinal + head.length, first, rfl, ?_,
    entriesShape, headMetadata, headCanonical, headValue⟩
  simpa using later

/-- The recorded absence lane is the compiler's exact generated Boolean name
at the live read ordinal. Its source value is false. -/
theorem sourceReadInputs_cons_absence (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (name : String) (keyTy : Ty)
    (key : Expr keyTy) (index ordinal : Nat) (rest : List (Effect × Nat))
    (before after : SourceEffects.Frame) (entries : List (Impact.Read × Scalar))
    (unguarded : guards[index]?.getD none = none)
    (success : sourceReadInputs ctx guards ((.requireAbsent name keyTy key, index) :: rest)
      ordinal before = .ok (entries, after)) :
    ({name := "_noctium_absence_" ++ toString ordinal, ty := .bool}, zero) ∈ entries := by
  obtain ⟨_, head, tail, _, recorded, _, shape⟩ :=
    sourceReadInputs_cons ctx guards (.requireAbsent name keyTy key, index) rest
      ordinal before after entries success
  have exactHead : head =
      [({name := "_noctium_absence_" ++ toString ordinal, ty := .bool}, zero)] := by
    simpa [effectEntries, unguarded] using recorded.symm
  rw [shape, exactHead]
  simp

/-- Successful scalar source recording follows the guarded source fold,
matches the compiler's generated read metadata and retains canonical typed
values for every record. -/
theorem sourceReadInputs_sound (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (items : List (Effect × Nat))
    (ordinal : Nat) (initial final : SourceEffects.Frame)
    (entries : List (Impact.Read × NativeRelation.Scalar))
    (success : sourceReadInputs ctx guards items ordinal initial = .ok (entries, final)) :
    GuardedSourceEffects.fold ctx guards items initial = .ok final ∧
      (entries.map Prod.fst).map GenericStateCheckedReadTrace.readMetadata =
        (GenericStateCheckedReadTrace.readChunks (items.map Prod.fst) ordinal).flatten ∧
      (∀ record ∈ entries, ScalarCellSourceReads.CanonicalReadRecord record) := by
  induction items generalizing ordinal initial final entries with
  | nil =>
    simp only [sourceReadInputs] at success
    cases success
    constructor
    · rfl
    constructor
    · rfl
    · intro record member
      simp at member
  | cons item rest ih =>
    obtain ⟨middle, head, tail, first, recorded, later, entriesShape⟩ :=
      sourceReadInputs_cons ctx guards item rest ordinal initial final entries success
    obtain ⟨foldLater, metadataLater, canonicalLater⟩ :=
      ih (ordinal + head.length) middle final tail later
    have ⟨headMetadata, headCanonical⟩ := effectEntries_properties
      (guards[item.2]?.getD none) item.1 ordinal middle head recorded
    have headLength : head.length =
        (GenericStateCheckedReadTrace.effectReadChunk item.1 ordinal).length := by
      have lengthEquality := congrArg List.length headMetadata
      simpa only [List.length_map] using lengthEquality
    constructor
    · rw [GuardedSourceEffects.fold_cons, first]
      exact foldLater
    constructor
    · simp only [entriesShape, List.map_append]
      rw [headMetadata, metadataLater, headLength]
      rfl
    · intro record member
      rw [entriesShape] at member
      rcases List.mem_append.mp member with headMember | tailMember
      · exact headCanonical record headMember
      · exact canonicalLater record tailMember

/-- A successful supported guarded fold has a successful scalar source-read
tape when every reached read destination contains a typed canonical value.
The fold result and per-frame value evidence remain separate premises. -/
theorem sourceReadInputs_complete (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (items : List (Effect × Nat))
    (ordinal : Nat) (initial final : SourceEffects.Frame)
    (scope : GenericStateCheckedReadTrace.GuardedScalarReadEffects guards items)
    (foldSuccess : GuardedSourceEffects.fold ctx guards items initial = .ok final)
    (canonical : sourceReadValuesCanonical ctx guards items initial) :
    ∃ entries,
      sourceReadInputs ctx guards items ordinal initial = .ok (entries, final) ∧
      (entries.map Prod.fst).map GenericStateCheckedReadTrace.readMetadata =
        (GenericStateCheckedReadTrace.readChunks (items.map Prod.fst) ordinal).flatten ∧
      (∀ record ∈ entries, ScalarCellSourceReads.CanonicalReadRecord record) := by
  induction items generalizing ordinal initial final with
  | nil =>
    simp only [GuardedSourceEffects.fold_nil] at foldSuccess
    cases foldSuccess
    simp only [sourceReadInputs]
    refine ⟨[], rfl, ?_, ?_⟩
    · rfl
    · intro record member
      simp at member
  | cons item rest ih =>
    have scopeHead :
        GenericStateCheckedReadTrace.GuardedScalarReadEffect
          (guards[item.2]?.getD none) item.1 :=
      scope item (by simp)
    have scopeTail :
        GenericStateCheckedReadTrace.GuardedScalarReadEffects guards rest := by
      intro next member
      exact scope next (by simp [member])
    rw [GuardedSourceEffects.fold_cons] at foldSuccess
    cases first : GuardedSourceEffects.step ctx
        (guards[item.2]?.getD none) item.1 initial with
    | error message =>
      simp only [first, Except.bind] at foldSuccess
      cases foldSuccess
    | ok middle =>
      simp only [first, Except.bind] at foldSuccess
      have canonicalAtMiddle : CanonicalReadAt item.1 middle := by
        simp [sourceReadValuesCanonical, first] at canonical
        exact canonical.1
      have canonicalLater :
          sourceReadValuesCanonical ctx guards rest middle := by
        have evidence := canonical
        simp [sourceReadValuesCanonical, first] at evidence
        exact evidence.2
      obtain ⟨head, headSuccess⟩ := effectEntries_complete
        (guards[item.2]?.getD none) item.1 ordinal middle scopeHead canonicalAtMiddle
      obtain ⟨tail, tailSuccess, _, _⟩ := ih (ordinal := ordinal + head.length)
        (initial := middle) (final := final) scopeTail foldSuccess canonicalLater
      have recordSuccess :
          sourceReadInputs ctx guards (item :: rest) ordinal initial =
            .ok (head ++ tail, final) := by
        simp only [sourceReadInputs, first, headSuccess, tailSuccess, bind,
          Except.bind, Pure.pure, Except.pure]
      obtain ⟨_, metadata, canonicalRecords⟩ := sourceReadInputs_sound
        ctx guards (item :: rest) ordinal initial final (head ++ tail) recordSuccess
      exact ⟨head ++ tail, recordSuccess, metadata, canonicalRecords⟩

/-- A successful supported guarded fold has a successful marker-aware scalar
source-read tape when reached reads are canonical, page-write preflight
succeeds, and the recorder uses the same paged bindings as the source
context. Bound page writes remain supported when they are unguarded. -/
theorem sourceReadInputsWithPagedMarkers_complete (ctx : EvalContext)
    (guards : List (Option (Expr .bool))) (bindings : List PagedOpaqueBinding)
    (items : List (Effect × Nat)) (ordinal : Nat) (initial final : SourceEffects.Frame)
    (scope : GenericStateCheckedReadTrace.GuardedScalarReadEffects guards items)
    (foldSuccess : GuardedSourceEffects.fold ctx guards items initial = .ok final)
    (canonical : sourceReadValuesCanonical ctx guards items initial)
    (preflight : GuardedSourceEffects.guardedPageWritePreflight ctx guards items = .ok ())
    (bindingsStable : ctx.pagedBindings = bindings) :
    ∃ entries,
      sourceReadInputsWithPagedMarkers ctx guards bindings items ordinal initial =
        .ok (entries, final) ∧
      (entries.map Prod.fst).map GenericStateCheckedReadTrace.readMetadata =
        (readChunksWithPagedMarkers bindings (items.map Prod.fst) ordinal).flatten ∧
      (∀ record ∈ entries, ScalarCellSourceReads.CanonicalReadRecord record) := by
  induction items generalizing ordinal initial final with
  | nil =>
    simp only [GuardedSourceEffects.fold_nil] at foldSuccess
    cases foldSuccess
    simp only [sourceReadInputsWithPagedMarkers]
    refine ⟨[], rfl, ?_, ?_⟩
    · rfl
    · intro record member
      simp at member
  | cons item rest ih =>
    have scopeHead :
        GenericStateCheckedReadTrace.GuardedScalarReadEffect
          (guards[item.2]?.getD none) item.1 :=
      scope item (by simp)
    have scopeTail :
        GenericStateCheckedReadTrace.GuardedScalarReadEffects guards rest := by
      intro next member
      exact scope next (by simp [member])
    rw [GuardedSourceEffects.fold_cons] at foldSuccess
    cases first : GuardedSourceEffects.step ctx
        (guards[item.2]?.getD none) item.1 initial with
    | error message =>
      simp only [first, Except.bind] at foldSuccess
      cases foldSuccess
    | ok middle =>
      simp only [first, Except.bind] at foldSuccess
      have canonicalAtMiddle : CanonicalReadAt item.1 middle := by
        simp [sourceReadValuesCanonical, first] at canonical
        exact canonical.1
      have canonicalLater : sourceReadValuesCanonical ctx guards rest middle := by
        have evidence := canonical
        simp [sourceReadValuesCanonical, first] at evidence
        exact evidence.2
      obtain ⟨head, headSuccess⟩ := effectEntries_complete
        (guards[item.2]?.getD none) item.1 ordinal middle scopeHead canonicalAtMiddle
      obtain ⟨marker, markerSuccess⟩ := boundPagedMarkerEntries_complete
        ctx guards bindings item (ordinal + head.length) (item :: rest) (by simp)
        preflight bindingsStable
      have targetSafe := GuardedSourceEffects.guardedPageWritePreflight_ok_implies_targetSafe
        ctx guards (item :: rest) preflight
      have tailTargetSafe : GuardedSourceEffects.GuardedPageWritePreflightTargetSafe
          ctx guards rest := by
        intro candidate member active
        exact targetSafe candidate (by simp [member]) active
      have tailPreflight := GuardedSourceEffects.guardedPageWritePreflight_ok_of_targetSafe
        ctx guards rest tailTargetSafe
      obtain ⟨tail, tailSuccess, _, _⟩ := ih
        (ordinal := ordinal + head.length + marker.length)
        (initial := middle) (final := final) scopeTail foldSuccess canonicalLater
        tailPreflight
      have recordSuccess :
          sourceReadInputsWithPagedMarkers ctx guards bindings (item :: rest) ordinal initial =
            .ok ((head ++ marker) ++ tail, final) := by
        simp only [sourceReadInputsWithPagedMarkers, first, headSuccess, markerSuccess,
          tailSuccess, Bind.bind, Except.bind, Pure.pure, Except.pure]
      obtain ⟨_, metadata, canonicalRecords⟩ := sourceReadInputsWithPagedMarkers_sound
        ctx guards bindings (item :: rest) ordinal initial final
        ((head ++ marker) ++ tail) recordSuccess
      exact ⟨(head ++ marker) ++ tail, recordSuccess, metadata, canonicalRecords⟩

end Noctium.Verification.ScalarSourceReadTape
