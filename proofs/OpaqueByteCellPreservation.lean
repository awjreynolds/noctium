import proofs.OpaqueByteWitnessNative
import Noctium.Verification.NativeState

namespace OpaqueByteCellPreservation

open Noctium
open Noctium.Verification
open Noctium.Verification.NativeState

abbrev Projection := NativeRelation.Scalar

/-- Reuse the witness-to-compressor binding from the native proof. The bridge
adds the typed source Cell and its corresponding native slot without restating
that binding's codec, length, or compressor claims. -/
abbrev CellEncoding (ctx : EvalContext) (bytes : List Nat) (projection : Projection) : Prop :=
  ∃ atom, OpaqueByteWitnessNative.RawBinding ctx (.opaqueBytes bytes) atom bytes projection

/-- A source OpaqueBytes Cell and its native scalar projection describe the
same typed root slot under an explicit suffix-01 Compress binding. -/
def Represents (ctx : EvalContext) (name : String) (slot : Nat)
    (source : LedgerState) (nativeSlots : List Slot)
    (bytes : List Nat) (projection : Projection) : Prop :=
  source.cells.lookup name = some (.opaqueBytes bytes) ∧
  nativeSlots[slot]? = some (.cell (NativeState.field projection)) ∧
  CellEncoding ctx bytes projection

def TargetUnbound (ctx : EvalContext) (name : String) : Prop :=
  (∀ binding ∈ ctx.pagedBindings,
    name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages) ∧
  (∀ binding ∈ ctx.pagedBindingsV2, binding.names.contains name = Bool.false)

def nativeWriteOperations (slot : Nat) (projection : Projection) : List NativeState.Op :=
  [.push (NativeState.field (NativeRelation.scalar slot)) _root_.Bool.false,
    .push (NativeState.field projection) _root_.Bool.true,
    .insert 1]

def nativeReadOperations (slot : Nat) (projection : Projection) : List NativeState.Op :=
  [.dup, .index slot _root_.Bool.false, .popeq (NativeState.field projection)]

def sourceWriteState (source : LedgerState) (name : String) (bytes : List Nat) : LedgerState :=
  {source with cells := updateAssoc name (.opaqueBytes bytes) source.cells}

private theorem opaqueValue_as (ctx : EvalContext) (bytes : List Nat)
    (canonical : SourceEffects.canonicalValue ctx .opaqueBytes bytes = Bool.true) :
    (Value.opaqueBytes bytes).as .opaqueBytes = some bytes := by
  change (if SourceEffects.canonicalValue ctx .opaqueBytes bytes then some bytes else none) = _
  simp [canonical]

private theorem opaqueRef_eval (ctx : EvalContext) (env : EvalEnv) (name : String)
    (bytes : List Nat) (canonical : SourceEffects.canonicalValue ctx .opaqueBytes bytes = Bool.true)
    (lookup : env.lookup name = some (.opaqueBytes bytes)) :
    (Expr.ref name : Expr .opaqueBytes).eval ctx env = .ok bytes := by
  rw [Expr.eval, lookup]
  simp only [opaqueValue_as ctx bytes canonical, canonical_eq]
  unfold SourceEffects.canonicalValue at canonical
  simp only [canonical]
  rfl

/-- The production evaluator writes any well-typed OpaqueBytes reference to
any unpaged Cell, preserving the caller environment and every other field. -/
theorem source_write_cell (ctx : EvalContext) (env : EvalEnv) (source : LedgerState)
    (name inputName : String) (old bytes : List Nat) (projection : Projection)
    (encoding : CellEncoding ctx bytes projection)
    (targetUnbound : TargetUnbound ctx name)
    (present : source.cells.lookup name = some (.opaqueBytes old))
    (oldCanonical : SourceEffects.canonicalValue ctx .opaqueBytes old = Bool.true)
    (input : env.lookup inputName = some (.opaqueBytes bytes)) :
    runEffectsWithEnv ctx [.writeCell name .opaqueBytes (.ref inputName)] env source =
      .ok (env, sourceWriteState source name bytes) := by
  rcases encoding with ⟨atom, binding⟩
  have oldValue := opaqueValue_as ctx old oldCanonical
  have inputValue := opaqueRef_eval ctx env inputName bytes binding.canonical input
  have direct : runEffectWithEnv ctx (.writeCell name .opaqueBytes (.ref inputName)) env source =
      .ok (env, sourceWriteState source name bytes) := by
    have noPagedRoot : ctx.pagedBindings.any (fun binding => binding.root == name) = Bool.false := by
      apply List.any_eq_false.mpr
      intro pageBinding hmem
      by_cases same : pageBinding.root == name
      ·
        have rootEq : pageBinding.root = name := beq_iff_eq.mp same
        exact False.elim ((targetUnbound.1 pageBinding hmem).2.1 rootEq.symm)
      · simp [same]
    unfold runEffectWithEnv
    simp [noPagedRoot, present, oldValue, inputValue, sourceWriteState, updateAssoc,
      Bind.bind, Except.bind]
    rfl
  rw [runEffectsWithEnv_singleton_unbound_writeTarget ctx
    (.writeCell name .opaqueBytes (.ref inputName)) env source name rfl
    targetUnbound.1 targetUnbound.2]
  exact direct

/-- The production evaluator reads the same logical OpaqueBytes value from an
unpaged Cell into the requested environment name. -/
theorem source_read_cell (ctx : EvalContext) (env : EvalEnv) (source : LedgerState)
    (name destination : String) (bytes : List Nat) (projection : Projection)
    (encoding : CellEncoding ctx bytes projection)
    (targetUnbound : TargetUnbound ctx name)
    (present : source.cells.lookup name = some (.opaqueBytes bytes)) :
    runEffectsWithEnv ctx [.readCell name destination .opaqueBytes] env source =
      .ok ((destination, .opaqueBytes bytes) :: env, source) := by
  rcases encoding with ⟨atom, binding⟩
  have typed := opaqueValue_as ctx bytes binding.canonical
  have noLegacyRoot : ctx.pagedBindings.any (fun pageBinding => pageBinding.root == name) = Bool.false := by
    apply List.any_eq_false.mpr
    intro pageBinding hmem
    by_cases same : pageBinding.root == name
    ·
      have rootEq : pageBinding.root = name := beq_iff_eq.mp same
      exact False.elim ((targetUnbound.1 pageBinding hmem).2.1 rootEq.symm)
    · simp [same]
  have noV2Root : ctx.pagedBindingsV2.any (fun pageBinding => pageBinding.root == name) = Bool.false := by
    apply List.any_eq_false.mpr
    intro pageBinding hmem
    have noName : name ∉ pageBinding.names := by
      simpa [List.contains_eq_mem] using targetUnbound.2 pageBinding hmem
    have rootMember : pageBinding.root ∈ pageBinding.names := by
      simp [PagedOpaqueV2Binding.names]
    by_cases same : pageBinding.root == name
    ·
      have rootEq : pageBinding.root = name := beq_iff_eq.mp same
      have nameMember : name ∈ pageBinding.names := by simpa [rootEq] using rootMember
      exact False.elim (noName nameMember)
    · simp [same]
  have sourceCanonical : SourceEffects.canonicalValue ctx .opaqueBytes bytes = Bool.true := by
    change OpaqueByteWitnessDisclosure.Canonical ctx bytes
    exact binding.canonical
  have direct : runEffectWithEnv ctx (.readCell name destination .opaqueBytes) env source =
      .ok ((destination, .opaqueBytes bytes) :: env, source) := by
    unfold runEffectWithEnv
    have validParts : bytes.length ≤ maxOpaqueBytesLength ∧ ∀ x ∈ bytes, x ≤ 255 := by
      simpa [SourceEffects.canonicalValue, List.all_eq_true] using sourceCanonical
    have notInvalid : ¬(maxOpaqueBytesLength < bytes.length ∨ ∃ x, x ∈ bytes ∧ 255 < x) := by
      intro invalid
      rcases invalid with lengthInvalid | ⟨x, inBytes, byteInvalid⟩
      · omega
      · have byteValid := validParts.2 x inBytes
        omega
    simp [noLegacyRoot, noV2Root, present, typed, canonical_eq, notInvalid]
    rfl
  calc
    runEffectsWithEnv ctx [.readCell name destination .opaqueBytes] env source =
        runEffectWithEnv ctx (.readCell name destination .opaqueBytes) env source :=
      runEffectsWithEnv_singleton_no_writeTarget ctx
        (.readCell name destination .opaqueBytes) env source rfl
    _ = .ok ((destination, .opaqueBytes bytes) :: env, source) := direct

/-- The target's native Cell write fragment stores exactly one Compress field
at an existing root slot, while retaining all sibling slots and prior reads. -/
theorem native_write_cell (nativeSlots : List Slot) (slot : Nat)
    (old projection : Projection) (reads : List NativeState.Cell)
    (present : nativeSlots[slot]? = some (.cell (NativeState.field old)))
    (slotBound : slot < Field.modulus) :
    NativeState.run (nativeWriteOperations slot projection)
        ⟨[.vector nativeSlots], reads⟩ =
      some ⟨[.vector (nativeSlots.set slot (.cell (NativeState.field projection)))], reads⟩ := by
  unfold nativeWriteOperations
  rw [NativeState.run_push, NativeState.run_push]
  rw [NativeState.run_insert_vector_cell nativeSlots slot (NativeState.field old)
    (NativeState.field projection) [] [] reads present slotBound]
  rw [NativeState.run_nil]

/-- The native Cell read fragment retains the root state and records exactly
the stored Compress field as its read. -/
theorem native_read_cell (nativeSlots : List Slot) (slot : Nat) (projection : Projection)
    (reads : List NativeState.Cell)
    (present : nativeSlots[slot]? = some (.cell (NativeState.field projection))) :
    NativeState.run (nativeReadOperations slot projection)
        ⟨[.vector nativeSlots], reads⟩ =
      some ⟨[.vector nativeSlots], reads ++ [NativeState.field projection]⟩ := by
  unfold nativeReadOperations
  rw [NativeState.run_dup]
  rw [NativeState.run_index_vector nativeSlots slot _root_.Bool.false
    (NativeState.Slot.cell (NativeState.field projection)) [.popeq (NativeState.field projection)]
    [.vector nativeSlots] reads present]
  simp only [NativeState.Slot.toNode, Bool.false_eq_true, ↓reduceIte]
  rw [NativeState.run_popeq]
  simp [NativeState.run_nil]

/-- One typed Cell relation survives both source and native writes. The
pre-state Cell and its selected field projection may be arbitrary. -/
theorem write_preserves (ctx : EvalContext) (env : EvalEnv) (source : LedgerState)
    (name inputName : String) (nativeSlots : List Slot) (slot : Nat)
    (oldBytes newBytes : List Nat) (oldProjection newProjection : Projection)
    (reads : List NativeState.Cell)
    (before : Represents ctx name slot source nativeSlots oldBytes oldProjection)
    (newEncoding : CellEncoding ctx newBytes newProjection)
    (targetUnbound : TargetUnbound ctx name)
    (input : env.lookup inputName = some (.opaqueBytes newBytes))
    (slotBound : slot < Field.modulus) :
    runEffectsWithEnv ctx [.writeCell name .opaqueBytes (.ref inputName)] env source =
      .ok (env, sourceWriteState source name newBytes) ∧
    NativeState.run (nativeWriteOperations slot newProjection)
        ⟨[.vector nativeSlots], reads⟩ =
      some ⟨[.vector (nativeSlots.set slot (.cell (NativeState.field newProjection)))], reads⟩ ∧
    Represents ctx name slot (sourceWriteState source name newBytes)
      (nativeSlots.set slot (.cell (NativeState.field newProjection))) newBytes newProjection := by
  obtain ⟨sourcePresent, nativePresent, oldEncoding⟩ := before
  obtain ⟨oldAtom, oldBinding⟩ := oldEncoding
  refine ⟨source_write_cell ctx env source name inputName oldBytes newBytes newProjection newEncoding
    targetUnbound sourcePresent oldBinding.canonical input,
    native_write_cell nativeSlots slot oldProjection newProjection reads nativePresent slotBound,
    ?_⟩
  have sourcePresentAfter :
      (sourceWriteState source name newBytes).cells.lookup name = some (.opaqueBytes newBytes) := by
    simp [sourceWriteState, updateAssoc]
  have nativePresentAfter :
      (nativeSlots.set slot (.cell (NativeState.field newProjection)))[slot]? =
        some (.cell (NativeState.field newProjection)) := by
    obtain ⟨indexBound, _⟩ := List.getElem?_eq_some_iff.mp nativePresent
    exact List.getElem?_set_self indexBound
  exact ⟨sourcePresentAfter, nativePresentAfter, newEncoding⟩

/-- Source and native reads preserve the encoded-cell relation while returning
their matching logical bytes and one-field projection. -/
theorem read_preserves (ctx : EvalContext) (env : EvalEnv) (source : LedgerState)
    (name destination : String) (nativeSlots : List Slot) (slot : Nat)
    (bytes : List Nat) (projection : Projection) (reads : List NativeState.Cell)
    (before : Represents ctx name slot source nativeSlots bytes projection)
    (targetUnbound : TargetUnbound ctx name) :
    runEffectsWithEnv ctx [.readCell name destination .opaqueBytes] env source =
      .ok ((destination, .opaqueBytes bytes) :: env, source) ∧
    NativeState.run (nativeReadOperations slot projection)
        ⟨[.vector nativeSlots], reads⟩ =
      some ⟨[.vector nativeSlots], reads ++ [NativeState.field projection]⟩ ∧
    Represents ctx name slot source nativeSlots bytes projection := by
  obtain ⟨sourcePresent, nativePresent, encoding⟩ := before
  exact ⟨source_read_cell ctx env source name destination bytes projection encoding targetUnbound sourcePresent,
    native_read_cell nativeSlots slot projection reads nativePresent,
    ⟨sourcePresent, nativePresent, encoding⟩⟩

/-! The concrete OpaqueByteWitnessCell instance uses the 3.2.1 suffix-01
codec. Its nonempty test compressor is explicit and scoped to the selected
encoded atom; empty bytes project directly to zero. -/

def fixtureContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused fixture hash"
  opaqueBytesCompress := fun atom =>
    if atom == [42, 1] then .ok 9
    else if atom == [0, 255, 0, 1] then .ok 17
    else .error "unbound fixture Compress input"
}

def fixtureSource : LedgerState := {
  cells := [("bytes", .opaqueBytes [42])]
}

def fixtureNativeSlots : List Slot :=
  [.cell (NativeState.field (NativeRelation.scalar 9))]

theorem fixture_old_encoding : CellEncoding fixtureContext [42] (NativeRelation.scalar 9) := by
  refine ⟨[42, 1], ⟨rfl, rfl, rfl, by decide, ?_⟩⟩
  simp [fixtureContext, NativeRelation.scalar]
  exact (Nat.mod_eq_of_lt (by decide : 9 < Field.modulus)).symm

theorem fixture_trailing_zero_binding :
    OpaqueByteWitnessNative.RawBinding fixtureContext
      (.opaqueBytes [0, 255, 0]) [0, 255, 0, 1] [0, 255, 0] (NativeRelation.scalar 17) := by
  exact OpaqueByteWitnessNative.trailing_zero_binding fixtureContext (NativeRelation.scalar 17) (by rfl)

theorem fixture_empty_binding :
    OpaqueByteWitnessNative.RawBinding fixtureContext (.opaqueBytes []) [] [] (NativeRelation.scalar 0) :=
  OpaqueByteWitnessNative.empty_binding fixtureContext

theorem fixture_trailing_zero_encoding :
    CellEncoding fixtureContext [0, 255, 0] (NativeRelation.scalar 17) :=
  ⟨[0, 255, 0, 1], fixture_trailing_zero_binding⟩

theorem fixture_empty_encoding : CellEncoding fixtureContext [] (NativeRelation.scalar 0) :=
  ⟨[], fixture_empty_binding⟩

theorem fixture_trailing_zero_projection :
    (Expr.opaqueBytesProjection (.ref "$helper2")).eval fixtureContext
        (OpaqueByteWitnessDisclosure.inputs 1 (.opaqueBytes [0, 255, 0])) = .ok 17 := by
  exact OpaqueByteWitnessNative.projected rfl fixture_trailing_zero_binding

theorem fixture_trailing_zero_write_read :
    runEffectsWithEnv fixtureContext
        [.writeCell "bytes" .opaqueBytes (.ref "disclosedBytes")]
        [("disclosedBytes", .opaqueBytes [0, 255, 0])] fixtureSource =
      .ok ([("disclosedBytes", .opaqueBytes [0, 255, 0])],
        sourceWriteState fixtureSource "bytes" [0, 255, 0]) ∧
    NativeState.run (nativeWriteOperations 0 (NativeRelation.scalar 17))
        ⟨[.vector fixtureNativeSlots], []⟩ =
      some ⟨[.vector [ .cell (NativeState.field (NativeRelation.scalar 17)) ]], []⟩ := by
  have before : Represents fixtureContext "bytes" 0 fixtureSource fixtureNativeSlots
      [42] (NativeRelation.scalar 9) := ⟨rfl, rfl, fixture_old_encoding⟩
  have result := write_preserves fixtureContext
    [("disclosedBytes", .opaqueBytes [0, 255, 0])] fixtureSource
    "bytes" "disclosedBytes" fixtureNativeSlots 0 [42] [0, 255, 0]
    (NativeRelation.scalar 9) (NativeRelation.scalar 17)
    [] before fixture_trailing_zero_encoding (by simp [TargetUnbound, fixtureContext]) rfl (by decide)
  exact ⟨result.1, result.2.1⟩

theorem fixture_trailing_zero_readback :
    runEffectsWithEnv fixtureContext [.readCell "bytes" "stored" .opaqueBytes]
        [] (sourceWriteState fixtureSource "bytes" [0, 255, 0]) =
      .ok ([ ("stored", .opaqueBytes [0, 255, 0]) ],
        sourceWriteState fixtureSource "bytes" [0, 255, 0]) ∧
    NativeState.run (nativeReadOperations 0 (NativeRelation.scalar 17))
        ⟨[.vector [.cell (NativeState.field (NativeRelation.scalar 17))]], []⟩ =
      some ⟨[.vector [.cell (NativeState.field (NativeRelation.scalar 17))]],
        [NativeState.field (NativeRelation.scalar 17)]⟩ := by
  have after : Represents fixtureContext "bytes" 0
      (sourceWriteState fixtureSource "bytes" [0, 255, 0])
      [.cell (NativeState.field (NativeRelation.scalar 17))] [0, 255, 0]
      (NativeRelation.scalar 17) := by
    have before : Represents fixtureContext "bytes" 0 fixtureSource fixtureNativeSlots
        [42] (NativeRelation.scalar 9) := ⟨rfl, rfl, fixture_old_encoding⟩
    obtain ⟨_, _, preserved⟩ := write_preserves fixtureContext
      [("disclosedBytes", .opaqueBytes [0, 255, 0])] fixtureSource
      "bytes" "disclosedBytes" fixtureNativeSlots 0 [42] [0, 255, 0]
      (NativeRelation.scalar 9) (NativeRelation.scalar 17) [] before
      fixture_trailing_zero_encoding (by simp [TargetUnbound, fixtureContext]) rfl (by decide)
    exact preserved
  obtain ⟨sourceRead, nativeRead, _⟩ := read_preserves fixtureContext []
    (sourceWriteState fixtureSource "bytes" [0, 255, 0]) "bytes" "stored"
    [.cell (NativeState.field (NativeRelation.scalar 17))] 0 [0, 255, 0]
    (NativeRelation.scalar 17) [] after (by simp [TargetUnbound, fixtureContext])
  exact ⟨sourceRead, nativeRead⟩

theorem fixture_source_entrypoints :
    OpaqueByteWitnessDisclosure.publish.run fixtureContext
        (OpaqueByteWitnessDisclosure.inputs 1 (.opaqueBytes [0, 255, 0])) fixtureSource =
      .ok ([ ("disclosedBytes", .opaqueBytes [0, 255, 0]) ],
        OpaqueByteWitnessDisclosure.written fixtureSource [0, 255, 0]) ∧
    OpaqueByteWitnessDisclosure.readBytes.run fixtureContext []
        (OpaqueByteWitnessDisclosure.written fixtureSource [0, 255, 0]) =
      .ok ([ ("payload", .opaqueBytes [0, 255, 0]) ],
        OpaqueByteWitnessDisclosure.written fixtureSource [0, 255, 0]) := by
  have oldCanonical : OpaqueByteWitnessDisclosure.Canonical fixtureContext [42] := by rfl
  have present : fixtureSource.cells.lookup "bytes" = some (.opaqueBytes [42]) := rfl
  have run := OpaqueByteWitnessDisclosure.trailing_zero (ctx := fixtureContext) (id := 1)
    (by rfl) (by decide) present oldCanonical
  exact ⟨run.2.1, run.2.2⟩

#print axioms write_preserves
#print axioms read_preserves
#print axioms fixture_trailing_zero_write_read
#print axioms fixture_trailing_zero_readback
#print axioms fixture_source_entrypoints

end OpaqueByteCellPreservation
