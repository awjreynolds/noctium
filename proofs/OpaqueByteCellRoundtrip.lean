import proofs.OpaqueByteCellPreservation

/-! A composition of the ordinary Cell preservation lemmas with the raw
Compress-atom machine. `AtomRepresents` makes the source bytes, selected
native field projection, and complete physical atom share one `RawBinding`.
This is a Lean model theorem. The compressor result remains an explicit
premise, and the relation to concrete FAB storage remains a runtime check. -/
namespace OpaqueByteCellRoundtrip

open Noctium
open Noctium.Verification
open Noctium.Verification.NativeState
open OpaqueByteWitnessDisclosure
open OpaqueByteWitnessNative
open OpaqueByteCellPreservation

abbrev Projection := OpaqueByteCellPreservation.Projection

/-- One unpaged source Cell and native projection are bound to the complete
encoded atom used by the raw native Cell machine. -/
def AtomRepresents (ctx : EvalContext) (name : String) (slot : Nat)
    (source : LedgerState) (nativeSlots : List Slot)
    (bytes : List Nat) (projection : Projection) (atom : List Nat) : Prop :=
  source.cells.lookup name = some (.opaqueBytes bytes) ∧
  nativeSlots[slot]? = some (.cell (NativeState.field projection)) ∧
  OpaqueByteWitnessNative.RawBinding ctx (.opaqueBytes bytes) atom bytes projection

private theorem atomCanonical {ctx : EvalContext} {bytes atom : List Nat}
    {projection : Projection}
    (binding : OpaqueByteWitnessNative.RawBinding ctx
      (.opaqueBytes bytes) atom bytes projection) :
    OpaqueByteWitnessDisclosure.Canonical ctx atom := by
  have sourceParts : bytes.length ≤ maxOpaqueBytesLength ∧ ∀ x ∈ bytes, x ≤ 255 := by
    simpa [OpaqueByteWitnessDisclosure.Canonical, SourceEffects.canonicalValue,
      List.all_eq_true] using binding.canonical
  have atomLength : atom.length ≤ maxOpaqueBytesLength := by
    have limit : 524287 ≤ maxOpaqueBytesLength := by decide
    exact Nat.le_trans binding.nativeLength limit
  have atomBytes : ∀ x ∈ atom, x ≤ 255 := by
    rw [binding.retained]
    cases bytes with
    | nil => simp [Noctium.encodeOpaqueBytes]
    | cons first rest =>
      intro x hx
      have encodedMember : x ∈ (first :: rest) ++ [1] := by
        simpa [Noctium.encodeOpaqueBytes] using hx
      rcases List.mem_append.mp encodedMember with sourceMember | markerMember
      · exact sourceParts.2 x sourceMember
      · simp only [List.mem_singleton] at markerMember
        subst x
        decide
  simpa [OpaqueByteWitnessDisclosure.Canonical, SourceEffects.canonicalValue,
    List.all_eq_true] using And.intro atomLength atomBytes

/-- An ordinary Cell write and read preserve logical bytes, native projection,
and the full suffix-01 atom together. The artifact gate fixes the raw program
to the checked witness fixture. Each old and new byte value carries its own
explicit compressor binding, so their projections stay correlated with their
atoms. -/
theorem write_read_roundtrip
    {f : OpaqueByteWitnessNative.Files} {d : OpaqueByteWitnessNative.Decoded}
    (checked : OpaqueByteWitnessNative.check f = Bool.true)
    (decoded : OpaqueByteWitnessNative.decode f = .ok d)
    (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (id : Nat) (caseOk : id ≤ 255)
    (name : String) (slot : Nat) (source : LedgerState) (nativeSlots : List Slot)
    (oldBytes newBytes oldAtom newAtom : List Nat)
    (oldProjection newProjection : Projection) (reads : List NativeState.Cell)
    (before : AtomRepresents ctx name slot source nativeSlots
      oldBytes oldProjection oldAtom)
    (newBinding : OpaqueByteWitnessNative.RawBinding ctx
      (.opaqueBytes newBytes) newAtom newBytes newProjection)
    (targetUnbound : OpaqueByteCellPreservation.TargetUnbound ctx name)
    (slotBound : slot < Field.modulus) :
    runEffectsWithEnv ctx
        [.writeCell name .opaqueBytes (.ref "disclosedBytes")]
        (("disclosedBytes", .opaqueBytes newBytes) :: inputs id (.opaqueBytes newBytes)) source =
      .ok (("disclosedBytes", .opaqueBytes newBytes) :: inputs id (.opaqueBytes newBytes),
        sourceWriteState source name newBytes) ∧
    NativeState.run (nativeWriteOperations slot newProjection)
        ⟨[.vector nativeSlots], reads⟩ =
      some ⟨[.vector (nativeSlots.set slot (.cell (NativeState.field newProjection)))], reads⟩ ∧
    AtomRepresents ctx name slot
      (sourceWriteState source name newBytes)
      (nativeSlots.set slot (.cell (NativeState.field newProjection)))
      newBytes newProjection newAtom ∧
    OpaqueByteWitnessNative.execute d.writeOps (NativeRelation.scalar id) newAtom oldAtom =
      some newAtom ∧
    OpaqueByteWitnessNative.execute d.readOps (NativeRelation.scalar id) newAtom newAtom =
      some newAtom ∧
    decodeOpaqueBytes newAtom = some newBytes ∧
    runEffectsWithEnv ctx [.readCell name "stored" .opaqueBytes]
        (("disclosedBytes", .opaqueBytes newBytes) :: inputs id (.opaqueBytes newBytes))
        (sourceWriteState source name newBytes) =
      .ok (("stored", .opaqueBytes newBytes) ::
          ("disclosedBytes", .opaqueBytes newBytes) :: inputs id (.opaqueBytes newBytes),
        sourceWriteState source name newBytes) ∧
    NativeState.run
        (nativeReadOperations slot newProjection)
        ⟨[.vector (nativeSlots.set slot (.cell (NativeState.field newProjection)))], reads⟩ =
      some ⟨[.vector (nativeSlots.set slot (.cell (NativeState.field newProjection)))],
        reads ++ [NativeState.field newProjection]⟩ ∧
    Represents ctx name slot (sourceWriteState source name newBytes)
      (nativeSlots.set slot (.cell (NativeState.field newProjection)))
      newBytes newProjection ∧
    (Expr.opaqueBytesProjection (.ref "$helper2")).eval ctx
        (inputs id (.opaqueBytes newBytes)) = .ok newProjection.val := by
  rcases before with ⟨sourcePresent, nativePresent, oldBinding⟩
  let disclosedEnv :=
    ("disclosedBytes", .opaqueBytes newBytes) :: inputs id (.opaqueBytes newBytes)
  have beforeProjection : OpaqueByteCellPreservation.Represents ctx name slot source
      nativeSlots oldBytes oldProjection :=
    ⟨sourcePresent, nativePresent, ⟨oldAtom, oldBinding⟩⟩
  have written := OpaqueByteCellPreservation.write_preserves
    ctx disclosedEnv source name "disclosedBytes" nativeSlots slot
    oldBytes newBytes oldProjection newProjection reads beforeProjection
    ⟨newAtom, newBinding⟩ targetUnbound rfl slotBound
  rcases written with ⟨sourceWrite, nativeWrite, afterWrite⟩
  let rawState : LedgerState := {cells := [("bytes", .opaqueBytes oldAtom)]}
  have rawBindingRun := OpaqueByteWitnessNative.checked_roundtrip
    (f := f) (d := d) (ctx := ctx) (id := id)
    checked decoded modulus caseOk newBinding
    (state := rawState) (old := oldAtom) rfl (atomCanonical oldBinding)
    (fun _ => NativeRelation.zero)
  rcases rawBindingRun with ⟨_, _, _, _, _, rawWrite, rawRead, rawDecode⟩
  have readResult := OpaqueByteCellPreservation.read_preserves
    ctx disclosedEnv (sourceWriteState source name newBytes) name "stored"
    (nativeSlots.set slot (.cell (NativeState.field newProjection))) slot
    newBytes newProjection reads afterWrite targetUnbound
  have selectedProjection := OpaqueByteWitnessNative.projected
    (ctx := ctx) (id := id) (reply := .opaqueBytes newBytes)
    (atom := newAtom) (bs := newBytes) (x := newProjection) modulus newBinding
  rcases readResult with ⟨sourceRead, nativeRead, afterRead⟩
  have afterAtom : AtomRepresents ctx name slot
      (sourceWriteState source name newBytes)
      (nativeSlots.set slot (.cell (NativeState.field newProjection)))
      newBytes newProjection newAtom := by
    unfold AtomRepresents
    exact ⟨afterWrite.1, afterWrite.2.1, newBinding⟩
  refine ⟨sourceWrite, ?_⟩
  refine ⟨nativeWrite, ?_⟩
  refine ⟨afterAtom, ?_⟩
  refine ⟨rawWrite, ?_⟩
  refine ⟨rawRead, ?_⟩
  refine ⟨rawDecode, ?_⟩
  refine ⟨sourceRead, ?_⟩
  refine ⟨nativeRead, ?_⟩
  exact ⟨afterRead, selectedProjection⟩

#print axioms write_read_roundtrip

end OpaqueByteCellRoundtrip
