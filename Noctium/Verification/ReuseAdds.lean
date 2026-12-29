import Noctium.Verification.ReuseFrame

/-! Lowering only ever adds: rows go at the end, and allocated names and cached
rows stay. This needs no fact about the state it starts in. -/
namespace Noctium.Verification.ReuseAdds

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseTrace

open Noctium.Backend.Zkir.Internal (lowerOpaqueBytes lowerOpaqueString lowerBytes lowerFabHashField lowerFabHashFields
  lowerBytes32VectorFields lowerNativeVectorFields rejectLowering lowerPersistentHash
  lowerAlignedDigest encodeFreshOutputs encodeCachedOutputs lowerJubjubScalarFromNative
  lowerJubjubScalarToNative lowerPointCoordinates lowerPointFromCoordinatesFresh
  lowerPointFromCoordinatesFinish lowerPointFromCoordinates lowerForeignConstant
  encodeForeign assertEqual assertForeignNonzero lowerForeignUnary
  lowerForeignBinary lowerTypedBoolConstant selectOperands lowerNativeToBool lowerBoolGate
  scalePackedBytes packBytesRecAux packBytesRec packBytes encodeBytes32Fresh
  lowerPersistentHashFresh encodeBytes32 encodeByte lowerToBytes32Bytes
  lowerToBytes32 bytes32Chunks lowerBytesFromChunks byteChunks lowerFixedBytesFromChunks
  encodeFixedBytes lowerAlignedDigestFresh lowerFixedByteHash
  lowerForeignToBytes lowerForeignFromBytes lowerFixedReverse lowerFixedSlice lowerFixedConcat
  lowerByteAtFromBytes lowerFixedByteAt lowerRawFixedByteAt lowerReversedBytes32ByteAt
  lowerFromBytes32 lowerFromBytes alignedBytes32Fields alignedBytes32Value)

/-- The operation adds to the state it starts in. -/
def Adds (operation : StateM LowerState α) : Prop :=
  ∀ state, Grows state (operation.run state).2

theorem adds_pure (value : α) : Adds (pure value) := fun _ => .refl _

theorem adds_bind {first : StateM LowerState α} {next : α → StateM LowerState β}
    (head : Adds first) (tail : ∀ value, Adds (next value)) : Adds (first >>= next) :=
  fun state => (head state).trans (tail (first.run state).1 (first.run state).2)

theorem adds_map {first : StateM LowerState α} (function : α → β) (head : Adds first) :
    Adds (function <$> first) := fun state => head state

theorem adds_get : Adds (get : StateM LowerState LowerState) := fun _ => .refl _

theorem adds_modify {update : LowerState → LowerState}
    (more : ∀ state, state.next ≤ (update state).next ∧
      (update state).rows = state.rows ∧
        ∀ entry ∈ state.expressions, entry ∈ (update state).expressions) :
    Adds (modify update : StateM LowerState PUnit) := fun state =>
  ⟨(more state).1, ⟨[], by
    rw [List.append_nil]
    exact congrArg (fun rows => (rows.map Emitted.write).toList) (more state).2.1⟩, (more state).2.2⟩

theorem adds_fresh : Adds fresh := fun _ =>
  ⟨Nat.le_succ _, ⟨[], (List.append_nil _).symm⟩, fun _ member => member⟩

theorem adds_push (row : Emitted) : Adds (modify fun state : LowerState =>
    {state with rows := state.rows.push row}) :=
  fun _ => grows_push _ (Nat.le_refl _) fun _ member => member

theorem adds_emit (row : Noctium.Zkir.WrittenRow) : Adds (emit row) := adds_push (.row row)

theorem adds_mapM {items : List α} {step : α → StateM LowerState β}
    (each : ∀ item, Adds (step item)) : Adds (items.mapM step) := by
  induction items with
  | nil => rw [List.mapM_nil]; exact adds_pure _
  | cons item rest ih =>
    rw [List.mapM_cons]
    exact adds_bind (each item) fun _ => adds_bind ih fun _ => adds_pure _

theorem adds_forIn {items : List α} {step : α → β → StateM LowerState (ForInStep β)}
    (each : ∀ item value, Adds (step item value)) : ∀ start, Adds (forIn items start step) := by
  induction items with
  | nil => intro start; rw [List.forIn_nil]; exact adds_pure _
  | cons item rest ih =>
    intro start
    rw [List.forIn_cons]
    refine adds_bind (each item start) fun value => ?_
    cases value
    · exact adds_pure _
    · exact ih _

/-- The helpers already known only to add. -/
syntax "adds_known" : tactic
macro_rules | `(tactic| adds_known) => `(tactic| assumption)

/-- One step of a proof that an operation only adds. -/
macro "adds_step" : tactic => `(tactic| first
  | with_reducible exact adds_pure _
  | with_reducible exact adds_get
  | with_reducible exact adds_fresh
  | with_reducible exact adds_emit _
  | with_reducible exact adds_push _
  | (with_reducible refine adds_modify ?_
     exact fun _ => ⟨Nat.le_refl _, rfl, by simp +contextual⟩)
  | with_reducible adds_known
  | with_reducible refine adds_bind ?_ fun _ => ?_
  | with_reducible refine adds_mapM fun _ => ?_
  | with_reducible refine adds_forIn (fun _ _ => ?_) _
  | with_reducible refine adds_map _ ?_
  | dsimp only
  | split)

macro "adds" : tactic => `(tactic| repeat' adds_step)

/-- State and register that a helper only adds. -/
macro "adds_helper " name:ident operation:ident arguments:ident* : command => `(
  theorem $name $[($arguments)]* : Adds ($operation $arguments*) := by
    unfold $operation
    adds
  macro_rules | `(tactic| adds_known) => `(tactic| exact $name ..))

section Helpers

adds_helper adds_rejectLowering rejectLowering a
adds_helper adds_unary unary a b
adds_helper adds_copyByteOperand copyByteOperand a
adds_helper adds_binary binary a b c
adds_helper adds_nativeAdd nativeAdd a b c d
adds_helper adds_constrainUnsigned constrainUnsigned a b
adds_helper adds_nativeUIntAdd nativeUIntAdd a b c d e
adds_helper adds_constrainType constrainType a b
adds_helper adds_lowerJubjubScalarFromNative lowerJubjubScalarFromNative a
adds_helper adds_lowerJubjubScalarToNative lowerJubjubScalarToNative a
adds_helper adds_lowerPointCoordinates lowerPointCoordinates a
adds_helper adds_lowerPointFromCoordinatesFresh lowerPointFromCoordinatesFresh a b
adds_helper adds_lowerPointFromCoordinatesFinish lowerPointFromCoordinatesFinish a b c d
adds_helper adds_lowerPointFromCoordinates lowerPointFromCoordinates a b
adds_helper adds_lowerForeignConstant lowerForeignConstant a b
adds_helper adds_encodeFreshOutputs encodeFreshOutputs a b
adds_helper adds_encodeCachedOutputs encodeCachedOutputs a b
adds_helper adds_encodeForeign encodeForeign a b
adds_helper adds_assertEqual assertEqual a b
adds_helper adds_assertForeignNonzero assertForeignNonzero a b
adds_helper adds_lowerForeignUnary lowerForeignUnary a b
adds_helper adds_lowerForeignBinary lowerForeignBinary a b c
adds_helper adds_lowerTypedBoolConstant lowerTypedBoolConstant a
adds_helper adds_selectOperands selectOperands a b c
adds_helper adds_lowerNativeToBool lowerNativeToBool a
adds_helper adds_lowerBoolGate lowerBoolGate a b c
adds_helper adds_scalePackedBytes scalePackedBytes a b

theorem adds_packBytesRecAux (count bytes) : Adds (packBytesRecAux count bytes) := by
  induction bytes generalizing count with
  | nil => rw [packBytesRecAux]; adds
  | cons byte rest ih => rw [packBytesRecAux]; repeat' first | exact ih _ | adds_step
macro_rules | `(tactic| adds_known) => `(tactic| exact adds_packBytesRecAux ..)

adds_helper adds_packBytesRec packBytesRec a
adds_helper adds_packBytes packBytes a
adds_helper adds_encodeBytes32Fresh encodeBytes32Fresh a
adds_helper adds_lowerPersistentHashFresh lowerPersistentHashFresh a b c
adds_helper adds_encodeBytes32 encodeBytes32 a
adds_helper adds_lowerPersistentHash lowerPersistentHash a b c
adds_helper adds_encodeByte encodeByte a
adds_helper adds_lowerToBytes32Bytes lowerToBytes32Bytes a
adds_helper adds_lowerToBytes32 lowerToBytes32 a
adds_helper adds_bytes32Chunks bytes32Chunks a
adds_helper adds_lowerBytesFromChunks lowerBytesFromChunks a b
adds_helper adds_byteChunks byteChunks a b
adds_helper adds_lowerFixedBytesFromChunks lowerFixedBytesFromChunks a b
adds_helper adds_encodeFixedBytes encodeFixedBytes a b
adds_helper adds_lowerAlignedDigestFresh lowerAlignedDigestFresh a b c d
adds_helper adds_lowerAlignedDigest lowerAlignedDigest a b c d e
adds_helper adds_lowerFixedByteHash lowerFixedByteHash a b c d
adds_helper adds_lowerForeignToBytes lowerForeignToBytes a b
adds_helper adds_lowerForeignFromBytes lowerForeignFromBytes a b c
adds_helper adds_lowerFixedReverse lowerFixedReverse a b
adds_helper adds_lowerFixedSlice lowerFixedSlice a b c d
adds_helper adds_lowerFixedConcat lowerFixedConcat a b c d
adds_helper adds_lowerByteAtFromBytes lowerByteAtFromBytes a b
adds_helper adds_lowerFixedByteAt lowerFixedByteAt a b c
adds_helper adds_lowerRawFixedByteAt lowerRawFixedByteAt a b c
adds_helper adds_lowerReversedBytes32ByteAt lowerReversedBytes32ByteAt a b
adds_helper adds_lowerFromBytes32 lowerFromBytes32 a b
adds_helper adds_lowerFromBytes lowerFromBytes a b c
adds_helper adds_alignedBytes32Fields alignedBytes32Fields a
adds_helper adds_alignedBytes32Value alignedBytes32Value a b

end Helpers

set_option maxHeartbeats 700000 in
private theorem lowering_adds :
    (∀ value : Expr .opaqueBytes, Adds (lowerOpaqueBytes value)) ∧
    (∀ {ty} (value : Expr ty), Adds (lowerExpr value)) ∧
    (∀ fields values, Adds (lowerFabHashFields fields values)) ∧
    (∀ shape value, Adds (lowerFabHashField shape value)) ∧
    (∀ {length} (value : Expr (.bytes length)), Adds (lowerBytes value)) ∧
    (∀ values, Adds (lowerNativeVectorFields values)) ∧
    (∀ values, Adds (lowerBytes32VectorFields values)) ∧
    (∀ value : Expr .opaqueString, Adds (lowerOpaqueString value)) := by
  apply lowerOpaqueBytes.mutual_induct
    (motive1 := fun expression => Adds (lowerOpaqueBytes expression))
    (motive2 := fun _ expression => Adds (lowerExpr expression))
    (motive3 := fun fields values => Adds (lowerFabHashFields fields values))
    (motive4 := fun shape value => Adds (lowerFabHashField shape value))
    (motive5 := fun _ expression => Adds (lowerBytes expression))
    (motive6 := fun values => Adds (lowerNativeVectorFields values))
    (motive7 := fun values => Adds (lowerBytes32VectorFields values))
    (motive8 := fun expression => Adds (lowerOpaqueString expression))
  all_goals intros
  all_goals
    simp only [lowerOpaqueBytes, lowerExpr, lowerFabHashFields, lowerFabHashField, lowerBytes,
      lowerNativeVectorFields, lowerBytes32VectorFields, lowerOpaqueString, *]
    repeat' first
      | adds_step
      | (apply_assumption)

theorem adds_lowerOpaqueBytes (value : Expr .opaqueBytes) : Adds (lowerOpaqueBytes value) :=
  lowering_adds.1 value

theorem adds_lowerOpaqueString (value : Expr .opaqueString) : Adds (lowerOpaqueString value) :=
  lowering_adds.2.2.2.2.2.2.2 value

theorem adds_lowerExpr (value : Expr ty) : Adds (lowerExpr value) := lowering_adds.2.1 value

theorem adds_lowerBytes (value : Expr (.bytes length)) : Adds (lowerBytes value) :=
  lowering_adds.2.2.2.2.1 value

theorem adds_lowerFabHashFields (fields : List (String × Types.Layout))
    (values : List (Sigma Expr)) : Adds (lowerFabHashFields fields values) :=
  lowering_adds.2.2.1 fields values

theorem adds_lowerFabHashField (shape : Types.Layout) (value : Sigma Expr) :
    Adds (lowerFabHashField shape value) := lowering_adds.2.2.2.1 shape value

theorem adds_lowerNativeVectorFields (values : List (Expr .native)) :
    Adds (lowerNativeVectorFields values) := lowering_adds.2.2.2.2.2.1 values

theorem adds_lowerBytes32VectorFields (values : List (Expr (.bytes 32))) :
    Adds (lowerBytes32VectorFields values) := lowering_adds.2.2.2.2.2.2.1 values

end Noctium.Verification.ReuseAdds
