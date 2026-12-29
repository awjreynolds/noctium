import Noctium.Verification.ReuseHelpers

/-! Lowering an expression leaves the names in scope as it found them. -/
namespace Noctium.Verification.ReuseFrame

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseTrace

open_lowering lowerOpaqueBytes lowerOpaqueString lowerBytes lowerFabHashField lowerFabHashFields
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
  lowerFromBytes32 lowerFromBytes alignedBytes32Fields alignedBytes32Value

/-- The operation returns with the scope it started in. -/
def Still (operation : StateM LowerState α) : Prop :=
  ∀ state, (operation.run state).2.aliases = state.aliases ∧
    (operation.run state).2.byteAliases = state.byteAliases

theorem still_pure (value : α) : Still (pure value) := fun _ => ⟨rfl, rfl⟩

theorem still_bind {first : StateM LowerState α} {next : α → StateM LowerState β}
    (head : Still first) (tail : ∀ value, Still (next value)) : Still (first >>= next) :=
  fun state =>
    have one := head state
    have two := tail (first.run state).1 (first.run state).2
    ⟨two.1.trans one.1, two.2.trans one.2⟩

theorem still_map {first : StateM LowerState α} (function : α → β) (head : Still first) :
    Still (function <$> first) := fun state => head state

theorem still_get : Still (get : StateM LowerState LowerState) := fun _ => ⟨rfl, rfl⟩

theorem still_modify {update : LowerState → LowerState}
    (same : ∀ state, (update state).aliases = state.aliases ∧
      (update state).byteAliases = state.byteAliases) :
    Still (modify update : StateM LowerState PUnit) := same

theorem still_fresh : Still fresh := fun _ => ⟨rfl, rfl⟩

theorem still_emit (op : String) (fields : List (String × Json)) : Still (emit op fields) :=
  fun _ => ⟨rfl, rfl⟩

theorem still_mapM {items : List α} {step : α → StateM LowerState β}
    (each : ∀ item, Still (step item)) : Still (items.mapM step) := by
  induction items with
  | nil => rw [List.mapM_nil]; exact still_pure _
  | cons item rest ih =>
    rw [List.mapM_cons]
    exact still_bind (each item) fun _ => still_bind ih fun _ => still_pure _

theorem still_forIn {items : List α} {step : α → β → StateM LowerState (ForInStep β)}
    (each : ∀ item value, Still (step item value)) : ∀ start, Still (forIn items start step) := by
  induction items with
  | nil => intro start; rw [List.forIn_nil]; exact still_pure _
  | cons item rest ih =>
    intro start
    rw [List.forIn_cons]
    refine still_bind (each item start) fun value => ?_
    cases value
    · exact still_pure _
    · exact ih _

theorem still_scope (name value : String) {body : StateM LowerState α} (inside : Still body) :
    Still (do
      let state ← get
      modify fun current => {current with aliases := (name, value) :: state.aliases}
      let result ← body
      modify fun current => {current with aliases := state.aliases}
      pure result) := fun state =>
  ⟨rfl, (inside {state with aliases := (name, value) :: state.aliases}).2⟩

theorem still_byteScope (name : String) (value : ByteOperands) {body : StateM LowerState α}
    (inside : Still body) :
    Still (do
      let state ← get
      modify fun current => {current with byteAliases := (name, value) :: state.byteAliases}
      let result ← body
      modify fun current => {current with byteAliases := state.byteAliases}
      pure result) := fun state =>
  ⟨(inside {state with byteAliases := (name, value) :: state.byteAliases}).1, rfl⟩

/-- The helpers already known to keep the scope. -/
syntax "still_known" : tactic
macro_rules | `(tactic| still_known) => `(tactic| assumption)

/-- One step of a scope proof. -/
macro "still_step" : tactic => `(tactic| first
  | with_reducible exact still_pure _
  | with_reducible exact still_get
  | with_reducible exact still_fresh
  | with_reducible exact still_emit _ _
  | (with_reducible refine still_modify ?_; exact fun _ => ⟨rfl, rfl⟩)
  | with_reducible still_known
  | with_reducible refine still_scope _ _ ?_
  | with_reducible refine still_byteScope _ _ ?_
  | with_reducible refine still_bind ?_ fun _ => ?_
  | with_reducible refine still_mapM fun _ => ?_
  | with_reducible refine still_forIn (fun _ _ => ?_) _
  | with_reducible refine still_map _ ?_
  | dsimp only
  | split)

macro "still" : tactic => `(tactic| repeat' still_step)

/-- State and register that a helper keeps the scope. -/
macro "still_helper " name:ident operation:ident arguments:ident* : command => `(
  theorem $name $[($arguments)]* : Still ($operation $arguments*) := by
    unfold $operation
    still
  macro_rules | `(tactic| still_known) => `(tactic| exact $name ..))

section Helpers

still_helper still_rejectLowering rejectLowering a
still_helper still_unary unary a b c
still_helper still_copyByteOperand copyByteOperand a
still_helper still_binary binary a b c
still_helper still_nativeAdd nativeAdd a b c d
still_helper still_constrainUnsigned constrainUnsigned a b
still_helper still_nativeUIntAdd nativeUIntAdd a b c d e
still_helper still_constrainType constrainType a b
still_helper still_lowerJubjubScalarFromNative lowerJubjubScalarFromNative a
still_helper still_lowerJubjubScalarToNative lowerJubjubScalarToNative a
still_helper still_lowerPointCoordinates lowerPointCoordinates a
still_helper still_lowerPointFromCoordinatesFresh lowerPointFromCoordinatesFresh a b
still_helper still_lowerPointFromCoordinatesFinish lowerPointFromCoordinatesFinish a b c d
still_helper still_lowerPointFromCoordinates lowerPointFromCoordinates a b
still_helper still_lowerForeignConstant lowerForeignConstant a b
still_helper still_encodeFreshOutputs encodeFreshOutputs a b c d
still_helper still_encodeCachedOutputs encodeCachedOutputs a b c d
still_helper still_encodeForeign encodeForeign a b
still_helper still_assertEqual assertEqual a b
still_helper still_assertForeignNonzero assertForeignNonzero a b
still_helper still_lowerForeignUnary lowerForeignUnary a b
still_helper still_lowerForeignBinary lowerForeignBinary a b c
still_helper still_lowerTypedBoolConstant lowerTypedBoolConstant a
still_helper still_selectOperands selectOperands a b c
still_helper still_lowerNativeToBool lowerNativeToBool a
still_helper still_lowerBoolGate lowerBoolGate a b c
still_helper still_scalePackedBytes scalePackedBytes a b

theorem still_packBytesRecAux (count bytes) : Still (packBytesRecAux count bytes) := by
  induction bytes generalizing count with
  | nil => rw [packBytesRecAux]; still
  | cons byte rest ih => rw [packBytesRecAux]; repeat' first | exact ih _ | still_step
macro_rules | `(tactic| still_known) => `(tactic| exact still_packBytesRecAux ..)

still_helper still_packBytesRec packBytesRec a
still_helper still_packBytes packBytes a
still_helper still_encodeBytes32Fresh encodeBytes32Fresh a
still_helper still_lowerPersistentHashFresh lowerPersistentHashFresh a b c
still_helper still_encodeBytes32 encodeBytes32 a
still_helper still_lowerPersistentHash lowerPersistentHash a b c
still_helper still_encodeByte encodeByte a
still_helper still_lowerToBytes32Bytes lowerToBytes32Bytes a
still_helper still_lowerToBytes32 lowerToBytes32 a
still_helper still_bytes32Chunks bytes32Chunks a
still_helper still_lowerBytesFromChunks lowerBytesFromChunks a b
still_helper still_byteChunks byteChunks a b
still_helper still_lowerFixedBytesFromChunks lowerFixedBytesFromChunks a b
still_helper still_encodeFixedBytes encodeFixedBytes a b
still_helper still_lowerAlignedDigestFresh lowerAlignedDigestFresh a b c d
still_helper still_lowerAlignedDigest lowerAlignedDigest a b c d e
still_helper still_lowerFixedByteHash lowerFixedByteHash a b c d
still_helper still_lowerForeignToBytes lowerForeignToBytes a b
still_helper still_lowerForeignFromBytes lowerForeignFromBytes a b c
still_helper still_lowerFixedReverse lowerFixedReverse a b
still_helper still_lowerFixedSlice lowerFixedSlice a b c d
still_helper still_lowerFixedConcat lowerFixedConcat a b c d
still_helper still_lowerByteAtFromBytes lowerByteAtFromBytes a b
still_helper still_lowerFixedByteAt lowerFixedByteAt a b c
still_helper still_lowerRawFixedByteAt lowerRawFixedByteAt a b c
still_helper still_lowerReversedBytes32ByteAt lowerReversedBytes32ByteAt a b
still_helper still_lowerFromBytes32 lowerFromBytes32 a b
still_helper still_lowerFromBytes lowerFromBytes a b c
still_helper still_alignedBytes32Fields alignedBytes32Fields a
still_helper still_alignedBytes32Value alignedBytes32Value a b

end Helpers

set_option maxHeartbeats 700000 in
private theorem lowering_still :
    (∀ value : Expr .opaqueBytes, Still (lowerOpaqueBytes value)) ∧
    (∀ {ty} (value : Expr ty), Still (lowerExpr value)) ∧
    (∀ fields values, Still (lowerFabHashFields fields values)) ∧
    (∀ shape value, Still (lowerFabHashField shape value)) ∧
    (∀ {length} (value : Expr (.bytes length)), Still (lowerBytes value)) ∧
    (∀ values, Still (lowerNativeVectorFields values)) ∧
    (∀ values, Still (lowerBytes32VectorFields values)) ∧
    (∀ value : Expr .opaqueString, Still (lowerOpaqueString value)) := by
  apply lowerOpaqueBytes.mutual_induct
    (motive1 := fun expression => Still (lowerOpaqueBytes expression))
    (motive2 := fun _ expression => Still (lowerExpr expression))
    (motive3 := fun fields values => Still (lowerFabHashFields fields values))
    (motive4 := fun shape value => Still (lowerFabHashField shape value))
    (motive5 := fun _ expression => Still (lowerBytes expression))
    (motive6 := fun values => Still (lowerNativeVectorFields values))
    (motive7 := fun values => Still (lowerBytes32VectorFields values))
    (motive8 := fun expression => Still (lowerOpaqueString expression))
  all_goals intros
  all_goals
    simp only [lowerOpaqueBytes, lowerExpr, lowerFabHashFields, lowerFabHashField, lowerBytes,
      lowerNativeVectorFields, lowerBytes32VectorFields, lowerOpaqueString, *]
    repeat' first
      | still_step
      | (apply_assumption)

theorem still_lowerOpaqueBytes (value : Expr .opaqueBytes) : Still (lowerOpaqueBytes value) :=
  lowering_still.1 value

theorem still_lowerOpaqueString (value : Expr .opaqueString) : Still (lowerOpaqueString value) :=
  lowering_still.2.2.2.2.2.2.2 value

theorem still_lowerExpr (value : Expr ty) : Still (lowerExpr value) := lowering_still.2.1 value

theorem still_lowerBytes (value : Expr (.bytes length)) : Still (lowerBytes value) :=
  lowering_still.2.2.2.2.1 value

theorem still_lowerFabHashFields (fields : List (String × Types.Layout))
    (values : List (Sigma Expr)) : Still (lowerFabHashFields fields values) :=
  lowering_still.2.2.1 fields values

theorem still_lowerFabHashField (shape : Types.Layout) (value : Sigma Expr) :
    Still (lowerFabHashField shape value) := lowering_still.2.2.2.1 shape value

theorem still_lowerNativeVectorFields (values : List (Expr .native)) :
    Still (lowerNativeVectorFields values) := lowering_still.2.2.2.2.2.1 values

theorem still_lowerBytes32VectorFields (values : List (Expr (.bytes 32))) :
    Still (lowerBytes32VectorFields values) := lowering_still.2.2.2.2.2.2.1 values

end Noctium.Verification.ReuseFrame
