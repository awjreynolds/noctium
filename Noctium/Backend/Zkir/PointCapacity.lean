import Noctium.Backend.Zkir.ScalarCapacity

namespace Noctium.Backend.Zkir

open Lean
open Internal
open Noctium.Zkir (Atom Digest Gate Lane WrittenRow)

private theorem encodeFreshOutputs_preservesOutputCapacityFrame
    (row : List String → WrittenRow) (keys : List ExpressionKey)
    (outputCount : ∀ outputs, (row outputs).outputs.length = outputs.length) :
    PreservesOutputCapacityFrame (encodeFreshOutputs row keys) := by
  intro state
  unfold encodeFreshOutputs
  simp only [StateT.run_bind]
  cases allocatedResult :
      ((keys.mapM (fun _ => fresh) : LowerM (List String)).run state) with
  | mk outputs allocated =>
    have allocatedState : allocated = {state with next := state.next + keys.length} := by
      simpa [allocatedResult] using freshList_state keys state
    have outputLength : outputs.length = keys.length := by
      simpa [allocatedResult] using freshList_length keys state
    rw [allocatedState]
    let emitted := (row outputs).write
    change OutputCapacityFrame state {state with
      next := state.next + keys.length
      instructions := state.instructions.push emitted
      expressions := keys.zip outputs ++ state.expressions}
    apply OutputCapacityFrame.of_instruction_push emitted
    · simp
    · rfl
    · change state.next + keys.length - state.next ≤
        Native.outputDefinitionsInInstruction emitted
      rw [written_outputs, outputCount, outputLength]
      omega

theorem Internal.encodeCachedOutputs_preservesOutputCapacityFrame
    (row : List String → WrittenRow) (keys : List ExpressionKey)
    (outputCount : ∀ outputs, (row outputs).outputs.length = outputs.length) :
    PreservesOutputCapacityFrame (encodeCachedOutputs row keys) := by
  intro state
  let cached := keys.map (fun key => state.expressions.lookup key)
  change OutputCapacityFrame state
    ((if cached.all Option.isSome then
        (pure (cached.filterMap id) : LowerM (List String))
      else encodeFreshOutputs row keys).run state).2
  cases cached.all Option.isSome
  · exact encodeFreshOutputs_preservesOutputCapacityFrame row keys outputCount state
  · exact OutputCapacityFrame.refl state

theorem Internal.encodeForeign_preservesOutputCapacityFrame (kind : Foreign.Kind) (value : String) :
    PreservesOutputCapacityFrame (encodeForeign kind value) := by
  unfold encodeForeign
  apply encodeCachedOutputs_preservesOutputCapacityFrame
  exact fun _ => rfl

theorem Internal.lowerJubjubScalarFromNative_preservesOutputCapacityFrame (native : String) :
    PreservesOutputCapacityFrame (lowerJubjubScalarFromNative native) :=
  cachedScalarOutput_preservesOutputCapacityFrame _ (.scalarFromNative native) fun _ => rfl

theorem Internal.lowerJubjubScalarToNative_preservesOutputCapacityFrame (scalar : String) :
    PreservesOutputCapacityFrame (lowerJubjubScalarToNative scalar) :=
  cachedScalarOutput_preservesOutputCapacityFrame _ (fun output => .encode scalar [output])
    fun _ => rfl

theorem Internal.lowerPointCoordinates_preservesOutputCapacityFrame (point : String) :
    PreservesOutputCapacityFrame (lowerPointCoordinates point) := by
  intro state
  cases hit : state.pointCoordinates.lookup point with
  | some outputs =>
    simp [lowerPointCoordinates, hit]
    exact OutputCapacityFrame.refl _
  | none =>
    simp [lowerPointCoordinates, hit, fresh, emit, StateT.run_bind, StateT.run_get,
      StateT.run_modify, StateT.run_set]
    let outputs := ("%v" ++ state.next.repr, "%v" ++ (state.next + 1).repr)
    change OutputCapacityFrame state {state with
      next := state.next + 1 + 1
      instructions := state.instructions.push (Zkir.Row.write (.intoCoordinates point outputs))
      pointCoordinates := (point, outputs) :: state.pointCoordinates}
    refine OutputCapacityFrame.of_instruction_push _ ?_ rfl ?_
    · change state.next ≤ state.next + 1 + 1
      omega
    · rw [written_outputs]
      change state.next + 1 + 1 - state.next ≤ 2
      omega

private theorem lowerPointFromCoordinatesFresh_preservesOutputCapacityFrame (x y : String) :
    PreservesOutputCapacityFrame (lowerPointFromCoordinatesFresh x y) :=
  freshEmit_bind_preservesOutputCapacityFrame (.fromCoordinates (x, y)) (fun _ => rfl) _
    pure_preservesOutputCapacityFrame

private theorem lowerPointFromCoordinatesFinish_preservesOutputCapacityFrame
    (key : ExpressionKey) (x y point : String) :
    PreservesOutputCapacityFrame (lowerPointFromCoordinatesFinish key x y point) := by
  unfold lowerPointFromCoordinatesFinish
  apply bind_preservesOutputCapacityFrame _ _ (lowerPointCoordinates_preservesOutputCapacityFrame point)
  intro coordinates
  apply bind_preservesOutputCapacityFrame _ _ (emit_preservesOutputCapacityFrame _)
  intro ignored
  apply bind_preservesOutputCapacityFrame _ _ (emit_preservesOutputCapacityFrame _)
  intro ignored
  apply bind_preservesOutputCapacityFrame _ _
    (modify_preservesOutputCapacityFrame (fun state =>
      {state with expressions := (key, point) :: state.expressions})
      (fun _ => rfl) (fun _ => rfl))
  intro ignored
  exact pure_preservesOutputCapacityFrame _

theorem Internal.lowerPointFromCoordinates_preservesOutputCapacityFrame (x y : String) :
    PreservesOutputCapacityFrame (lowerPointFromCoordinates x y) := by
  intro state
  cases hit : state.expressions.lookup ("from_coordinates_jubjub", [x, y], none) with
  | some point =>
    simp [lowerPointFromCoordinates, hit]
    exact OutputCapacityFrame.refl _
  | none =>
    have result := bind_preservesOutputCapacityFrame
      (lowerPointFromCoordinatesFresh x y)
      (fun point => lowerPointFromCoordinatesFinish
        ("from_coordinates_jubjub", [x, y], none) x y point)
      (lowerPointFromCoordinatesFresh_preservesOutputCapacityFrame x y)
      (fun point => lowerPointFromCoordinatesFinish_preservesOutputCapacityFrame
        ("from_coordinates_jubjub", [x, y], none) x y point)
    simpa [lowerPointFromCoordinates, hit, StateT.run_bind, StateT.run_get] using
      result state

theorem Internal.freshLessThan_preservesOutputCapacityFrame (a b : String) (bits : Nat) :
    PreservesOutputCapacityFrame (do
      let output ← fresh
      emit (.lessThan a b bits output)
      pure output) :=
  freshEmit_bind_preservesOutputCapacityFrame (.lessThan a b bits) (fun _ => rfl) _
    pure_preservesOutputCapacityFrame

theorem constrainUnsigned_preservesOutputCapacityFrame (maximum : Nat)
    (value : String) : PreservesOutputCapacityFrame (constrainUnsigned maximum value) := by
  intro state
  by_cases isZero : maximum = 0
  · simpa [constrainUnsigned, isZero] using
      (emit_preservesOutputCapacityFrame _ state)
  · by_cases exactPower : maximum + 1 = 2 ^ (maximum.log2 + 1)
    · simpa [constrainUnsigned, isZero, exactPower] using
        (emit_preservesOutputCapacityFrame _ state)
    · have suffixFrame : PreservesOutputCapacityFrame (do
          let output ← fresh
          emit (.lessThan value (fieldImmediate (maximum + 1)) (maximum.log2 + 1) output)
          emit (.assert output)) :=
        freshEmit_bind_preservesOutputCapacityFrame
          (.lessThan value (fieldImmediate (maximum + 1)) (maximum.log2 + 1)) (fun _ => rfl) _
          fun _ => emit_preservesOutputCapacityFrame _
      have bodyFrame : PreservesOutputCapacityFrame (do
          emit (.bits value (maximum.log2 + 1))
          let output ← fresh
          emit (.lessThan value (fieldImmediate (maximum + 1)) (maximum.log2 + 1) output)
          emit (.assert output)) := by
        apply bind_preservesOutputCapacityFrame _ _
          (emit_preservesOutputCapacityFrame _)
        intro _
        exact suffixFrame
      simpa [constrainUnsigned, isZero, exactPower] using bodyFrame state

theorem nativeUIntAdd_preservesOutputCapacityFrame (maximum : Nat)
    (leftIsZero rightIsZero : Bool) (left right : String) :
    PreservesOutputCapacityFrame (nativeUIntAdd maximum leftIsZero rightIsZero left right) := by
  apply bind_preservesOutputCapacityFrame _ _
    (nativeAdd_preservesOutputCapacityFrame leftIsZero rightIsZero left right)
  intro output
  apply bind_preservesOutputCapacityFrame _ _
    (constrainUnsigned_preservesOutputCapacityFrame maximum output)
  intro _
  exact pure_preservesOutputCapacityFrame output

theorem constrainType_preservesOutputCapacityFrame (ty : Ty) (value : String) :
    PreservesOutputCapacityFrame (constrainType ty value) := by
  cases ty with
  | native => exact pure_preservesOutputCapacityFrame ()
  | bool => exact emit_preservesOutputCapacityFrame _
  | uint maximum => exact constrainUnsigned_preservesOutputCapacityFrame maximum value
  | bytes _ | jubjubScalar | jubjubPoint | foreign _ =>
    exact rejectLowering_preservesOutputCapacityFrame _
  | opaqueBytes | opaqueString => exact pure_preservesOutputCapacityFrame ()

theorem Internal.lowerInputRead_preservesOutputCapacityFrame (lane : Lane) (raw : Bool)
    (identifier : String) (ty : String := "Scalar<BLS12-381>") :
    PreservesOutputCapacityFrame (lowerInputRead lane raw identifier ty) := by
  cases raw
  · simpa [lowerInputRead] using emit_preservesOutputCapacityFrame _
  · simp [lowerInputRead]
    exact pure_preservesOutputCapacityFrame ()

private theorem lowerInputRequirement_preservesOutputCapacityFrame (lane : Lane)
    (raw : Bool) (spec : Native.InputRequirement) :
    PreservesOutputCapacityFrame (lowerInputRequirement lane raw spec) := by
  unfold lowerInputRequirement
  apply bind_preservesOutputCapacityFrame _ _
    (lowerInputRead_preservesOutputCapacityFrame lane raw spec.identifier)
  intro _
  exact constrainType_preservesOutputCapacityFrame spec.ty spec.identifier

theorem Internal.lowerInputRequirements_preservesOutputCapacityFrame (lane : Lane)
    (raw : Bool) (requirements : List Native.InputRequirement) :
    PreservesOutputCapacityFrame (lowerInputRequirements lane raw requirements) := by
  induction requirements with
  | nil => exact pure_preservesOutputCapacityFrame ()
  | cons spec rest ih =>
    apply bind_preservesOutputCapacityFrame _ _
      (lowerInputRequirement_preservesOutputCapacityFrame lane raw spec)
    intro _
    exact ih

end Noctium.Backend.Zkir
