import Noctium.Backend.Zkir.PointCapacity
import Noctium.Backend.Zkir.Digests

namespace Noctium.Backend.Zkir

open Lean
open Internal
open Noctium.Zkir (Atom Digest Gate Lane WrittenRow)

def Internal.alignedBytes32Fields (values : List String) : LowerM (String × String) := do
  match values.length with
  | 32 =>
    let low31 ← packBytes (values.take 31)
    pure (values[31]!, low31)
  | 2 => pure (values[1]!, values[0]!)
  | _ => do
    rejectLowering "Bytes32 source has wrong aligned encoding"
    pure ("0x00", "0x00")

def Internal.alignedBytes32Value (source : Expr (.bytes 32))
    (operands : List String) : LowerM (String × String) :=
  match source with
  | .bytes32Literal bytes =>
    if bytes.length == 32 && bytes.all (· ≤ 255) then
      pure (fieldImmediate bytes[31]!, fieldImmediate (Native.littleEndian (bytes.take 31)))
    else alignedBytes32Fields operands
  | _ => alignedBytes32Fields operands

theorem Internal.alignedBytes32Fields_preservesOutputCapacityFrame (values : List String) :
    PreservesOutputCapacityFrame (alignedBytes32Fields values) := by
  unfold alignedBytes32Fields
  split
  · apply bind_preservesOutputCapacityFrame _ _ (packBytes_preservesOutputCapacityFrame (values.take 31))
    intro low31
    exact pure_preservesOutputCapacityFrame (values[31]!, low31)
  · exact pure_preservesOutputCapacityFrame (values[1]!, values[0]!)
  · exact rejectThenPure_preservesOutputCapacityFrame
      "Bytes32 source has wrong aligned encoding" ("0x00", "0x00")

theorem Internal.alignedBytes32Value_preservesOutputCapacityFrame
    (source : Expr (.bytes 32)) (values : List String) :
    PreservesOutputCapacityFrame (alignedBytes32Value source values) := by
  unfold alignedBytes32Value
  split
  · split
    · exact pure_preservesOutputCapacityFrame _
    · exact alignedBytes32Fields_preservesOutputCapacityFrame values
  · exact alignedBytes32Fields_preservesOutputCapacityFrame values

def Internal.lowerInputReads (lane : Lane) (raw : Bool)
    (identifiers : List String) : LowerM Unit := do
  for identifier in identifiers do
    lowerInputRead lane raw identifier

private theorem lowerInputReads_preservesOutputCapacityFrame (lane : Lane) (raw : Bool)
    (identifiers : List String) :
    PreservesOutputCapacityFrame (lowerInputReads lane raw identifiers) := by
  unfold lowerInputReads
  apply forIn_preservesOutputCapacityFrame
  intro identifier accumulator
  apply bind_preservesOutputCapacityFrame _ _
    (lowerInputRead_preservesOutputCapacityFrame lane raw identifier)
  intro ignored
  exact pure_preservesOutputCapacityFrame _

def Internal.insertAlias (name value : String) : LowerM Unit := do
  modify fun state => {state with aliases := (name, value) :: state.aliases}
  pure ()

private theorem insertAlias_preservesOutputCapacityFrame (name value : String) :
    PreservesOutputCapacityFrame (insertAlias name value) := by
  intro state
  change OutputCapacityFrame state {state with aliases := (name, value) :: state.aliases}
  exact OutputCapacityFrame.of_sameInstructions rfl rfl

def Internal.insertByteAlias (name : String) (value : ByteOperands) : LowerM Unit := do
  modify fun state => {state with byteAliases := (name, value) :: state.byteAliases}
  pure ()

private theorem insertByteAlias_preservesOutputCapacityFrame (name : String)
    (value : ByteOperands) : PreservesOutputCapacityFrame (insertByteAlias name value) := by
  intro state
  change OutputCapacityFrame state {state with byteAliases := (name, value) :: state.byteAliases}
  exact OutputCapacityFrame.of_sameInstructions rfl rfl

def lowerByteInput (input : Input) (raw : Bool := false) : LowerM Unit := do
  let lane := if input.visibility == .«public» then Lane.publicLane else .privateLane
  let read (identifier : String) (ty : String := "Scalar<BLS12-381>") :=
    lowerInputRead lane raw identifier ty
  match raw, input.ty with
  | true, .bytes _ => do
      let requirements := Native.Input.callArgumentRequirements input
      lowerInputRequirements lane true requirements
      insertByteAlias input.name
        {values := (requirements.map (·.identifier)).reverse, packed := true}
  | false, .bytes length => do
    let requirements := Native.Input.requirements input
    lowerInputRequirements lane false requirements
    let values := requirements.map (·.identifier)
    let packed := input.packedBytes length
    insertByteAlias input.name {values := if packed then values.reverse else values, packed}
  | _, .foreign kind => do
    let output := "%input_" ++ input.name
    read output kind.nativeName
    insertAlias input.name output
  | _, .opaqueBytes | _, .opaqueString => do
    let output := "%input_" ++ input.name
    read output
    insertAlias input.name output
  | _, .jubjubScalar => do
    let native := input.nativeIdentifiers.head!
    read native
    let scalar ← lowerJubjubScalarFromNative native
    let encoded ← lowerJubjubScalarToNative scalar
    emit (.equal native encoded)
    insertAlias input.name scalar
  | _, .jubjubPoint => do
    let x := input.nativeIdentifiers[0]!
    let y := input.nativeIdentifiers[1]!
    lowerInputReads lane raw [x, y]
    let point ← lowerPointFromCoordinates x y
    insertAlias input.name point
  | _, _ =>
    let output := input.nativeIdentifiers.head!
    read output
    constrainType input.ty output

theorem lowerByteInput_preservesOutputCapacityFrame (input : Input) (raw : Bool) :
    PreservesOutputCapacityFrame (lowerByteInput input raw) := by
  cases input with
  | mk name ty visibility span =>
    let source : Input := {name, ty, visibility, span}
    let lane := if visibility == .«public» then Lane.publicLane else .privateLane
    cases ty with
    | native =>
      let identifier := source.nativeIdentifiers.head!
      have h := bind_preservesOutputCapacityFrame
        (lowerInputRead lane raw identifier)
        (fun _ => constrainType .native identifier)
        (lowerInputRead_preservesOutputCapacityFrame lane raw identifier)
        (fun _ => constrainType_preservesOutputCapacityFrame .native identifier)
      simpa [lowerByteInput, source, lane] using h
    | bool =>
      let identifier := source.nativeIdentifiers.head!
      have h := bind_preservesOutputCapacityFrame
        (lowerInputRead lane raw identifier)
        (fun _ => constrainType .bool identifier)
        (lowerInputRead_preservesOutputCapacityFrame lane raw identifier)
        (fun _ => constrainType_preservesOutputCapacityFrame .bool identifier)
      simpa [lowerByteInput, source, lane] using h
    | uint maximum =>
      let identifier := source.nativeIdentifiers.head!
      have h := bind_preservesOutputCapacityFrame
        (lowerInputRead lane raw identifier)
        (fun _ => constrainType (.uint maximum) identifier)
        (lowerInputRead_preservesOutputCapacityFrame lane raw identifier)
        (fun _ => constrainType_preservesOutputCapacityFrame (.uint maximum) identifier)
      simpa [lowerByteInput, source, lane] using h
    | bytes length =>
      cases raw with
      | false =>
        let requirements := Native.Input.requirements source
        let value : ByteOperands :=
          {values := if source.packedBytes length then
              (requirements.map (·.identifier)).reverse else requirements.map (·.identifier),
            packed := source.packedBytes length}
        have h := bind_preservesOutputCapacityFrame
          (lowerInputRequirements lane false requirements)
          (fun _ => insertByteAlias name value)
          (lowerInputRequirements_preservesOutputCapacityFrame lane false requirements)
          (fun _ => insertByteAlias_preservesOutputCapacityFrame name value)
        simpa [lowerByteInput, source, lane, requirements, value] using h
      | true =>
        let requirements := Native.Input.callArgumentRequirements source
        let value : ByteOperands :=
          {values := (requirements.map (·.identifier)).reverse, packed := true}
        have h := bind_preservesOutputCapacityFrame
          (lowerInputRequirements lane true requirements)
          (fun _ => insertByteAlias name value)
          (lowerInputRequirements_preservesOutputCapacityFrame lane true requirements)
          (fun _ => insertByteAlias_preservesOutputCapacityFrame name value)
        simpa [lowerByteInput, source, lane, requirements, value] using h
    | opaqueBytes | opaqueString =>
      let identifier := "%input_" ++ name
      have h := bind_preservesOutputCapacityFrame
        (lowerInputRead lane raw identifier)
        (fun _ => insertAlias name identifier)
        (lowerInputRead_preservesOutputCapacityFrame lane raw identifier)
        (fun _ => insertAlias_preservesOutputCapacityFrame name identifier)
      simpa [lowerByteInput, source, lane] using h
    | foreign kind =>
      let identifier := "%input_" ++ name
      have h := bind_preservesOutputCapacityFrame
        (lowerInputRead lane raw identifier kind.nativeName)
        (fun _ => insertAlias name identifier)
        (lowerInputRead_preservesOutputCapacityFrame lane raw identifier kind.nativeName)
        (fun _ => insertAlias_preservesOutputCapacityFrame name identifier)
      simpa [lowerByteInput, source, lane] using h
    | jubjubScalar =>
      let identifier := source.nativeIdentifiers.head!
      have bridge : PreservesOutputCapacityFrame (do
          let scalar ← lowerJubjubScalarFromNative identifier
          let encoded ← lowerJubjubScalarToNative scalar
          emit (.equal identifier encoded)
          insertAlias name scalar) := by
        apply bind_preservesOutputCapacityFrame _ _
          (lowerJubjubScalarFromNative_preservesOutputCapacityFrame identifier)
        intro scalar
        apply bind_preservesOutputCapacityFrame _ _
          (lowerJubjubScalarToNative_preservesOutputCapacityFrame scalar)
        intro encoded
        apply bind_preservesOutputCapacityFrame _ _ (emit_preservesOutputCapacityFrame _)
        intro ignored
        exact insertAlias_preservesOutputCapacityFrame name scalar
      have h := bind_preservesOutputCapacityFrame
        (lowerInputRead lane raw identifier)
        (fun _ => do
          let scalar ← lowerJubjubScalarFromNative identifier
          let encoded ← lowerJubjubScalarToNative scalar
          emit (.equal identifier encoded)
          insertAlias name scalar)
        (lowerInputRead_preservesOutputCapacityFrame lane raw identifier)
        (fun _ => bridge)
      simpa [lowerByteInput, source, lane, Input.nativeIdentifiers, identifier] using h
    | jubjubPoint =>
      let identifiers := source.nativeIdentifiers
      have bridge : PreservesOutputCapacityFrame (do
          let point ← lowerPointFromCoordinates identifiers[0]! identifiers[1]!
          insertAlias name point) := by
        apply bind_preservesOutputCapacityFrame _ _
          (lowerPointFromCoordinates_preservesOutputCapacityFrame identifiers[0]! identifiers[1]!)
        intro point
        exact insertAlias_preservesOutputCapacityFrame name point
      have h := bind_preservesOutputCapacityFrame
        (lowerInputReads lane raw identifiers)
        (fun _ => do
          let point ← lowerPointFromCoordinates identifiers[0]! identifiers[1]!
          insertAlias name point)
        (lowerInputReads_preservesOutputCapacityFrame lane raw identifiers)
        (fun _ => bridge)
      simpa [lowerByteInput, source, lane, Input.nativeIdentifiers, identifiers,
        List.head!] using h

theorem lowerByteInput_fixedBytes_preservesOutputCapacityFrame (name : String)
    (length : Nat) (visibility : Visibility) (raw : Bool) (span : SourceSpan := {}) :
    PreservesOutputCapacityFrame
      (lowerByteInput {name, ty := .bytes length, visibility, span} raw) :=
  lowerByteInput_preservesOutputCapacityFrame _ raw

private theorem publicBytes32Requirements (name : String) :
    Native.Input.requirements {name, ty := .bytes 32, visibility := .«public»} = [
      {identifier := "%input__noctium_bytes32_" ++ name ++ "_high", visibility := .«public», ty := .uint 255},
      {identifier := "%input__noctium_bytes32_" ++ name ++ "_low31", visibility := .«public»,
        ty := .uint (2 ^ 248 - 1)}] := by
  rfl

/-- A public Bytes32 input's 1-byte and 31-byte range constraints allocate no SSA names. -/
theorem lowerByteInput_publicBytes32_next (name : String) (state : LowerState) :
    (lowerByteInput {name, ty := .bytes 32, visibility := .«public»}).run state |>.2.next =
      state.next := by
  simp [lowerByteInput, publicBytes32Requirements]
  rfl

end Noctium.Backend.Zkir
