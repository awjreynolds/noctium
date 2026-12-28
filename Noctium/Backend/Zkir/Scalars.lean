import Noctium.Backend.Zkir.State

namespace Noctium.Backend.Zkir

open Lean
open Internal

def Internal.lowerInputRead (op : String) (raw : Bool) (identifier : String)
    (ty : Json := nativeType) : LowerM Unit :=
  unless raw do emit op [("guard", Json.null), ("type", ty), ("output", toJson identifier)]

def Internal.lowerInputRequirement (op : String) (raw : Bool)
    (spec : Native.InputRequirement) : LowerM Unit := do
  lowerInputRead op raw spec.identifier
  constrainType spec.ty spec.identifier

def Internal.lowerInputRequirements (op : String) (raw : Bool) :
    List Native.InputRequirement → LowerM Unit
  | [] => pure ()
  | spec :: rest => do
    lowerInputRequirement op raw spec
    lowerInputRequirements op raw rest

def Internal.lowerJubjubScalarFromNative (native : String) : LowerM String := do
  let key : ExpressionKey := ("jubjub_scalar_from_native", [native], none)
  if let some existing := (← get).expressions.lookup key then return existing
  let output ← fresh
  emit "jubjub_scalar_from_native" [("native", toJson native), ("output", toJson output)]
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  pure output

def Internal.lowerJubjubScalarToNative (scalar : String) : LowerM String := do
  let key : ExpressionKey := ("encode_jubjub_scalar", [scalar], none)
  if let some existing := (← get).expressions.lookup key then return existing
  let output ← fresh
  emit "encode" [("input", toJson scalar), ("outputs", toJson [output])]
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  pure output

def Internal.lowerPointCoordinates (point : String) : LowerM (String × String) := do
  if let some outputs := (← get).pointCoordinates.lookup point then return outputs
  let x ← fresh
  let y ← fresh
  emit "into_coordinates" [("point", toJson point), ("outputs", toJson [x, y])]
  modify fun state => {state with pointCoordinates := (point, (x, y)) :: state.pointCoordinates}
  pure (x, y)

/-- Every coordinate reconstruction checks both affine limbs after the pinned
FromCoordinates operation. This closes the source/native x roundtrip gap. -/
def Internal.lowerPointFromCoordinatesFresh (x y : String) : LowerM String := do
  let point ← fresh
  emit "from_coordinates" [
    ("inputs", toJson [x, y]),
    ("output", toJson point)]
  pure point

def Internal.lowerPointFromCoordinatesFinish (key : ExpressionKey)
    (x y point : String) : LowerM String := do
  let (actualX, actualY) ← lowerPointCoordinates point
  emit "constrain_eq" [("a", toJson x), ("b", toJson actualX)]
  emit "constrain_eq" [("a", toJson y), ("b", toJson actualY)]
  modify fun state => {state with expressions := (key, point) :: state.expressions}
  pure point

def Internal.lowerPointFromCoordinates (x y : String) : LowerM String := do
  let key : ExpressionKey := ("from_coordinates_jubjub", [x, y], none)
  if let some existing := (← get).expressions.lookup key then return existing
  let point ← lowerPointFromCoordinatesFresh x y
  lowerPointFromCoordinatesFinish key x y point

def Internal.lowerForeignConstant (kind : Foreign.Kind) (encoding : Except String (List Nat)) : LowerM String := do
  let values ← match encoding with
    | .ok values => pure values
    | .error message => do
      rejectLowering message
      pure []
  let operands := values.map fieldImmediate
  let key : ExpressionKey := ("load_constant:" ++ kind.nativeName, operands, none)
  if let some existing := (← get).expressions.lookup key then return existing
  let output ← fresh
  emit "load_constant" [("type", toJson kind.nativeName), ("encoding", toJson operands), ("output", toJson output)]
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  pure output

def Internal.encodeFreshOutputs (opcode inputField : String) (value : Json)
    (keys : List ExpressionKey) : LowerM (List String) := do
  let outputs ← keys.mapM fun _ => fresh
  emit opcode [(inputField, value), ("outputs", toJson outputs)]
  modify fun state => {state with expressions := keys.zip outputs ++ state.expressions}
  pure outputs

/-- Read the entire group before allocating any new outputs. A partial cache
hit therefore cannot change the ordering or arity of an encoded value. -/
def Internal.encodeCachedOutputs (opcode inputField : String) (value : Json)
    (keys : List ExpressionKey) : LowerM (List String) := do
  let expressions := (← get).expressions
  let cached := keys.map (fun key => expressions.lookup key)
  if cached.all Option.isSome then return cached.filterMap id
  encodeFreshOutputs opcode inputField value keys

def Internal.encodeForeign (kind : Foreign.Kind) (value : String) : LowerM (List String) :=
  let keys := (List.range kind.encodedFieldCount).map fun index =>
    (("encode_foreign:" ++ kind.nativeName, [value], some index) : ExpressionKey)
  encodeCachedOutputs "encode" "input" (toJson value) keys

def Internal.assertEqual (left right : String) : LowerM Unit := do
  let equal ← binary "test_eq" left right
  emit "assert" [("cond", toJson equal)]

def Internal.assertForeignNonzero (kind : Foreign.Kind) (value : String) : LowerM Unit := do
  let zero ← lowerForeignConstant kind (match kind with
    | .point curve => .ok (Foreign.identityEncoding curve)
    | _ => Foreign.encodeField kind 0)
  let equal ← binary "test_eq" value zero
  let nonzero ← unary "not" equal
  emit "assert" [("cond", toJson nonzero)]

def Internal.lowerForeignUnary (op : Foreign.UnaryOp) (value : String) : LowerM String := do
  match op with
  | .neg _ => unary "neg" value
  | .inv field => do
    assertForeignNonzero field.kind value
    unary "inv" value
  | .x curve | .y curve => do
    if Noctium.Backend.Native.coordinateExtractionRequiresNonidentity curve then
      assertForeignNonzero (.point curve) value
    let (x, y) ← lowerPointCoordinates value
    pure (match op with | .x _ => x | _ => y)
  | .mulGenerator curve => do
    let key : ExpressionKey := ("ec_mul_generator:" ++ curve.name, [value], none)
    if let some existing := (← get).expressions.lookup key then return existing
    let output ← fresh
    emit "ec_mul_generator" [("scalar", toJson value), ("output", toJson output)]
    modify fun state => {state with expressions := (key, output) :: state.expressions}
    pure output

def Internal.lowerForeignBinary (op : Foreign.BinaryOp) (left right : String) : LowerM String := do
  match op with
  | .add _ => binary "add" left right
  | .sub _ => binary "add" left (← unary "neg" right)
  | .mul _ => binary "mul" left right
  | .ecMul curve => do
    let key : ExpressionKey := ("ec_mul:" ++ curve.name, [left, right], none)
    if let some existing := (← get).expressions.lookup key then return existing
    let output ← fresh
    emit "ec_mul" [("a", toJson left), ("scalar", toJson right), ("output", toJson output)]
    modify fun state => {state with expressions := (key, output) :: state.expressions}
    pure output
  | .fromCoordinates curve => do
    let key : ExpressionKey := ("from_coordinates:" ++ curve.name, [left, right], none)
    let output ← match (← get).expressions.lookup key with
      | some existing => pure existing
      | none => do
        let output ← fresh
        emit "from_coordinates" [("inputs", toJson [left, right]), ("output", toJson output)]
        modify fun state => {state with expressions := (key, output) :: state.expressions}
        pure output
    let (x, y) ← lowerPointCoordinates output
    assertEqual left x
    assertEqual right y
    pure output

def Internal.lowerTypedBoolConstant (value : Bool) : LowerM String := do
  let encoded := if value then "0x01" else "0x00"
  let key : ExpressionKey := ("load_constant:Bool", [encoded], none)
  if let some existing := (← get).expressions.lookup key then return existing
  let output ← fresh
  emit "load_constant" [("type", toJson ("Bool" : String)),
    ("encoding", toJson [encoded]), ("output", toJson output)]
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  pure output

def Internal.selectOperands (bit yes no : String) : LowerM String := do
  if yes == no then return yes
  let key : ExpressionKey := ("cond_select", [bit, yes, no], none)
  if let some existing := (← get).expressions.lookup key then return existing
  let output ← fresh
  emit "cond_select" [("bit", toJson bit), ("a", toJson yes),
    ("b", toJson no), ("output", toJson output)]
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  return output

def Internal.lowerNativeToBool (value : String) : LowerM String := do
  let key : ExpressionKey := ("native_to_bool", [value], none)
  if let some existing := (← get).expressions.lookup key then return existing
  let yes ← lowerTypedBoolConstant true
  let no ← lowerTypedBoolConstant false
  let output ← fresh
  emit "cond_select" [("bit", toJson value), ("a", toJson yes),
    ("b", toJson no), ("output", toJson output)]
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  pure output

def Internal.lowerBoolGate (opcode left right : String) : LowerM String := do
  let left ← lowerNativeToBool left
  let right ← lowerNativeToBool right
  let key : ExpressionKey := ("typed_bool:" ++ opcode, [left, right], none)
  if let some existing := (← get).expressions.lookup key then return existing
  let result ← fresh
  emit opcode [("inputs", toJson [left, right]), ("output", toJson result)]
  let output ← fresh
  emit "encode" [("input", toJson result), ("outputs", toJson [output])]
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  pure output

def Internal.scalePackedBytes (zeroCount : Nat) (value : String) : LowerM String := do
  if zeroCount == 0 || value == "0x00" then pure value
  else
    binary "mul" (fieldImmediate (256 ^ zeroCount % nativeModulus)) value

def Internal.packBytesRecAux (zeroCount : Nat) : List String → LowerM String
  | [] => pure "0x00"
  | byte :: rest => do
    if byte == "0x00" then
      packBytesRecAux (zeroCount + 1) rest
    else
      let suffix ← packBytesRecAux 0 rest
      let packed ← if suffix == "0x00" then pure byte else do
        let scaled ← binary "mul" "0x0001" suffix
        binary "add" byte scaled
      scalePackedBytes zeroCount packed
termination_by bytes => bytes.length
decreasing_by all_goals simp_wf

def Internal.packBytesRec (bytes : List String) : LowerM String :=
  packBytesRecAux 0 bytes

/-- Skip symbolic packing when every already-lowered byte is canonical zero.
The one linear scan runs before the byte recurrence. -/
def Internal.packBytes (bytes : List String) : LowerM String :=
  if bytes.all (fun byte => byte == "0x00") then pure "0x00" else packBytesRec bytes

private theorem packBytes_zero_exact (bytes : List String) (state : LowerState)
    (allZero : bytes.all (fun byte => byte == "0x00") = true) :
    (packBytes bytes).run state = ("0x00", state) := by
  simp [packBytes, allZero]
  rfl

def Internal.bytes32Alignment : Json := Json.arr #[Json.mkObj [
  ("tag", toJson ("atom" : String)),
  ("value", Json.mkObj [("tag", toJson ("bytes" : String)), ("length", toJson (32 : Nat))])]]

private def bytes32Atom : Json := Json.mkObj [
  ("tag", toJson ("atom" : String)),
  ("value", Json.mkObj [("tag", toJson ("bytes" : String)), ("length", toJson (32 : Nat))])]

def Internal.bytes32VectorAlignment (length : Nat) : Json :=
  Json.arr ((List.replicate length bytes32Atom).toArray)

private def nativeFieldAtom : Json := Json.mkObj [
  ("tag", toJson ("atom" : String)),
  ("value", Json.mkObj [("tag", toJson ("field" : String))])]

def Internal.bytesAlignmentAtom (length : Nat) : Json := Json.mkObj [
  ("tag", toJson ("atom" : String)),
  ("value", Json.mkObj [("tag", toJson ("bytes" : String)), ("length", toJson length)])]

def Internal.fabHashAlignmentAtoms (layout : Types.Layout) : List Json :=
  match Noctium.fabHashLayoutAtoms layout with
  | .ok descriptors => descriptors.map fun descriptor =>
      if descriptor == "field" then nativeFieldAtom
      else match (descriptor.drop 6).toNat? with
        | some width => bytesAlignmentAtom width
        | none => Json.null
  | .error _ => []

def Internal.nativeFieldAlignment : Json := Json.arr #[nativeFieldAtom]

def Internal.nativeFieldVectorAlignment (length : Nat) : Json :=
  Json.arr ((List.replicate length nativeFieldAtom).toArray)

end Noctium.Backend.Zkir
