import Noctium.Backend.Zkir.State

namespace Noctium.Backend.Zkir

open Lean
open Internal
open Noctium.Zkir (Atom Digest Gate Lane WrittenRow)

def Internal.lowerInputRead (lane : Lane) (raw : Bool) (identifier : String)
    (ty : String := "Scalar<BLS12-381>") : LowerM Unit :=
  unless raw do emit (.input lane none ty identifier)

def Internal.lowerInputRequirement (lane : Lane) (raw : Bool)
    (spec : Native.InputRequirement) : LowerM Unit := do
  lowerInputRead lane raw spec.identifier
  constrainType spec.ty spec.identifier

def Internal.lowerInputRequirements (lane : Lane) (raw : Bool) :
    List Native.InputRequirement → LowerM Unit
  | [] => pure ()
  | spec :: rest => do
    lowerInputRequirement lane raw spec
    lowerInputRequirements lane raw rest

def Internal.lowerJubjubScalarFromNative (native : String) : LowerM String := do
  let key : ExpressionKey := ("jubjub_scalar_from_native", [native], none)
  if let some existing := (← get).expressions.lookup key then return existing
  let output ← fresh
  emit (.scalarFromNative native output)
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  pure output

def Internal.lowerJubjubScalarToNative (scalar : String) : LowerM String := do
  let key : ExpressionKey := ("encode_jubjub_scalar", [scalar], none)
  if let some existing := (← get).expressions.lookup key then return existing
  let output ← fresh
  emit (.encode scalar [output])
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  pure output

def Internal.lowerPointCoordinates (point : String) : LowerM (String × String) := do
  if let some outputs := (← get).pointCoordinates.lookup point then return outputs
  let x ← fresh
  let y ← fresh
  emit (.intoCoordinates point (x, y))
  modify fun state => {state with pointCoordinates := (point, (x, y)) :: state.pointCoordinates}
  pure (x, y)

/-- Every coordinate reconstruction checks both affine limbs after the pinned
FromCoordinates operation. This closes the source/native x roundtrip gap. -/
def Internal.lowerPointFromCoordinatesFresh (x y : String) : LowerM String := do
  let point ← fresh
  emit (.fromCoordinates (x, y) point)
  pure point

def Internal.lowerPointFromCoordinatesFinish (key : ExpressionKey)
    (x y point : String) : LowerM String := do
  let (actualX, actualY) ← lowerPointCoordinates point
  emit (.equal x actualX)
  emit (.equal y actualY)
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
  emit (.constant kind.nativeName operands output)
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  pure output

def Internal.encodeFreshOutputs (row : List String → WrittenRow)
    (keys : List ExpressionKey) : LowerM (List String) := do
  let outputs ← keys.mapM fun _ => fresh
  emit (row outputs)
  modify fun state => {state with expressions := keys.zip outputs ++ state.expressions}
  pure outputs

/-- Read the entire group before allocating any new outputs. A partial cache
hit therefore cannot change the ordering or arity of an encoded value. -/
def Internal.encodeCachedOutputs (row : List String → WrittenRow)
    (keys : List ExpressionKey) : LowerM (List String) := do
  let expressions := (← get).expressions
  let cached := keys.map (fun key => expressions.lookup key)
  if cached.all Option.isSome then return cached.filterMap id
  encodeFreshOutputs row keys

def Internal.encodeForeign (kind : Foreign.Kind) (value : String) : LowerM (List String) :=
  let keys := (List.range kind.encodedFieldCount).map fun index =>
    (("encode_foreign:" ++ kind.nativeName, [value], some index) : ExpressionKey)
  encodeCachedOutputs (.encode value) keys

def Internal.assertEqual (left right : String) : LowerM Unit := do
  let equal ← binary .testEq left right
  emit (.assert equal)

def Internal.assertForeignNonzero (kind : Foreign.Kind) (value : String) : LowerM Unit := do
  let zero ← lowerForeignConstant kind (match kind with
    | .point curve => .ok (Foreign.identityEncoding curve)
    | _ => Foreign.encodeField kind 0)
  let equal ← binary .testEq value zero
  let nonzero ← unary .not equal
  emit (.assert nonzero)

def Internal.lowerForeignUnary (op : Foreign.UnaryOp) (value : String) : LowerM String := do
  match op with
  | .neg _ => unary .neg value
  | .inv field => do
    assertForeignNonzero field.kind value
    unary .inv value
  | .x curve | .y curve => do
    if Noctium.Backend.Native.coordinateExtractionRequiresNonidentity curve then
      assertForeignNonzero (.point curve) value
    let (x, y) ← lowerPointCoordinates value
    pure (match op with | .x _ => x | _ => y)
  | .mulGenerator curve => do
    let key : ExpressionKey := ("ec_mul_generator:" ++ curve.name, [value], none)
    if let some existing := (← get).expressions.lookup key then return existing
    let output ← fresh
    emit (.mulGenerator value output)
    modify fun state => {state with expressions := (key, output) :: state.expressions}
    pure output

def Internal.lowerForeignBinary (op : Foreign.BinaryOp) (left right : String) : LowerM String := do
  match op with
  | .add _ => binary .add left right
  | .sub _ => binary .add left (← unary .neg right)
  | .mul _ => binary .mul left right
  | .ecMul curve => do
    let key : ExpressionKey := ("ec_mul:" ++ curve.name, [left, right], none)
    if let some existing := (← get).expressions.lookup key then return existing
    let output ← fresh
    emit (.pointMul left right output)
    modify fun state => {state with expressions := (key, output) :: state.expressions}
    pure output
  | .fromCoordinates curve => do
    let key : ExpressionKey := ("from_coordinates:" ++ curve.name, [left, right], none)
    let output ← match (← get).expressions.lookup key with
      | some existing => pure existing
      | none => do
        let output ← fresh
        emit (.fromCoordinates (left, right) output)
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
  emit (.constant "Bool" [encoded] output)
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  pure output

def Internal.selectOperands (bit yes no : String) : LowerM String := do
  if yes == no then return yes
  let key : ExpressionKey := ("cond_select", [bit, yes, no], none)
  if let some existing := (← get).expressions.lookup key then return existing
  let output ← fresh
  emit (.select bit yes no output)
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  return output

def Internal.lowerNativeToBool (value : String) : LowerM String := do
  let key : ExpressionKey := ("native_to_bool", [value], none)
  if let some existing := (← get).expressions.lookup key then return existing
  let yes ← lowerTypedBoolConstant true
  let no ← lowerTypedBoolConstant false
  let output ← fresh
  emit (.select value yes no output)
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  pure output

def Internal.lowerBoolGate (kind : Gate) (left right : String) : LowerM String := do
  let left ← lowerNativeToBool left
  let right ← lowerNativeToBool right
  let key : ExpressionKey := ("typed_bool:" ++ kind.opcode, [left, right], none)
  if let some existing := (← get).expressions.lookup key then return existing
  let result ← fresh
  emit (.gate kind [left, right] result)
  let output ← fresh
  emit (.encode result [output])
  modify fun state => {state with expressions := (key, output) :: state.expressions}
  pure output

def Internal.scalePackedBytes (zeroCount : Nat) (value : String) : LowerM String := do
  if zeroCount == 0 || value == "0x00" then pure value
  else
    binary .mul (fieldImmediate (256 ^ zeroCount % nativeModulus)) value

def Internal.packBytesRecAux (zeroCount : Nat) : List String → LowerM String
  | [] => pure "0x00"
  | byte :: rest => do
    if byte == "0x00" then
      packBytesRecAux (zeroCount + 1) rest
    else
      let suffix ← packBytesRecAux 0 rest
      let packed ← if suffix == "0x00" then pure byte else do
        let scaled ← binary .mul "0x0001" suffix
        binary .add byte scaled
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

def Internal.fabHashAlignmentAtoms (layout : Types.Layout) : List Atom :=
  match Noctium.fabHashLayoutAtoms layout with
  | .ok descriptors => descriptors.filterMap fun descriptor =>
      if descriptor == "field" then some .field
      else (descriptor.drop 6).toNat?.map .bytes
  | .error _ => []

end Noctium.Backend.Zkir
