import Init.Data.Nat.PowMod
import Noctium.Semantics.Values

namespace Noctium

private def bytes32IntegerLE (values : List Nat) : Nat := Id.run do
  let mut result := 0
  for (value, index) in values.zipIdx do result := result + value * 256 ^ index
  return result

private def checkedPrimeFieldInverse (value modulus : Nat) : Except String Nat := do
  if modulus ≤ 2 then throw "invalid prime-field modulus for inverse"
  if value == 0 then throw "inverse of zero is undefined"
  if value ≥ modulus then throw "inverse operand is outside its prime field"
  let inverse := Nat.powMod value (modulus - 2) modulus
  if value * inverse % modulus != 1 then
    throw "prime-field inverse failed its multiplication postcondition"
  pure inverse

private def integerBytesLE (value length : Nat) : List Nat :=
  (List.range length).map fun index => (value / 256 ^ index) % 256

private def fabUnsignedWidth (maximum : Nat) : Nat := Id.run do
  let mut width := 1
  while maximum ≥ 256 ^ width do width := width + 1
  return width

private def checkedForeignPoint (curve : Foreign.Curve) (point : Foreign.Point) :
    Except String Foreign.Point := do
  unless Foreign.pointValid curve point do throw "foreign point is not canonical or on curve"
  pure point

private def checkedForeignBytes (length : Nat) (bytes : List Nat) :
    Except String (List Nat) := do
  unless bytes.length == length && bytes.all (· ≤ 255) do
    throw "foreign byte oracle returned a malformed encoding"
  pure bytes

private def checkForeignByteInput (length : Nat) (bytes : List Nat) : Except String Unit := do
  if length > maxByteOperationLength then
    throw s!"byte string length exceeds the maximum of {maxByteOperationLength}"
  unless bytes.length == length && bytes.all (· ≤ 255) do
    throw "foreign byte input is not a canonical fixed byte string"

private def checkedForeignToBytes : (ctx : EvalContext) → (kind : Foreign.Kind) →
    kind.Denote → Except String (List Nat)
  | _, .base curve, value => do
    unless value < curve.baseModulus do throw "foreign base value is noncanonical"
    pure (integerBytesLE value 32)
  | _, .scalar curve, value => do
    unless value < curve.scalarModulus do throw "foreign scalar value is noncanonical"
    pure (integerBytesLE value 32)
  | ctx, .point curve, point => do
    let point ← checkedForeignPoint curve point
    let bytes ← ctx.foreign.pointToBytes curve point
    checkedForeignBytes (Foreign.Kind.point curve).byteLength bytes

private def checkedForeignFromBytes : (ctx : EvalContext) → (kind : Foreign.Kind) →
    (length : Nat) → (bytes : List Nat) → Except String kind.Denote
  | _, .base curve, length, bytes => do
    checkForeignByteInput length bytes
    pure (bytes32IntegerLE bytes % curve.baseModulus)
  | _, .scalar curve, length, bytes => do
    checkForeignByteInput length bytes
    pure (bytes32IntegerLE bytes % curve.scalarModulus)
  | ctx, .point curve, length, bytes => do
    checkForeignByteInput length bytes
    unless length == (Foreign.Kind.point curve).byteLength do
      throw s!"foreign point decoding requires exactly {(Foreign.Kind.point curve).byteLength} bytes"
    let point ← ctx.foreign.pointFromBytes curve bytes
    let point := match point with
      | .affine x y => Foreign.normalizePoint curve x y
      | .identity => .identity
    let point ← checkedForeignPoint curve point
    let encoded ← ctx.foreign.pointToBytes curve point
    let encoded ← checkedForeignBytes (Foreign.Kind.point curve).byteLength encoded
    unless encoded == bytes do throw "foreign point byte encoding is not canonical"
    pure point

private def checkedForeignUnary : (ctx : EvalContext) → (operation : Foreign.UnaryOp) →
    operation.inputKind.Denote → Except String operation.outputKind.Denote
  | _, .neg (.base curve), value => do
    unless value < curve.baseModulus do throw "foreign base negation input is noncanonical"
    pure ((curve.baseModulus - value) % curve.baseModulus)
  | _, .neg (.scalar curve), value => do
    unless value < curve.scalarModulus do throw "foreign scalar negation input is noncanonical"
    pure ((curve.scalarModulus - value) % curve.scalarModulus)
  | _, .neg (.point curve), point => do
    let point ← checkedForeignPoint curve point
    match point with
    | .identity => pure .identity
    | .affine x y =>
      if curve == .curve25519 then
        checkedForeignPoint curve (Foreign.normalizePoint curve ((curve.baseModulus - x) % curve.baseModulus) y)
      else
        checkedForeignPoint curve (.affine x ((curve.baseModulus - y) % curve.baseModulus))
  | _, .inv (.base curve), value => do
    unless value < curve.baseModulus do throw "foreign inverse input is noncanonical"
    checkedPrimeFieldInverse value curve.baseModulus
  | _, .inv (.scalar curve), value => do
    unless value < curve.scalarModulus do throw "foreign inverse input is noncanonical"
    checkedPrimeFieldInverse value curve.scalarModulus
  | ctx, .mulGenerator curve, scalar => do
    unless scalar < curve.scalarModulus do throw "foreign generator scalar is noncanonical"
    checkedForeignPoint curve (← ctx.foreign.mulGenerator curve scalar)
  | _, .x curve, point => do
    let point ← checkedForeignPoint curve point
    match point with
    | .identity => if curve == .curve25519 then pure 0 else throw "foreign identity has no affine x coordinate"
    | .affine x _ => pure x
  | _, .y curve, point => do
    let point ← checkedForeignPoint curve point
    match point with
    | .identity => if curve == .curve25519 then pure 1 else throw "foreign identity has no affine y coordinate"
    | .affine _ y => pure y

private def checkedForeignBinary : (ctx : EvalContext) → (operation : Foreign.BinaryOp) →
    operation.leftKind.Denote → operation.rightKind.Denote →
    Except String operation.outputKind.Denote
  | _, .add (.base curve), left, right => do
    unless left < curve.baseModulus && right < curve.baseModulus do throw "foreign base addition input is noncanonical"
    pure ((left + right) % curve.baseModulus)
  | _, .add (.scalar curve), left, right => do
    unless left < curve.scalarModulus && right < curve.scalarModulus do throw "foreign scalar addition input is noncanonical"
    pure ((left + right) % curve.scalarModulus)
  | ctx, .add (.point curve), left, right => do
    let left ← checkedForeignPoint curve left
    let right ← checkedForeignPoint curve right
    checkedForeignPoint curve (← ctx.foreign.pointAdd curve left right)
  | _, .sub (.base curve), left, right => do
    unless left < curve.baseModulus && right < curve.baseModulus do throw "foreign base subtraction input is noncanonical"
    pure ((curve.baseModulus + left - right) % curve.baseModulus)
  | _, .sub (.scalar curve), left, right => do
    unless left < curve.scalarModulus && right < curve.scalarModulus do throw "foreign scalar subtraction input is noncanonical"
    pure ((curve.scalarModulus + left - right) % curve.scalarModulus)
  | ctx, .sub (.point curve), left, right => do
    let left ← checkedForeignPoint curve left
    let right ← checkedForeignPoint curve right
    let negative ← match right with
      | .identity => pure .identity
      | .affine x y =>
        if curve == .curve25519 then
          checkedForeignPoint curve (Foreign.normalizePoint curve ((curve.baseModulus - x) % curve.baseModulus) y)
        else
          checkedForeignPoint curve (.affine x ((curve.baseModulus - y) % curve.baseModulus))
    checkedForeignPoint curve (← ctx.foreign.pointAdd curve left negative)
  | _, .mul (.base curve), left, right => do
    unless left < curve.baseModulus && right < curve.baseModulus do throw "foreign base multiplication input is noncanonical"
    pure ((left * right) % curve.baseModulus)
  | _, .mul (.scalar curve), left, right => do
    unless left < curve.scalarModulus && right < curve.scalarModulus do throw "foreign scalar multiplication input is noncanonical"
    pure ((left * right) % curve.scalarModulus)
  | ctx, .ecMul curve, point, scalar => do
    let point ← checkedForeignPoint curve point
    unless scalar < curve.scalarModulus do throw "foreign point-multiplication scalar is noncanonical"
    checkedForeignPoint curve (← ctx.foreign.pointMul curve point scalar)
  | _, .fromCoordinates curve, x, y => do
    unless x < curve.baseModulus && y < curve.baseModulus do throw "foreign coordinates are noncanonical"
    checkedForeignPoint curve (Foreign.normalizePoint curve x y)

mutual
private def fabHashFieldPreimage (ctx : EvalContext) (env : EvalEnv)
    : Types.Layout → Sigma Expr → Except String (List Nat)
  | layout, value => do
  match layout, value with
  | .bytes length .byteField, ⟨.bytes actualLength, expression⟩ => do
    unless length == actualLength do throw "mixed FAB Bytes field type mismatch"
    let bytes ← expression.eval ctx env
    unless bytes.length == length && bytes.all (· ≤ 255) do
      throw "mixed FAB Bytes field is not canonical"
    pure bytes
  | .scalar .nativeField, ⟨.native, expression⟩ =>
    pure (nativeFieldBytesLE (← expression.eval ctx env))
  | .scalar .booleanField, ⟨.bool, expression⟩ =>
    pure [if (← expression.eval ctx env) then 1 else 0]
  | .scalar (.boundedUnsignedField maximum), ⟨.uint actualMaximum, expression⟩ => do
    unless maximum == actualMaximum do throw "mixed FAB UInt field type mismatch"
    pure (integerBytesLE (← expression.eval ctx env) (fabUnsignedWidth maximum))
  | .enumeration _ (.enumTagField maximum) _ 0 _ variants,
      ⟨.uint actualMaximum, expression⟩ => do
    unless maximum == actualMaximum && !variants.isEmpty && variants.all (·.2.1.isEmpty) do
      throw "mixed FAB enum layout is unsupported"
    pure (integerBytesLE (← expression.eval ctx env) (fabUnsignedWidth maximum))
  | .curve type, value => do
    let fields ← match type, value with
      | .jubjubScalar, ⟨.jubjubScalar, expression⟩ =>
        pure [← Noctium.Expr.eval (ty := .jubjubScalar) ctx env expression]
      | .jubjubPoint, ⟨.jubjubPoint, expression⟩ => do
        let (x, y) ← Noctium.Expr.eval (ty := .jubjubPoint) ctx env expression
        pure [x, y]
      | .foreign (.base curve), ⟨.foreign (.base actual), expression⟩ => do
        unless curve == actual do throw "mixed FAB curve type mismatch"
        Foreign.encodeValue (.base curve)
          (← Noctium.Expr.eval (ty := .foreign (.base actual)) ctx env expression)
      | .foreign (.scalar curve), ⟨.foreign (.scalar actual), expression⟩ => do
        unless curve == actual do throw "mixed FAB curve type mismatch"
        Foreign.encodeValue (.scalar curve)
          (← Noctium.Expr.eval (ty := .foreign (.scalar actual)) ctx env expression)
      | .foreign (.point curve), ⟨.foreign (.point actual), expression⟩ => do
        unless curve == actual do throw "mixed FAB curve type mismatch"
        Foreign.encodeValue (.point curve)
          (← Noctium.Expr.eval (ty := .foreign (.point actual)) ctx env expression)
      | _, _ => throw "mixed FAB curve type mismatch"
    let atoms ← Noctium.fabHashLayoutAtoms (.curve type)
    unless atoms.length == fields.length do throw "mixed FAB curve encoding width mismatch"
    for (atom, field) in atoms.zip fields do
      if atom == "field" then
        unless field < ctx.modulus do throw "mixed FAB curve field is noncanonical"
      else do
        let some width := (atom.drop 6).toNat? | throw "mixed FAB curve byte atom is malformed"
        unless field < 2 ^ (8 * width) do throw "mixed FAB curve byte atom is out of range"
    pure (atoms.zip fields |>.flatMap fun (atom, field) =>
      if atom == "field" then nativeFieldBytesLE field
      else match (atom.drop 6).toNat? with
        | some width => integerBytesLE field width
        | none => [])
  | _, _ => throw (ctx.reportUnsupported .unsupportedField)
termination_by _ value => sizeOf value
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Noctium.sizeOfSigmaExprValueLt _
    | omega

private def fabHashFieldsPreimage (ctx : EvalContext) (env : EvalEnv)
    : List Types.Layout → List (Sigma Expr) → Except String (List Nat)
  | [], [] => pure []
  | layout :: layouts, value :: rest => do
    pure ((← fabHashFieldPreimage ctx env layout value) ++
      (← fabHashFieldsPreimage ctx env layouts rest))
  | _, _ => throw "mixed FAB field count changed after validation"
termination_by _ values => sizeOf values
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Noctium.sizeOfMemberListLt (by simp)
    | omega

private def fabAlignedFieldValues (ctx : EvalContext) (env : EvalEnv)
    : Types.Layout → Sigma Expr → Except String (List Nat)
  | .bytes length .byteField, ⟨.bytes actualLength, expression⟩ => do
    unless length == actualLength && length ≤ maxByteOperationLength do
      throw "mixed FAB Bytes field type mismatch"
    let bytes ← expression.eval ctx env
    unless bytes.length == length && bytes.all (· ≤ 255) do
      throw "mixed FAB Bytes field is not canonical"
    pure ((List.range ((length + 30) / 31)).map fun index => bytesFieldChunk length index bytes)
  | .scalar .nativeField, ⟨.native, expression⟩ => do
    pure [← expression.eval ctx env]
  | .scalar .booleanField, ⟨.bool, expression⟩ => do
    pure [if (← expression.eval ctx env) then 1 else 0]
  | .scalar (.boundedUnsignedField maximum), ⟨.uint actualMaximum, expression⟩ => do
    unless maximum == actualMaximum do throw "mixed FAB UInt field type mismatch"
    pure [← expression.eval ctx env]
  | .enumeration _ (.enumTagField maximum) _ 0 _ variants,
      ⟨.uint actualMaximum, expression⟩ => do
    unless maximum == actualMaximum && !variants.isEmpty && variants.all (·.2.1.isEmpty) do
      throw "mixed FAB enum layout is unsupported"
    pure [← expression.eval ctx env]
  | .curve type, value => do
    let fields ← match type, value with
      | .jubjubScalar, ⟨.jubjubScalar, expression⟩ =>
        pure [← Noctium.Expr.eval (ty := .jubjubScalar) ctx env expression]
      | .jubjubPoint, ⟨.jubjubPoint, expression⟩ => do
        let (x, y) ← Noctium.Expr.eval (ty := .jubjubPoint) ctx env expression
        pure [x, y]
      | .foreign (.base curve), ⟨.foreign (.base actual), expression⟩ => do
        unless curve == actual do throw "mixed FAB curve type mismatch"
        Foreign.encodeValue (.base curve)
          (← Noctium.Expr.eval (ty := .foreign (.base actual)) ctx env expression)
      | .foreign (.scalar curve), ⟨.foreign (.scalar actual), expression⟩ => do
        unless curve == actual do throw "mixed FAB curve type mismatch"
        Foreign.encodeValue (.scalar curve)
          (← Noctium.Expr.eval (ty := .foreign (.scalar actual)) ctx env expression)
      | .foreign (.point curve), ⟨.foreign (.point actual), expression⟩ => do
        unless curve == actual do throw "mixed FAB curve type mismatch"
        Foreign.encodeValue (.point curve)
          (← Noctium.Expr.eval (ty := .foreign (.point actual)) ctx env expression)
      | _, _ => throw "mixed FAB curve type mismatch"
    let atoms ← Noctium.fabHashLayoutAtoms (.curve type)
    unless atoms.length == fields.length do throw "mixed FAB curve encoding width mismatch"
    for (atom, field) in atoms.zip fields do
      if atom == "field" then
        unless field < ctx.modulus do throw "mixed FAB curve field is noncanonical"
      else do
        let some width := (atom.drop 6).toNat? | throw "mixed FAB curve byte atom is malformed"
        unless field < 2 ^ (8 * width) do throw "mixed FAB curve byte atom is out of range"
    pure fields
  | _, _ => throw (ctx.reportUnsupported .unsupportedField)
termination_by _ value => sizeOf value
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Noctium.sizeOfSigmaExprValueLt _
    | omega

private def fabAlignedFieldSequence (ctx : EvalContext) (env : EvalEnv)
    : List Types.Layout → List (Sigma Expr) → Except String (List Nat)
  | [], [] => pure []
  | layout :: layouts, value :: rest => do
    pure ((← fabAlignedFieldValues ctx env layout value) ++
      (← fabAlignedFieldSequence ctx env layouts rest))
  | _, _ => throw "mixed FAB field count changed after validation"
termination_by _ values => sizeOf values
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Noctium.sizeOfSigmaExprMemberLt (by simp)
    | omega

/-- Evaluation is total and returns errors for absent/mistyped witnesses or
noncanonical field data, rather than silently inventing witness values. -/
def Expr.eval (ctx : EvalContext) (env : EvalEnv) : Expr ty → Except String ty.Denote
  | .native n => if n < ctx.modulus then pure n else .error "noncanonical native constant"
  | .bool b => .ok b
  | .boolAnd left right => do
    let left ← left.eval ctx env
    let right ← right.eval ctx env
    pure (left && right)
  | .boolOr left right => do
    let left ← left.eval ctx env
    let right ← right.eval ctx env
    pure (left || right)
  | .boolXor left right => do
    let left ← left.eval ctx env
    let right ← right.eval ctx env
    pure (left != right)
  | .uint maximum n =>
    if canonical ctx (.uint maximum) n then pure n else .error "noncanonical unsigned constant"
  | .bytesField (length := length) value index => do
    let values ← value.eval ctx env
    let result := bytesFieldChunk length index values
    if result < ctx.modulus then pure result else .error "noncanonical packed byte field"
  | .opaqueBytesProjection value => do
    let bytes ← value.eval ctx env
    unless canonical ctx .opaqueBytes bytes do
      throw "invalid opaque byte input"
    if ctx.compactBinaryKeys && bytes.getLast? == some 0 then
      throw "noncanonical binary key"
    let atom := if ctx.compactBinaryKeys then bytes else encodeOpaqueBytes bytes
    let projected ← if bytes.isEmpty then pure 0 else ctx.opaqueBytesCompress atom
    if projected < ctx.modulus then pure projected
    else throw "FAB Compress oracle returned a noncanonical field"
  | .opaqueBytesEmpty => pure []
  | .opaqueStringEmpty => pure ""
  | .opaqueStringProjection value => do
    let text ← value.eval ctx env
    let bytes := text.toUTF8.data.toList.map UInt8.toNat
    unless bytes.length ≤ maxOpaqueStringBytes && (bytes.isEmpty || bytes.getLast! != 0) do
      throw "opaque string is not in canonical UTF-8 Compress form"
    let projected ← if bytes.isEmpty then pure 0 else ctx.opaqueBytesCompress bytes
    if projected < ctx.modulus then pure projected
    else throw "FAB Compress oracle returned a noncanonical field"
  | .bytes32Literal values =>
    if values.length == 32 && values.all (· ≤ 255) then pure values
    else .error "Bytes32 literal must contain exactly 32 byte values"
  | .bytesLiteral length values =>
    if length ≤ maxByteLiteralLength && values.length == length && values.all (· ≤ 255) then
      pure values
    else .error "byte literal must contain exactly its declared number of byte values"
  | .reverseBytes value => do
    pure ((← value.eval ctx env).reverse)
  | .sliceBytes value start stop => do
    let bytes ← value.eval ctx env
    if start > stop || stop > bytes.length then throw "byte slice bounds are out of range"
    pure ((bytes.drop start).take (stop - start))
  | .concatBytes left right => do
    pure ((← left.eval ctx env) ++ (← right.eval ctx env))
  | .sha256 (length := length) value => do
    if length > maxByteOperationLength then
      throw s!"byte string length exceeds the maximum of {maxByteOperationLength}"
    let input ← value.eval ctx env
    if input.length != length || !input.all (· ≤ 255) then
      throw "SHA-256 input is not a canonical fixed byte string"
    evaluatePersistentHash ctx input
  | .sha512 (length := length) value => do
    if length > maxByteOperationLength then
      throw s!"byte string length exceeds the maximum of {maxByteOperationLength}"
    let input ← value.eval ctx env
    if input.length != length || !input.all (· ≤ 255) then
      throw "SHA-512 input is not a canonical fixed byte string"
    let digest ← ctx.sha512 input
    if digest.length != 64 || !digest.all (· ≤ 255) then
      throw "SHA-512 oracle returned a malformed Bytes64 digest"
    pure digest
  | .sha512Fab compositeEnv type values => do
    let layout ← validateFabHashLayout compositeEnv type values
    let fields ← fabHashLayoutFields layout
    let input ← fabHashFieldsPreimage ctx env (fields.map Prod.snd) values
    let digest ← ctx.sha512 input
    if digest.length != 64 || !digest.all (· ≤ 255) then
      throw "FAB SHA-512 oracle returned a malformed Bytes64 digest"
    pure digest
  | .keccak256Fab compositeEnv type values => do
    let layout ← validateFabHashLayout compositeEnv type values
    let fields ← fabHashLayoutFields layout
    let input ← fabHashFieldsPreimage ctx env (fields.map Prod.snd) values
    let digest ← ctx.keccak256 input
    if digest.length != 32 || !digest.all (· ≤ 255) then
      throw "FAB Keccak-256 oracle returned a malformed Bytes32 digest"
    pure digest
  | .keccak256 (length := length) value => do
    if length > maxByteOperationLength then
      throw s!"byte string length exceeds the maximum of {maxByteOperationLength}"
    let input ← value.eval ctx env
    if input.length != length || !input.all (· ≤ 255) then
      throw "Keccak-256 input is not a canonical fixed byte string"
    let digest ← ctx.keccak256 input
    if digest.length != 32 || !digest.all (· ≤ 255) then
      throw "Keccak-256 oracle returned a malformed Bytes32 digest"
    pure digest
  | .keccak256Secp256k1Point value => do
    let point ← value.eval ctx env
    let input ← Foreign.secp256k1PointFabBytes point
    let digest ← ctx.keccak256 input
    if digest.length != 32 || !digest.all (· ≤ 255) then
      throw "Keccak-256 oracle returned a malformed Bytes32 digest"
    pure digest
  | .reverseBytes32 value => do
    pure ((← value.eval ctx env).reverse)
  | .jubjubScalarFromNative value => do
    pure ((← value.eval ctx env) % Jubjub.scalarOrder)
  | .jubjubScalarToNative value => do
    let scalar ← value.eval ctx env
    if scalar < ctx.modulus then pure scalar else .error "Jubjub scalar does not fit Native"
  | .jubjubMulGenerator scalar => do
    checkedJubjubPoint ctx (← ctx.jubjub.mulGenerator (← scalar.eval ctx env))
  | .jubjubMul point scalar => do
    checkedJubjubPoint ctx (← ctx.jubjub.mul (← point.eval ctx env) (← scalar.eval ctx env))
  | .jubjubAdd left right => do
    checkedJubjubPoint ctx (← ctx.jubjub.add (← left.eval ctx env) (← right.eval ctx env))
  | .jubjubNeg point => do
    checkedJubjubPoint ctx (← ctx.jubjub.neg (← point.eval ctx env))
  | .jubjubCoordinate point index => do
    let (x, y) ← point.eval ctx env
    match index with
    | 0 => pure x
    | 1 => pure y
    | _ => throw "Jubjub coordinate index must be 0 or 1"
  | .jubjubFromCoordinates x y => do
    checkedJubjubPoint ctx (← ctx.jubjub.fromCoordinates (← x.eval ctx env) (← y.eval ctx env))
  | .hashToCurve values => do
    if values.length > Types.maxCryptoOperands then
      throw s!"hash_to_curve input count exceeds the maximum of {Types.maxCryptoOperands}"
    let mut reversedInputs := []
    for value in values do
      let field ← value.eval ctx env
      if field >= ctx.modulus then throw "noncanonical hash_to_curve Native input"
      reversedInputs := field :: reversedInputs
    let inputs := reversedInputs.reverse
    checkedJubjubPoint ctx (← ctx.jubjub.hashToCurve inputs)
  | .hashToCurveFab compositeEnv type values => do
    let layout ← validateFabHashLayout compositeEnv type values
    let fields ← fabHashLayoutFields layout
    let inputs ← fabAlignedFieldSequence ctx env (fields.map Prod.snd) values
    if inputs.length > Types.maxCryptoOperands then
      throw s!"hash_to_curve input count exceeds the maximum of {Types.maxCryptoOperands}"
    checkedJubjubPoint ctx (← ctx.jubjub.hashToCurve inputs)
  | .foreignBase curve value =>
    if value < curve.baseModulus then pure value else .error "foreign base-field constant is not canonical"
  | .foreignScalar curve value =>
    if value < curve.scalarModulus then pure value else .error "foreign scalar constant is not canonical"
  | .foreignPoint curve value => checkedForeignPoint curve value
  | .foreignEncodedField (kind := kind) value index => do
    let encoded ← Foreign.encodeValue kind (← value.eval ctx env)
    match encoded[index]? with
    | some field =>
      if field < ctx.modulus then pure field else throw "foreign Encode field is noncanonical"
    | none => throw "foreign encoded-field index is out of range"
  | .foreignUnary operation value => do
    checkedForeignUnary ctx operation (← value.eval ctx env)
  | .foreignBinary operation left right => do
    let left ← left.eval ctx env
    let right ← right.eval ctx env
    checkedForeignBinary ctx operation left right
  | .foreignToBytes (kind := kind) value => do
    checkedForeignToBytes ctx kind (← value.eval ctx env)
  | .foreignFromBytes (kind := kind) (length := length) value => do
    let bytes ← value.eval ctx env
    checkedForeignFromBytes ctx kind length bytes
  | .bytesAt (length := length) value index => do
    let values ← value.eval ctx env
    match values[index]? with
    | some byte =>
      if byte ≤ 255 then pure byte
      else if length == 32 then .error "noncanonical Bytes32 byte"
      else .error "noncanonical byte value"
    | none =>
      if length == 32 then .error "Bytes32 byte index is out of range"
      else .error "byte index is out of range"
  | .persistentHash32 value => do
    let input ← value.eval ctx env
    evaluatePersistentHash ctx input
  | .persistentHashVector32 values => do
    if values.length < 1 || values.length > 32 then
      throw "persistent hash vector must contain 1 to 32 Bytes32 values"
    let mut preimage := []
    for value in values do preimage := preimage ++ (← value.eval ctx env)
    evaluatePersistentHash ctx preimage
  | .persistentHashNative value => do
    let field ← value.eval ctx env
    evaluatePersistentHash ctx (nativeFieldBytesLE field)
  | .persistentHashNativeVector values => do
    if values.isEmpty || values.length > 32 then
      throw "Native persistent-hash vector must contain 1 to 32 fields"
    let mut preimage := []
    for value in values do
      preimage := preimage ++ nativeFieldBytesLE (← value.eval ctx env)
    evaluatePersistentHash ctx preimage
  | .persistentHashFab compositeEnv type values => do
    let layout ← validateFabHashLayout compositeEnv type values
    let fields ← fabHashLayoutFields layout
    evaluatePersistentHash ctx (← fabHashFieldsPreimage ctx env (fields.map Prod.snd) values)
  | .persistentCommitFab compositeEnv type opening values => do
    let layout ← validateFabCommitLayout compositeEnv type values
    let fields ← fabCommitHashLayoutFields layout
    unless fabHashEncodedFieldCount fields + 2 ≤ fabHashNativeOperandLimit do
      throw "mixed FAB persistent commitment exceeds the native operand-vector budget"
    let opening ← opening.eval ctx env
    unless opening.length == 32 && opening.all (· ≤ 255) do
      throw "mixed FAB persistent commitment opening is not canonical Bytes32"
    let payload ← fabHashFieldsPreimage ctx env (fields.map Prod.snd) values
    evaluatePersistentHash ctx (opening ++ payload)
  | .transientCommitFab compositeEnv type opening values => do
    let layout ← validateFabCommitLayout compositeEnv type values
    let fields ← fabCommitHashLayoutFields layout
    unless fabHashEncodedFieldCount fields + 1 ≤ Types.maxCryptoOperands do
      throw "mixed FAB transient commitment exceeds the native field-vector budget"
    let opening ← opening.eval ctx env
    if opening >= ctx.modulus then throw "noncanonical transient commitment opening"
    let payload ← fabAlignedFieldSequence ctx env (fields.map Prod.snd) values
    let input := opening :: payload
    let result ← ctx.transientHash input
    if result >= ctx.modulus then throw "transient commitment oracle returned noncanonical value"
    pure result
  | .transientHashFab compositeEnv type values => do
    let fields ← validateTransientFabHashFields compositeEnv type values
    let inputs ← fabAlignedFieldSequence ctx env (fields.map Prod.snd) values
    let result ← ctx.transientHash inputs
    if result >= ctx.modulus then throw "transient_hash oracle returned noncanonical value"
    pure result
  | .toBytes32 (source := .native) value => do
    pure (nativeFieldBytesLE (← value.eval ctx env))
  | .toBytes32 (source := .jubjubScalar) value => do
    pure (nativeFieldBytesLE (← value.eval ctx env))
  | .toBytes32 (source := .jubjubPoint) value => do
    let point ← value.eval ctx env
    let _ ← checkedJubjubPoint ctx point
    let bytes ← ctx.jubjubToBytes32 point
    if bytes.length != 32 || !bytes.all (· ≤ 255) then
      throw "Jubjub byte-serialization oracle returned malformed Bytes32"
    pure bytes
  | .toBytes32 _ => .error "toBytes32 supports only Native, JubjubScalar and JubjubPoint"
  | .fromBytes32 (target := .native) value => do
    let bytes ← value.eval ctx env
    if ctx.modulus == 0 then throw "invalid zero Native modulus for Bytes32 decoding"
    pure (bytes32IntegerLE bytes % ctx.modulus)
  | .fromBytes32 (target := .jubjubScalar) value => do
    let bytes ← value.eval ctx env
    pure (bytes32IntegerLE bytes % Jubjub.scalarOrder)
  | .fromBytes32 (target := .jubjubPoint) value => do
    let bytes ← value.eval ctx env
    let point ← ctx.jubjubFromBytes32 bytes
    let _ ← checkedJubjubPoint ctx point
    let encoded ← ctx.jubjubToBytes32 point
    if encoded != bytes then throw "noncanonical Jubjub Bytes32 point encoding"
    pure point
  | .fromBytes32 _ => .error "fromBytes32 supports only Native, JubjubScalar and JubjubPoint"
  | .fromBytes (target := .native) (length := length) value => do
    let bytes ← value.eval ctx env
    if length > maxByteOperationLength then
      throw s!"byte string length exceeds the maximum of {maxByteOperationLength}"
    if ctx.modulus == 0 then throw "invalid zero Native modulus for byte decoding"
    pure (bytes32IntegerLE bytes % ctx.modulus)
  | .fromBytes (target := .jubjubScalar) (length := length) value => do
    let bytes ← value.eval ctx env
    if length > maxByteOperationLength then
      throw s!"byte string length exceeds the maximum of {maxByteOperationLength}"
    pure (bytes32IntegerLE bytes % Jubjub.scalarOrder)
  | .fromBytes _ => .error "fromBytes supports only Native and JubjubScalar"
  | .inv (ty := .native) value => do
    checkedPrimeFieldInverse (← value.eval ctx env) ctx.modulus
  | .inv (ty := .jubjubScalar) value => do
    checkedPrimeFieldInverse (← value.eval ctx env) Jubjub.scalarOrder
  | .inv _ => .error "inverse supports only Native and JubjubScalar"
  | .ref name => do
    let some raw := env.lookup name | throw s!"missing value '{name}'"
    let some value := raw.as ty | throw s!"value type mismatch for '{name}'"
    if !canonical ctx ty value then throw s!"noncanonical value '{name}'"
    pure value
  | .add a b => do
    if ctx.modulus == 0 then throw "invalid zero field modulus"
    pure (((← a.eval ctx env) + (← b.eval ctx env)) % ctx.modulus)
  | .mul a b => do
    if ctx.modulus == 0 then throw "invalid zero field modulus"
    pure (((← a.eval ctx env) * (← b.eval ctx env)) % ctx.modulus)
  | .sub a b => do
    if ctx.modulus == 0 then throw "invalid zero field modulus"
    pure ((ctx.modulus + (← a.eval ctx env) - (← b.eval ctx env)) % ctx.modulus)
  | .uadd (m := m) (n := n) a b => do
    let result := (← a.eval ctx env) + (← b.eval ctx env)
    scalarCast ctx (.uint (m + n)) result
  | .umul (m := m) (n := n) a b => do
    let result := (← a.eval ctx env) * (← b.eval ctx env)
    scalarCast ctx (.uint (m * n)) result
  | .usub (m := m) a b => do
    let a ← a.eval ctx env
    let b ← b.eval ctx env
    if a < b then throw "unsigned subtraction underflow"
    scalarCast ctx (.uint m) (a - b)
  | .cast (source := source) target value => do
    if target.isBytes || source.isBytes || target.isJubjub || source.isJubjub ||
        target.isForeign || source.isForeign then
      throw "byte strings and curve values do not support scalar conversion"
    scalarCast ctx target (← scalarNumber source (← value.eval ctx env))
  | .letE (source := source) name value body => do
    let value ← value.eval ctx env
    body.eval ctx ((name, Value.pack source value) :: env)
  | .assertE condition body => do
    unless (← condition.eval ctx env) do throw (ctx.reportUnsupported .expressionAssertion)
    body.eval ctx env
  | .copyValue value | .disclose _ value => value.eval ctx env
  | .eq (ty := ty) a b => do
    pure (sameValue ty (← a.eval ctx env) (← b.eval ctx env))
  | .select c a b => do
    let condition ← c.eval ctx env
    let yes ← a.eval ctx env
    let no ← b.eval ctx env
    pure (if condition then yes else no)
  | .poseidon2 domain a b => do
    if domain >= ctx.modulus then throw "noncanonical Poseidon domain"
    let value ← ctx.poseidon2 domain (← a.eval ctx env) (← b.eval ctx env)
    if value >= ctx.modulus then throw "hash oracle returned noncanonical value"
    pure value
  | .transientHash values => do
    if values.length > transientHashInputLimit values then
      throw s!"transient_hash input count exceeds the maximum of {transientHashInputLimit values}"
    let mut inputs := []
    for value in values do
      let field ← value.eval ctx env
      if field >= ctx.modulus then throw "noncanonical transient_hash Native input"
      inputs := inputs ++ [field]
    let result ← ctx.transientHash inputs
    if result >= ctx.modulus then throw "transient_hash oracle returned noncanonical value"
    pure result
  | .ult a b => do pure (decide ((← a.eval ctx env) < (← b.eval ctx env)))

termination_by value => sizeOf value
decreasing_by
  all_goals simp_wf
  all_goals first
    | have h := Noctium.sizeOfMemberListLt (by assumption); omega
    | exact Noctium.sizeOfSigmaExprHeadLt _ _
    | exact Noctium.sizeOfSigmaExprValueLt _
    | have _h := Noctium.sizeOfSigmaExprMemberLt (by assumption); omega
    | omega
end

/-- Returns the checked bytes of the fields in tuple or record declaration order. -/
def persistentHashPreimage (ctx : EvalContext) (env : EvalEnv) (environment : Types.CompositeEnv)
    (type : Types.CompositeType) (values : List (Sigma Expr)) : Except String (List Nat) := do
  let layout ← validateFabHashLayout environment type values
  let fields ← fabHashLayoutFields layout
  fabHashFieldsPreimage ctx env (fields.map Prod.snd) values

theorem Expr.eval_persistentHashFab (ctx : EvalContext) (env : EvalEnv)
    (environment : Types.CompositeEnv) (type : Types.CompositeType) (values : List (Sigma Expr)) :
    (Expr.persistentHashFab environment type values).eval ctx env =
      (persistentHashPreimage ctx env environment type values >>= evaluatePersistentHash ctx) := by
  rw [Expr.eval, persistentHashPreimage]
  cases validateFabHashLayout environment type values with
  | error => rfl
  | ok layout =>
    dsimp only [Bind.bind, Except.bind]
    cases fabHashLayoutFields layout <;> rfl

private theorem fabHashFieldPreimage_env_congr (ctx : EvalContext) (left right : EvalEnv)
    (layout : Types.Layout) (item : Sigma Expr)
    (same : item.2.eval ctx left = item.2.eval ctx right) :
    fabHashFieldPreimage ctx left layout item = fabHashFieldPreimage ctx right layout item := by
  unfold fabHashFieldPreimage
  repeat' first | split
  all_goals first | rfl | rw [same]

private theorem fabHashFieldsPreimage_env_congr (ctx : EvalContext) (left right : EvalEnv)
    (layouts : List Types.Layout) (values : List (Sigma Expr))
    (same : ∀ item ∈ values, item.2.eval ctx left = item.2.eval ctx right) :
    fabHashFieldsPreimage ctx left layouts values = fabHashFieldsPreimage ctx right layouts values := by
  induction layouts generalizing values with
  | nil => cases values <;> simp [fabHashFieldsPreimage]
  | cons layout layouts ih =>
    cases values with
    | nil => simp [fabHashFieldsPreimage]
    | cons item values =>
      simp only [fabHashFieldsPreimage]
      rw [fabHashFieldPreimage_env_congr ctx left right layout item (same item (by simp))]
      have tailSame : ∀ value ∈ values, value.2.eval ctx left = value.2.eval ctx right := by
        intro value member
        exact same value (by simp [member])
      rw [ih values tailSame]

private theorem fabAlignedFieldValues_env_congr (ctx : EvalContext) (left right : EvalEnv)
    (layout : Types.Layout) (item : Sigma Expr)
    (same : item.2.eval ctx left = item.2.eval ctx right) :
    fabAlignedFieldValues ctx left layout item = fabAlignedFieldValues ctx right layout item := by
  unfold fabAlignedFieldValues
  repeat' first | split
  all_goals first | rfl | rw [same]

private theorem fabAlignedFieldSequence_env_congr (ctx : EvalContext) (left right : EvalEnv)
    (layouts : List Types.Layout) (values : List (Sigma Expr))
    (same : ∀ item ∈ values, item.2.eval ctx left = item.2.eval ctx right) :
    fabAlignedFieldSequence ctx left layouts values = fabAlignedFieldSequence ctx right layouts values := by
  induction layouts generalizing values with
  | nil => cases values <;> simp [fabAlignedFieldSequence]
  | cons layout layouts ih =>
    cases values with
    | nil => simp [fabAlignedFieldSequence]
    | cons item values =>
      simp only [fabAlignedFieldSequence]
      rw [fabAlignedFieldValues_env_congr ctx left right layout item (same item (by simp))]
      have tailSame : ∀ value ∈ values, value.2.eval ctx left = value.2.eval ctx right := by
        intro value member
        exact same value (by simp [member])
      rw [ih values tailSame]

theorem Expr.eval_hashToCurveFab_env_congr (ctx : EvalContext) (left right : EvalEnv)
    (environment : Types.CompositeEnv) (type : Types.CompositeType) (values : List (Sigma Expr))
    (same : ∀ item ∈ values, item.2.eval ctx left = item.2.eval ctx right) :
    Expr.eval ctx left (.hashToCurveFab environment type values) =
      Expr.eval ctx right (.hashToCurveFab environment type values) := by
  simp [Expr.eval, fabAlignedFieldSequence_env_congr ctx left right _ values same]

theorem Expr.eval_transientHashFab_env_congr (ctx : EvalContext) (left right : EvalEnv)
    (environment : Types.CompositeEnv) (type : Types.CompositeType) (values : List (Sigma Expr))
    (same : ∀ item ∈ values, item.2.eval ctx left = item.2.eval ctx right) :
    Expr.eval ctx left (.transientHashFab environment type values) =
      Expr.eval ctx right (.transientHashFab environment type values) := by
  simp [Expr.eval, fabAlignedFieldSequence_env_congr ctx left right _ values same]

theorem Expr.eval_persistentHashFab_env_congr (ctx : EvalContext) (left right : EvalEnv)
    (environment : Types.CompositeEnv) (type : Types.CompositeType) (values : List (Sigma Expr))
    (same : ∀ item ∈ values, item.2.eval ctx left = item.2.eval ctx right) :
    Expr.eval ctx left (.persistentHashFab environment type values) =
      Expr.eval ctx right (.persistentHashFab environment type values) := by
  simp [Expr.eval, fabHashFieldsPreimage_env_congr ctx left right _ values same]

theorem Expr.eval_sha512Fab_env_congr (ctx : EvalContext) (left right : EvalEnv)
    (environment : Types.CompositeEnv) (type : Types.CompositeType) (values : List (Sigma Expr))
    (same : ∀ item ∈ values, item.2.eval ctx left = item.2.eval ctx right) :
    Expr.eval ctx left (.sha512Fab environment type values) =
      Expr.eval ctx right (.sha512Fab environment type values) := by
  simp [Expr.eval, fabHashFieldsPreimage_env_congr ctx left right _ values same]

theorem Expr.eval_keccak256Fab_env_congr (ctx : EvalContext) (left right : EvalEnv)
    (environment : Types.CompositeEnv) (type : Types.CompositeType) (values : List (Sigma Expr))
    (same : ∀ item ∈ values, item.2.eval ctx left = item.2.eval ctx right) :
    Expr.eval ctx left (.keccak256Fab environment type values) =
      Expr.eval ctx right (.keccak256Fab environment type values) := by
  simp [Expr.eval, fabHashFieldsPreimage_env_congr ctx left right _ values same]

theorem Expr.eval_persistentCommitFab_env_congr (ctx : EvalContext) (left right : EvalEnv)
    (environment : Types.CompositeEnv) (type : Types.CompositeType)
    (opening : Expr (.bytes 32)) (values : List (Sigma Expr))
    (openingSame : opening.eval ctx left = opening.eval ctx right)
    (same : ∀ item ∈ values, item.2.eval ctx left = item.2.eval ctx right) :
    Expr.eval ctx left (.persistentCommitFab environment type opening values) =
      Expr.eval ctx right (.persistentCommitFab environment type opening values) := by
  simp [Expr.eval, openingSame,
    fabHashFieldsPreimage_env_congr ctx left right _ values same]

theorem Expr.eval_transientCommitFab_env_congr (ctx : EvalContext) (left right : EvalEnv)
    (environment : Types.CompositeEnv) (type : Types.CompositeType)
    (opening : Expr Ty.native) (values : List (Sigma Expr))
    (openingSame : opening.eval ctx left = opening.eval ctx right)
    (same : ∀ item ∈ values, item.2.eval ctx left = item.2.eval ctx right) :
    Expr.eval ctx left (.transientCommitFab environment type opening values) =
      Expr.eval ctx right (.transientCommitFab environment type opening values) := by
  simp [Expr.eval, openingSame,
    fabAlignedFieldSequence_env_congr ctx left right _ values same]

theorem Expr.eval_reverseBytes32_twice (ctx : EvalContext) (env : EvalEnv)
    (value : Expr (.bytes 32)) :
    (Expr.reverseBytes32 (Expr.reverseBytes32 value)).eval ctx env = value.eval ctx env := by
  simp [Expr.eval]

theorem Expr.eval_reverseBytes_twice (ctx : EvalContext) (env : EvalEnv)
    (value : Expr (.bytes length)) :
    (Expr.reverseBytes (Expr.reverseBytes value)).eval ctx env = value.eval ctx env := by
  simp [Expr.eval]

/-- Check constraints in source order, preserving the first evaluation error. -/
def runConstraints (ctx : EvalContext) (env : EvalEnv) (conditions : List (Expr .bool))
    (report : EvaluationIssue → String := EvaluationIssue.message) : Except String Unit :=
  match conditions with
  | [] => .ok ()
  | condition :: rest =>
    match condition.eval ctx env with
    | .error message => .error message
    | .ok false => .error (report .constraint)
    | .ok true => runConstraints ctx env rest report

theorem disclose_evaluation (ctx : EvalContext) (env : EvalEnv) (span : SourceSpan) (value : Expr ty) :
    (Expr.disclose span value).eval ctx env = value.eval ctx env := by
  simp [Expr.eval]

end Noctium
