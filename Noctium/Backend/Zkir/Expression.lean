import Noctium.Backend.Zkir.Bytes
import Noctium.Backend.Zkir.Inputs

namespace Noctium.Backend.Zkir

open Lean
open Internal

mutual
def Internal.lowerOpaqueBytes : Expr .opaqueBytes → LowerM String
  | .opaqueBytesEmpty => pure "0x00"
  | .ref name => do
    pure ((← get).aliases.lookup name |>.getD ("%input_" ++ name))
  | .disclose _ value => Internal.lowerOpaqueBytes value
  | .copyValue value => do
    unary "copy" (← Internal.lowerOpaqueBytes value) "val"
  | .select condition yes no => do
    let bit ← lowerExpr condition
    let a ← Internal.lowerOpaqueBytes yes
    let b ← Internal.lowerOpaqueBytes no
    selectOperands bit a b
  | @Expr.letE .bool .opaqueBytes name value body => do
    let value ← lowerExpr value
    let aliases := (← get).aliases
    modify fun state => {state with aliases := (name, value) :: aliases}
    let result ← Internal.lowerOpaqueBytes body
    modify fun state => {state with aliases}
    pure result
  | @Expr.letE .opaqueBytes _ name value body => do
    let value ← Internal.lowerOpaqueBytes value
    let aliases := (← get).aliases
    modify fun state => {state with aliases := (name, value) :: aliases}
    let result ← Internal.lowerOpaqueBytes body
    modify fun state => {state with aliases}
    pure result
  | .assertE condition body => do
    emit "assert" [("cond", toJson (← lowerExpr condition))]
    Internal.lowerOpaqueBytes body
  | _ => do
    rejectLowering "unsupported OpaqueBytes expression in Compress projection"
    pure "0x00"
termination_by value => sizeOf value
decreasing_by
  all_goals simp_wf <;> omega

def Internal.lowerOpaqueString : Expr .opaqueString → LowerM String
  | .opaqueStringEmpty => pure "0x00"
  | .ref name => do
    pure ((← get).aliases.lookup name |>.getD ("%input_" ++ name))
  | .disclose _ value => Internal.lowerOpaqueString value
  | .copyValue value => do
    unary "copy" (← Internal.lowerOpaqueString value) "val"
  | .select condition yes no => do
    let bit ← lowerExpr condition
    let a ← Internal.lowerOpaqueString yes
    let b ← Internal.lowerOpaqueString no
    selectOperands bit a b
  | @Expr.letE .bool .opaqueString name value body => do
    let value ← lowerExpr value
    let aliases := (← get).aliases
    modify fun state => {state with aliases := (name, value) :: aliases}
    let result ← Internal.lowerOpaqueString body
    modify fun state => {state with aliases}
    pure result
  | @Expr.letE .opaqueString _ name value body => do
    let value ← Internal.lowerOpaqueString value
    let aliases := (← get).aliases
    modify fun state => {state with aliases := (name, value) :: aliases}
    let result ← Internal.lowerOpaqueString body
    modify fun state => {state with aliases}
    pure result
  | .assertE condition body => do
    emit "assert" [("cond", toJson (← lowerExpr condition))]
    Internal.lowerOpaqueString body
  | _ => do
    rejectLowering "unsupported OpaqueString expression in Compress projection"
    pure "0x00"
termination_by value => sizeOf value
decreasing_by
  all_goals simp_wf <;> omega

def Internal.lowerBytes : Expr (.bytes length) → LowerM ByteOperands
  | .ref name => do
    match (← get).byteAliases.lookup name with
    | some values => pure values
    | none =>
      rejectLowering s!"unbound Bytes32 source symbol '{name}'"
      pure {values := []}
  | .disclose _ value => Internal.lowerBytes value
  | .copyValue value => do
    let operand ← Internal.lowerBytes value
    pure {operand with values := ← operand.values.mapM (fun value => unary "copy" value "val")}
  | .bytes32Literal values | .bytesLiteral _ values => pure {values := values.map fieldImmediate}
  | .reverseBytes (length := length) value => do
    lowerFixedReverse length (← Internal.lowerBytes value)
  | .sliceBytes (length := length) value start end_ => do
    lowerFixedSlice length start end_ (← Internal.lowerBytes value)
  | .concatBytes (leftLength := leftLength) (rightLength := rightLength) left right => do
    let left ← Internal.lowerBytes left
    let right ← Internal.lowerBytes right
    lowerFixedConcat leftLength rightLength left right
  | .sha256 (length := length) value => do
    let values ← Internal.lowerBytes value
    if length == 32 then
      let (highByte, low31) ← alignedBytes32Fields values.values
      pure {values := ← lowerPersistentHash "bytes32" bytes32Alignment [highByte, low31], packed := true}
    else
      lowerFixedByteHash "persistent_hash" length 32 values
  | .sha512 (length := length) value => do
    lowerFixedByteHash "sha512" length 64 (← Internal.lowerBytes value)
  | .sha512Fab environment type values => do
    match validateFabHashLayout environment type values with
    | .error message =>
      rejectLowering message
      pure {values := []}
    | .ok compiled => do
      let fields ← match fabHashLayoutFields compiled with
        | .ok fields => pure fields
        | .error message =>
          rejectLowering message
          pure []
      let operands ← Internal.lowerFabHashFields fields values
      let alignment := Json.arr (fields.flatMap (fun field => fabHashAlignmentAtoms field.2)).toArray
      lowerAlignedDigest "sha512" 64 alignment operands
        ("sha512_fab:" ++ type.fingerprint environment, operands, none)
  | .keccak256Fab environment type values => do
    match validateFabHashLayout environment type values with
    | .error message =>
      rejectLowering message
      pure {values := []}
    | .ok compiled => do
      let fields ← match fabHashLayoutFields compiled with
        | .ok fields => pure fields
        | .error message =>
          rejectLowering message
          pure []
      let operands ← Internal.lowerFabHashFields fields values
      let alignment := Json.arr (fields.flatMap (fun field => fabHashAlignmentAtoms field.2)).toArray
      lowerAlignedDigest "keccak256" 32 alignment operands
        ("keccak256_fab:" ++ type.fingerprint environment, operands, none)
  | .keccak256 (length := length) value => do
    lowerFixedByteHash "keccak256" length 32 (← Internal.lowerBytes value)
  | .keccak256Secp256k1Point value => do
    let point ← lowerExpr value
    let fields ← encodeForeign (.point .secp256k1) point
    let alignment := Json.arr (fabHashAlignmentAtoms (.curve (.foreign (.point .secp256k1)))).toArray
    lowerAlignedDigest "keccak256" 32 alignment fields ("keccak256", fields, some 96)
  | .persistentHash32 value => do
    let operands ← Internal.lowerBytes value
    let (highByte, low31) ← alignedBytes32Value value operands.values
    pure {values := ← lowerPersistentHash "bytes32" bytes32Alignment [highByte, low31], packed := true}
  | .persistentHashVector32 values => do
    let operands ← Internal.lowerBytes32VectorFields values
    if values.length == 1 then
      pure {values := ← lowerPersistentHash "bytes32" bytes32Alignment operands, packed := true}
    else
      let result ← lowerPersistentHash ("bytes32-vector:" ++ toString values.length)
        (bytes32VectorAlignment values.length) operands
      pure {values := result, packed := true}
  | .persistentHashNative value => do
    let native ← lowerExpr value
    pure {values := ← lowerPersistentHash "native-field" nativeFieldAlignment [native], packed := true}
  | .persistentHashNativeVector values => do
    let operands ← Internal.lowerNativeVectorFields values
    if values.length == 1 then
      pure {values := ← lowerPersistentHash "native-field" nativeFieldAlignment operands, packed := true}
    else
      let result ← lowerPersistentHash ("native-field-vector:" ++ toString values.length)
        (nativeFieldVectorAlignment values.length) operands
      pure {values := result, packed := true}
  | .persistentHashFab environment type values => do
    match validateFabHashLayout environment type values with
    | .error message =>
      rejectLowering message
      pure {values := []}
    | .ok compiled => do
      let fields ← match fabHashLayoutFields compiled with
        | .ok fields => pure fields
        | .error message =>
          rejectLowering message
          pure []
      let operands ← Internal.lowerFabHashFields fields values
      let alignment := Json.arr (fields.flatMap (fun field => fabHashAlignmentAtoms field.2)).toArray
      let result ← lowerPersistentHash ("fab:" ++ type.fingerprint environment) alignment operands
      pure {values := result, packed := true}
  | .persistentCommitFab environment type opening values => do
    match validateFabCommitLayout environment type values with
    | .error message =>
      rejectLowering message
      pure {values := []}
    | .ok compiled => do
      let fields ← match fabCommitHashLayoutFields compiled with
        | .ok fields => pure fields
        | .error message =>
          rejectLowering message
          pure []
      unless fabHashEncodedFieldCount fields + 2 ≤ fabHashNativeOperandLimit do
        rejectLowering "mixed FAB persistent commitment exceeds the native operand-vector budget"
      let openingBytes ← Internal.lowerBytes opening
      let (openingHighByte, openingLow31) ← alignedBytes32Value opening openingBytes.values
      let payloadOperands ← Internal.lowerFabHashFields fields values
      let alignment := Json.arr
        (#[bytesAlignmentAtom 32] ++
          (fields.flatMap (fun field => fabHashAlignmentAtoms field.2)).toArray)
      let result ← lowerPersistentHash
        ("fab-commit:" ++ type.fingerprint environment) alignment
        ([openingHighByte, openingLow31] ++ payloadOperands)
      pure {values := result, packed := true}
  | .foreignToBytes (kind := kind) value => do
    lowerForeignToBytes kind (← lowerExpr value)
  | .toBytes32 value => do
    let input ← lowerExpr value
    if Native.isWidenedByte value then
      return {values := input :: List.replicate 31 "0x00"}
    let (low, high) ← lowerToBytes32 input
    pure {values := [low, high], packed := true}
  | .reverseBytes32 value => do
    lowerFixedReverse 32 (← Internal.lowerBytes value)
  | .select condition yes no => do
    let condition ← lowerExpr condition
    let yes ← byteChunks length (← Internal.lowerBytes yes)
    let no ← byteChunks length (← Internal.lowerBytes no)
    let values ← (yes.zip no).mapM fun (yes, no) => selectOperands condition yes no
    pure {values, packed := true}
  | @Expr.letE (.bytes _) _ name value body => do
    let values ← Internal.lowerBytes value
    let aliases := (← get).byteAliases
    modify fun state => {state with byteAliases := (name, values) :: aliases}
    let result ← Internal.lowerBytes body
    modify fun state => {state with byteAliases := aliases}
    pure result
  | @Expr.letE _ _ name value body => do
    let value ← lowerExpr value
    let aliases := (← get).aliases
    modify fun state => {state with aliases := (name, value) :: aliases}
    let result ← Internal.lowerBytes body
    modify fun state => {state with aliases}
    pure result
  | .assertE condition body => do
    emit "assert" [("cond", toJson (← lowerExpr condition))]
    Internal.lowerBytes body
  | _ => do
    rejectLowering "unsupported Bytes32 expression in native lowering"
    pure {values := []}
termination_by value => sizeOf value
decreasing_by
  all_goals simp_wf <;> omega

def Internal.lowerFabHashField : Types.Layout → Sigma Expr → LowerM (List String)
  | .bytes length .byteField, value@⟨.bytes _, expression⟩ => do
    let bytes ← Internal.lowerBytes expression
    if length == 32 then do
      let (highByte, low31) ← match value with
        | ⟨.bytes 32, source⟩ => alignedBytes32Value source bytes.values
        | _ => alignedBytes32Fields bytes.values
      pure [highByte, low31]
    else do pure ((← byteChunks length bytes).reverse)
  | .scalar .nativeField, ⟨.native, expression⟩ => do
    pure [← lowerExpr expression]
  | .scalar .booleanField, ⟨.bool, expression⟩ => do
    pure [← lowerExpr expression]
  | .scalar (.boundedUnsignedField _), ⟨.uint _, expression⟩ => do
    pure [← lowerExpr expression]
  | .enumeration _ (.enumTagField _) _ 0 _ _, ⟨.uint _, expression⟩ => do
    pure [← lowerExpr expression]
  | .curve .jubjubScalar, ⟨.jubjubScalar, expression⟩ => do
    let scalar ← lowerExpr expression
    pure [← lowerJubjubScalarToNative scalar]
  | .curve .jubjubPoint, ⟨.jubjubPoint, expression⟩ => do
    let point ← lowerExpr expression
    let (x, y) ← lowerPointCoordinates point
    pure [x, y]
  | .curve (.foreign expected), ⟨.foreign actual, expression⟩ => do
    unless expected == actual do
      rejectLowering "mixed FAB curve type differs from its checked layout"
    encodeForeign actual (← lowerExpr expression)
  | _, _ => do
    rejectLowering "mixed FAB field type differs from its checked layout"
    pure []
termination_by _ value => sizeOf value
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact sizeOfSigmaExprHeadLt _ _
    | omega

def Internal.lowerFabHashFields : List (String × Types.Layout) → List (Sigma Expr) → LowerM (List String)
  | [], [] => pure []
  | field :: fields, value :: rest => do
    let aligned ← Internal.lowerFabHashField field.2 value
    pure (aligned ++ (← Internal.lowerFabHashFields fields rest))
  | _, _ => do
    rejectLowering "mixed FAB field count differs from its checked layout"
    pure []
termination_by _ values => sizeOf values
decreasing_by
  all_goals simp_wf <;> omega

def Internal.lowerBytes32VectorFields : List (Expr (.bytes 32)) → LowerM (List String)
  | [] => pure []
  | value :: rest => do
    let operands ← Internal.lowerBytes value
    let (highByte, low31) ← alignedBytes32Value value operands.values
    pure ([highByte, low31] ++ (← Internal.lowerBytes32VectorFields rest))
termination_by values => sizeOf values
decreasing_by
  all_goals simp_wf <;> omega

def Internal.lowerNativeVectorFields : List (Expr .native) → LowerM (List String)
  | [] => pure []
  | value :: rest => do
    let first ← lowerExpr value
    pure (first :: (← Internal.lowerNativeVectorFields rest))
termination_by values => sizeOf values
decreasing_by
  all_goals simp_wf <;> omega

/-- Source Bool values retain the constrained Native 0/1 ABI. Typed gates bridge locally. -/
def lowerExpr : Expr ty → LowerM String
  | .copyValue value => do unary "copy" (← lowerExpr value) "val"
  | .native n => pure (fieldImmediate n)
  | .uint _ n => pure (fieldImmediate n)
  | .bool b => pure (if b then "0x01" else "0x00")
  | .foreignUnary op value => do
    lowerForeignUnary op (← lowerExpr value)
  | .foreignBinary op left right => do
    let left ← lowerExpr left
    let right ← lowerExpr right
    lowerForeignBinary op left right
  | .foreignFromBytes (length := length) kind value => do
    lowerForeignFromBytes kind length (← Internal.lowerBytes value)
  | .opaqueBytesProjection value => Internal.lowerOpaqueBytes value
  | .opaqueStringProjection value => Internal.lowerOpaqueString value
  | .opaqueBytesEmpty | .opaqueStringEmpty => pure "0x00"
  | .foreignBase curve value => lowerForeignConstant (.base curve) (Foreign.encodeField (.base curve) value)
  | .foreignScalar curve value => lowerForeignConstant (.scalar curve) (Foreign.encodeField (.scalar curve) value)
  | .foreignPoint curve value => lowerForeignConstant (.point curve) (Foreign.encodePoint curve value)
  | .foreignEncodedField (kind := kind) value index => do
    let value ← lowerExpr value
    let fields ← encodeForeign kind value
    match fields[index]? with
    | some output => pure output
    | none => do
      rejectLowering "foreign encoding projection index is out of range"
      pure "0x00"
  | .boolAnd left right => do
    let left ← lowerExpr left
    let right ← lowerExpr right
    lowerBoolGate "and" left right
  | .boolOr left right => do
    let left ← lowerExpr left
    let right ← lowerExpr right
    lowerBoolGate "or" left right
  | .boolXor left right => do
    let leftValue ← lowerExpr left
    let rightValue ← lowerExpr right
    match left, right with
    | .bool true, _ => unary "not" rightValue
    | _, .bool true => unary "not" leftValue
    | _, _ => lowerBoolGate "xor" leftValue rightValue
  | .ref name => do
    match ty with
    | .bytes _ | .opaqueBytes | .opaqueString => do
      rejectLowering "byte strings require their typed FAB alignment"
      pure "0x00"
    | .jubjubScalar | .jubjubPoint =>
      match (← get).aliases.lookup name with
      | some value => pure value
      | none => do
        rejectLowering "unbound typed Jubjub source symbol"
        pure "0x00"
    | _ => pure ((← get).aliases.lookup name |>.getD ("%input_" ++ name))
  | .bytesField (length := length) value index => do
    let value ← Internal.lowerBytes value
    if index ≥ Noctium.bytesChunkCount length then
      rejectLowering "byte field chunk index is out of range"
      return "0x00"
    if value.packed then
      if value.values.length != Noctium.bytesChunkCount length then
        rejectLowering "byte chunk count mismatch"
        return "0x00"
      pure value.values.reverse[index]!
    else
      if value.values.length != length then
        rejectLowering "byte leaf count mismatch"
        return "0x00"
      packBytes ((value.values.drop ((Noctium.bytesChunkCount length - 1 - index) * 31)).take 31)
  | .bytesAt (length := 32) (.toBytes32 value) index => do
    let input ← lowerExpr value
    if Native.isWidenedByte value then
      lowerFixedByteAt 32 index {values := input :: List.replicate 31 "0x00"}
    else do
      let bytes ← lowerToBytes32Bytes input
      lowerRawFixedByteAt 32 index bytes
  | .bytesAt (length := 32) (.reverseBytes32 value) index => do
    let bytes ← Internal.lowerBytes value
    lowerReversedBytes32ByteAt index bytes
  | .bytesAt (length := length) value index => do
    lowerFixedByteAt length index (← Internal.lowerBytes value)
  | .jubjubScalarFromNative value => do
    lowerJubjubScalarFromNative (← lowerExpr value)
  | .jubjubScalarToNative value => do
    lowerJubjubScalarToNative (← lowerExpr value)
  | .hashToCurve values => do
    let operands ← Internal.lowerNativeVectorFields values
    let key : ExpressionKey := ("hash_to_curve", operands, none)
    if let some existing := (← get).expressions.lookup key then return existing
    let output ← fresh
    emit "hash_to_curve" [("inputs", toJson operands), ("output", toJson output)]
    modify fun state => {state with expressions := (key, output) :: state.expressions}
    pure output
  | .hashToCurveFab environment type values => do
    match validateFabHashLayout environment type values with
    | .error message =>
      rejectLowering message
      pure "0x00"
    | .ok compiled => do
      let fields ← match fabHashLayoutFields compiled with
        | .ok fields => pure fields
        | .error message =>
          rejectLowering message
          pure []
      unless fabHashEncodedFieldCount fields ≤ Types.maxCryptoOperands do
        rejectLowering s!"hash_to_curve input count exceeds the maximum of {Types.maxCryptoOperands}"
      let operands ← Internal.lowerFabHashFields fields values
      let key : ExpressionKey := ("hash_to_curve", operands, none)
      if let some existing := (← get).expressions.lookup key then return existing
      let output ← fresh
      emit "hash_to_curve" [("inputs", toJson operands), ("output", toJson output)]
      modify fun state => {state with expressions := (key, output) :: state.expressions}
      pure output
  | .transientHash values => do
    let operands ← Internal.lowerNativeVectorFields values
    let key : ExpressionKey := ("transient_hash", operands, none)
    if let some existing := (← get).expressions.lookup key then return existing
    let output ← fresh
    emit "transient_hash" [("inputs", toJson operands), ("output", toJson output)]
    modify fun state => {state with expressions := (key, output) :: state.expressions}
    pure output
  | .transientHashFab environment type values => do
    match validateTransientFabHashFields environment type values with
    | .error message =>
      rejectLowering message
      pure "0x00"
    | .ok fields => do
      let operands ← Internal.lowerFabHashFields fields values
      let key : ExpressionKey := ("transient_hash", operands, none)
      if let some existing := (← get).expressions.lookup key then return existing
      let output ← fresh
      emit "transient_hash" [("inputs", toJson operands), ("output", toJson output)]
      modify fun state => {state with expressions := (key, output) :: state.expressions}
      pure output
  | .transientCommitFab environment type opening values => do
    match validateFabCommitLayout environment type values with
    | .error message =>
      rejectLowering message
      pure "0x00"
    | .ok compiled => do
      let fields ← match fabCommitHashLayoutFields compiled with
        | .ok fields => pure fields
        | .error message =>
          rejectLowering message
          pure []
      unless fabHashEncodedFieldCount fields + 1 ≤ Types.maxCryptoOperands do
        rejectLowering "mixed FAB transient commitment exceeds the native field-vector budget"
      let opening ← lowerExpr opening
      let payload ← Internal.lowerFabHashFields fields values
      let operands := opening :: payload
      let key : ExpressionKey := ("transient_hash", operands, none)
      if let some existing := (← get).expressions.lookup key then return existing
      let output ← fresh
      emit "transient_hash" [("inputs", toJson operands), ("output", toJson output)]
      modify fun state => {state with expressions := (key, output) :: state.expressions}
      pure output
  | .jubjubMulGenerator scalar => do
    let scalar ← lowerExpr scalar
    let key : ExpressionKey := ("ec_mul_generator", [scalar], none)
    if let some existing := (← get).expressions.lookup key then return existing
    let output ← fresh
    emit "ec_mul_generator" [("scalar", toJson scalar), ("output", toJson output)]
    modify fun state => {state with expressions := (key, output) :: state.expressions}
    pure output
  | .jubjubMul point scalar => do
    let point ← lowerExpr point
    let scalar ← lowerExpr scalar
    let key : ExpressionKey := ("ec_mul", [point, scalar], none)
    if let some existing := (← get).expressions.lookup key then return existing
    let output ← fresh
    emit "ec_mul" [("a", toJson point), ("scalar", toJson scalar), ("output", toJson output)]
    modify fun state => {state with expressions := (key, output) :: state.expressions}
    pure output
  | .jubjubAdd left right => do
    binary "add" (← lowerExpr left) (← lowerExpr right)
  | .jubjubNeg point => do unary "neg" (← lowerExpr point)
  | .jubjubCoordinate point index => do
    let point ← lowerExpr point
    let (x, y) ← lowerPointCoordinates point
    match index with
    | 0 => pure x
    | 1 => pure y
    | _ => do
      rejectLowering "Jubjub coordinate index must be 0 or 1"
      pure "0x00"
  | .jubjubFromCoordinates x y => do
    lowerPointFromCoordinates (← lowerExpr x) (← lowerExpr y)
  | .fromBytes32 value => do
    let values ← Internal.lowerBytes value
    lowerFromBytes32 ty values.values
  | .fromBytes (length := length) value => do
    let bytes ← Internal.lowerBytes value
    lowerFromBytes ty length bytes
  | .add a b => do
    let leftIsZero := Native.isLiteralNativeZero a
    let rightIsZero := Native.isLiteralNativeZero b
    let left ← lowerExpr a
    let right ← lowerExpr b
    nativeAdd leftIsZero rightIsZero left right
  | .mul a b => do binary "mul" (← lowerExpr a) (← lowerExpr b)
  | .sub a b => do binary "add" (← lowerExpr a) (← unary "neg" (← lowerExpr b))
  | .uadd (m := m) (n := n) a b => do
    let leftIsZero := Native.isLiteralUIntZero a
    let rightIsZero := Native.isLiteralUIntZero b
    let left ← lowerExpr a
    let right ← lowerExpr b
    nativeUIntAdd (m + n) leftIsZero rightIsZero left right
  | .umul (m := m) (n := n) a b => do
    let output ← binary "mul" (← lowerExpr a) (← lowerExpr b)
    constrainUnsigned (m * n) output
    pure output
  | .inv value => do
    let operand ← lowerExpr value
    let nonzeroOperand ← match ty with
      | .native => pure operand
      | .jubjubScalar => lowerJubjubScalarToNative operand
      | _ => do
        rejectLowering "inv supports only Native and JubjubScalar values"
        pure operand
    let isZero ← binary "test_eq" nonzeroOperand "0x00"
    let isNonzero ← unary "not" isZero
    emit "assert" [("cond", toJson isNonzero)]
    unary "inv" operand
  | .usub (m := m) a b => do
    let output ← binary "add" (← lowerExpr a) (← unary "neg" (← lowerExpr b))
    constrainUnsigned m output
    pure output
  | .cast target value => do
    let output ← lowerExpr value
    match target with
    | .native => pure output
    | .bool =>
      let zero ← binary "test_eq" output "0x00"
      unary "not" zero
    | .uint maximum => do
      constrainUnsigned maximum output
      pure output
    | .bytes _ => do
      rejectLowering "byte strings do not support scalar casts"
      pure "0x00"
    | .opaqueBytes => do
      rejectLowering "opaque byte strings do not support scalar casts"
      pure "0x00"
    | .opaqueString => do
      rejectLowering "opaque strings do not support scalar casts"
      pure "0x00"
    | .jubjubScalar | .jubjubPoint | .foreign _ => do
      rejectLowering "opaque values do not support generic scalar casts"
      pure "0x00"
  | @Expr.letE (.bytes _) _ name value body => do
    let value ← Internal.lowerBytes value
    let byteAliases := (← get).byteAliases
    modify fun state => {state with byteAliases := (name, value) :: byteAliases}
    let result ← lowerExpr body
    modify fun state => {state with byteAliases}
    pure result
  | .letE (source := source) name value body => do
    let value ← match source, value with
      | .opaqueBytes, value => Internal.lowerOpaqueBytes value
      | .opaqueString, value => Internal.lowerOpaqueString value
      | _, value => lowerExpr value
    let aliases := (← get).aliases
    modify fun s => {s with aliases := (name, value) :: aliases}
    let result ← lowerExpr body
    modify fun s => {s with aliases := aliases}
    pure result
  | .assertE condition body => do
    emit "assert" [("cond", toJson (← lowerExpr condition))]
    lowerExpr body
  | .disclose _ value => lowerExpr value
  | .eq (ty := .opaqueBytes) a b => do binary "test_eq" (← Internal.lowerOpaqueBytes a) (← Internal.lowerOpaqueBytes b)
  | .eq (ty := .opaqueString) a b => do binary "test_eq" (← Internal.lowerOpaqueString a) (← Internal.lowerOpaqueString b)
  | .eq a b => do binary "test_eq" (← lowerExpr a) (← lowerExpr b)
  | .select condition yes no => do
    let bit ← lowerExpr condition
    let a ← lowerExpr yes
    let b ← lowerExpr no
    selectOperands bit a b
  | .poseidon2 domain a b => do
    let a ← lowerExpr a
    let b ← lowerExpr b
    let key : ExpressionKey := ("transient_hash", [fieldImmediate domain, a, b], none)
    if let some existing := (← get).expressions.lookup key then return existing
    let output ← fresh
    emit "transient_hash" [("inputs", toJson [fieldImmediate domain, a, b]),
      ("output", toJson output)]
    modify fun s => {s with expressions := (key, output) :: s.expressions}
    return output
  | .foreignToBytes _ | .sha256 _ | .sha512 _ | .keccak256 _ | .keccak256Secp256k1Point _
  | .bytesLiteral _ _ | .reverseBytes _ | .sliceBytes _ _ _ | .concatBytes _ _
  | .bytes32Literal _ | .persistentHash32 _ | .persistentHashVector32 _
  | .persistentHashNative _ | .persistentHashNativeVector _ | .persistentHashFab _ _ _
  | .sha512Fab _ _ _ | .keccak256Fab _ _ _
  | .persistentCommitFab _ _ _ _
  | .toBytes32 _ | .reverseBytes32 _ => do
    rejectLowering "Bytes32 expressions must be consumed with their typed FAB alignment"
    pure "0x00"
  | .ult (m := m) (n := n) a b => do
    let left ← lowerExpr a
    let right ← lowerExpr b
    let output ← fresh
    emit "less_than" [("a", toJson left), ("b", toJson right),
      ("bits", toJson ((max m n).log2 + 1)), ("output", toJson output)]
    pure output
termination_by value => sizeOf value
decreasing_by
  all_goals simp_wf <;> omega
end

end Noctium.Backend.Zkir
