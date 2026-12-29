import Noctium.IR.HashLayout
import Noctium.IR.ValidationBasis

namespace Noctium

mutual
def Expr.validate (caps : Capabilities) (env : TypeEnv) : Expr ty → Except String Unit
  | .native value =>
    if value < caps.nativeModulus then pure () else .error "noncanonical native constant"
  | .boolAnd left right | .boolOr left right | .boolXor left right => do
    unless caps.typedBoolean do throw "target lacks typed Boolean support"
    left.validate caps env
    right.validate caps env
  | .uint maximum value => do
    (Ty.uint maximum).validate caps
    if value ≤ maximum then pure () else .error "unsigned constant exceeds its type"
  | .bool _ => .ok ()
  | .bytesField (length := length) value chunkIndex => do
    value.validate caps env
    unless chunkIndex < (length + 30) / 31 do
      if length == 32 then throw "Bytes32 field chunk index is out of range"
      else throw "byte field chunk index is out of range"
  | .bytesAt (length := length) value index => do
    value.validate caps env
    unless length ≤ maxBytesLength do
      throw s!"byte string length exceeds the maximum of {maxBytesLength}"
    unless index < length do
      if length == 32 then throw "Bytes32 byte index is out of range"
      else throw "byte index is out of range"
  | .opaqueBytesProjection value => value.validate caps env
  | .opaqueStringProjection value => value.validate caps env
  | .opaqueBytesEmpty | .opaqueStringEmpty => pure ()
  | .bytesLiteral length values => do
    unless length ≤ maxByteLiteralLength do throw "byte literal exceeds the materialization budget"
    unless values.length == length && values.all (· ≤ 255) do
      throw "byte literal must contain exactly its declared number of byte values"
  | .reverseBytes (length := length) value => do
    unless caps.bytes32Conversions do throw "target lacks qualified fixed-byte support"
    unless length ≤ maxByteSequenceOperationLength do
      throw s!"byte string length exceeds the maximum of {maxByteSequenceOperationLength}"
    value.validate caps env
  | .sliceBytes (length := length) value start stop => do
    unless caps.bytes32Conversions do throw "target lacks qualified fixed-byte support"
    unless length ≤ maxByteSequenceOperationLength do
      throw s!"byte string length exceeds the maximum of {maxByteSequenceOperationLength}"
    unless start ≤ stop && stop ≤ length do throw "byte slice bounds are out of range"
    value.validate caps env
  | .concatBytes (leftLength := leftLength) (rightLength := rightLength) left right => do
    unless caps.bytes32Conversions do throw "target lacks qualified fixed-byte support"
    unless leftLength + rightLength ≤ maxByteSequenceOperationLength do
      throw s!"byte string length exceeds the maximum of {maxByteSequenceOperationLength}"
    left.validate caps env
    right.validate caps env
  | .sha256 (length := length) value => do
    unless caps.persistentHash32 do throw "target lacks qualified SHA-256 support"
    unless length ≤ maxByteOperationLength do
      throw s!"byte string length exceeds the maximum of {maxByteOperationLength}"
    (Ty.bytes length).validate caps
    value.validate caps env
  | .sha512 (length := length) value => do
    unless caps.sha512 do throw "target lacks qualified SHA-512 support"
    unless length ≤ maxByteOperationLength do
      throw s!"byte string length exceeds the maximum of {maxByteOperationLength}"
    value.validate caps env
  | .sha512Fab compositeEnv type values => do
    unless caps.sha512 do throw "target lacks qualified FAB SHA-512 support"
    discard (validateFabHashLayout compositeEnv type values)
    validateFabHashValues caps env values
  | .keccak256Fab compositeEnv type values => do
    unless caps.keccak256 do throw "target lacks qualified FAB Keccak-256 support"
    discard (validateFabHashLayout compositeEnv type values)
    validateFabHashValues caps env values
  | .keccak256 (length := length) value => do
    unless caps.keccak256 do throw "target lacks qualified Keccak-256 support"
    unless length ≤ maxByteOperationLength do
      throw s!"byte string length exceeds the maximum of {maxByteOperationLength}"
    value.validate caps env
  | .keccak256Secp256k1Point value => do
    unless caps.keccak256 do throw "target lacks qualified Keccak-256 support"
    value.validate caps env
  | .reverseBytes32 value => do
    unless caps.bytes32Conversions do throw "target lacks qualified Bytes32 conversion support"
    value.validate caps env
  | .persistentHash32 value => do
    unless caps.persistentHash32 do throw "target lacks qualified Bytes32 persistent-hash support"
    value.validate caps env
  | .bytes32Literal values => do
    unless values.length == 32 && values.all (· ≤ 255) do
      throw "Bytes32 literal must contain exactly 32 byte values"
  | .persistentHashVector32 values => do
    unless caps.persistentHashVector32 do throw "target lacks qualified Bytes32-vector persistent-hash support"
    unless values.length ≥ 1 && values.length ≤ 32 do
      throw "persistent hash vector must contain 1 to 32 Bytes32 values"
    for value in values do value.validate caps env
  | .persistentHashNative value => do
    unless caps.persistentHashNative do throw "target lacks qualified Native persistent-hash support"
    value.validate caps env
  | .persistentHashNativeVector values => do
    unless caps.persistentHashNative do throw "target lacks qualified Native persistent-hash support"
    unless values.length ≥ 1 && values.length ≤ 32 do
      throw "Native persistent-hash vector must contain 1 to 32 fields"
    for value in values do value.validate caps env
  | .persistentHashFab compositeEnv type values => do
    unless caps.persistentHash32 do throw "target lacks qualified FAB persistent-hash support"
    discard (validateFabHashLayout compositeEnv type values)
    validateFabHashValues caps env values
  | .persistentCommitFab compositeEnv type opening values => do
    unless caps.persistentHash32 do throw "target lacks qualified FAB persistent-commit support"
    let layout ← validateFabCommitLayout compositeEnv type values
    let fields ← fabCommitHashLayoutFields layout
    unless fabHashEncodedFieldCount fields + 2 ≤ fabHashNativeOperandLimit do
      throw "mixed FAB persistent commitment exceeds the native operand-vector budget"
    opening.validate caps env
    validateFabHashValues caps env values
  | .transientCommitFab compositeEnv type opening values => do
    unless caps.poseidon2 do throw "target lacks qualified FAB transient-commit support"
    let layout ← validateFabCommitLayout compositeEnv type values
    let fields ← fabCommitHashLayoutFields layout
    unless fabHashEncodedFieldCount fields + 1 ≤ Types.maxCryptoOperands do
      throw "mixed FAB transient commitment exceeds the native field-vector budget"
    opening.validate caps env
    validateFabHashValues caps env values
  | .transientHashFab compositeEnv type values => do
    unless caps.poseidon2 do throw "target lacks qualified FAB transient-hash support"
    discard (validateTransientFabHashFields compositeEnv type values)
    validateFabHashValues caps env values
  | .toBytes32 (source := source) value => do
    unless caps.bytes32Conversions do throw "target lacks qualified Bytes32 conversion support"
    unless source == .native || source == .jubjubScalar || source == .jubjubPoint do
      throw "toBytes32 supports only Native, JubjubScalar and JubjubPoint"
    value.validate caps env
  | .fromBytes32 (target := target) value => do
    unless caps.bytes32Conversions do throw "target lacks qualified Bytes32 conversion support"
    unless target == .native || target == .jubjubScalar || target == .jubjubPoint do
      throw "fromBytes32 supports only Native, JubjubScalar and JubjubPoint"
    value.validate caps env
  | .fromBytes (target := target) (length := length) value => do
    unless target == .native || target == .jubjubScalar do
      throw "fromBytes supports only Native and JubjubScalar"
    unless length ≤ maxByteOperationLength do
      throw s!"byte string length exceeds the maximum of {maxByteOperationLength}"
    target.validate caps
    value.validate caps env
  | .jubjubScalarFromNative value => do
    unless caps.jubjub do throw "target lacks qualified Jubjub support"
    value.validate caps env
  | .jubjubScalarToNative value => do
    unless caps.jubjub do throw "target lacks qualified Jubjub support"
    value.validate caps env
  | .jubjubMulGenerator scalar => do
    unless caps.jubjub do throw "target lacks qualified Jubjub support"
    scalar.validate caps env
  | .jubjubMul point scalar => do
    unless caps.jubjub do throw "target lacks qualified Jubjub support"
    point.validate caps env
    scalar.validate caps env
  | .jubjubAdd left right => do
    unless caps.jubjub do throw "target lacks qualified Jubjub support"
    left.validate caps env
    right.validate caps env
  | .jubjubNeg point => do
    unless caps.jubjub do throw "target lacks qualified Jubjub support"
    point.validate caps env
  | .jubjubCoordinate point index => do
    unless caps.jubjub do throw "target lacks qualified Jubjub support"
    point.validate caps env
    unless index < 2 do throw "Jubjub coordinate index must be 0 or 1"
  | .jubjubFromCoordinates x y => do
    unless caps.jubjub do throw "target lacks qualified Jubjub support"
    x.validate caps env
    y.validate caps env
  | .hashToCurve values => do
    unless caps.hashToCurve do throw "target lacks qualified hash_to_curve support"
    unless caps.jubjub do throw "target lacks qualified Jubjub support"
    unless values.length ≤ Types.maxCryptoOperands do
      throw s!"hash_to_curve input count exceeds the maximum of {Types.maxCryptoOperands}"
    for value in values do value.validate caps env
  | .hashToCurveFab compositeEnv type values => do
    unless caps.hashToCurve do throw "target lacks qualified hash_to_curve support"
    unless caps.jubjub do throw "target lacks qualified Jubjub support"
    let layout ← validateFabHashLayout compositeEnv type values
    let fields ← fabHashLayoutFields layout
    unless fabHashEncodedFieldCount fields ≤ Types.maxCryptoOperands do
      throw s!"hash_to_curve input count exceeds the maximum of {Types.maxCryptoOperands}"
    validateFabHashValues caps env values
  | .foreignBase curve value => do
    unless caps.foreignValues do throw "target lacks typed foreign-curve value support"
    unless value < curve.baseModulus do throw "foreign base-field constant is not canonical"
  | .foreignScalar curve value => do
    unless caps.foreignValues do throw "target lacks typed foreign-curve value support"
    unless value < curve.scalarModulus do throw "foreign scalar constant is not canonical"
  | .foreignPoint curve value => do
    unless caps.foreignValues do throw "target lacks typed foreign-curve value support"
    discard (Foreign.encodePoint curve value)
  | .foreignEncodedField (kind := kind) value index => do
    unless caps.foreignValues do throw "target lacks typed foreign-curve value support"
    value.validate caps env
    unless index < kind.encodedFieldCount do throw "foreign encoded-field index is out of range"
  | .foreignUnary operation value => do
    unless caps.foreignArithmetic do throw "target lacks foreign-curve arithmetic support"
    (Ty.foreign operation.inputKind).validate caps
    (Ty.foreign operation.outputKind).validate caps
    value.validate caps env
  | .foreignBinary operation left right => do
    unless caps.foreignArithmetic do throw "target lacks foreign-curve arithmetic support"
    (Ty.foreign operation.leftKind).validate caps
    (Ty.foreign operation.rightKind).validate caps
    (Ty.foreign operation.outputKind).validate caps
    left.validate caps env
    right.validate caps env
  | .foreignToBytes value => do
    unless caps.foreignByteConversions do throw "target lacks foreign-curve byte conversion support"
    value.validate caps env
  | .foreignFromBytes (kind := kind) (length := length) value => do
    unless caps.foreignByteConversions do throw "target lacks foreign-curve byte conversion support"
    (Ty.foreign kind).validate caps
    unless length ≤ maxByteOperationLength do
      throw s!"byte string length exceeds the maximum of {maxByteOperationLength}"
    if kind.byteLength == 33 then
      unless length == 33 do throw "foreign point decoding requires 33 bytes"
    value.validate caps env
  | .ref name => do
    match ty with
    | .bytes length =>
      unless length ≤ maxPublicBytesLength do
        throw s!"byte string length exceeds the maximum of {maxPublicBytesLength}"
    | _ => ty.validate caps
    match env.lookup name with
    | none => .error s!"unknown reference '{name}'"
    | some found => if found == ty then pure () else .error s!"type mismatch for '{name}'"
  | .add a b | .mul a b | .sub a b => do
    if !caps.nativeArithmetic then throw "target lacks native arithmetic"
    a.validate caps env
    b.validate caps env
  | .ult a b | .uadd a b | .usub a b | .umul a b => do
    ty.validate caps
    if !caps.nativeArithmetic then throw "target lacks native arithmetic"
    a.validate caps env
    b.validate caps env
  | .inv value => do
    match ty with
    | .native =>
      unless caps.nativeArithmetic do throw "target lacks Native inverse support"
    | .jubjubScalar =>
      unless caps.jubjub do throw "target lacks Jubjub scalar inverse support"
    | _ => throw "inverse supports only Native and JubjubScalar"
    value.validate caps env
  | .cast target (source := source) value => do
    if target.isBytes || source.isBytes || target.isOpaqueBytes || source.isOpaqueBytes ||
        target.isOpaqueString || source.isOpaqueString then
      throw "byte strings do not support scalar casts"
    if target.isJubjub || source.isJubjub || target.isForeign || source.isForeign then
      throw "curve values do not support scalar casts"
    target.validate caps
    value.validate caps env
  | .letE (source := source) name value body => do
    value.validate caps env
    body.validate caps ((name, source) :: env)
  | .assertE condition body => do
    condition.validate caps env
    body.validate caps env
  | .copyValue value | .disclose _ value => value.validate caps env
  | .eq (ty := operandTy) a b => do
    if operandTy.isBytes then
      throw "byte string equality is not supported by this source surface"
    if !caps.equality then throw "target lacks equality"
    a.validate caps env
    b.validate caps env
  | .select c a b => do
    if ty.isJubjub || (ty.isBytes && !caps.bytes32Conversions) then
      throw "byte string and Jubjub selection is not supported by this source surface"
    if ty.isForeign && !caps.foreignValues then
      throw "target lacks typed foreign-curve value support"
    if !caps.select then throw "target lacks conditional selection"
    c.validate caps env
    a.validate caps env
    b.validate caps env
  | .poseidon2 domain a b => do
    if domain >= caps.nativeModulus then throw "noncanonical Poseidon domain"
    if !caps.poseidon2 then throw "target lacks qualified Poseidon support"
    a.validate caps env
    b.validate caps env
  | .transientHash values => do
    unless caps.poseidon2 do throw "target lacks qualified Poseidon support"
    unless values.length ≤ transientHashInputLimit values do
      throw s!"transient_hash input count exceeds the maximum of {transientHashInputLimit values}"
    for value in values do value.validate caps env
termination_by value => sizeOf value
decreasing_by
  all_goals simp_wf
  all_goals first
    | have _h := sizeOfSigmaExprMemberLt (by assumption); omega
    | have _h := sizeOfSigmaExprHeadLt _ _; omega
    | have h := sizeOfMemberListLt (by assumption); omega
    | omega

private def validateFabHashValues (caps : Capabilities) (env : TypeEnv) :
    List (Sigma Expr) → Except String Unit
  | [] => pure ()
  | ⟨_, value⟩ :: rest => do
    value.validate caps env
    validateFabHashValues caps env rest
termination_by values => sizeOf values
decreasing_by
  all_goals simp_wf
  all_goals first | exact sizeOfSigmaExprHeadLt _ _ | omega
end

/-- A successful mixed FAB value check preserves validation for every item. -/
theorem validateFabHashValues_members (caps : Capabilities) (env : TypeEnv)
    (values : List (Sigma Expr))
    (success : validateFabHashValues caps env values = .ok ()) :
    ∀ item ∈ values, item.2.validate caps env = .ok () := by
  induction values with
  | nil => simp
  | cons head tail ih =>
    unfold validateFabHashValues at success
    simp only [Bind.bind, Except.bind] at success
    cases headValid : head.2.validate caps env with
    | error message => simp [headValid] at success
    | ok checked =>
      have tailValid : validateFabHashValues caps env tail = .ok () := by
        simpa [headValid, Bind.bind, Except.bind] using success
      intro item member
      rcases List.mem_cons.mp member with equal | member
      · cases equal
        exact headValid
      · exact ih tailValid item member

end Noctium
