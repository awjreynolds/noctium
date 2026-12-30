import Noctium.GuardedExpression
import Noctium.Helpers.ResultTypes

namespace Noctium.Helpers

open Noctium.Helpers.Internal

structure Scalar where
  ty : Ty
  value : Expr ty
  deriving Repr

instance : Inhabited Scalar := ⟨⟨.bool, .bool true⟩⟩

/-- Unit uses an unobservable internal Bool token, so scalar sequencing still
retains unused arguments, assertions and fallible casts. -/
structure Lowered where
  ty : ResultType
  scalar : Scalar
  components : List Scalar := []
  constraints : List (Expr .bool) := []
  ruleTails : List (Nat × String × SourceSpan) := []
  deriving Inhabited

def Internal.scalarValue {ty : Ty} (value : Expr ty) : Lowered :=
  { ty := .scalar ty, scalar := ⟨ty, value⟩ }

def Internal.foreignConstantExpr : (kind : Foreign.Kind) → kind.Denote → Expr (.foreign kind)
  | .base curve, value => .foreignBase curve value
  | .scalar curve, value => .foreignScalar curve value
  | .point curve, value => .foreignPoint curve value

def Internal.unitValue : Lowered := {ty := .unit, scalar := ⟨.bool, .bool true⟩}

def Internal.components (value : Lowered) : List Scalar :=
  match value.ty with
  | .unit => []
  | .scalar _ => [value.scalar]
  | .composite _ => value.components

def Internal.aggregateValue (type : Types.CompositeType) (values : List Scalar)
    (constraints : List (Expr .bool) := []) : Lowered :=
  { ty := .composite type, scalar := values.headD ⟨.bool, .bool true⟩,
    components := values, constraints }

def Internal.nativeOfScalar (span : SourceSpan) (value : Scalar) : Except Diagnostic (Expr .native) :=
  match value with
  | ⟨.native, value⟩ => pure value
  | ⟨.bool, value⟩ => pure (.cast .native value)
  | ⟨.uint _, value⟩ => pure (.cast .native value)
  | ⟨.bytes _, _⟩ => fail span "byte strings require separate native byte leaves"
  | ⟨.opaqueBytes, _⟩ => fail span "OpaqueBytes require a Compress projection"
  | ⟨.opaqueString, _⟩ => fail span "OpaqueString requires a Compress projection"
  | ⟨.jubjubScalar, _⟩ | ⟨.jubjubPoint, _⟩ =>
    fail span "Jubjub values require a qualified curve operation"
  | ⟨.foreign _, _⟩ => fail span "foreign values require a qualified curve operation"

def Internal.nativeAggregateField (span : SourceSpan) (value : Scalar) :
    Except Diagnostic (Expr .native) :=
  match value with
  | ⟨.opaqueBytes, expression⟩ => pure (.opaqueBytesProjection expression)
  | ⟨.opaqueString, expression⟩ => pure (.opaqueStringProjection expression)
  | value => nativeOfScalar span value

def Internal.normalizeAggregateField (span : SourceSpan) (value : Scalar) :
    Except Diagnostic Scalar :=
  match value with
  | ⟨.opaqueBytes, _⟩ | ⟨.opaqueString, _⟩ => pure value
  | value => do
    let expression ← nativeOfScalar span value
    pure ⟨.native, expression⟩

def Internal.fabReturnChunkWidths (length : Nat) : List Nat := Id.run do
  if length == 0 then return []
  let count := (length + 30) / 31
  (length - 31 * (count - 1)) :: List.replicate (count - 1) 31

private def packReturnByteChunk (bytes : List Scalar) : Expr .native := Id.run do
  let terms := bytes.zipIdx.map fun (byte, index) =>
    Expr.mul (.cast .native byte.value) (.native (256 ^ index))
  return terms.foldl Expr.add (.native 0)

def Internal.packedReturnByteChunks (bytes : List Scalar) (widths : List Nat) :
    Except String (List (Expr .native)) := do
  unless widths.sum == bytes.length do throw "packed return chunk widths do not cover their bytes"
  let mut remaining := bytes
  let mut lowFirst := []
  for width in widths.reverse do
    lowFirst := lowFirst ++ [packReturnByteChunk (remaining.take width)]
    remaining := remaining.drop width
  unless remaining.isEmpty do throw "packed return chunks left unencoded bytes"
  pure lowFirst.reverse

def Internal.lowerSourceLeaves (span : SourceSpan) (expected : List Ty)
    (values : List Scalar) : Except Diagnostic (List (Expr .native)) := do
  unless expected.length == values.length do fail span "aggregate source leaf count mismatch"
  let mut fields := []
  for (expectedType, value) in expected.zip values do
    if expectedType.isJubjub || expectedType.isForeign then
      unless expectedType.nativeCallFieldCount > 0 do
        fail span "invalid qualified curve layout leaf"
      let encoded ← match value with
        | ⟨actual, expression⟩ =>
          if h : actual = expectedType then
            let encoded := (h ▸ expression).nativeCallFields
            if encoded.length == expectedType.nativeCallFieldCount then pure encoded
            else fail span "qualified curve ABI field count mismatch"
          else fail span "aggregate source leaf type mismatch"
      fields := fields ++ encoded
    else
      fields := fields ++ [← nativeOfScalar span value]
  pure fields

private def decodeCurveFields (span : SourceSpan) (type : Ty)
    (fields : List Scalar) : Except Diagnostic (Expr type) := do
  unless type.isJubjub || type.isForeign do
    fail span "invalid qualified curve layout leaf"
  unless fields.length == type.nativeCallFieldCount do
    fail span "qualified curve ABI field count mismatch"
  let nativeFields ← fields.mapM (nativeOfScalar span)
  let expression ← (Wire.decodeCurveFields type nativeFields).mapError fun message => {span, message}
  pure expression

def Internal.restoreLayoutScalar (span : SourceSpan) (type : Ty)
    (fields : List Scalar) : Except Diagnostic (Expr type) := do
  if type.isJubjub || type.isForeign then
    decodeCurveFields span type fields
  else
    unless fields.length == 1 do fail span "aggregate scalar projection field count mismatch"
    let some field := fields.head? | fail span "aggregate scalar projection has no field"
    if type == .opaqueBytes || type == .opaqueString then
      if h : field.ty = type then pure (h ▸ field.value)
      else fail span "aggregate opaque leaf requires a logical typed value"
    else
      pure (.cast type (← nativeOfScalar span field))

def Internal.coerce (span : SourceSpan) (value : Lowered) (target : ResultType) : Except Diagnostic Lowered := do
  unless subtype value.ty target do fail span "helper lowering type mismatch"
  match target with
  | .unit => pure value
  | .scalar ty =>
    if h : value.scalar.ty = ty then pure {value with ty := target, scalar := ⟨ty, h ▸ value.scalar.value⟩}
    else pure {value with ty := target, scalar := ⟨ty, .cast ty value.scalar.value⟩}
  | .composite type => do
    let normalized ← (components value).mapM (normalizeAggregateField span)
    pure {value with
      ty := .composite type
      scalar := normalized.headD value.scalar
      components := normalized}

def Internal.boolExpr (span : SourceSpan) (value : Lowered) : Except Diagnostic (Expr .bool) :=
  if h : value.scalar.ty = .bool then pure (h ▸ value.scalar.value)
  else fail span "helper lowering expected Bool"

def Internal.nativeExpr (span : SourceSpan) (value : Lowered) : Except Diagnostic (Expr .native) := do
  let value ← coerce span value (.scalar .native)
  if h : value.scalar.ty = .native then pure (h ▸ value.scalar.value)
  else fail span "helper lowering expected Native"

def Internal.typedExpr (span : SourceSpan) (target : Ty) (value : Lowered) : Except Diagnostic (Expr target) := do
  let value ← coerce span value (.scalar target)
  if h : value.scalar.ty = target then pure (h ▸ value.scalar.value)
  else fail span "helper lowering expected declared scalar type"

private def packFabOctets : List (Expr .native) → Expr .native
  | [] => .native 0
  | [octet] => octet
  | octet :: rest => .add octet (.mul (.native 256) (packFabOctets rest))

private def fabDigestPackedBytes : (length : Nat) → List (Expr .native) → Expr (.bytes length)
  | 0, _ => .bytesLiteral 0 []
  | length + 1, octets =>
    if h : length + 1 ≤ 31 then
      .sliceBytes (.toBytes32 (packFabOctets (octets.take (length + 1)))) 0 (length + 1)
    else
      let restLength := length + 1 - 31
      let first : Expr (.bytes 31) :=
        .sliceBytes (.toBytes32 (packFabOctets (octets.take 31))) 0 31
      let rest : Expr (.bytes restLength) := fabDigestPackedBytes restLength (octets.drop 31)
      have chunksCoverInput : 31 + restLength = length + 1 := by omega
      chunksCoverInput ▸ Expr.concatBytes first rest
termination_by length => length
decreasing_by
  all_goals simp_wf
  omega

/-- Build a fixed Bytes expression from exactly its checked Native octets.
Octets use the source's little-endian order and are packed in chunks that stay
below the field modulus. -/
def fixedBytesFromOctets (length : Nat) (octets : List (Expr .native)) :
    Except String (Expr (.bytes length)) := do
  unless octets.length == length do throw "helper byte projection width mismatch"
  if h : length = 0 then
    pure (h.symm ▸ Expr.bytesLiteral 0 [])
  else if length > 32 then
    pure (fabDigestPackedBytes length octets)
  else if h : length = 32 then
    let low := Expr.toBytes32 (packFabOctets (octets.take 31))
    let high := Expr.toBytes32 (octets.getD 31 (.native 0))
    pure (h.symm ▸ Expr.concatBytes (.sliceBytes low 0 31) (.sliceBytes high 0 1))
  else
    let packed := Expr.toBytes32 (packFabOctets octets)
    pure (by simpa using Expr.sliceBytes packed 0 length)

def Internal.typedExprWithByteProjection (span : SourceSpan) :
    (type : Ty) → Lowered → Except Diagnostic (Expr type)
  | .bytes length, value => do
    if value.ty == .composite (.bytes length) then
      let octets ← (components value).mapM (nativeOfScalar span)
      liftError span (fixedBytesFromOctets length octets)
    else typedExpr span (.bytes length) value
  | type, value => typedExpr span type value

partial def Internal.expressionUsesName (name : String) : Expr ty → Bool
  | .native _ | .bool _ | .uint _ _ | .opaqueBytesEmpty | .opaqueStringEmpty
  | .bytesLiteral _ _ | .bytes32Literal _
  | .foreignBase _ _ | .foreignScalar _ _ | .foreignPoint _ _ => false
  | .bytesField value _ | .bytesAt value _ | .reverseBytes value | .sliceBytes value _ _
  | .sha256 value | .sha512 value | .keccak256 value | .keccak256Secp256k1Point value
  | .persistentHash32 value | .reverseBytes32 value
  | .persistentHashNative value | .toBytes32 value | .fromBytes32 value | .fromBytes value
  | .jubjubScalarFromNative value | .jubjubScalarToNative value | .jubjubMulGenerator value
  | .jubjubNeg value | .jubjubCoordinate value _ | .foreignEncodedField value _
  | .foreignUnary _ value | .foreignToBytes value | .foreignFromBytes _ value
  | .inv value | .cast _ value | .disclose _ value => expressionUsesName name value
  | .persistentHashVector32 values | .hashToCurve values
  | .persistentHashNativeVector values | .transientHash values => values.any (expressionUsesName name)
  | .persistentCommitFab _ _ opening values | .transientCommitFab _ _ opening values =>
    expressionUsesName name opening ||
      values.any (fun ⟨_, value⟩ => expressionUsesName name value)
  | .persistentHashFab _ _ values | .sha512Fab _ _ values
  | .keccak256Fab _ _ values | .transientHashFab _ _ values =>
    values.any (fun ⟨_, value⟩ => expressionUsesName name value)
  | .concatBytes left right | .foreignBinary _ left right | .jubjubMul left right
  | .jubjubAdd left right | .add left right | .mul left right | .sub left right
  | .ult left right | .uadd left right | .usub left right | .umul left right | .eq left right
  | .poseidon2 _ left right => expressionUsesName name left || expressionUsesName name right
  | .jubjubFromCoordinates left right => expressionUsesName name left || expressionUsesName name right
  | .boolAnd left right | .boolOr left right | .boolXor left right =>
    expressionUsesName name left || expressionUsesName name right
  | .select condition yes no =>
    expressionUsesName name condition || expressionUsesName name yes || expressionUsesName name no
  | .letE localName value body => expressionUsesName name value ||
      (localName != name && expressionUsesName name body)
  | .assertE condition body => expressionUsesName name condition || expressionUsesName name body
  | .ref candidate => candidate == name
  | _ => true

partial def Internal.expressionIsTotal (env : TypeEnv) : Expr ty → Bool
  | .native _ | .bool _ | .uint _ _ | .opaqueBytesEmpty | .opaqueStringEmpty => true
  | .foreignPoint curve point => Foreign.pointValid curve point
  | .bytesLiteral length values =>
    length ≤ maxByteLiteralLength && values.length == length && values.all (· ≤ 255)
  | .bytes32Literal values => values.length == 32 && values.all (· ≤ 255)
  | .bytesAt (length := length) value index => index < length && expressionIsTotal env value
  | .ref name => env.lookup name == some ty
  | .add left right | .mul left right | .sub left right
  | .boolAnd left right | .boolOr left right | .boolXor left right
  | .eq left right => expressionIsTotal env left && expressionIsTotal env right
  | .select condition yes no => expressionIsTotal env condition &&
      expressionIsTotal env yes && expressionIsTotal env no
  | .letE (source := source) name value body => expressionIsTotal env value &&
      expressionIsTotal ((name, source) :: env) body
  | .disclose _ value => expressionIsTotal env value
  | .cast .native (source := source) value =>
    match source with
    | .native | .bool | .uint _ => expressionIsTotal env value
    | _ => false
  | _ => false

def Internal.sequence (types : TypeEnv) (name : String) (value body : Lowered)
    (outputBinding : Bool := false) : Lowered :=
  let bind {ty : Ty} (expression : Expr ty) : Expr ty :=
    if !expressionUsesName name expression && (outputBinding || expressionIsTotal types value.scalar.value) then
      expression
    else .letE name value.scalar.value expression
  {body with
    scalar := ⟨body.scalar.ty, bind body.scalar.value⟩
    components := body.components.map fun component =>
      ⟨component.ty, bind component.value⟩
    constraints := body.constraints.map fun condition => bind condition}

private def selectExpr {ty : Ty} (condition : Expr .bool) (yes no : Expr ty) : Expr ty :=
  match ty with
  | .jubjubScalar => .jubjubScalarFromNative (.select condition
      (.jubjubScalarToNative yes) (.jubjubScalarToNative no))
  | .jubjubPoint => .jubjubFromCoordinates
      (.select condition (.jubjubCoordinate yes 0) (.jubjubCoordinate no 0))
      (.select condition (.jubjubCoordinate yes 1) (.jubjubCoordinate no 1))
  | _ => .select condition yes no

private def selectScalar (span : SourceSpan) (condition : Expr .bool)
    (yes no : Scalar) : Except Diagnostic Scalar := do
  if h : yes.ty = no.ty then
    pure ⟨yes.ty, selectExpr condition yes.value (h.symm ▸ no.value)⟩
  else
    fail span "native helper branch scalar type mismatch"

def Internal.guardConstraint (condition : Expr .bool) (active : Bool)
    (constraint : Expr .bool) : Expr .bool :=
  let guard := if active then condition else .eq condition (.bool false)
  .select guard (GuardedExpression.totalize guard constraint) (.bool true)

def Internal.selectLowered (span : SourceSpan) (condition : Expr .bool)
    (yes no : Lowered) : Except Diagnostic Lowered := do
  unless yes.ty == no.ty do fail span "native helper branch result type mismatch"
  unless (components yes).length == (components no).length do
    fail span "native helper branch component count mismatch"
  let inactive := Expr.eq condition (.bool false)
  let components ← (components yes).zip (components no) |>.mapM fun (left, right) => do
    selectScalar span condition
      ⟨left.ty, GuardedExpression.totalize condition left.value⟩
      ⟨right.ty, GuardedExpression.totalize inactive right.value⟩
  let scalar ← selectScalar span condition
    ⟨yes.scalar.ty, GuardedExpression.totalize condition yes.scalar.value⟩
    ⟨no.scalar.ty, GuardedExpression.totalize inactive no.scalar.value⟩
  let value : Lowered := {yes with
    scalar := scalar
    components := components
    ruleTails := match yes.ty with
      | .composite _ => yes.ruleTails.map (fun (tail, rule) => (tail + no.constraints.length, rule)) ++
          no.ruleTails
      | .unit | .scalar _ => []
    constraints := yes.constraints.map (guardConstraint condition true) ++
      no.constraints.map (guardConstraint condition false)}
  pure value

def Internal.bindCondition (name : String) (condition : Expr .bool)
    (value : Lowered) : Lowered :=
  let bind {ty : Ty} (expression : Expr ty) : Expr ty := .letE name condition expression
  {value with
    scalar := ⟨value.scalar.ty, bind value.scalar.value⟩
    components := value.components.map fun component => ⟨component.ty, bind component.value⟩
    constraints := value.constraints.map bind}

end Noctium.Helpers
