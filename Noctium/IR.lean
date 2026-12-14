import Noctium.Core
import Noctium.Types.Composite

namespace Noctium

def maxBytesLength : Nat := Types.defaultLimits.maxBytesLength

def maxPublicBytesLength : Nat := Types.maxPublicBytesLength

/-- Numeric codecs, ledger values and cryptographic preimages have their own bounds. -/
def maxByteOperationLength : Nat := 1024

/-- Bound materialization by the distinct native input and instruction budgets. -/
def nativeInputLimit : Nat := 2048
def nativeOperandLimit : Nat := 4096
def maxByteSequenceOperationLength : Nat := 31 * nativeOperandLimit

/-- A literal materializes one node per byte, including implicit padding. -/
def maxByteLiteralLength : Nat := Types.defaultLimits.maxExpandedNodes

/-- Keep existing private bytewise bindings. Wider values use high-first FAB chunks. -/
def maxBytewiseInputLength : Nat := 34 * 31

/-- Number of canonical 31-byte Native chunks needed for a fixed byte value. -/
def bytesChunkCount (length : Nat) : Nat := (length + 30) / 31

/-- Width of one low-to-high 31-byte chunk, counting from the least significant chunk. -/
def bytesChunkWidth (length index : Nat) : Nat := min 31 (length - index * 31)

/-- Variable UTF-8 strings use the native Compress codec's byte limit, not the
fixed-vector limit used by `Bytes`. Keep this aligned with the host scalar codec. -/
def maxOpaqueStringBytes : Nat := 1_048_576

def balanceMaximum : Nat := 2 ^ 128 - 1

inductive Visibility where
  | «public» | «private»
  deriving Repr, BEq, DecidableEq, Inhabited

inductive PrivateOriginKind where
  | parameter | provider | privateState
  deriving Repr, BEq, DecidableEq

/-- Every expression carries its result type, independently of a backend. -/
inductive Expr : Ty → Type where
  | native (value : Nat) : Expr .native
  | bool (value : Bool) : Expr .bool
  /-- Eager Boolean conjunction. Both operands evaluate before the result. -/
  | boolAnd (left right : Expr .bool) : Expr .bool
  /-- Eager Boolean disjunction. Both operands evaluate before the result. -/
  | boolOr (left right : Expr .bool) : Expr .bool
  /-- Eager Boolean exclusive-or. Both operands evaluate before the result. -/
  | boolXor (left right : Expr .bool) : Expr .bool
  | uint (maximum value : Nat) : Expr (.uint maximum)
  /-- Pack one field-sized chunk of a typed byte string using the pinned
  little-endian chunk encoding. This constructor is for backend transcript
  lowering. Source expressions cannot cast or do arithmetic on byte strings. -/
  | bytesField (value : Expr (.bytes length)) (chunkIndex : Nat) : Expr .native
  | bytesAt (value : Expr (.bytes length)) (index : Nat) : Expr (.uint 255)
  /-- The one Native projection used for FAB `Compress` alignment. The raw byte
  sequence stays in the host plan and is never reconstructed from this field. -/
  | opaqueBytesProjection (value : Expr .opaqueBytes) : Expr .native
  /-- The one Native projection used for FAB `Compress` alignment of UTF-8 text. -/
  | opaqueStringProjection (value : Expr .opaqueString) : Expr .native
  /-- Canonical empty values for opaque Compress-aligned state. -/
  | opaqueBytesEmpty : Expr .opaqueBytes
  | opaqueStringEmpty : Expr .opaqueString
  /-- A fixed-length, right-zero-padded source byte string. -/
  | bytesLiteral (length : Nat) (values : List Nat) : Expr (.bytes length)
  /-- Reverse a fixed-length source byte string without changing its type. -/
  | reverseBytes {length : Nat} (value : Expr (.bytes length)) : Expr (.bytes length)
  /-- Take the half-open byte range [start, end) from a fixed-length string. -/
  | sliceBytes {length : Nat} (value : Expr (.bytes length)) (start stop : Nat) :
      Expr (.bytes (stop - start))
  /-- Concatenate two fixed-length byte strings. -/
  | concatBytes {leftLength rightLength : Nat} (left : Expr (.bytes leftLength))
      (right : Expr (.bytes rightLength)) : Expr (.bytes (leftLength + rightLength))
  /-- Internal SHA-256 expression lowered through the pinned persistent-hash path. -/
  | sha256 {length : Nat} (value : Expr (.bytes length)) : Expr (.bytes 32)
  /-- SHA-512 over a source byte string, returning its full fixed-width digest. -/
  | sha512 {length : Nat} (value : Expr (.bytes length)) : Expr (.bytes 64)
  /-- Keccak-256 over a source byte string, returning its full fixed-width digest. -/
  | keccak256 {length : Nat} (value : Expr (.bytes length)) : Expr (.bytes 32)
  /-- Compact-compatible Keccak over the canonical FAB encoding of a
  Secp256k1Point. This is distinct from the point's compressed byte form. -/
  | keccak256Secp256k1Point
      (value : Expr (.foreign (.point .secp256k1))) : Expr (.bytes 32)
  /-- SHA-256 over the pinned FAB Bytes32 alignment, using native ZKIR
  persistent_hash and returning a typed Bytes32 digest. -/
  | persistentHash32 (value : Expr (.bytes 32)) : Expr (.bytes 32)
  /-- A canonical source-time Bytes32 value. The frontend pads UTF-8 bytes on
  the right and validation checks the resulting 32 byte values. -/
  | bytes32Literal (values : List Nat) : Expr (.bytes 32)
  /-- Reverse the source-order bytes of a typed Bytes32 value. -/
  | reverseBytes32 (value : Expr (.bytes 32)) : Expr (.bytes 32)
  /-- SHA-256 over an ordered, bounded vector of FAB-aligned Bytes32 values. -/
  | persistentHashVector32 (values : List (Expr (.bytes 32))) : Expr (.bytes 32)
  /-- SHA-256 over the canonical 32-byte little-endian Native field encoding. -/
  | persistentHashNative (value : Expr .native) : Expr (.bytes 32)
  /-- SHA-256 over an ordered vector of canonical Native field encodings. -/
  | persistentHashNativeVector (values : List (Expr .native)) : Expr (.bytes 32)
  /-- Serialize a typed field or Jubjub value using the pinned ZKIR byte codec. -/
  | toBytes32 (value : Expr source) : Expr (.bytes 32)
  /-- Decode a Bytes32 value into one of the explicitly supported typed values. -/
  | fromBytes32 (value : Expr (.bytes 32)) : Expr target
  /-- Decode little-endian bytes directly into Native or JubjubScalar. -/
  | fromBytes {length : Nat} (value : Expr (.bytes length)) : Expr target
  /-- Explicitly reduce a Native field into the Jubjub scalar field. -/
  | jubjubScalarFromNative (value : Expr .native) : Expr .jubjubScalar
  /-- Losslessly expose a canonical Jubjub scalar as its Native limb. -/
  | jubjubScalarToNative (value : Expr .jubjubScalar) : Expr .native
  | jubjubMulGenerator (scalar : Expr .jubjubScalar) : Expr .jubjubPoint
  | jubjubMul (point : Expr .jubjubPoint) (scalar : Expr .jubjubScalar) : Expr .jubjubPoint
  | jubjubAdd (left right : Expr .jubjubPoint) : Expr .jubjubPoint
  | jubjubNeg (point : Expr .jubjubPoint) : Expr .jubjubPoint
  | jubjubCoordinate (point : Expr .jubjubPoint) (index : Nat) : Expr .native
  | jubjubFromCoordinates (x y : Expr .native) : Expr .jubjubPoint
  /-- Hash an ordered, bounded list of Native values to a Jubjub subgroup point. -/
  | hashToCurve (values : List (Expr .native)) : Expr .jubjubPoint
  /-- Hash one checked flat FAB payload to a Jubjub subgroup point. The
  backends derive its ordered field representation from the checked layout. -/
  | hashToCurveFab (environment : Types.CompositeEnv) (type : Types.CompositeType)
      (values : List (Sigma Expr)) : Expr .jubjubPoint
  /-- Canonical literals for the pinned foreign field families. -/
  | foreignBase (curve : Foreign.Curve) (value : Nat) : Expr (.foreign (.base curve))
  | foreignScalar (curve : Foreign.Curve) (value : Nat) : Expr (.foreign (.scalar curve))
  | foreignPoint (curve : Foreign.Curve) (value : Foreign.Point) : Expr (.foreign (.point curve))
  /-- One canonical native Encode projection from a typed foreign value. -/
  | foreignEncodedField {kind : Foreign.Kind} (value : Expr (.foreign kind))
      (index : Nat) : Expr .native
  | foreignUnary (operation : Foreign.UnaryOp)
      (value : Expr (.foreign operation.inputKind)) : Expr (.foreign operation.outputKind)
  | foreignBinary (operation : Foreign.BinaryOp)
      (left : Expr (.foreign operation.leftKind))
      (right : Expr (.foreign operation.rightKind)) : Expr (.foreign operation.outputKind)
  | foreignToBytes {kind : Foreign.Kind} (value : Expr (.foreign kind)) :
      Expr (.bytes kind.byteLength)
  | foreignFromBytes (kind : Foreign.Kind) {length : Nat}
      (value : Expr (.bytes length)) : Expr (.foreign kind)
  | copyValue (value : Expr ty) : Expr ty
  | ref (name : String) : Expr ty
  | add (a b : Expr .native) : Expr .native
  | mul (a b : Expr .native) : Expr .native
  | sub (a b : Expr .native) : Expr .native
  | uadd (a : Expr (.uint m)) (b : Expr (.uint n)) : Expr (.uint (m + n))
  | usub (a : Expr (.uint m)) (b : Expr (.uint n)) : Expr (.uint m)
  | umul (a : Expr (.uint m)) (b : Expr (.uint n)) : Expr (.uint (m * n))
  /-- Multiplicative inverse in the source type's pinned prime field. -/
  | inv (value : Expr ty) : Expr ty
  | cast (target : Ty) (value : Expr source) : Expr target
  | letE (name : String) (value : Expr source) (body : Expr ty) : Expr ty
  | assertE (condition : Expr .bool) (body : Expr ty) : Expr ty
  | disclose (span : SourceSpan) (value : Expr ty) : Expr ty
  | eq (a b : Expr ty) : Expr .bool
  | select (condition : Expr .bool) (yes no : Expr ty) : Expr ty
  | poseidon2 (domain : Nat) (a b : Expr .native) : Expr .native
  /-- Hash the exact ordered Native operands with the pinned transient_hash. -/
  | transientHash (values : List (Expr .native)) : Expr .native
  /-- Hash the canonical field sequence of a checked FAB payload. -/
  | transientHashFab (environment : Types.CompositeEnv) (type : Types.CompositeType)
      (values : List (Sigma Expr)) : Expr .native
  /-- Hash a checked, flat Compact composite using its FAB field alignment.
  Values stay logically typed here. Backends derive the alignment from the
  checked layout rather than accepting a caller-provided alignment vector. -/
  | persistentHashFab (environment : Types.CompositeEnv) (type : Types.CompositeType)
      (values : List (Sigma Expr)) : Expr (.bytes 32)
  /-- SHA-512 over the pinned FAB binary representation of one checked flat
  composite. The output keeps the standard 64-byte digest type. -/
  | sha512Fab (environment : Types.CompositeEnv) (type : Types.CompositeType)
      (values : List (Sigma Expr)) : Expr (.bytes 64)
  /-- Keccak-256 over the ordered binary encoding of a checked FAB payload. -/
  | keccak256Fab (environment : Types.CompositeEnv) (type : Types.CompositeType)
      (values : List (Sigma Expr)) : Expr (.bytes 32)
  /-- Commit to a checked flat FAB payload using a Bytes32 opening prepended
  to its canonical binary encoding. -/
  | persistentCommitFab (environment : Types.CompositeEnv) (type : Types.CompositeType)
      (opening : Expr (.bytes 32)) (values : List (Sigma Expr)) : Expr (.bytes 32)
  /-- Commit to a checked flat FAB payload using a Native opening prepended
  to its canonical FAB field sequence. -/
  | transientCommitFab (environment : Types.CompositeEnv) (type : Types.CompositeType)
      (opening : Expr .native) (values : List (Sigma Expr)) : Expr .native
  /-- One lane of the raw width-three Poseidon permutation in the local ZKIR
  continuation target. All three lane projections share one native instruction. -/
  | poseidonPermutationLane (lane : Fin 3) (a b c : Expr .native) : Expr .native
  deriving Repr

/-- The target-330 two-page suffix-01 root for exactly 31 raw bytes. The
first permutation absorbs encoded length and suffix; the second absorbs the
zero-extended little-endian raw field. -/
def Expr.pagedOpaque31Root (raw : Expr (.bytes 31)) : Expr .native :=
  let first0 := Expr.poseidonPermutationLane 0 (.native 32) (.native 1) (.native 3)
  let first1 := Expr.poseidonPermutationLane 1 (.native 32) (.native 1) (.native 3)
  let first2 := Expr.poseidonPermutationLane 2 (.native 32) (.native 1) (.native 3)
  let rawField : Expr .native := .fromBytes (.concatBytes raw (.bytesLiteral 1 [0]))
  .poseidonPermutationLane 0 (.add first0 rawField) first1 first2

/-- Native ZKIR operand arrays share this checked FAB preimage budget. -/
def fabHashNativeOperandLimit : Nat := nativeOperandLimit

/-- A Schnorr challenge hashes two affine points followed by the source vector.
The native operand budget includes four coordinates in addition to the message. -/
def maxSchnorrMessageFields : Nat :=
  min Types.maxCryptoOperands (fabHashNativeOperandLimit - 4)

def Expr.jubjubSchnorrChallenge (announcement key : Expr .jubjubPoint)
    (message : List (Expr .native)) : Expr .native :=
  .transientHash ([.jubjubCoordinate announcement 0, .jubjubCoordinate announcement 1,
    .jubjubCoordinate key 0, .jubjubCoordinate key 1] ++ message)

/-- Keep the ordinary hash bound for vectors without the affine prefix. -/
def transientHashInputLimit : List (Expr .native) → Nat
  | .jubjubCoordinate (.ref r) 0 :: .jubjubCoordinate (.ref ry) 1 ::
      .jubjubCoordinate (.ref key) 0 :: .jubjubCoordinate (.ref keyY) 1 :: _ =>
    if r == ry && key == keyY then maxSchnorrMessageFields + 4
    else Types.maxCryptoOperands
  | _ => Types.maxCryptoOperands

def Expr.foreignIdentity (curve : Foreign.Curve) : Expr (.foreign (.point curve)) :=
  .foreignPoint curve .identity

private def fabHashFieldMatches (layout : Types.Layout) (value : Sigma Expr) : Bool :=
  match layout, value with
  | .bytes length .byteField, ⟨.bytes actualLength, _⟩ =>
      length == actualLength && length ≤ maxByteOperationLength
  | .scalar .nativeField, ⟨.native, _⟩ => true
  | .scalar .booleanField, ⟨.bool, _⟩ => true
  | .scalar (.boundedUnsignedField maximum), ⟨.uint actualMaximum, _⟩ => maximum == actualMaximum
  | .enumeration _id (.enumTagField maximum) _ 0 _ variants, ⟨.uint actualMaximum, _⟩ =>
      maximum == actualMaximum && !variants.isEmpty && variants.all (·.2.1.isEmpty)
  | .curve expected, ⟨actual, _⟩ => expected == actual
  | _, _ => false

private def flattenFabHashLayoutFields : Nat → String → Types.Layout →
    Except String (List (String × Types.Layout))
  | 0, _, _ => throw "mixed FAB layout traversal exhausted checked fuel"
  | fuel + 1, path, layout => do
    match layout with
    | .unit => pure []
    | .structure _ fields =>
      pure (← fields.mapM fun (name, item) =>
        flattenFabHashLayoutFields fuel (if path.isEmpty then name else path ++ "." ++ name) item).flatten
    | .tuple items =>
      pure (← items.zipIdx.mapM fun (item, index) =>
        flattenFabHashLayoutFields fuel (if path.isEmpty then toString index else path ++ "." ++ toString index) item).flatten
    | .vector length element =>
      pure (← (List.range length).mapM fun index =>
        flattenFabHashLayoutFields fuel s!"{path}[{index}]" element).flatten
    | _ => pure [(path, layout)]

/-- Preserve the checked root's logical order for mixed-FAB hashing. Named
structures use declaration order. Root tuples and vectors use item and index
order. Nested records, tuples and fixed vectors retain their recursive source
order. -/
def fabHashLayoutFields (layout : Types.Layout) : Except String (List (String × Types.Layout)) := do
  match layout with
  | .structure _ _ | .tuple _ | .vector _ _ => pure ()
  | _ => throw "mixed FAB hashing requires a structure, tuple or root vector"
  flattenFabHashLayoutFields (layout.nodeCount + 1) "" layout

/-- Commitments accept a single checked FAB leaf in addition to aggregates.
The ordinary hash root policy stays separate. -/
def fabCommitHashLayoutFields (layout : Types.Layout) : Except String (List (String × Types.Layout)) := do
  match layout with
  | .scalar .nativeField | .scalar .booleanField | .scalar (.boundedUnsignedField _)
  | .bytes _ .byteField | .curve _ | .enumeration .. => pure [("payload", layout)]
  | _ => fabHashLayoutFields layout

def fabHashEncodedFieldCount (fields : List (String × Types.Layout)) : Nat :=
  fields.foldl (fun count field => count + match field.2 with
    | .bytes length .byteField => (length + 30) / 31
    | .curve type => type.nativeCallFieldCount
    | _ => 1) 0

private def fabHashUnsignedByteWidth (maximum : Nat) : Nat := Id.run do
  for width in List.range 32 do
    let width := width + 1
    if maximum < 2 ^ (8 * width) then return width
  return 0

/-- Compact FAB atom descriptors for each checked logical leaf. Curve values
expand to their canonical Encode atoms while remaining one typed source value. -/
def fabHashLayoutAtoms : Types.Layout → Except String (List String)
  | .bytes length .byteField => do
    unless length ≤ maxByteOperationLength do throw "unsupported mixed FAB byte width"
    -- Compact keeps one logical alignment descriptor. Native encoding expands
    -- positive widths into canonical 31-byte chunks.
    pure [s!"bytes:{length}"]
  | .scalar .nativeField => pure ["field"]
  | .scalar .booleanField => pure ["bytes:1"]
  | .scalar (.boundedUnsignedField maximum) => do
    let width := fabHashUnsignedByteWidth maximum
    unless width > 0 do throw "unsupported mixed FAB unsigned width"
    pure [s!"bytes:{width}"]
  | .enumeration _ (.enumTagField maximum) _ 0 _ variants => do
    unless maximum < 256 && !variants.isEmpty && variants.all (fun variant => variant.2.1.isEmpty) do
      throw "unsupported mixed FAB enum layout"
    pure ["bytes:1"]
  | .curve .jubjubScalar => pure ["field"]
  | .curve .jubjubPoint => pure ["field", "field"]
  | .curve (.foreign (.base _)) | .curve (.foreign (.scalar .secp256k1))
  | .curve (.foreign (.scalar .secp256r1)) => pure ["bytes:24", "bytes:8"]
  | .curve (.foreign (.scalar .curve25519)) => pure ["bytes:26", "bytes:7"]
  | .curve (.foreign (.point .curve25519)) =>
    pure ["bytes:24", "bytes:8", "bytes:24", "bytes:8"]
  | .curve (.foreign (.point _)) =>
    pure ["bytes:24", "bytes:8", "bytes:24", "bytes:8", "field"]
  | _ => throw "unsupported mixed FAB field layout"

/-- Project leaves in declaration and index order. Fixed bytes remain a
single logical field so native packing preserves their chunk boundaries. -/
def transientFabHashLayoutFields (layout : Types.Layout) :
    Except String (List (String × Types.Layout)) :=
  visit (layout.nodeCount + 1) "payload" layout
where
  visit : Nat → String → Types.Layout → Except String (List (String × Types.Layout))
    | 0, _, _ => throw "transient FAB layout traversal exhausted checked fuel"
    | fuel + 1, path, layout => do
      match layout with
      | .unit => pure []
      | .structure _ fields =>
        pure (← fields.mapM fun (name, field) => visit fuel (path ++ "." ++ name) field).flatten
      | .tuple items =>
        pure (← items.zipIdx.mapM fun (item, index) => visit fuel s!"{path}.{index}" item).flatten
      | .vector 0 _ => pure []
      | .vector length element =>
        pure (List.replicate length (← visit fuel (path ++ "[]") element)).flatten
      | _ => pure [(path, layout)]

theorem sizeOfSigmaExprHeadLt {ty : Ty} (value : Expr ty) (rest : List (Sigma Expr)) :
    sizeOf value < sizeOf (Sigma.mk ty value :: rest) := by
  change sizeOf value < 1 + (1 + sizeOf ty + sizeOf value) + sizeOf rest
  omega

theorem sizeOfSigmaExprValueLt {ty : Ty} (value : Expr ty) :
    sizeOf value < sizeOf (Sigma.mk ty value) := by
  change sizeOf value < 1 + sizeOf ty + sizeOf value
  omega

theorem sizeOfMemberListLt {α : Type u} [SizeOf α] {value : α} :
    ∀ {values : List α}, value ∈ values → sizeOf value < sizeOf values := by
  intro values hMem
  induction values with
  | nil => cases hMem
  | cons head tail ih =>
    cases hMem with
    | head => change sizeOf value < 1 + sizeOf value + sizeOf tail; omega
    | tail _ hTail =>
      change sizeOf value < 1 + sizeOf head + sizeOf tail
      have hSize := ih hTail
      omega

theorem sizeOfSigmaExprMemberLt {ty : Ty} {value : Expr ty}
    {values : List (Sigma Expr)} (member : Sigma.mk ty value ∈ values) :
    sizeOf value < sizeOf values := by
  have hItem := sizeOfMemberListLt member
  have hValue : sizeOf value < sizeOf (Sigma.mk ty value) := by
    change sizeOf value < 1 + sizeOf ty + sizeOf value
    omega
  omega

private def validateFabHashFields (fields : List (String × Types.Layout))
    (values : List (Sigma Expr)) : Except String Unit := do
  for (field, value) in fields.zip values do
    unless fabHashFieldMatches field.2 value do
      throw s!"unsupported or mismatched mixed FAB field '{field.1}'"
    match field.2 with
    | .enumeration _ (.enumTagField maximum) _ 0 _ _ =>
      unless maximum < 256 do
        throw s!"mixed FAB enum field '{field.1}' exceeds the supported one-byte tag width"
    | _ => pure ()

/-- Validate a checked FAB layout with the caller's root-field policy. -/
private def validateFabHashLayoutUsing (fieldLimit : Nat)
    (layoutFields : Types.Layout → Except String (List (String × Types.Layout)))
    (environment : Types.CompositeEnv) (type : Types.CompositeType)
    (values : List (Sigma Expr)) : Except String Types.Layout := do
  let checked ← (Types.checkedExpansion Types.defaultLimits environment type).mapError (·.message)
  let fields ← layoutFields checked.value
  let emptyRootVector := match checked.value with
    | .vector 0 _ => true
    | _ => false
  unless (fields.length > 0 || emptyRootVector) &&
      fields.length ≤ fieldLimit && fields.length ≤ checked.expandedNodes &&
      values.length == fields.length do
    throw "mixed FAB field count is outside the source limit or differs from its layout"
  unless fabHashEncodedFieldCount fields ≤ fabHashNativeOperandLimit do
    throw "mixed FAB encoded operand count exceeds the native vector budget"
  validateFabHashFields fields values
  pure checked.value

/-- Check the flat mixed-FAB subset for the other hash and commitment operations. -/
def validateFabHashLayoutWithLimit (fieldLimit : Nat) (environment : Types.CompositeEnv)
    (type : Types.CompositeType) (values : List (Sigma Expr)) : Except String Types.Layout :=
  validateFabHashLayoutUsing fieldLimit fabHashLayoutFields environment type values

/-- General checked FAB preimages use the checked layout-node budget. -/
def validateFabHashLayout (environment : Types.CompositeEnv) (type : Types.CompositeType)
    (values : List (Sigma Expr)) : Except String Types.Layout :=
  validateFabHashLayoutWithLimit Types.defaultLimits.maxExpandedNodes environment type values

/-- Validate the mixed-FAB subset accepted by persistent and transient
commitments, including single-leaf roots. -/
def validateFabCommitLayout (environment : Types.CompositeEnv) (type : Types.CompositeType)
    (values : List (Sigma Expr)) : Except String Types.Layout :=
  validateFabHashLayoutUsing Types.defaultLimits.maxExpandedNodes
    fabCommitHashLayoutFields environment type values

def validateTransientFabHashFields (environment : Types.CompositeEnv) (type : Types.CompositeType)
    (values : List (Sigma Expr)) : Except String (List (String × Types.Layout)) := do
  let checked ← (Types.checkedExpansion Types.defaultLimits environment type).mapError (·.message)
  let fields ← transientFabHashLayoutFields checked.value
  unless values.length == fields.length do
    throw "transient FAB value count differs from its layout"
  unless fabHashEncodedFieldCount fields ≤ Types.maxCryptoOperands do
    throw s!"transient_hash input count exceeds the maximum of {Types.maxCryptoOperands}"
  validateFabHashFields fields values
  pure fields

structure Input where
  name : String
  ty : Ty
  visibility : Visibility
  span : SourceSpan := {}
  deriving Repr

/-- Public bytes use FAB chunks in high-to-low order. -/
def Input.byteProjectionIdentifiers (name : String) (length : Nat) : List String :=
  if length == 32 then
    [s!"_noctium_bytes32_{name}_high", s!"_noctium_bytes32_{name}_low31"]
  else
    (List.range ((length + 30) / 31)).map fun index => s!"_noctium_bytes_{name}_{index}"

def Input.packedBytes (input : Input) (length : Nat) : Bool :=
  input.visibility == .«public» || length > maxBytewiseInputLength

def Input.nativeIdentifiers (input : Input) : List String :=
  match input.ty with
  | .bytes length =>
    if input.packedBytes length then
      (Input.byteProjectionIdentifiers input.name length).map fun name => "%input_" ++ name
    else (List.range length).map fun index =>
      s!"%input_{input.name}_byte_{index}"
  | .jubjubPoint => [s!"%input_{input.name}_x", s!"%input_{input.name}_y"]
  | .foreign _ => ["%input_" ++ input.name]
  | .opaqueBytes => ["%input_" ++ input.name]
  | .opaqueString => ["%input_" ++ input.name]
  | _ => ["%input_" ++ input.name]

/-- Committed byte arguments use FAB high-to-low chunks, as returns do. -/
def Input.callArgumentIdentifiers (input : Input) : List String :=
  match input.ty with
  | .bytes length => (List.range ((length + 30) / 31)).map fun index =>
      s!"%input_{input.name}_call_chunk_{index}"
  | _ => input.nativeIdentifiers

/-- Reserved Native projections used by the public transcript prologue.
These names never replace the typed source alias. -/
def Input.publicProjectionIdentifiers (input : Input) : List String :=
  if input.visibility != .«public» then [] else
  match input.ty with
  | .bytes length => Input.byteProjectionIdentifiers input.name length
  | .jubjubScalar => [s!"_noctium_jubjub_scalar_{input.name}"]
  | .jubjubPoint => [s!"_noctium_jubjub_point_{input.name}_0",
      s!"_noctium_jubjub_point_{input.name}_1"]
  | .foreign kind => (List.range kind.encodedFieldCount).map fun index =>
      s!"_noctium_foreign_{input.name}_{index}"
  | _ => []

structure Output where
  name : String
  ty : Ty
  value : Expr ty
  span : SourceSpan := {}
  deriving Repr

/-- The scalar and fixed-byte layouts committed by the call ABI. -/
def Expr.nativeCallFields : Expr ty → List (Expr .native) :=
  match ty with
  | .native => fun value => [value]
  | .bool => fun value => [.cast .native value]
  | .uint _ => fun value => [.cast .native value]
  | .bytes length => fun value =>
    (List.range ((length + 30) / 31)).map fun index => .bytesField value index
  | .jubjubScalar => fun value => [.jubjubScalarToNative value]
  | .jubjubPoint => fun value => [.jubjubCoordinate value 0, .jubjubCoordinate value 1]
  | .foreign kind => fun value =>
    (List.range kind.encodedFieldCount).map fun index => .foreignEncodedField value index
  | .opaqueBytes => fun value => [.opaqueBytesProjection value]
  | .opaqueString => fun value => [.opaqueStringProjection value]

def Output.nativeReturnFields (output : Output) : Except String (List (Expr .native)) :=
  pure (output.value.nativeCallFields)

def Output.nativeReturnFieldCount (output : Output) : Nat := output.ty.nativeCallFieldCount

def maxEntrypointReturnFields : Nat := 256

private def fabChunkWidths (length : Nat) : List Nat := Id.run do
  if length == 0 then return []
  let count := (length + 30) / 31
  let highWidth := length - 31 * (count - 1)
  return highWidth :: List.replicate (count - 1) 31

private partial def layoutByteRanges (layout : Types.Layout) (offset : Nat := 0) :
    List (Nat × Nat) :=
  match layout with
  | .bytes length .byteField => if length == 0 then [] else [(offset, length)]
  | .tuple items => Id.run do
      let mut current := offset
      let mut ranges := []
      for item in items do
        ranges := ranges ++ layoutByteRanges item current
        current := current + item.leafCount
      return ranges
  | .structure _ fields => Id.run do
      let mut current := offset
      let mut ranges := []
      for (_, field) in fields do
        ranges := ranges ++ layoutByteRanges field current
        current := current + field.leafCount
      return ranges
  | .vector length element => Id.run do
      let mut current := offset
      let mut ranges := []
      for _ in [0:length] do
        ranges := ranges ++ layoutByteRanges element current
        current := current + element.leafCount
      return ranges
  | _ => []

private partial def layoutReturnFieldTypes (layout : Types.Layout) : List Ty :=
  match layout with
  | .opaque type => [type]
  | .tuple items => items.flatMap layoutReturnFieldTypes
  | .structure _ fields => fields.flatMap (layoutReturnFieldTypes ∘ Prod.snd)
  | .vector length element => (List.replicate length (layoutReturnFieldTypes element)).flatten
  | _ => List.replicate layout.leafCount .native

/-- A nominal UInt identity attached to one checked leaf of a composite return view. -/
structure NominalUIntReturnField where
  path : List String
  nominalUInt : NominalUIntType
  deriving Repr, BEq, DecidableEq

/-- One logical fixed-byte field represented by checked FAB Native chunks in a
composite return. Chunk widths are ordered high chunk first, matching the
public Native return field order. -/
structure PackedBytesReturnField where
  leafOffset : Nat
  byteLength : Nat
  fields : List String
  chunkWidths : List Nat
  deriving Repr, BEq, DecidableEq

structure ReturnView where
  name : String
  environment : Types.CompositeEnv
  type : Types.CompositeType
  fields : List String
  /-- Source-only nominal UInt identities keyed by logical composite field path.
  The aggregate schema and Native return leaves keep their existing wire types. -/
  nominalUIntFields : List NominalUIntReturnField := []
  /-- Opt-in packed FAB byte fields. Unlisted logical leaves use one Native
  field each, preserving the original return-view encoding. -/
  packedBytesFields : List PackedBytesReturnField := []
  deriving Repr

def ReturnView.physicalFieldCount (view : ReturnView) (logicalLeaves : Nat) : Nat :=
  logicalLeaves - view.packedBytesFields.foldl
    (fun reduction field => reduction + field.byteLength - field.fields.length) 0

structure CallInputView where
  name : String
  fields : List (String × Ty)
  deriving Repr

/-- Recursive ledger value descriptions. Scalar leaves use the existing typed
scalar surface. Maps retain their key type and recursively describe values. -/
inductive LedgerValueType where
  | scalar (ty : Ty)
  | map (keyTy : Ty) (value : LedgerValueType)
  | set (keyTy : Ty)
  /-- A root Set keyed by one checked flat typed record. Field order and types
  come from the shared record layout. Nested paths still use scalar PathKeys. -/
  | recordSet (environment : Types.CompositeEnv) (type : Types.CompositeType)
  /-- A Map keyed by one checked flat typed record, with scalar values. -/
  | recordMapKey (environment : Types.CompositeEnv) (type : Types.CompositeType) (valueTy : Ty)
  /-- A root Map keyed by one checked flat typed record, with checked flat
  record values. -/
  | recordMapComposite (keyEnvironment : Types.CompositeEnv) (keyType : Types.CompositeType)
      (valueEnvironment : Types.CompositeEnv) (valueType : Types.CompositeType)
  /-- The fixed QualifiedShieldedCoinInfo Set key stays on its specialized
  native coin operations, separate from ordinary typed record Set keys. -/
  | shieldedCoinSet (environment : Types.CompositeEnv) (type : Types.CompositeType)
  | composite (environment : Types.CompositeEnv) (type : Types.CompositeType)
  | list (environment : Types.CompositeEnv) (type : Types.CompositeType)
  | counter
  | merkleTree (depth : Nat) (historic : Bool)
  deriving Repr, BEq, DecidableEq

def LedgerValueType.merkleTreeConfig? : LedgerValueType → Option (Nat × Bool)
  | .merkleTree depth historic => some (depth, historic)
  | _ => none

/-- A typed dynamic key in a nested ledger path. -/
inductive PathKey where
  | mk (ty : Ty) (value : Expr ty)
  deriving Repr

def PathKey.ty : PathKey → Ty
  | .mk ty _ => ty

/-- Resolve a complete source key path against a recursive map schema. -/
def LedgerValueType.resolvePath (schema : LedgerValueType) : List PathKey →
    Except String LedgerValueType
  | [] => pure schema
  | .mk keyTy _ :: rest => do
    match schema with
    | .scalar _ => throw "nested map path continues through a scalar value"
    | .counter => throw "nested map path continues through a Counter value"
    | .map expected value =>
      unless keyTy == expected do throw "nested map key type mismatch"
      value.resolvePath rest
    | .set _ => throw "set members have no readable value"
    | .recordSet .. => throw "record Set members have no readable value"
    | .recordMapKey .. => throw "record Map values are scalar and have no nested path"
    | .recordMapComposite .. => throw "record Map values are composite and have no nested path"
    | .shieldedCoinSet .. => throw "qualified shielded coin Set members have no readable value"
    | .composite .. => throw "nested map path continues through a composite value"
    | .list .. => throw "nested map path continues through a list value"
    | .merkleTree .. => throw "nested map path continues through a MerkleTree value"

def LedgerValueType.merkleTreePathConfig (schema : LedgerValueType)
    (keys : List PathKey) : Except String (Nat × Bool) := do
  if keys.isEmpty then throw "nested MerkleTree path requires at least one map key"
  if keys.length > 12 then throw "nested MerkleTree path supports at most 12 map keys"
  let selected ← schema.resolvePath keys
  let some config := selected.merkleTreeConfig?
    | throw "nested path does not select a MerkleTree"
  let (depth, _) := config
  unless 2 ≤ depth && depth ≤ 32 do throw "MerkleTree depth must be between 2 and 32"
  pure config

def LedgerValueType.counterPath (schema : LedgerValueType) (keys : List PathKey) :
    Except String Unit := do
  if keys.length > 14 then throw "counter path exceeds the native insertion depth"
  if keys.isEmpty then
    unless schema == .counter do throw "counter operation requires a Counter value"
  else
    let .counter ← schema.resolvePath keys
      | throw "counter path must select a Counter value"

def LedgerValueType.collectionKey? : LedgerValueType → Option Ty
  | .map ty _ | .set ty => some ty
  | _ => none

/-- Whole-collection operations such as size, emptiness, and reset
need no entry key, including for root record Sets and record-key Maps. -/
def LedgerValueType.isCollection : LedgerValueType → Bool
  | .map .. | .set _ | .recordSet .. | .recordMapKey .. | .recordMapComposite .. => true
  | _ => false

/-- The final key addresses an entry in the selected parent map or set. -/
def LedgerValueType.entryParent (schema : LedgerValueType) (keys : List PathKey) :
    Except String LedgerValueType := do
  let some key := keys.getLast? | throw "map or set operation requires a key"
  if keys.length > 14 then throw "map or set path exceeds the native insertion depth"
  let parent ← schema.resolvePath (keys.take (keys.length - 1))
  let some expected := parent.collectionKey? | throw "entry path must select a map or set"
  unless key.ty == expected do throw "map or set key type mismatch"
  pure parent

/-- A removal path names the complete entry path in a map or set. -/
def LedgerValueType.removalPath (schema : LedgerValueType) (keys : List PathKey) :
    Except String Unit := do
  discard (schema.entryParent keys)

private def checkedNativeRecord (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except String (Types.CheckedLayout Types.defaultLimits) := do
  let checked ← (Types.checkedExpansion Types.defaultLimits environment type).mapError (·.message)
  unless checked.expandedLeaves > 0 && checked.value.nativeFieldOnly do
    throw "ledger composite values must contain one or more Native fields only"
  pure checked

def LedgerValueType.recordFields (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except String (List (String × Ty)) := do
  match checkedNativeRecord environment type with
  | .ok checked => do
    let rec names : Nat → Types.Layout → Except String (List String)
      | 0, _ => throw "composite leaf name traversal exhausted checked fuel"
      | fuel + 1, layout => do
        match layout with
        | .scalar .nativeField => pure ["value"]
        | .tuple items =>
          pure (← items.zipIdx.mapM fun (item, index) => do
            pure ((← names fuel item).map fun name => s!"{index}_{name}")).flatten
        | .structure _ fields =>
          pure (← fields.mapM fun (field, item) => do
            pure ((← names fuel item).map fun name =>
              if name == "value" then field else s!"{field}_{name}")).flatten
        | .vector length element =>
          pure (← (List.range length).mapM fun index => do
            pure ((← names fuel element).map fun name => s!"{index}_{name}")).flatten
        | _ => throw "ledger composite values must contain Native fields only"
    let result ← names (checked.layoutNodes + 1) checked.value
    unless result.length == checked.expandedLeaves do throw "composite leaf name count mismatch"
    unless result.eraseDups.length == result.length do throw "duplicate composite leaf name"
    pure (result.map fun name => (name, .native))
  | .error nativeError => do
    let .structure id := type | throw nativeError
    let some declaration := environment.structures.find? (·.id == id)
      | throw nativeError
    unless !declaration.fields.isEmpty do throw "ledger records must contain at least one field"
    let fields ← declaration.fields.mapM fun field => do
      match field.type with
      | .scalar .native => pure (field.name, Ty.native)
      | .scalar (.bytes 32) => pure (field.name, Ty.bytes 32)
      | .scalar .jubjubPoint => pure (field.name, Ty.jubjubPoint)
      | _ => throw "mixed ledger records must be flat Native, Bytes32, or JubjubPoint fields"
    let referencedByOtherStruct := environment.structures.any fun existing =>
      existing.id != id && existing.fields.any fun field =>
        field.type.referencedIds.contains id
    let referencedByEnum := environment.enumerations.any fun enumeration =>
      enumeration.variants.any fun variant => variant.fields.any fun field =>
        field.type.referencedIds.contains id
    unless !referencedByOtherStruct && !referencedByEnum do
      throw "mixed ledger records cannot be nested in other composite declarations"
    -- Normalize only the requested leaf record for the existing bounded layout checker.
    let structures := environment.structures.map fun existing =>
      if existing.id == id then
        {existing with fields := existing.fields.map fun field =>
          match field.type with
          | .scalar (.bytes 32) | .scalar .jubjubPoint =>
            {field with type := .scalar .native}
          | _ => field}
      else existing
    let normalized : Types.CompositeEnv := {environment with structures}
    let checked ← (Types.checkedExpansion Types.defaultLimits normalized type).mapError (·.message)
    unless checked.value.nativeFieldOnly && checked.expandedLeaves == fields.length do
      throw "mixed ledger record layout does not match its flat field declaration"
    pure fields

/-- Composite layouts encode fixed bytes as a byte sequence. Root Cell source
records keep fixed bytes as scalar `Ty` fields, so normalize only the temporary
schema environment used by the checked layout compiler. Named declarations,
field order, and each byte width remain intact. -/
def LedgerValueType.cellRecordSchemaEnvironment
    (environment : Types.CompositeEnv) : Types.CompositeEnv := Id.run do
  let normalizeField (field : Types.Field) : Types.Field :=
    match field.type with
    | .scalar (.bytes length) => {field with type := .bytes length}
    | _ => field
  let structures := environment.structures.map fun declaration =>
    {declaration with fields := declaration.fields.map normalizeField}
  return {environment with structures}

/-- Describe a flat typed root Cell record after the generic checked Native
record path. The List element path uses a narrower byte-width policy, and
nested Map records keep their existing recordFields rules. -/
private def flatTypedRecordFields (environment : Types.CompositeEnv)
    (type : Types.CompositeType) (allowFixedBytes : Bool) : Except String (List (String × Ty)) := do
  let .structure id := type | throw "typed ledger records must be named structures"
  let some declaration := environment.structures.find? (·.id == id)
    | throw "typed ledger record declaration is missing"
  unless !declaration.fields.isEmpty do throw "typed ledger records must contain at least one field"
  let fields ← declaration.fields.mapM fun field => do
    match field.type with
    | .scalar .native => pure (field.name, Ty.native)
    | .scalar .bool => pure (field.name, Ty.bool)
    | .scalar (.uint maximum) => do
      ScalarPolicy.validate (.uint maximum)
      pure (field.name, .uint maximum)
    | .scalar (.bytes 32) => pure (field.name, Ty.bytes 32)
    | .scalar (.bytes length) | .bytes length => do
      unless allowFixedBytes do
        throw "typed ledger records must be flat Native, Bool, UInt, Bytes32, or JubjubPoint fields"
      unless length ≤ maxByteOperationLength do
        throw s!"byte string length exceeds the maximum of {maxByteOperationLength}"
      pure (field.name, .bytes length)
    | .scalar .jubjubPoint => pure (field.name, Ty.jubjubPoint)
    | _ => throw "typed ledger records must be flat Native, Bool, UInt, fixed Bytes, or JubjubPoint fields"
  let referencedByOtherStruct := environment.structures.any fun existing =>
    existing.id != id && existing.fields.any fun field =>
      field.type.referencedIds.contains id
  let referencedByEnum := environment.enumerations.any fun enumeration =>
    enumeration.variants.any fun variant => variant.fields.any fun field =>
      field.type.referencedIds.contains id
  unless !referencedByOtherStruct && !referencedByEnum do
    throw "typed ledger records cannot be nested in other composite declarations"
  -- Validate the bounded layout while treating each supported ledger field as
  -- one host field. Fixed Bytes and JubjubPoint retain their typed codecs below.
  let normalized : Types.CompositeEnv := {environment with structures := environment.structures.map fun existing =>
    if existing.id == id then
      {existing with fields := existing.fields.map fun field =>
        {field with type := .scalar .native}}
    else existing}
  let checked ← (Types.checkedExpansion Types.defaultLimits normalized type).mapError (·.message)
  unless checked.value.nativeFieldOnly && checked.expandedLeaves == fields.length do
    throw "typed ledger record layout does not match its flat field declaration"
  pure fields

/-- Describe a checked root Cell record with one nested structure level. Nested
fields keep their source paths while the ledger uses underscore-joined names. -/
private def nestedCellRecordFieldPaths (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except String (List (List String × String × Ty)) := do
  let .structure id := type | throw "nested root Cell records must be named structures"
  let some declaration := environment.structures.find? (·.id == id)
    | throw "typed ledger record declaration is missing"
  unless !declaration.fields.isEmpty do throw "typed ledger records must contain at least one field"
  unless declaration.fields.any (fun field => match field.type with
      | .structure _ => true
      | _ => false) do
    throw "nested root Cell record path requires a nested structure"
  let schemaEnvironment := LedgerValueType.cellRecordSchemaEnvironment environment
  let checked ← (Types.checkedExpansion Types.defaultLimits schemaEnvironment type).mapError (·.message)
  let scalarTy (field : Types.Field) : Except String Ty := do
    match field.type with
    | .scalar .native => pure .native
    | .scalar .bool => pure .bool
    | .scalar (.uint maximum) => do
      ScalarPolicy.validate (.uint maximum)
      pure (.uint maximum)
    | .scalar (.bytes length) | .bytes length => do
      unless length ≤ maxByteOperationLength do
        throw s!"byte string length exceeds the maximum of {maxByteOperationLength}"
      pure (.bytes length)
    | _ => throw "nested root Cell fields must be Native, Bool, UInt, or fixed Bytes"
  let groups ← declaration.fields.mapM fun field => do
    match field.type with
    | .structure childId => do
      let some child := environment.structures.find? (·.id == childId)
        | throw s!"nested root Cell record declaration '{childId}' is missing"
      unless !child.fields.isEmpty do throw "nested root Cell records must contain at least one field"
      child.fields.mapM fun nestedField => do
        let ty ← scalarTy nestedField
        pure ([field.name, nestedField.name], s!"{field.name}_{nestedField.name}", ty)
    | _ => do
      let ty ← scalarTy field
      pure [([field.name], field.name, ty)]
  let fields := groups.flatten
  let names := fields.map (fun (_, name, _) => name)
  unless names.eraseDups.length == names.length do
    throw "nested root Cell fields produce duplicate physical names"
  let expectedLeaves := fields.foldl (fun total (_, _, ty) =>
    total + match ty with
      | .bytes length => length
      | _ => 1) 0
  unless checked.expandedLeaves == expectedLeaves do
    throw "root Cell leaf count does not match its checked schema"
  pure fields

def LedgerValueType.shieldedCoinRecordFields (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except String (List (String × Ty)) := do
  let .structure id := type | throw "shielded coin map value must be a named flat record"
  let some declaration := environment.structures.find? (·.id == id)
    | throw "shielded coin map record declaration is missing"
  let shape := declaration.fields.map fun field => (field.name, field.type)
  unless shape == [
      ("nonce", .scalar (.bytes 32)), ("color", .scalar (.bytes 32)),
      ("value", .scalar (.uint (2 ^ 128 - 1))),
      ("mtIndex", .scalar (.uint (2 ^ 64 - 1)))] do
    throw "shielded coin map record must be flat nonce: Bytes32, color: Bytes32, value: UInt128, mtIndex: UInt64"
  pure [("nonce", .bytes 32), ("color", .bytes 32),
    ("value", .uint (2 ^ 128 - 1)), ("mtIndex", .uint (2 ^ 64 - 1))]

/-- Describe a root composite Cell as flattened typed ledger fields. -/
def LedgerValueType.cellRecordFields (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except String (List (String × Ty)) := do
  match LedgerValueType.recordFields environment type with
  | .ok fields => pure fields
  | .error _ => match LedgerValueType.shieldedCoinRecordFields environment type with
    | .ok fields => pure fields
    | .error _ => do
      let hasNested : Bool := match type with
        | .structure id =>
          (environment.structures.find? (fun item : Types.StructDecl => item.id == id)).any
            fun declaration : Types.StructDecl =>
              declaration.fields.any fun field : Types.Field => match field.type with
                | .structure _ => true
                | _ => false
        | _ => false
      if hasNested then
        pure ((← nestedCellRecordFieldPaths environment type).map fun (_, name, ty) =>
          (name, ty))
      else flatTypedRecordFields environment type true

/-- Read the narrower ledger record layout used by Lists. Qualified coin
records retain their schema-specific fields for transcript alignment. -/
def LedgerValueType.ledgerRecordFields (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except String (List (String × Ty)) :=
  match LedgerValueType.shieldedCoinRecordFields environment type with
  | .ok fields => pure fields
  | .error _ => match LedgerValueType.recordFields environment type with
    | .ok fields => pure fields
    | .error _ => flatTypedRecordFields environment type false

/-- Write the narrower ledger record layout. Qualified coin records keep their
specialized write effects. -/
def LedgerValueType.ledgerRecordWriteFields (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except String (List (String × Ty)) :=
  match LedgerValueType.shieldedCoinRecordFields environment type with
    | .ok _ => .error "shielded coin records require their specialized write effect"
    | .error _ => LedgerValueType.ledgerRecordFields environment type

/-- Ordinary Map record values accept fixed Bytes fields. -/
def LedgerValueType.mapRecordFields (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except String (List (String × Ty)) := do
  match LedgerValueType.ledgerRecordFields environment type with
  | .ok fields => pure fields
  | .error _ => flatTypedRecordFields environment type true

/-- Map record writes accept fixed Bytes while preserving qualified coin
records' specialized write boundary. -/
def LedgerValueType.mapRecordWriteFields (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except String (List (String × Ty)) := do
  match LedgerValueType.shieldedCoinRecordFields environment type with
  | .ok _ => throw "shielded coin records require their specialized write effect"
  | .error _ => LedgerValueType.mapRecordFields environment type

/-- Record Set keys retain checked Native vector layouts. Flat typed keys also
accept fixed Bytes widths. Root record Maps reuse this key policy, while nested
record Map keys keep their narrower policy. -/
def LedgerValueType.recordSetKeyFields (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except String (List (String × Ty)) := do
  match LedgerValueType.shieldedCoinRecordFields environment type with
  | .ok _ => throw "shielded coin records require their specialized write effect"
  | .error _ => match type with
    | .vector _ (.scalar .native) => LedgerValueType.recordFields environment type
    | _ => flatTypedRecordFields environment type true

/-- Ordinary record-key Maps use the same flat fixed-byte layouts as record
Sets. -/
def LedgerValueType.recordMapKeyFields (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except String (List (String × Ty)) :=
  LedgerValueType.recordSetKeyFields environment type

/-- Reserve room for the record key and value when inserting through a scalar
Map path. The native insertion depth must be less than sixteen. -/
def LedgerValueType.recordMapKeyFieldsAtDepth (environment : Types.CompositeEnv)
    (type : Types.CompositeType) (mapDepth : Nat) : Except String (List (String × Ty)) :=
  if mapDepth ≤ 13 then LedgerValueType.recordMapKeyFields environment type
  else .error "record Map parent path exceeds the native insertion depth"

/-- Ordinary root Cell writes accept checked Native and typed flat records,
including fixed Bytes widths. Qualified coin records keep specialized writes. -/
def LedgerValueType.cellWriteRecordFields (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except String (List (String × Ty)) :=
  match LedgerValueType.shieldedCoinRecordFields environment type with
  | .ok _ => .error "shielded coin Cells require their specialized write effect"
  | .error _ => LedgerValueType.cellRecordFields environment type

private def listRecordFields (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except String (List (String × Ty)) :=
  LedgerValueType.ledgerRecordFields environment type

/-- Describe each leaf in a checked List record. The first component records
its nested field path. The second gives the unique physical field name used by
the ledger List ABI. -/
def LedgerValueType.listElementFieldPaths (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except String (List (List String × String × Ty)) := do
  let flatPaths := do
    let fields ← listRecordFields environment type
    pure (fields.map fun (name, ty) => ([name], name, ty))
  match type with
  | .scalar ty => pure [(["value"], "value", ty)]
  | .structure id => do
    let some declaration := environment.structures.find? (·.id == id)
      | throw s!"List record declaration '{id}' is missing"
    let isNested := declaration.fields.any fun field =>
      match field.type with
      | .structure _ => true
      | _ => false
    if !isNested then flatPaths
    else do
      let checked ← (Types.checkedExpansion Types.defaultLimits environment type).mapError (·.message)
      let scalarTy (fieldType : Types.CompositeType) : Except String Ty := do
        match fieldType with
        | .scalar .native => pure Ty.native
        | .scalar .bool => pure Ty.bool
        | .scalar (.uint maximum) => do
          ScalarPolicy.validate (.uint maximum)
          pure (.uint maximum)
        | .scalar _ => throw "nested List record fields must be Native, Bool, or bounded UInt"
        | _ => throw "nested List records support one nested level"
      let groups ← declaration.fields.mapM fun field => do
        match field.type with
        | .scalar _ => do
          let ty ← scalarTy field.type
          pure [([field.name], field.name, ty)]
        | .structure childId => do
          let some child := environment.structures.find? (·.id == childId)
            | throw s!"nested List record declaration '{childId}' is missing"
          unless !child.fields.isEmpty do
            throw "nested List records must contain at least one field"
          child.fields.mapM fun nestedField => do
            let ty ← scalarTy nestedField.type
            pure ([field.name, nestedField.name],
              s!"{field.name}_{nestedField.name}", ty)
        | _ => throw "nested List records support one nested level"
      let fields := groups.flatten
      let names := fields.map (fun (_, name, _) => name)
      unless names.eraseDups.length == names.length do
        throw "nested List record fields produce duplicate physical names"
      unless checked.expandedLeaves == fields.length do
        throw "List record leaf count does not match its checked schema"
      pure fields
  | _ => flatPaths

/-- Describe a List element as its typed scalar value or as the flattened leaves
of its checked record representation. -/
def LedgerValueType.listElementFields (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except String (List (String × Ty)) := do
  return (← LedgerValueType.listElementFieldPaths environment type).map fun (_, name, ty) =>
    (name, ty)

def LedgerValueType.listPath (schema : LedgerValueType) (keys : List PathKey) :
    Except String (Types.CompositeEnv × Types.CompositeType × List (String × Ty)) := do
  if keys.length > 13 then throw "list path exceeds the native insertion depth"
  let .list environment type ← schema.resolvePath keys
    | throw "list operation path must select a List value"
  let fields ← LedgerValueType.listElementFields environment type
  pure (environment, type, fields)

def LedgerValueType.compositeSchema (schema : LedgerValueType) :
    Except String (Types.CompositeEnv × Types.CompositeType × List (String × Ty)) :=
  match schema with
  | .composite environment type => do
    let fields ← LedgerValueType.ledgerRecordFields environment type
    pure (environment, type, fields)
  | _ => .error "nested map value is not a composite record"

structure Circuit where
  name : String
  inputs : List Input := []
  outputs : List Output := []
  constraints : List (Expr .bool) := []
  span : SourceSpan := {}
  /-- Private provenance labels for declared provider/private-state input fixtures.
  These strengthen visibility and never authorize disclosure. -/
  privateOrigins : List (String × PrivateOriginKind) := []
  deriving Repr

inductive StateKind where
  | cell (valueTy : Ty)
  | map (keyTy valueTy : Ty)
  | tree (value : LedgerValueType)
  | merkleTree (depth : Nat)
  | historicMerkleTree (depth : Nat)
  /-- UTF-8 FAB state metadata. This value is host/deployment-only and never a circuit Ty. -/
  | opaqueString
  deriving Repr, BEq, DecidableEq

def StateKind.pathSchema : StateKind → Option LedgerValueType
  | .map keyTy valueTy => some (.map keyTy (.scalar valueTy))
  | .tree schema => some schema
  | _ => none

/-- Collections with a native empty deployment value. -/
def StateKind.isDefaultEmptyRoot : StateKind → Bool
  | .tree .counter | .tree (.map ..) | .tree (.set _) | .tree (.recordSet _ _) | .tree (.recordMapKey _ _ _) |
      .tree (.recordMapComposite _ _ _ _) |
      .tree (.«list» _ (.scalar _)) => true
  | _ => false

def StateKind.validateCollectionPath (kind : StateKind) (keys : List PathKey) :
    Except String Unit := do
  if keys.length >= 16 then throw "collection path exceeds the native index limit"
  let some schema := kind.pathSchema | throw "path must select a Map or Set"
  let selected ← schema.resolvePath keys
  let nestedShieldedCoinSet := match selected with
    | .shieldedCoinSet .. => 1 ≤ keys.length && keys.length ≤ 14
    | _ => false
  unless selected.isCollection || nestedShieldedCoinSet do
    throw "path must select a Map or Set"

def StateKind.merkleTreeDepth? : StateKind → Option Nat
  | .merkleTree depth | .historicMerkleTree depth => some depth
  | _ => none

def StateKind.isHistoricMerkleTree : StateKind → Bool
  | .historicMerkleTree _ => true
  | _ => false

inductive CellAlignment where
  | u128
  deriving Repr, BEq, DecidableEq

structure StateDecl where
  name : String
  kind : StateKind
  sealed : Bool := false
  span : SourceSpan := {}
  /-- Explicit ledger encoding for a direct state cell. The logical cell type
  stays unchanged; alignment selects the native ledger atom representation. -/
  cellAlignment? : Option CellAlignment := none
  deriving Repr

structure PagedOpaqueBinding where
  root : String
  pages : String
  marker : String
  deriving Repr, BEq, DecidableEq

/-- State layout for the versioned full-width OpaqueBytes continuation. Keep
the existing `PagedOpaqueBinding` as the Bytes31 V1 layout. -/
structure PagedOpaqueV2Binding where
  root : String
  pages : String
  marker : String
  owner : String
  ownerIsContract : String
  session : String
  cursor : String
  logicalLength : String
  lane0 : String
  lane1 : String
  lane2 : String
  pendingRatePresent : String
  pendingRateField : String
  rawCarry : String
  carryLength : String
  expectedRoot : String
  deriving Repr, BEq, DecidableEq

/-- Every state name reserved by a V2 OpaqueBytes continuation. -/
def PagedOpaqueV2Binding.names (binding : PagedOpaqueV2Binding) : List String :=
  [binding.root, binding.pages, binding.marker, binding.owner, binding.ownerIsContract,
    binding.session,
    binding.cursor, binding.logicalLength, binding.lane0, binding.lane1,
    binding.lane2, binding.pendingRatePresent, binding.pendingRateField,
    binding.rawCarry, binding.carryLength, binding.expectedRoot]

inductive ConstructorType where
  | scalar (ty : Ty)
  | opaqueString
  deriving Repr, BEq, DecidableEq

structure ConstructorProjection where
  name : String
  /-- Expanded checked leaf ordinal in the aggregate's declaration order. -/
  index : Nat
  type : Ty
  deriving Repr, BEq, DecidableEq

inductive ConstructorParameterType where
  | scalar (ty : Ty)
  | opaqueString
  | aggregate (environment : Types.CompositeEnv) (type : Types.CompositeType)
      (projections : List ConstructorProjection)
  deriving Repr, BEq, DecidableEq

private def constructorAggregateLayoutLeafTypes : Nat → Types.Layout → Except String (List Ty)
  | 0, _ => throw "constructor aggregate traversal exhausted checked fuel"
  | fuel + 1, layout => do
    match layout with
    | .structure _ fields =>
      pure (← fields.mapM fun (_, field) => constructorAggregateLayoutLeafTypes fuel field).flatten
    | .tuple items =>
      pure (← items.mapM (constructorAggregateLayoutLeafTypes fuel)).flatten
    | .scalar .nativeField => pure [.native]
    | .scalar .booleanField => pure [.bool]
    | .scalar (.boundedUnsignedField maximum) => pure [.uint maximum]
    | .unit | .scalar (.enumTagField _) | .scalar .byteField | .opaque _ | .curve _ |
      .vector _ _ | .bytes _ _ | .enumeration .. =>
      throw "constructor aggregate supports only nested records, tuples, Native, Bool, and UInt leaves"

namespace ConstructorParameterType

/-- Compile a named constructor record through the complete composite checker,
then return its scalar leaf types in expanded declaration order. -/
def checkedAggregateLeafTypes (environment : Types.CompositeEnv)
    (type : Types.CompositeType) :
    Except String (Types.CheckedLayout Types.defaultLimits × List Ty) := do
  let checked ← (Types.checkedExpansion Types.defaultLimits environment type).mapError (·.message)
  match checked.value with
  | .structure _ _ => pure ()
  | _ => throw "constructor aggregate parameter must be a named record"
  let leafTypes ← constructorAggregateLayoutLeafTypes
    (checked.layoutNodes + 1) checked.value
  unless leafTypes.length == checked.expandedLeaves do
    throw "constructor aggregate leaf count differs from its checked layout"
  pure (checked, leafTypes)

end ConstructorParameterType

structure ConstructorParameter where
  name : String
  type : ConstructorParameterType
  deriving Repr

inductive ConstructorValue where
  | scalar {ty : Ty} (value : Expr ty)
  | opaqueStringParameter (name : String)
  | opaqueStringLiteral (value : String)
  deriving Repr

structure ConstructorInitializer where
  state : String
  type : ConstructorType
  value : ConstructorValue
  deriving Repr

structure ConstructorMapInsert where
  state : String
  key : PathKey
  valueType : Ty
  value : Expr valueType
  deriving Repr

structure ConstructorCounterIncrement where
  state : String
  amount : Expr (.uint (2 ^ 32 - 1))
  guard : Option (Expr .bool) := none
  deriving Repr

structure ConstructorListPush where
  state : String
  valueType : Ty
  value : Expr valueType
  guard : Option (Expr .bool) := none
  deriving Repr

structure ConstructorSetInsert where
  name : String
  key : PathKey
  guard : Option (Expr .bool) := none
  deriving Repr

structure ConstructorOrderedMapInsert where
  state : String
  key : PathKey
  valueType : Ty
  value : Expr valueType
  guard : Option (Expr .bool) := none
  deriving Repr

structure ConstructorMapMemberInitializer where
  state : String
  map : String
  key : PathKey
  deriving Repr

inductive LedgerFieldExpr where
  | mk (ty : Ty) (value : Expr ty)
  deriving Repr

inductive ConstructorRecordKeyMapValue where
  | scalar (valueType : Ty) (value : Expr valueType)
  | record (valueType : Types.CompositeType) (fields : List LedgerFieldExpr)
  deriving Repr

structure ConstructorRecordKeyMapInsert where
  state : String
  fields : List LedgerFieldExpr
  value : ConstructorRecordKeyMapValue
  guard : Option (Expr .bool) := none
  deriving Repr

def LedgerFieldExpr.ty : LedgerFieldExpr → Ty
  | .mk ty _ => ty

inductive ConstructorAction where
  | mapInsert (action : ConstructorOrderedMapInsert)
  | initializeNestedMap (state : String) (owner : PathKey)
  | insertNestedScalarMap (state : String) (owner key : PathKey)
      (valueType : Ty) (value : Expr valueType)
  | initializeCellFromMapMember (action : ConstructorMapMemberInitializer)
  | initializeRecordCell (state : String) (fields : List LedgerFieldExpr)
  | insertRecordKeyMap (insertion : ConstructorRecordKeyMapInsert)
  | insertRecordMap (state : String) (key : PathKey) (fields : List LedgerFieldExpr)
      (guard : Option (Expr .bool))
  | pushRecordList (state : String) (fields : List LedgerFieldExpr) (guard : Option (Expr .bool))
  | insertRecordSet (state : String) (fields : List LedgerFieldExpr) (guard : Option (Expr .bool))
  | counterIncrement (action : ConstructorCounterIncrement)
  | initializeCellFromCounter (state counter : String)
  deriving Repr

/-- A registered standalone witness circuit evaluated before public initialization.
Only its disclosed scalar result extends the constructor environment. -/
structure ConstructorWitness where
  name : String
  type : Ty
  control : String
  deriving Repr

/-- Fresh-deployment inputs and cell values. This metadata never enters a circuit. -/
structure Constructor where
  parameters : List ConstructorParameter := []
  initializers : List ConstructorInitializer := []
  mapInserts : List ConstructorMapInsert := []
  counterIncrements : List ConstructorCounterIncrement := []
  listPushes : List ConstructorListPush := []
  setInserts : List ConstructorSetInsert := []
  actions : List ConstructorAction := []
  witness : Option ConstructorWitness := none
  deriving Repr

inductive EventFieldType where
  | bytes (length : Nat)
  | flag
  | amount

def EventFieldType.width : EventFieldType → Nat
  | .bytes length => length
  | .flag => 1
  | .amount => 16

/-- Standard log layouts for the pinned Ledger 9 event schema. -/
inductive EventKind where
  | shieldedSpend
  | shieldedReceive
  | shieldedMint
  | shieldedBurn
  | unshieldedSpend
  | unshieldedReceive
  | unshieldedMint
  | unshieldedBurn
  | paused
  | unpaused
  | misc
  deriving Repr, BEq

def EventKind.tag : EventKind → Nat
  | .shieldedSpend => 0
  | .shieldedReceive => 1
  | .shieldedMint => 2
  | .shieldedBurn => 3
  | .unshieldedSpend => 4
  | .unshieldedReceive => 5
  | .unshieldedMint => 6
  | .unshieldedBurn => 7
  | .paused => 8
  | .unpaused => 9
  | .misc => 10

private def eventAddressFields : List (String × EventFieldType) :=
  [("isUser", .flag), ("userKey", .bytes 32), ("contractAddress", .bytes 32)]

private def eventTokenFields : List (String × EventFieldType) :=
  [("domainSep", .bytes 32), ("tokenType", .bytes 32), ("amount", .amount)]

def EventKind.fields : EventKind → List (String × EventFieldType)
  | .shieldedSpend => [("nullifier", .bytes 32)]
  | .shieldedReceive =>
    [("commitment", .bytes 32), ("hasCiphertext", .flag), ("ciphertext", .bytes 512),
      ("hasContractAddress", .flag), ("contractAddress", .bytes 32)]
  | .shieldedMint =>
    [("commitment", .bytes 32), ("domainSep", .bytes 32), ("hasAmount", .flag), ("amount", .amount)]
  | .shieldedBurn => [("nullifier", .bytes 32), ("hasAmount", .flag), ("amount", .amount)]
  | .unshieldedSpend | .unshieldedReceive => eventAddressFields ++ eventTokenFields
  | .unshieldedMint => eventTokenFields
  | .unshieldedBurn => eventAddressFields ++ [("tokenType", .bytes 32), ("amount", .amount)]
  | .paused | .unpaused => []
  | .misc => [("name", .bytes 32), ("payload", .bytes 256)]

def EventKind.payloadSize (kind : EventKind) : Nat :=
  kind.fields.foldl (fun size field => size + field.2.width) 0

structure CallerBindings where
  present : String
  isContract : String
  contractAddress : String
  userAddress : String
  deriving Repr

def CallerBindings.types (names : CallerBindings) : List (String × Ty) :=
  [(names.present, .bool), (names.isContract, .bool),
    (names.contractAddress, .bytes 32), (names.userAddress, .bytes 32)]
/-- Query the starting ledger balance of either native token namespace. -/
inductive BalanceQuery where
  | exact
  | compare (less : Bool) (limit : Expr (.uint balanceMaximum))
  deriving Repr

def BalanceQuery.resultType : BalanceQuery → Ty
  | .exact => .uint balanceMaximum
  | .compare .. => .bool

inductive ShieldedClaimKind where
  | nullifier | receive | spend
  deriving Repr, BEq, DecidableEq, Inhabited

def ShieldedClaimKind.name : ShieldedClaimKind → String
  | .nullifier => "nullifier"
  | .receive => "receive"
  | .spend => "spend"

def ShieldedClaimKind.slot : ShieldedClaimKind → Nat
  | .nullifier => 0
  | .receive => 1
  | .spend => 2

/-- A staged coin and its ledger claim share one preimage. Index zero is
reserved for an immediate input. A receipt alone never writes a collection. -/
inductive ShieldedAction where
  | receive
  | input (mtIndex : Expr (.uint (2 ^ 64 - 1))) (immediate : Bool)
  | output (isContract : Expr .bool)
  deriving Repr

def ShieldedAction.kind : ShieldedAction → ShieldedClaimKind
  | .receive => .receive
  | .input .. => .nullifier
  | .output .. => .spend

def ShieldedAction.name : ShieldedAction → String
  | .receive => "receiveShielded"
  | .input .. => "spendShieldedInput"
  | .output .. => "outputShielded"

/-- The existing qualified coin reset is the only ordinary effect that may
write a qualified record without a booked coin. -/
def LedgerValueType.cellWriteEffectFields (environment : Types.CompositeEnv)
    (type : Types.CompositeType) (values : List LedgerFieldExpr) :
    Except String (List (String × Ty)) := do
  if let .ok fields := LedgerValueType.shieldedCoinRecordFields environment type then
    let [.mk (.bytes 32) (.bytes32Literal nonce), .mk (.bytes 32) (.bytes32Literal color),
        .mk (.uint _) (.uint _ 0), .mk (.uint _) (.uint _ 0)] := values
      | throw "qualified coin Cell writes require a booked coin or a zero reset"
    unless nonce == List.replicate 32 0 && color == List.replicate 32 0 do
      throw "qualified coin Cell resets require zero bytes"
    pure fields
  else LedgerValueType.cellWriteRecordFields environment type

/-- State effects are ordered transaction instructions, not circuit nodes.
A read binds a typed name for later guards/writes. Outputs are bound explicitly
by an entrypoint. The backend must bind these values into the accepted transcript. -/
inductive Effect where
  | readCell (state destination : String) (ty : Ty)
  | readPublishedOpaque (root pages destination : String)
  | readMap (state destination : String) (keyTy valueTy : Ty) (key : Expr keyTy)
  | readMember (state destination : String) (keyTy valueTy : Ty) (key : Expr keyTy)
  | readContractAddress (destination : String)
  | require (condition : Expr .bool)
  | writeCell (state : String) (ty : Ty) (value : Expr ty)
  | publishPagedOpaque (root pages : String) (raw : Expr (.bytes 31))
      (rootField : Expr .native)
  /-- Start a qualified 1 MiB OpaqueBytes upload. The effect initializes the
  selected binding's sponge and continuation metadata after authenticating the
  owner and checking the root, marker, and page Map are pristine. -/
  | beginPagedOpaqueV2 (owner session : Expr (.bytes 32))
      (logicalLength : Expr (.uint (2 ^ 64 - 1))) (expectedRoot : Expr .native)
  /-- Append one four-value 4,092-byte data page after checking the supplied
  owner/session/cursor and continuation witnesses against the current saved
  state. V2 lowering recomputes and stores the next continuation, and checks
  exact Map growth, the 1 MiB bound, and the sponge/carry transition. -/
  | stagePagedOpaqueV2 (root pages : String)
      (chunk0 chunk1 chunk2 chunk3 : Expr (.bytes 1023))
      (owner session : Expr (.bytes 32))
      (cursor logicalLength : Expr (.uint (2 ^ 64 - 1)))
      (lane0 lane1 lane2 : Expr .native)
      (pendingRatePresent : Expr .bool) (pendingRateField : Expr .native)
      (rawCarry : Expr (.bytes 30)) (carryLength : Expr (.uint 255))
      (expectedRoot : Expr .native)
  /-- Atomically store the final 1,024 logical bytes as four 256-byte chunks,
  each zero-padded to Bytes1023, check the computed root against the bound
  expected-root state, then publish the OpaqueBytes root and marker. -/
  | finalizePagedOpaqueV2 (root pages : String)
      (chunk0 chunk1 chunk2 chunk3 : Expr (.bytes 1023))
      (computedRoot : Expr .native)
  | writeMap (state : String) (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
  | requireAbsent (state : String) (keyTy : Ty) (key : Expr keyTy)
  /-- Direct-IR/direct-contract-DSL claim using the ledger's fixed contract-call
  transcript slot. The commitment is the native transient input/output hash.
  Helper and witness-statement authoring APIs do not expose this effect yet. -/
  | claimContractCall (address entryPointHash : Expr (.bytes 32)) (commitment : Expr .native)
  /-- Claim one raw Zswap digest using the ledger's fixed claim slot. -/
  | claimShielded (kind : ShieldedClaimKind) (digest : Expr (.bytes 32))
  | mintShielded (domain : Expr (.bytes 32)) (amount : Expr (.uint (2 ^ 64 - 1)))
  /-- Receive an already-funded shielded coin into a typed Bytes32-keyed tree Map,
  at its root or below one Bytes32 parent. The backend computes its commitment
  from the disclosed coin data and the contract address read from ledger context. -/
  | receiveShieldedToMap (state : String) (nonce color : Expr (.bytes 32))
      (amount : Expr (.uint (2 ^ 128 - 1))) (selfAddress : Expr (.bytes 32))
      (keys : List PathKey)
  /-- Insert a coin whose self-recipient commitment is already booked in the
  current transaction into a root qualified-record Set or one selected under
  up to fourteen Map parents. The runtime gets its index from context. -/
  | insertShieldedCoinSet (state : String) (nonce color : Expr (.bytes 32))
      (amount : Expr (.uint (2 ^ 128 - 1))) (selfAddress : Expr (.bytes 32))
      (keys : List PathKey)
  /-- Insert a transaction-booked coin for an explicit wallet or contract
  recipient into a root qualified-record Set or one selected under up to fourteen
  Map parents. The runtime gets its index from context. -/
  | insertShieldedCoinSetTo (state : String) (nonce color : Expr (.bytes 32))
      (amount : Expr (.uint (2 ^ 128 - 1))) (isContract : Expr .bool)
      (recipient : Expr (.bytes 32)) (keys : List PathKey)
  /-- Insert a transaction-booked coin under the declared Map key type.
  The selected Map supports up to fourteen parent Maps. -/
  | insertShieldedCoinMap (state : String) {keyTy : Ty} (key : Expr keyTy)
      (nonce color : Expr (.bytes 32))
      (amount : Expr (.uint (2 ^ 128 - 1))) (isContract : Expr .bool)
      (recipient : Expr (.bytes 32)) (keys : List PathKey)
  /-- Record-key form of the same booked insertion. The key fields are
  validated in declaration order against the selected Map schema. -/
  | insertShieldedCoinRecordMap (state : String) (fields : List LedgerFieldExpr)
      (nonce color : Expr (.bytes 32)) (amount : Expr (.uint (2 ^ 128 - 1)))
      (isContract : Expr .bool) (recipient : Expr (.bytes 32)) (keys : List PathKey)
  /-- Store a coin whose self-recipient commitment is already booked in the
  current transaction. The runtime obtains its Ledger index from context. -/
  | writeShieldedCoinCell (state : String) (nonce color : Expr (.bytes 32))
      (amount : Expr (.uint (2 ^ 128 - 1))) (selfAddress : Expr (.bytes 32))
  /-- Store a transaction-booked coin for an explicit wallet or contract
  recipient in a qualified coin Cell. The runtime gets its index from the
  current transaction context. -/
  | writeShieldedCoinCellTo (state : String) (nonce color : Expr (.bytes 32))
      (amount : Expr (.uint (2 ^ 128 - 1))) (isContract : Expr .bool)
      (recipient : Expr (.bytes 32))
  /-- Push a transaction-booked self-recipient shielded coin to a root List
  or a List under up to thirteen Maps. The backend obtains the coin's current
  transaction index from ledger context. -/
  | pushFrontCoin (state : String) (nonce color : Expr (.bytes 32))
      (amount : Expr (.uint (2 ^ 128 - 1))) (selfAddress : Expr (.bytes 32))
      (keys : List PathKey)
  /-- Push a transaction-booked coin for an explicit wallet or contract
  recipient to a qualified coin List under up to thirteen Maps. The
  runtime gets its index from the current transaction context. -/
  | pushFrontCoinTo (state : String) (nonce color : Expr (.bytes 32))
      (amount : Expr (.uint (2 ^ 128 - 1))) (isContract : Expr .bool)
      (recipient : Expr (.bytes 32)) (keys : List PathKey)
  /-- Spend the exact coin record read from a Bytes32-keyed tree Map entry.
  The backend derives native nullifier and output-commitment claims. -/
  | spendShieldedFromMap (state : String) (nonce color : Expr (.bytes 32))
      (amount : Expr (.uint (2 ^ 128 - 1))) (recipient selfAddress : Expr (.bytes 32))
  /-- Merge a finalized Map coin with a finalized or same-operation contract coin. -/
  | mergeShieldedFromMap (state : String)
      (nonceA colorA : Expr (.bytes 32)) (amountA : Expr (.uint (2 ^ 128 - 1)))
      (nonceB colorB : Expr (.bytes 32)) (amountB : Expr (.uint (2 ^ 128 - 1)))
      (selfAddress : Expr (.bytes 32)) (stagedInput : Bool)
  /-- Split a recorded shielded coin between one recipient output and one
  contract-owned change output. The frontend removes the old map key and then
  reuses receiveShieldedToMap to qualify and insert the change coin. -/
  | sendShieldedFromMap (state : String) (nonce color : Expr (.bytes 32))
      (inputAmount sendAmount : Expr (.uint (2 ^ 128 - 1)))
      (recipient selfAddress : Expr (.bytes 32)) (recipientIsContract : Bool)
  /-- Receive an exact shielded coin transiently at this contract and forward
  its full value to another contract. The backend derives receive, nullifier
  and contract-recipient spend commitments. This operation does not store a
  relay coin or create change. -/
  | relayShieldedImmediate (nonce color : Expr (.bytes 32))
      (amount : Expr (.uint (2 ^ 128 - 1))) (recipient selfAddress : Expr (.bytes 32))
  | mintUnshielded (domain : Expr (.bytes 32)) (amount : Expr (.uint (2 ^ 64 - 1)))
  | incUnshieldedInputs (color : Expr (.bytes 32)) (amount : Expr (.uint balanceMaximum))
      (isUnshielded : Expr .bool)
  | incUnshieldedOutputs (color : Expr (.bytes 32)) (amount : Expr (.uint balanceMaximum))
      (isUnshielded : Expr .bool)
  | claimUnshieldedCoinSpend (color : Expr (.bytes 32)) (amount : Expr (.uint balanceMaximum))
      (isUnshielded isContract : Expr .bool) (recipient : Expr (.bytes 32))
  | requireContractCaller (address : Expr (.bytes 32))
  /-- Candidate boundary for the native guaranteed and fallible transcripts. -/
  | checkpoint
  | readCaller (destinations : CallerBindings)
  | readTokenBalance (destination : String) (color : Expr (.bytes 32))
      (isUnshielded : Expr .bool) (query : BalanceQuery)
  /-- Compare the native ledger transcript's block time, in seconds, with a
  public cutoff. `before` selects the strict `<` direction; false selects `>`. -/
  | blockTimeCompare (destination : String) (before : Bool)
      (deadline : Expr (.uint (2 ^ 64 - 1)))
  | emitEvent (kind : EventKind) (payload : Expr (.bytes kind.payloadSize))
  | readPath (state destination : String) (keys : List PathKey) (valueTy : Ty)
  | memberPath (state destination : String) (keys : List PathKey)
  | memberRecordSet (state destination : String) (keys : List PathKey)
      (values : List LedgerFieldExpr)
  | readRecordMap (state destination : String) (valueTy : Ty) (values : List LedgerFieldExpr)
      (parentKeys : List PathKey)
  | readRecordMapComposite (state destination : String) (valueType : Types.CompositeType)
      (values : List LedgerFieldExpr)
      (destinations : List (String × Ty)) (parentKeys : List PathKey)
  | memberRecordMap (state destination : String) (values : List LedgerFieldExpr)
      (parentKeys : List PathKey)
  | writeRecordMap (state : String) (values : List LedgerFieldExpr)
      (valueTy : Ty) (value : Expr valueTy) (parentKeys : List PathKey)
  | writeRecordMapComposite (state : String) (valueType : Types.CompositeType)
      (keyValues : List LedgerFieldExpr)
      (valueValues : List LedgerFieldExpr) (parentKeys : List PathKey)
  | removeRecordMap (state : String) (values : List LedgerFieldExpr)
      (parentKeys : List PathKey)
  | mapIsEmpty (state destination : String) (keys : List PathKey)
  | mapSize (state destination : String) (keys : List PathKey)
  | counterRead (state destination : String) (keys : List PathKey)
  | counterLessThan (state destination : String) (keys : List PathKey)
      (threshold : Expr (.uint (2 ^ 64 - 1)))
  | counterAdjust (state : String) (keys : List PathKey) (subtract : Bool)
      (amount : Expr (.uint (2 ^ 32 - 1)))
  | counterReset (state : String) (keys : List PathKey)
  | insertPath (state : String) (keys : List PathKey) (valueTy : Ty) (value : Expr valueTy)
  | writePath (state : String) (keys : List PathKey) (valueTy : Ty) (value : Expr valueTy)
  | readCompositePath (state destination : String) (keys : List PathKey)
      (type : Types.CompositeType) (destinations : List (String × Ty))
  | writeCompositePath (state : String) (keys : List PathKey)
      (type : Types.CompositeType) (values : List LedgerFieldExpr)
  | listLength (state destination : String) (keys : List PathKey)
  | listHead (state destination : String) (keys : List PathKey)
      (type : Types.CompositeType) (destinations : List (String × Ty))
  | listPushFront (state : String) (keys : List PathKey)
      (type : Types.CompositeType) (values : List LedgerFieldExpr)
  | listPopFront (state : String) (keys : List PathKey)
  | listReset (state : String) (keys : List PathKey)
  | merkleTreeIsFull (state destination : String)
  | merkleTreeCheckRoot (state : String) (expected : Expr .native) (destination : String)
  | merkleTreeInsertHash (state : String) (hash : Expr (.bytes 32))
  | merkleTreeInsertHashIndex (state : String) (hash : Expr (.bytes 32))
      (index : Expr (.uint (2 ^ 64 - 1)))
  | merkleTreeReset (state : String)
  | merkleTreeResetHistory (state : String)
  | merkleTreeIsFullAt (state : String) (keys : List PathKey) (destination : String)
  | merkleTreeCheckRootAt (state : String) (keys : List PathKey)
      (expected : Expr .native) (destination : String)
  | merkleTreeInsertHashAt (state : String) (keys : List PathKey) (hash : Expr (.bytes 32))
  | merkleTreeInsertHashIndexAt (state : String) (keys : List PathKey)
      (hash : Expr (.bytes 32)) (index : Expr (.uint (2 ^ 64 - 1)))
  | merkleTreeResetAt (state : String) (keys : List PathKey) (depth : Nat) (historic : Bool)
      (emptyHistory : Bool := false)
  | merkleTreeResetHistoryAt (state : String) (keys : List PathKey)
  | emptyMapPath (state : String) (keys : List PathKey)
  | setInsert (state : String) (keys : List PathKey)
  | setInsertRecord (state : String) (keys : List PathKey) (values : List LedgerFieldExpr)
  | removeRecordSet (state : String) (keys : List PathKey) (values : List LedgerFieldExpr)
  | removePath (state : String) (keys : List PathKey)
  | shielded (action : ShieldedAction) (nonce color : Expr (.bytes 32))
      (amount : Expr (.uint (2 ^ 128 - 1))) (address : Expr (.bytes 32))
  deriving Repr

structure Entrypoint where
  name : String
  circuit : Circuit
  /-- Private Native circuit inputs promoted to the ledger call argument ABI.
  Names retain their order in the call's aligned input value. -/
  callInputs : List String := []
  /-- Logical arguments expanded to Native slots in the call header. -/
  callInputViews : List CallInputView := []
  effects : List Effect := []
  /-- Proof-bound public values returned with the entrypoint call. -/
  returns : List Output := []
  /-- Logical composite returns grouped from their canonical Native fields. -/
  returnViews : List ReturnView := []
  span : SourceSpan := {}
  effectSpans : List SourceSpan := []
  /-- Optional activity guards aligned with `effects`. An empty list preserves
  legacy behavior. -/
  effectGuards : List (Option (Expr .bool)) := []
  pagedBindings : List PagedOpaqueBinding := []
  /-- Versioned full-width bindings. V1 bindings remain in `pagedBindings`. -/
  pagedBindingsV2 : List PagedOpaqueV2Binding := []
  deriving Repr

/-- Selected in the explicit call order, independently of transcript declaration order. -/
def Entrypoint.callArguments (entry : Entrypoint) : List Input :=
  entry.callInputs.filterMap fun name => entry.circuit.inputs.find? (·.name == name)

def Entrypoint.effectGuardAt (entry : Entrypoint) (index : Nat) : Option (Expr .bool) :=
  (entry.effectGuards[index]?).getD none

structure Contract where
  name : String
  state : List StateDecl := []
  constructor : Option Constructor := none
  entrypoints : List Entrypoint := []
  span : SourceSpan := {}
  deriving Repr

private def constructorTypeOfValue : ConstructorValue → ConstructorType
  | .scalar (ty := ty) _ => .scalar ty
  | .opaqueStringParameter _ | .opaqueStringLiteral _ => .opaqueString


structure Capabilities where
  nativeModulus : Nat := Field.modulus
  nativeArithmetic : Bool := true
  equality : Bool := true
  select : Bool := true
  typedBoolean : Bool := false
  poseidon2 : Bool := false
  poseidonPermutationV1 : Bool := false
  persistentHash32 : Bool := false
  persistentHashVector32 : Bool := false
  persistentHashNative : Bool := false
  sha512 : Bool := false
  keccak256 : Bool := false
  bytes32Conversions : Bool := false
  hashToCurve : Bool := false
  jubjub : Bool := false
  foreignValues : Bool := false
  foreignArithmetic : Bool := false
  foreignByteConversions : Bool := false
  stateCells : Bool := false
  stateMaps : Bool := false
  deriving Repr

/-- Pure expression capabilities implemented by the pinned native crypto path. -/
def Capabilities.crypto : Capabilities := {
  typedBoolean := true, poseidon2 := true,
  persistentHash32 := true, persistentHashVector32 := true,
  persistentHashNative := true, sha512 := true, keccak256 := true,
  bytes32Conversions := true, hashToCurve := true, jubjub := true, foreignValues := true,
  foreignArithmetic := true, foreignByteConversions := true
}

/-- Source checking includes the currently implemented ledger state features. -/
def Capabilities.source : Capabilities := {
  typedBoolean := true, poseidon2 := true,
  persistentHash32 := true, persistentHashVector32 := true,
  persistentHashNative := true, sha512 := true, keccak256 := true,
  bytes32Conversions := true, hashToCurve := true, jubjub := true, foreignValues := true,
  foreignArithmetic := true, foreignByteConversions := true,
  stateCells := true, stateMaps := true
}

/-- The raw permutation is available only to the local IR 3.3 continuation. -/
def Capabilities.continuation330 : Capabilities :=
  {Capabilities.crypto with poseidonPermutationV1 := true}

def Capabilities.sourceContinuation330 : Capabilities :=
  {Capabilities.source with poseidonPermutationV1 := true}

structure Diagnostic where
  span : SourceSpan
  message : String
  deriving Repr

abbrev TypeEnv := List (String × Ty)

def Ty.validate (caps : Capabilities) (ty : Ty) : Except String Unit := do
  match ty with
  | .bytes length =>
    unless length ≤ maxBytesLength do
      throw s!"byte string length exceeds the maximum of {maxBytesLength}"
  | .opaqueBytes | .opaqueString => pure ()
  | .jubjubScalar | .jubjubPoint =>
    unless caps.jubjub do throw "target lacks qualified Jubjub support"
  | .foreign _ =>
    unless caps.foreignValues do throw "target lacks typed foreign-curve value support"
  | .native | .bool => ScalarPolicy.validate ty.scalarKind
  | .uint maximum =>
    ScalarPolicy.validate ty.scalarKind
    unless maximum < caps.nativeModulus do throw "unsigned type exceeds native representation"

def Ty.validatePublicReturn (caps : Capabilities) (ty : Ty) : Except String Unit :=
  ty.validate caps

private def Ty.validateTransport (caps : Capabilities) (ty : Ty)
    (fieldBudget : Nat) : Except String Unit := do
  ty.validate caps
  if let .bytes length := ty then
    unless bytesChunkCount length ≤ fieldBudget do
      throw "fixed byte transport exceeds the native field budget"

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
  | .uadd a b | .usub a b | .umul a b => do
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
  | .poseidonPermutationLane _ a b c => do
    unless caps.poseidonPermutationV1 do
      throw "target lacks qualified raw Poseidon permutation support"
    a.validate caps env
    b.validate caps env
    c.validate caps env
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
    | error message => simp [headValid, Bind.bind, Except.bind] at success
    | ok checked =>
      have tailValid : validateFabHashValues caps env tail = .ok () := by
        simpa [headValid, Bind.bind, Except.bind] using success
      intro item member
      rcases List.mem_cons.mp member with equal | member
      · cases equal
        exact headValid
      · exact ih tailValid item member

def PathKey.validate (caps : Capabilities) (env : TypeEnv) : PathKey → Except String Unit
  | .mk _ value => value.validate caps env

private def validateStateScalar (caps : Capabilities) (ty : Ty) : Except String Unit := do
  if ty.isOpaqueString then
    throw "OpaqueString is only supported as a root Bytes32 tree Map value"
  if let .bytes length := ty then
    unless length ≤ maxByteOperationLength do
      throw s!"byte string length exceeds the maximum of {maxByteOperationLength}"
  ty.validate caps

private def validateCellStateScalar (caps : Capabilities) (ty : Ty) : Except String Unit := do
  if ty.isOpaqueString then
    ty.validate caps
  else
    validateStateScalar caps ty

/-- Opaque keys use Compress only on paths ending in a booked coin collection. -/
def LedgerValueType.hasQualifiedCoinLeaf : LedgerValueType → Bool
  | .map _ child => child.hasQualifiedCoinLeaf
  | .composite environment type | .recordMapComposite _ _ environment type
  | .shieldedCoinSet environment type | .list environment type =>
    (LedgerValueType.shieldedCoinRecordFields environment type).isOk
  | _ => false

/-- Booked insertions rebuild the parent Maps individually, so the key does
not consume a second index in the parent path. -/
def LedgerValueType.bookedRecordMapKeyFields (schema : LedgerValueType) (depth : Nat) :
    Except String (List (String × Ty)) := do
  if depth > 14 then throw "qualified coin Map parent path exceeds fourteen Maps"
  let .recordMapComposite env ty coinEnv coinTy := schema
    | throw "expected a record-key Map with qualified coin values"
  discard (LedgerValueType.shieldedCoinRecordFields coinEnv coinTy)
  LedgerValueType.recordMapKeyFields env ty

def LedgerValueType.validate (caps : Capabilities) (schema : LedgerValueType) : Except String Unit :=
  match schema with
  | .map (.bytes 32) (.scalar .opaqueString) => Ty.validate caps .opaqueString
  | .map (.bytes 32) (.map (.bytes 32) (.scalar .opaqueString)) =>
    Ty.validate caps .opaqueString
  | .map (.bytes 32) (.map (.bytes 32) (.map (.bytes 32) (.scalar .opaqueString))) =>
    Ty.validate caps .opaqueString
  | .map (.bytes 32) (.list _ (.scalar .opaqueString)) => Ty.validate caps .opaqueString
  | .map (.bytes 32) (.map (.bytes 32) (.list _ (.scalar .opaqueString))) =>
    Ty.validate caps .opaqueString
  | _ => nested 0 schema
where
  nested : Nat → LedgerValueType → Except String Unit
    | _, .counter => pure ()
    | _, .merkleTree depth _ => do
      unless 2 ≤ depth && depth ≤ 32 do
        throw "MerkleTree depth must be between 2 and 32"
    | _, .scalar ty => validateStateScalar caps ty
    | mapDepth, .map keyTy value => do
      if keyTy.isOpaqueString && value.hasQualifiedCoinLeaf then keyTy.validate caps
      else validateStateScalar caps keyTy
      nested (mapDepth + 1) value
    | _, .set keyTy => do
      validateStateScalar caps keyTy
    | _, .recordSet environment type => do
      let fields ← LedgerValueType.recordSetKeyFields environment type
      for (_, ty) in fields do
        validateStateScalar caps ty
    | mapDepth, .recordMapKey environment type valueTy => do
      let fields ← LedgerValueType.recordMapKeyFieldsAtDepth environment type mapDepth
      for (_, ty) in fields do validateStateScalar caps ty
      validateStateScalar caps valueTy
    | mapDepth, schema@(.recordMapComposite keyEnvironment keyType valueEnvironment valueType) => do
      let keyFields ← if schema.hasQualifiedCoinLeaf then
        schema.bookedRecordMapKeyFields mapDepth
      else LedgerValueType.recordMapKeyFieldsAtDepth keyEnvironment keyType mapDepth
      let valueFields ← LedgerValueType.mapRecordFields valueEnvironment valueType
      for (_, ty) in keyFields ++ valueFields do validateStateScalar caps ty
    | _, .shieldedCoinSet environment type => do
      let fields ← LedgerValueType.shieldedCoinRecordFields environment type
      for (_, ty) in fields do
        validateStateScalar caps ty
    | mapDepth, .composite environment type => do
      let fields ← if mapDepth > 0 then
        LedgerValueType.mapRecordFields environment type
      else LedgerValueType.ledgerRecordFields environment type
      for (_, ty) in fields do
        validateStateScalar caps ty
    | _, .list environment type => do
      let fields ← LedgerValueType.listElementFields environment type
      for (_, ty) in fields do
        validateStateScalar caps ty

/-- Validate a root tree value. Opaque strings use the root List exception or
one of the specifically supported Bytes32 Map leaf schemas. -/
def LedgerValueType.validateCellRoot (caps : Capabilities)
    (schema : LedgerValueType) : Except String Unit := do
  match schema with
  | .list _ (.scalar .opaqueString) => Ty.validate caps .opaqueString
  | .composite environment type => do
    let fields ← LedgerValueType.cellRecordFields environment type
    for (_, ty) in fields do
      validateStateScalar caps ty
  | _ => LedgerValueType.validate caps schema

private def resolveTreeState (decls : List StateDecl) (state : String)
    (keys : List PathKey) : Except String LedgerValueType := do
  let some decl := decls.find? (·.name == state) | throw s!"unknown tree state '{state}'"
  let .tree schema := decl.kind | throw s!"state '{state}' is not a recursive map"
  if keys.isEmpty then throw "nested map path must contain at least one key"
  if keys.length > 14 then throw "nested map path exceeds the native insertion depth"
  schema.resolvePath keys

private def resolveRecordSetFields (decls : List StateDecl) (state : String)
    (keys : List PathKey) (values : List LedgerFieldExpr) : Except String (List (String × Ty)) := do
  let some declaration := decls.find? (·.name == state)
    | throw s!"unknown record Set '{state}'"
  let .tree schema := declaration.kind
    | throw s!"state '{state}' is not a recursive map"
  if keys.length > 13 then throw "record Set path exceeds the native insertion depth"
  let selected ← if keys.isEmpty then pure schema else schema.resolvePath keys
  let .recordSet environment type := selected
    | throw s!"path does not select a typed record Set in '{state}'"
  let fields ← LedgerValueType.recordSetKeyFields environment type
  unless fields.map Prod.snd == values.map LedgerFieldExpr.ty do
    throw "record Set key field type mismatch"
  pure fields

private def resolveRecordMapSchema (decls : List StateDecl) (state : String)
    (parentKeys : List PathKey) : Except String LedgerValueType := do
  let some declaration := decls.find? (·.name == state)
    | throw s!"unknown record-key Map '{state}'"
  let .tree schema := declaration.kind
    | throw s!"state '{state}' is not a recursive map"
  if parentKeys.length > 13 then throw "record Map parent path exceeds the native insertion depth"
  schema.resolvePath parentKeys

private def resolveRecordMap (decls : List StateDecl) (state : String)
    (values : List LedgerFieldExpr) (parentKeys : List PathKey) :
    Except String (Types.CompositeEnv × List (String × Ty) × Ty) := do
  let .recordMapKey environment type valueTy ← resolveRecordMapSchema decls state parentKeys
    | throw s!"path does not select a scalar-valued record-key Map in '{state}'"
  let fields ← LedgerValueType.recordMapKeyFieldsAtDepth environment type parentKeys.length
  unless fields.map Prod.snd == values.map LedgerFieldExpr.ty do
    throw "record Map key field type mismatch"
  pure (environment, fields, valueTy)

private def resolveAnyRecordMapKeyFields (decls : List StateDecl) (state : String)
    (values : List LedgerFieldExpr) (parentKeys : List PathKey) :
    Except String (List (String × Ty)) := do
  let selected ← resolveRecordMapSchema decls state parentKeys
  let fields ← match selected with
    | .recordMapKey environment type _ | .recordMapComposite environment type _ _ =>
      LedgerValueType.recordMapKeyFieldsAtDepth environment type parentKeys.length
    | _ => throw s!"path does not select a record-key Map in '{state}'"
  unless fields.map Prod.snd == values.map LedgerFieldExpr.ty do
    throw "record Map key field type mismatch"
  pure fields

private def resolveRecordMapCompositeKey (decls : List StateDecl) (state : String)
    (values : List LedgerFieldExpr) (parentKeys : List PathKey) :
    Except String (Types.CompositeEnv × Types.CompositeType × List (String × Ty)) := do
  let selected ← resolveRecordMapSchema decls state parentKeys
  let .recordMapComposite environment type _ _ := selected
    | throw s!"path does not select a composite-valued record-key Map in '{state}'"
  let fields ← LedgerValueType.recordMapKeyFieldsAtDepth environment type parentKeys.length
  unless fields.map Prod.snd == values.map LedgerFieldExpr.ty do
    throw "record Map key field type mismatch"
  pure (environment, type, fields)

private def resolveRecordMapCompositeValue (decls : List StateDecl) (state : String)
    (parentKeys : List PathKey) :
    Except String (Types.CompositeEnv × Types.CompositeType × List (String × Ty)) := do
  let selected ← resolveRecordMapSchema decls state parentKeys
  let .recordMapComposite _ _ environment type := selected
    | throw s!"path does not select a composite-valued record-key Map in '{state}'"
  let fields ← LedgerValueType.mapRecordWriteFields environment type
  pure (environment, type, fields)

private def resolveMerkleTreePath (decls : List StateDecl) (state : String)
    (keys : List PathKey) : Except String (Nat × Bool) := do
  let some decl := decls.find? (·.name == state) | throw s!"unknown MerkleTree state '{state}'"
  let .tree schema := decl.kind | throw s!"state '{state}' is not a recursive tree"
  schema.merkleTreePathConfig keys

private def resolveListState (decls : List StateDecl) (state : String)
    (keys : List PathKey) :
    Except String (Types.CompositeEnv × Types.CompositeType × List (String × Ty)) := do
  let some decl := decls.find? (·.name == state) | throw s!"unknown list state '{state}'"
  let .tree schema := decl.kind | throw s!"state '{state}' is not a recursive tree"
  schema.listPath keys

private def validateQualifiedCoinSetTarget (decls : List StateDecl) (state : String)
    (keys : List PathKey) : Except String Unit := do
  unless keys.length ≤ 14 do
    throw "insertShieldedCoinSet supports at most fourteen Map parents"
  let some declaration := decls.find? (·.name == state)
    | throw s!"unknown qualified shielded coin Set '{state}'"
  let .tree schema := declaration.kind
    | throw s!"qualified coin insertion requires a recursive Set tree '{state}'"
  let selected ← if keys.isEmpty then pure schema else schema.resolvePath keys
  let (environment, recordType) ← match selected with
    | .shieldedCoinSet environment recordType => pure (environment, recordType)
    | .recordSet environment recordType =>
      if keys.isEmpty then
        throw s!"qualified coin insertion root must be a shielded coin Set '{state}'"
      pure (environment, recordType)
    | _ => throw s!"qualified coin insertion requires a root record Set or nested qualified coin Set '{state}'"
  discard (LedgerValueType.shieldedCoinRecordFields environment recordType)

private def validateQualifiedCoinMapTarget (decls : List StateDecl) (state : String)
    (keyTy : Ty) (keys : List PathKey) : Except String Unit := do
  if keys.length > 14 then
    throw "qualified coin Map parent path exceeds fourteen Maps"
  let some declaration := decls.find? (·.name == state)
    | throw s!"unknown qualified shielded coin Map '{state}'"
  let .tree schema := declaration.kind
    | throw s!"qualified coin insertion requires a recursive tree '{state}'"
  let .map expected (.composite environment recordType) ← schema.resolvePath keys
    | throw s!"qualified coin insertion requires a Map with a qualified coin record value '{state}'"
  unless expected == keyTy do throw s!"qualified coin Map key type mismatch in '{state}'"
  discard (LedgerValueType.shieldedCoinRecordFields environment recordType)

private def validateCounterEffect (decls : List StateDecl) (state : String)
    (keys : List PathKey) : Except String Unit := do
  let some decl := decls.find? (·.name == state) | throw s!"unknown tree state '{state}'"
  let .tree schema := decl.kind | throw s!"state '{state}' is not a recursive tree"
  schema.counterPath keys

def uniqueNames (names : List String) : Bool := names.eraseDups.length == names.length

def maxConstructorParameters : Nat := 64

private def validateConstructorRecordFields (caps : Capabilities)
    (env : TypeEnv) (fields : List (String × Ty)) (values : List LedgerFieldExpr) :
    Except String Unit := do
  unless fields.map Prod.snd == values.map LedgerFieldExpr.ty do
    throw "constructor record field type mismatch"
  for value in values do
    match value with
    | .mk ty expression => do
      validateStateScalar caps ty
      expression.validate caps env

private def Constructor.validate (caps : Capabilities) (states : List StateDecl)
    (constructor : Constructor) (span : SourceSpan) : Except Diagnostic Unit := do
  let parameterNames := constructor.parameters.map (·.name)
  unless uniqueNames parameterNames do
    throw {span, message := "duplicate constructor parameter"}
  if constructor.parameters.length > maxConstructorParameters then
    throw {span, message := "constructor parameter limit exceeded"}
  let projectionNames := constructor.parameters.flatMap fun parameter =>
    match parameter.type with
    | .aggregate _ _ projections => projections.map (·.name)
    | .scalar _ | .opaqueString => []
  unless uniqueNames projectionNames do
    throw {span, message := "duplicate constructor projection"}
  unless uniqueNames (parameterNames ++ projectionNames) do
    throw {span, message := "constructor projection conflicts with a parameter name"}
  for parameter in constructor.parameters do
    unless Types.validFieldName parameter.name do
      throw {span, message := s!"invalid constructor parameter '{parameter.name}'"}
    match parameter.type with
    | .scalar ty =>
      match ty.validate caps with
      | .error message => throw {span, message}
      | .ok _ => pure ()
    | .opaqueString => pure ()
    | .aggregate environment type projections => do
      unless (projections.map (·.index)).eraseDups.length == projections.length do
        throw {span, message := "duplicate constructor projection leaf index"}
      let leafTypes ← match ConstructorParameterType.checkedAggregateLeafTypes environment type with
        | .ok (_, leaves) => pure leaves
        | .error message => throw {span, message}
      for projection in projections do
        unless Types.validFieldName projection.name do
          throw {span, message := s!"invalid constructor projection '{projection.name}'"}
        let some expectedType := leafTypes[projection.index]? |
          throw {span, message := s!"constructor projection '{projection.name}' has an out-of-range leaf index"}
        unless projection.type == expectedType do
          throw {span, message := s!"constructor projection '{projection.name}' type does not match its aggregate leaf"}
        match projection.type.validate caps with
        | .error message => throw {span, message}
        | .ok _ => pure ()
  let scalarParameterEnvironment := constructor.parameters.filterMap fun parameter =>
    match parameter.type with
    | .scalar ty => some (parameter.name, ty)
    | .opaqueString => none
    | .aggregate _ _ _ => none
  let projectionEnvironment := constructor.parameters.flatMap fun parameter =>
    match parameter.type with
    | .aggregate _ _ projections => projections.map fun projection => (projection.name, projection.type)
    | .scalar _ | .opaqueString => []
  if let some witness := constructor.witness then
    unless Types.validFieldName witness.name && !(parameterNames ++ projectionNames).contains witness.name do
      throw {span, message := "invalid or duplicate constructor witness binding"}
    match witness.type.validate caps with
    | .error message => throw {span, message}
    | .ok _ => pure ()
  let scalarEnvironment := scalarParameterEnvironment ++ projectionEnvironment ++
    constructor.witness.toList.map fun witness => (witness.name, witness.type)
  let initializerNames := constructor.initializers.map (·.state)
  unless uniqueNames initializerNames do
    throw {span, message := "duplicate constructor state initializer"}
  if constructor.actions.length + constructor.mapInserts.length +
      constructor.counterIncrements.length + constructor.listPushes.length +
      constructor.setInserts.length > 64 then
    throw {span, message := "constructor collection action limit exceeded"}
  if !constructor.actions.isEmpty && !constructor.mapInserts.isEmpty then
    throw {span, message := "ordered constructor Map actions cannot be mixed with legacy Map inserts"}
  if !constructor.counterIncrements.isEmpty && constructor.actions.any (fun action =>
      match action with
      | .counterIncrement _ | .initializeCellFromCounter .. => true
      | _ => false) then
    throw {span, message :=
      "ordered constructor Counter actions cannot be mixed with legacy Counter increments"}
  for initializer in constructor.initializers do
    unless Types.validFieldName initializer.state do
      throw {span, message := s!"invalid constructor state name '{initializer.state}'"}
    let some state := states.find? (·.name == initializer.state)
      | throw {span, message := s!"constructor initializes unknown state '{initializer.state}'"}
    unless constructorTypeOfValue initializer.value == initializer.type do
      throw {span, message := s!"constructor initializer type mismatch for '{initializer.state}'"}
    match state.kind, initializer.type, initializer.value with
    | .cell stateTy, .scalar initializerTy, .scalar (ty := expressionTy) value => do
      unless stateTy == initializerTy && stateTy == expressionTy do
        throw {span := state.span, message := s!"constructor scalar type mismatch for '{initializer.state}'"}
      match value.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
    | .opaqueString, .opaqueString, .opaqueStringLiteral _ => pure ()
    | .opaqueString, .opaqueString, .opaqueStringParameter parameterName =>
      unless constructor.parameters.any (fun parameter =>
        parameter.name == parameterName && (match parameter.type with
          | .opaqueString => true
          | _ => false)) do
        throw {span, message := s!"unknown OpaqueString constructor parameter '{parameterName}'"}
    | .cell .opaqueString, .opaqueString, .opaqueStringLiteral _ => pure ()
    | .cell .opaqueString, .opaqueString, .opaqueStringParameter parameterName =>
      unless constructor.parameters.any (fun parameter =>
        parameter.name == parameterName && (match parameter.type with
          | .opaqueString => true
          | _ => false)) do
        throw {span, message := s!"unknown OpaqueString constructor parameter '{parameterName}'"}
    | _, _, _ =>
      throw {span := state.span, message := s!"constructor initializer does not match cell '{initializer.state}'"}
  for insertion in constructor.mapInserts do
    unless Types.validFieldName insertion.state do
      throw {span, message := s!"invalid constructor Map state name '{insertion.state}'"}
    let some state := states.find? (·.name == insertion.state)
      | throw {span, message := s!"constructor inserts into unknown Map '{insertion.state}'"}
    let .map keyTy valueTy := state.kind
      | throw {span := state.span, message := s!"constructor insert requires a Map '{insertion.state}'"}
    let .mk insertedKeyTy key := insertion.key
    unless insertedKeyTy == keyTy do
      throw {span := state.span, message := s!"constructor Map key type mismatch for '{insertion.state}'"}
    match key.validate caps scalarEnvironment with
    | .error message => throw {span, message}
    | .ok _ => pure ()
    unless insertion.valueType == valueTy do
      throw {span := state.span, message := s!"constructor Map value type mismatch for '{insertion.state}'"}
    match insertion.value.validate caps scalarEnvironment with
    | .error message => throw {span, message}
    | .ok _ => pure ()
  let mut orderedInitializerNames : List String := []
  for action in constructor.actions do
    match action with
    | .mapInsert insertion => do
      unless Types.validFieldName insertion.state do
        throw {span, message := s!"invalid constructor Map state name '{insertion.state}'"}
      let some state := states.find? (·.name == insertion.state)
        | throw {span, message := s!"constructor inserts into unknown Map '{insertion.state}'"}
      let .map keyTy valueTy := state.kind
        | throw {span := state.span, message := s!"constructor insert requires a Map '{insertion.state}'"}
      let .mk insertedKeyTy key := insertion.key
      unless insertedKeyTy == keyTy do
        throw {span := state.span, message := s!"constructor Map key type mismatch for '{insertion.state}'"}
      match key.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
      unless insertion.valueType == valueTy do
        throw {span := state.span, message := s!"constructor Map value type mismatch for '{insertion.state}'"}
      match insertion.value.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
      if let some guard := insertion.guard then
        match guard.validate caps scalarEnvironment with
        | .error message => throw {span, message}
        | .ok _ => pure ()
    | .initializeNestedMap stateName owner => do
      let some destination := states.find? (·.name == stateName)
        | throw {span, message := s!"constructor inserts into unknown Map '{stateName}'"}
      unless destination.kind == .tree (.map (.bytes 32) (.map .native (.scalar .native))) do
        throw {span := destination.span, message := "constructor nested Map schema mismatch"}
      let .mk ownerTy ownerValue := owner
      unless ownerTy == .bytes 32 do
        throw {span, message := "constructor nested Map owner type mismatch"}
      match ownerValue.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
    | .insertNestedScalarMap stateName owner key valueType value => do
      let some destination := states.find? (·.name == stateName)
        | throw {span, message := s!"constructor inserts into unknown Map '{stateName}'"}
      unless destination.kind == .tree (.map (.bytes 32) (.map .native (.scalar .native))) do
        throw {span := destination.span, message := "constructor nested Map schema mismatch"}
      let .mk ownerTy ownerValue := owner
      let .mk keyTy keyValue := key
      unless ownerTy == .bytes 32 && keyTy == .native && valueType == .native do
        throw {span, message := "constructor nested Map key or value type mismatch"}
      match ownerValue.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
      match keyValue.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
      match value.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
    | .counterIncrement increment => do
      unless Types.validFieldName increment.state do
        throw {span, message := s!"invalid constructor Counter state name '{increment.state}'"}
      let some state := states.find? (·.name == increment.state)
        | throw {span, message := s!"constructor increments unknown Counter '{increment.state}'"}
      unless state.kind == .tree .counter do
        throw {span := state.span, message := s!"constructor increment requires a root Counter '{increment.state}'"}
      match increment.amount.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
      if let some guard := increment.guard then
        match guard.validate caps scalarEnvironment with
        | .error message => throw {span, message}
        | .ok _ => pure ()
    | .initializeCellFromCounter stateName counterName => do
      unless Types.validFieldName stateName do
        throw {span, message := s!"invalid constructor state name '{stateName}'"}
      let some destination := states.find? (·.name == stateName)
        | throw {span, message := s!"constructor initializes unknown state '{stateName}'"}
      unless destination.kind == .cell (.uint (2 ^ 64 - 1)) do
        throw {span := destination.span, message := s!"counter snapshot requires a UInt64 Cell '{stateName}'"}
      if initializerNames.contains stateName || orderedInitializerNames.contains stateName then
        throw {span, message := s!"duplicate constructor state initializer for '{stateName}'"}
      orderedInitializerNames := stateName :: orderedInitializerNames
      unless Types.validFieldName counterName do
        throw {span, message := s!"invalid constructor Counter state name '{counterName}'"}
      let some source := states.find? (·.name == counterName)
        | throw {span, message := s!"constructor reads unknown Counter '{counterName}'"}
      unless source.kind == .tree .counter do
        throw {span := source.span, message := s!"counter snapshot requires a root Counter '{counterName}'"}
    | .initializeCellFromMapMember initializer => do
      unless Types.validFieldName initializer.state do
        throw {span, message := s!"invalid constructor state name '{initializer.state}'"}
      let some destination := states.find? (·.name == initializer.state)
        | throw {span, message := s!"constructor initializes unknown state '{initializer.state}'"}
      unless destination.kind == .cell .bool && destination.sealed do
        throw {span := destination.span, message :=
          s!"Map membership constructor initialization requires a sealed Bool cell '{initializer.state}'"}
      if initializerNames.contains initializer.state || orderedInitializerNames.contains initializer.state then
        throw {span, message := s!"duplicate constructor state initializer for '{initializer.state}'"}
      orderedInitializerNames := initializer.state :: orderedInitializerNames
      unless Types.validFieldName initializer.map do
        throw {span, message := s!"invalid constructor Map state name '{initializer.map}'"}
      let some source := states.find? (·.name == initializer.map)
        | throw {span, message := s!"constructor reads unknown Map '{initializer.map}'"}
      let .map keyTy _ := source.kind
        | throw {span := source.span, message := s!"constructor membership read requires a Map '{initializer.map}'"}
      let .mk readKeyTy key := initializer.key
      unless readKeyTy == keyTy do
        throw {span := source.span, message := s!"constructor Map key type mismatch for '{initializer.map}'"}
      match key.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
    | .initializeRecordCell stateName fields => do
      unless Types.validFieldName stateName do
        throw {span, message := s!"invalid constructor state name '{stateName}'"}
      let some destination := states.find? (·.name == stateName)
        | throw {span, message := s!"constructor initializes unknown state '{stateName}'"}
      let .tree (.composite environment type) := destination.kind
        | throw {span := destination.span, message :=
          s!"constructor record initializer requires a root record Cell '{stateName}'"}
      let checkedFields ← match LedgerValueType.cellWriteRecordFields environment type with
        | .ok checkedFields => pure checkedFields
        | .error message => throw {span := destination.span, message}
      match validateConstructorRecordFields caps scalarEnvironment checkedFields fields with
      | .error message => throw {span := destination.span, message}
      | .ok _ => pure ()
      if initializerNames.contains stateName || orderedInitializerNames.contains stateName then
        throw {span, message := s!"duplicate constructor state initializer for '{stateName}'"}
      orderedInitializerNames := stateName :: orderedInitializerNames
    | .insertRecordKeyMap insertion => do
      let stateName := insertion.state
      unless Types.validFieldName stateName do
        throw {span, message := s!"invalid constructor Map state name '{stateName}'"}
      let some destination := states.find? (·.name == stateName)
        | throw {span, message := s!"constructor inserts into unknown Map '{stateName}'"}
      let (keyEnvironment, keyType) ← match destination.kind, insertion.value with
        | .tree (.recordMapKey environment type valueTy), .scalar actualTy value => do
          unless actualTy == valueTy do
            throw {span := destination.span, message :=
              s!"constructor Map value type mismatch for '{stateName}'"}
          match value.validate caps scalarEnvironment with
          | .error message => throw {span, message}
          | .ok _ => pure ()
          pure (environment, type)
        | .tree (.recordMapComposite keyEnvironment keyType valueEnvironment valueType),
            .record actualType fields => do
          unless actualType == valueType do
            throw {span := destination.span, message :=
              s!"constructor record Map value type mismatch for '{stateName}'"}
          let checkedFields ← match LedgerValueType.ledgerRecordWriteFields
              valueEnvironment valueType with
            | .ok checkedFields => pure checkedFields
            | .error message => throw {span := destination.span, message}
          match validateConstructorRecordFields caps scalarEnvironment checkedFields fields with
          | .error message => throw {span, message}
          | .ok _ => pure ()
          pure (keyEnvironment, keyType)
        | .tree (.recordMapKey ..), .record .. =>
          throw {span := destination.span, message :=
            s!"constructor record Map value shape mismatch for '{stateName}'"}
        | .tree (.recordMapComposite ..), .scalar .. =>
          throw {span := destination.span, message :=
            s!"constructor record Map value shape mismatch for '{stateName}'"}
        | _, _ =>
          throw {span := destination.span, message :=
            s!"constructor fields insert requires a root record-key Map '{stateName}'"}
      let checkedFields ← match LedgerValueType.recordMapKeyFields keyEnvironment keyType with
        | .ok checkedFields => pure checkedFields
        | .error message => throw {span := destination.span, message}
      match validateConstructorRecordFields caps scalarEnvironment checkedFields insertion.fields with
      | .error message => throw {span, message}
      | .ok _ => pure ()
      if let some guard := insertion.guard then
        match guard.validate caps scalarEnvironment with
        | .error message => throw {span, message}
        | .ok _ => pure ()
    | .insertRecordMap stateName key fields guard => do
      unless Types.validFieldName stateName do
        throw {span, message := s!"invalid constructor Map state name '{stateName}'"}
      let some destination := states.find? (·.name == stateName)
        | throw {span, message := s!"constructor inserts into unknown Map '{stateName}'"}
      let .tree (.map keyTy (.composite environment type)) := destination.kind
        | throw {span := destination.span, message :=
          s!"constructor record insert requires a Bytes32 Map of records '{stateName}'"}
      unless keyTy == .bytes 32 do
        throw {span := destination.span, message :=
          s!"constructor record Map key must be Bytes32 for '{stateName}'"}
      let .mk insertedKeyTy keyValue := key
      unless insertedKeyTy == keyTy do
        throw {span := destination.span, message :=
          s!"constructor Map key type mismatch for '{stateName}'"}
      match keyValue.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
      let checkedFields ← match LedgerValueType.mapRecordWriteFields environment type with
        | .ok checkedFields => pure checkedFields
        | .error message => throw {span := destination.span, message}
      match validateConstructorRecordFields caps scalarEnvironment checkedFields fields with
      | .error message => throw {span := destination.span, message}
      | .ok _ => pure ()
      if let some guard := guard then
        match guard.validate caps scalarEnvironment with
        | .error message => throw {span, message}
        | .ok _ => pure ()
    | .insertRecordSet stateName fields guard => do
      unless Types.validFieldName stateName do
        throw {span, message := s!"invalid constructor Set state name '{stateName}'"}
      let some destination := states.find? (·.name == stateName)
        | throw {span, message := s!"constructor inserts into unknown Set '{stateName}'"}
      let .tree (.recordSet environment type) := destination.kind
        | throw {span := destination.span, message :=
          s!"constructor record insert requires a root record Set '{stateName}'"}
      let checkedFields ← match LedgerValueType.recordSetKeyFields environment type with
        | .ok checkedFields => pure checkedFields
        | .error message => throw {span := destination.span, message}
      match validateConstructorRecordFields caps scalarEnvironment checkedFields fields with
      | .error message => throw {span := destination.span, message}
      | .ok _ => pure ()
      if let some guard := guard then
        match guard.validate caps scalarEnvironment with
        | .error message => throw {span, message}
        | .ok _ => pure ()
    | .pushRecordList stateName fields guard => do
      unless Types.validFieldName stateName do
        throw {span, message := s!"invalid constructor List state name '{stateName}'"}
      let some destination := states.find? (·.name == stateName)
        | throw {span, message := s!"constructor pushes to unknown List '{stateName}'"}
      let .tree (.«list» environment (.structure recordType)) := destination.kind
        | throw {span := destination.span, message :=
          s!"constructor pushFront requires a root record List '{stateName}'"}
      let checkedFields ← match LedgerValueType.listElementFields environment (.structure recordType) with
        | .ok checkedFields => pure checkedFields
        | .error message => throw {span := destination.span, message}
      match validateConstructorRecordFields caps scalarEnvironment checkedFields fields with
      | .error message => throw {span := destination.span, message}
      | .ok _ => pure ()
      if let some guard := guard then
        match guard.validate caps scalarEnvironment with
        | .error message => throw {span, message}
        | .ok _ => pure ()
  for increment in constructor.counterIncrements do
    unless Types.validFieldName increment.state do
      throw {span, message := s!"invalid constructor Counter state name '{increment.state}'"}
    let some state := states.find? (·.name == increment.state)
      | throw {span, message := s!"constructor increments unknown Counter '{increment.state}'"}
    unless state.kind == .tree .counter do
      throw {span := state.span, message := s!"constructor increment requires a root Counter '{increment.state}'"}
    match increment.amount.validate caps scalarEnvironment with
    | .error message => throw {span, message}
    | .ok _ => pure ()
    if let some guard := increment.guard then
      match guard.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
  for push in constructor.listPushes do
    unless Types.validFieldName push.state do
      throw {span, message := s!"invalid constructor List state name '{push.state}'"}
    let some state := states.find? (·.name == push.state)
      | throw {span, message := s!"constructor pushes to unknown List '{push.state}'"}
    let .tree (.«list» _ (.scalar elementTy)) := state.kind
      | throw {span := state.span, message := s!"constructor pushFront requires a root scalar List '{push.state}'"}
    unless push.valueType == elementTy do
      throw {span := state.span, message := s!"constructor List element type mismatch for '{push.state}'"}
    match push.value.validate caps scalarEnvironment with
    | .error message => throw {span, message}
    | .ok _ => pure ()
    if let some guard := push.guard then
      match guard.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()
  for insertion in constructor.setInserts do
    unless Types.validFieldName insertion.name do
      throw {span, message := s!"invalid constructor Set state name '{insertion.name}'"}
    let some state := states.find? (·.name == insertion.name)
      | throw {span, message := s!"constructor inserts into unknown Set '{insertion.name}'"}
    let .tree (.set keyTy) := state.kind
      | throw {span := state.span, message := s!"constructor insert requires a root Set '{insertion.name}'"}
    let .mk insertedKeyTy key := insertion.key
    unless insertedKeyTy == keyTy do
      throw {span := state.span, message := s!"constructor Set key type mismatch for '{insertion.name}'"}
    match key.validate caps scalarEnvironment with
    | .error message => throw {span, message}
    | .ok _ => pure ()
    if let some guard := insertion.guard then
      match guard.validate caps scalarEnvironment with
      | .error message => throw {span, message}
      | .ok _ => pure ()

def Effect.writeTarget : Effect → Option String
  | .writeCell state _ _ | .publishPagedOpaque state .. |
    .finalizePagedOpaqueV2 state .. | .stagePagedOpaqueV2 _ state .. |
    .writeMap state .. | .writeRecordMap state .. |
    .writeRecordMapComposite state .. |
    .removeRecordMap state .. | .insertPath state .. | .writePath state .. |
    .receiveShieldedToMap state .. | .insertShieldedCoinSet state .. |
    .insertShieldedCoinSetTo state .. | .insertShieldedCoinMap state .. |
    .insertShieldedCoinRecordMap state .. |
    .sendShieldedFromMap state .. |
    .writeShieldedCoinCell state .. | .writeShieldedCoinCellTo state .. |
    .pushFrontCoin state .. | .pushFrontCoinTo state .. |
    .writeCompositePath state .. | .counterAdjust state .. | .counterReset state .. |
    .listPushFront state .. | .listPopFront state .. | .listReset state .. |
    .emptyMapPath state .. | .setInsert state .. | .setInsertRecord state .. |
    .removeRecordSet state .. | .removePath state .. |
    .merkleTreeInsertHash state .. | .merkleTreeInsertHashIndex state .. |
    .merkleTreeReset state | .merkleTreeResetHistory state |
    .merkleTreeInsertHashAt state .. | .merkleTreeInsertHashIndexAt state .. |
    .merkleTreeResetAt state .. | .merkleTreeResetHistoryAt state .. => some state
  | _ => none

/-- Preserve first constraint diagnostic and source span in list order. -/
def validateConstraints (caps : Capabilities) (env : TypeEnv) (span : SourceSpan) :
    List (Expr .bool) → Except Diagnostic Unit
  | [] => .ok ()
  | condition :: rest =>
    match condition.validate caps env with
    | .error message => .error {span, message}
    | .ok _ => validateConstraints caps env span rest

def Circuit.validate (caps : Capabilities) (c : Circuit) : Except Diagnostic Unit := do
  if !uniqueNames (c.inputs.map (·.name)) then
    throw {span := c.span, message := "duplicate circuit input"}
  let env := c.inputs.map fun i => (i.name, i.ty)
  for input in c.inputs do
    let validation := input.ty.validateTransport caps nativeInputLimit
    match validation with
    | .error message => throw {span := input.span, message}
    | .ok _ => pure ()
  if !uniqueNames (c.inputs.flatMap Input.nativeIdentifiers) then
    throw {span := c.span, message := "input names collide after native byte expansion"}
  let projections := c.inputs.flatMap Input.publicProjectionIdentifiers
  if !uniqueNames projections || projections.any (fun name =>
      c.inputs.any (fun input => input.name == name)) then
    throw {span := c.span, message := "input names collide with generated typed curve public projections"}
  if !uniqueNames (c.outputs.map (·.name)) then
    throw {span := c.span, message := "duplicate circuit output"}
  validateConstraints caps env c.span c.constraints
  for output in c.outputs do
    match output.ty.validate caps with
    | .error message => throw {span := output.span, message}
    | .ok _ => pure ()
    if (env.lookup output.name).isSome then
      throw {span := output.span, message := s!"output '{output.name}' shadows a circuit input"}
    match output.value.validate caps env with
    | .error message => throw {span := output.span, message}
    | .ok _ => pure ()

private def requireStateInternal (decls : List StateDecl) (name : String)
    (kind : StateKind) : Except String Unit :=
  match decls.find? (·.name == name) with
  | none => .error s!"unknown state '{name}'"
  | some {kind := .opaqueString, ..} =>
    .error "OpaqueString constructor metadata cannot be read or written by entrypoints"
  | some decl => if decl.kind == kind then pure () else .error s!"state type mismatch for '{name}'"

/-- Expose the existing typed state-name check to verification proofs. -/
def Entrypoint.requireState (decls : List StateDecl) (name : String)
    (kind : StateKind) : Except String Unit :=
  requireStateInternal decls name kind

/-- A successful production state-name check identifies the declared state
and proves its stored kind equals the requested kind. -/
theorem Entrypoint.requireState_succeeded (decls : List StateDecl) (name : String)
    (kind : StateKind)
    (success : Entrypoint.requireState decls name kind = .ok ()) :
    ∃ declaration, decls.find? (fun item => item.name == name) = some declaration ∧
      (declaration.kind == kind) = true := by
  unfold Entrypoint.requireState requireStateInternal at success
  cases found : decls.find? (fun item => item.name == name) with
  | none => simp [found] at success
  | some declaration =>
    cases declaration with
    | mk declarationName storedKind sealed span alignment =>
      cases storedKind with
      | opaqueString => simp [found] at success
      | cell ty =>
        cases matching : (StateKind.cell ty == kind) with
        | false => simp [found, matching] at success
        | true =>
          exact ⟨_, rfl, matching⟩
      | map keyTy valueTy =>
        cases matching : (StateKind.map keyTy valueTy == kind) with
        | false => simp [found, matching] at success
        | true =>
          exact ⟨_, rfl, matching⟩
      | tree schema =>
        cases matching : (StateKind.tree schema == kind) with
        | false => simp [found, matching] at success
        | true =>
          exact ⟨_, rfl, matching⟩
      | merkleTree depth =>
        cases matching : (StateKind.merkleTree depth == kind) with
        | false => simp [found, matching] at success
        | true =>
          exact ⟨_, rfl, matching⟩
      | historicMerkleTree depth =>
        cases matching : (StateKind.historicMerkleTree depth == kind) with
        | false => simp [found, matching] at success
        | true =>
          exact ⟨_, rfl, matching⟩
private def validateCallArgumentStep (inputs : List Input) (span : SourceSpan)
    (name : String) (fieldCount : Nat) : Except Diagnostic (ForInStep Nat) := do
  let some input := inputs.find? (·.name == name)
    | throw {span := span, message := s!"unknown circuit call argument '{name}'"}
  unless input.visibility == .private do
    throw {span := input.span, message := s!"call argument '{name}' must be a private circuit input"}
  pure (.yield (fieldCount + input.ty.nativeCallFieldCount))

private def validateCallArguments (inputs : List Input) (names : List String)
    (span : SourceSpan) : Except Diagnostic Unit := do
  unless uniqueNames names do
    throw {span := span, message := "duplicate native call argument"}
  if names.length > 256 then
    throw {span := span, message := "too many native call arguments"}
  let fieldCount ← forIn names 0 (validateCallArgumentStep inputs span)
  if fieldCount > 256 then
    throw {span := span, message := "too many native call argument fields"}

private theorem except_bind_ok {α β : Type} {first : Except ε α}
    {next : α → Except ε β} {result : β} :
    (first >>= next) = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

private theorem validateCallArguments_loop_private (inputs : List Input)
    (span : SourceSpan) :
    ∀ (names : List String) (initial final : Nat),
      (forIn names initial (validateCallArgumentStep inputs span) = .ok final) →
      ∀ name ∈ names, ∃ input,
        inputs.find? (·.name == name) = some input ∧ input.visibility = .private := by
  intro names
  induction names with
  | nil =>
    intro initial final success name member
    simp at member
  | cons head tail ih =>
    intro initial final success name member
    simp only [List.forIn_cons] at success
    cases found : inputs.find? (·.name == head) with
    | none =>
      simp [validateCallArgumentStep, found, Bind.bind, Except.bind,
        Pure.pure, Except.pure, throw, throwThe] at success
    | some input =>
      cases privateCheck : (input.visibility == .private) with
      | false =>
        simp [validateCallArgumentStep, found, privateCheck,
          Bind.bind, Except.bind] at success
      | true =>
        simp only [validateCallArgumentStep, found, privateCheck,
          Bind.bind, Except.bind] at success
        rcases List.mem_cons.mp member with same | member
        · subst name
          refine ⟨input, found, ?_⟩
          cases visibility : input.visibility with
          | «public» =>
            have invalid : (input.visibility == .private) = false := by
              rw [visibility]
              rfl
            rw [invalid] at privateCheck
            cases privateCheck
          | «private» => rfl
        · exact ih _ _ success name member

private theorem find_input_of_nodupNames {inputs : List Input} (input : Input)
    (distinct : (inputs.map (·.name)).Nodup) (member : input ∈ inputs) :
    inputs.find? (·.name == input.name) = some input := by
  induction inputs with
  | nil => simp at member
  | cons head tail ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp member with equal | member
    · subst input
      simp
    · cases sameName : (head.name == input.name) with
      | true =>
        have nameEq : head.name = input.name := beq_iff_eq.mp sameName
        have inputNameMember : input.name ∈ tail.map (·.name) :=
          List.mem_map.mpr ⟨input, member, rfl⟩
        have headNameMember : head.name ∈ tail.map (·.name) := by
          simpa [nameEq] using inputNameMember
        exact False.elim (distinct.1 headNameMember)
      | false =>
        simp only [List.find?_cons, sameName]
        exact ih distinct.2 member

private theorem validateCallArguments_members_private (inputs : List Input)
    (names : List String) (span : SourceSpan)
    (inputNamesNodup : (inputs.map (·.name)).Nodup)
    (accepted : validateCallArguments inputs names span = .ok ()) :
    ∀ input ∈ inputs, input.name ∈ names → input.visibility = .private := by
  have loopAccepted : ∃ finalCount,
      forIn names 0 (validateCallArgumentStep inputs span) = .ok finalCount := by
    unfold validateCallArguments at accepted
    by_cases namesValid : uniqueNames names = true
    · by_cases countValid : names.length > 256
      · simp [namesValid, countValid, Bind.bind, Except.bind,
          Pure.pure, Except.pure, throw, throwThe] at accepted
      · simp [namesValid, countValid] at accepted
        rcases except_bind_ok.mp accepted with ⟨finalCount, loopAccepted, _⟩
        exact ⟨finalCount, loopAccepted⟩
    · simp [namesValid, Bind.bind, Except.bind,
        Pure.pure, Except.pure, throw, throwThe] at accepted
  obtain ⟨finalCount, loopAccepted⟩ := loopAccepted
  intro input inputMember nameMember
  obtain ⟨found, foundAccepted, foundPrivate⟩ :=
    validateCallArguments_loop_private inputs span names 0 finalCount loopAccepted
      input.name nameMember
  have lookupInput := find_input_of_nodupNames input inputNamesNodup inputMember
  rw [lookupInput] at foundAccepted
  cases foundAccepted
  exact foundPrivate

/-- Run the entrypoint checks that precede the source binding environment. -/
def Entrypoint.validateEffectPrechecks (caps : Capabilities) (decls : List StateDecl)
    (e : Entrypoint) : Except Diagnostic Unit := do
  for decl in decls do
    match decl.kind with
    | .tree schema =>
      match schema.validateCellRoot caps with
      | .error message => throw {span := decl.span, message}
      | .ok _ => pure ()
    | _ => pure ()
    let types := match decl.kind with
      | .cell ty => [ty]
      | .map keyTy valueTy => [keyTy, valueTy]
      | .tree _ => []
      | .merkleTree _ | .historicMerkleTree _ => []
      | .opaqueString => []
    for ty in types do
      let validation := match decl.kind with
        | .cell _ => validateCellStateScalar caps ty
        | _ => validateStateScalar caps ty
      match validation with
      | .error message => throw {span := decl.span, message}
      | .ok _ => pure ()
  e.circuit.validate caps
  validateCallArguments e.circuit.inputs e.callInputs e.span
  unless e.callInputViews.length ≤ 256 && uniqueNames (e.callInputViews.map (·.name)) do
    throw {span := e.span, message := "invalid logical call argument list"}
  let mut groupedInputs := []
  for view in e.callInputViews do
    let fields := view.fields.map Prod.fst
    unless !view.name.isEmpty && uniqueNames fields && !fields.any groupedInputs.contains do
      throw {span := e.span, message := "invalid aggregate call argument fields"}
    if let some first := fields.head? then
      unless ((e.callInputs.dropWhile (· != first)).take fields.length) == fields do
        throw {span := e.span, message := "aggregate call argument fields must remain adjacent in layout order"}
    unless view.fields.all (fun (name, ty) => e.circuit.inputs.any (fun input =>
        input.name == name && (input.ty == ty || input.ty == .native))) do
      throw {span := e.span, message := "aggregate call fields must match their circuit types or use Native slots"}
    groupedInputs := groupedInputs ++ fields
  unless e.effectGuards.isEmpty || e.effectGuards.length == e.effects.length do
    throw {span := e.span, message := "effect guard metadata length mismatch"}
  unless e.pagedBindings.isEmpty || caps.poseidonPermutationV1 do
    throw {span := e.span, message := "paged OpaqueBytes requires target 330"}
  unless e.pagedBindings.length ≤ 1 do
    throw {span := e.span, message := "multiple paged OpaqueBytes bindings unsupported"}
  unless uniqueNames (e.pagedBindings.map (·.root)) &&
      uniqueNames (e.pagedBindings.map (·.pages)) &&
      uniqueNames (e.pagedBindings.map (·.marker)) do
    throw {span := e.span, message := "duplicate paged OpaqueBytes binding"}
  for binding in e.pagedBindings do
    unless decls.any (fun d => d.name == binding.root && d.kind == .cell .opaqueBytes) &&
        decls.any (fun d => d.name == binding.pages &&
          d.kind == .map .native (.bytes 31)) &&
        decls.any (fun d => d.name == binding.marker && d.kind == .cell .bool && !d.sealed) &&
        binding.root != binding.pages && binding.root != binding.marker &&
        binding.pages != binding.marker do
      throw {span := e.span, message := "paged OpaqueBytes declaration mismatch"}
  unless e.pagedBindingsV2.isEmpty ||
      (caps.poseidonPermutationV1 && caps.stateCells && caps.stateMaps) do
    throw {span := e.span, message := "paged OpaqueBytes V2 requires target 330"}
  unless e.pagedBindingsV2.length ≤ 1 do
    throw {span := e.span, message := "multiple paged OpaqueBytes V2 bindings unsupported"}
  let v1Names := e.pagedBindings.flatMap fun binding =>
    [binding.root, binding.pages, binding.marker]
  let v2Names := e.pagedBindingsV2.flatMap PagedOpaqueV2Binding.names
  unless v2Names.all (fun name => !name.isEmpty) && uniqueNames v2Names &&
      v2Names.all (fun name => !v1Names.contains name) do
    throw {span := e.span, message := "duplicate or overlapping paged OpaqueBytes V2 state name"}
  for binding in e.pagedBindingsV2 do
    let expected : List (String × StateKind) := [
      (binding.root, .cell .opaqueBytes),
      (binding.pages, .map .native (.bytes 1023)),
      (binding.marker, .cell .bool),
      (binding.owner, .cell (.bytes 32)),
      (binding.ownerIsContract, .cell .bool),
      (binding.session, .cell (.bytes 32)),
      (binding.cursor, .cell (.uint (2 ^ 64 - 1))),
      (binding.logicalLength, .cell (.uint (2 ^ 64 - 1))),
      (binding.lane0, .cell .native),
      (binding.lane1, .cell .native),
      (binding.lane2, .cell .native),
      (binding.pendingRatePresent, .cell .bool),
      (binding.pendingRateField, .cell .native),
      (binding.rawCarry, .cell (.bytes 30)),
      (binding.carryLength, .cell (.uint 255)),
      (binding.expectedRoot, .cell .native)]
    unless expected.all (fun (name, kind) => decls.any (fun decl =>
        decl.name == name && decl.kind == kind && !decl.sealed)) do
      throw {span := e.span, message := "paged OpaqueBytes V2 declaration mismatch"}
  let mut publications := 0
  let mut v2Begins := 0
  let mut v2Finalizations := 0
  for (effect, index) in e.effects.zipIdx do
    match effect with
    | .publishPagedOpaque root pages raw rootField =>
      unless e.pagedBindings.any (fun b => b.root == root && b.pages == pages) do
        throw {span := e.span, message := "paged OpaqueBytes effect lacks binding"}
      let rawName := match raw with
        | .ref name => name
        | _ => ""
      let rootName := match rootField with
        | .ref name => name
        | _ => ""
      unless rawName == "rawPage" && rootName == "rootField" &&
          e.circuit.inputs.any (fun input => input.name == "rawPage" &&
            input.ty == .bytes 31 && input.visibility == .«public») &&
          e.circuit.inputs.any (fun input => input.name == "rootField" &&
            input.ty == .native && input.visibility == .«public») do
        throw {span := e.span, message := "paged OpaqueBytes publication requires public rawPage and rootField inputs"}
      publications := publications + 1
    | .readPublishedOpaque root pages .. =>
      unless e.pagedBindings.any (fun b => b.root == root && b.pages == pages) do
        throw {span := e.span, message := "paged OpaqueBytes effect lacks binding"}
    | .stagePagedOpaqueV2 root pages .. =>
      unless e.pagedBindingsV2.any (fun b => b.root == root && b.pages == pages) do
        throw {span := e.span, message := "paged OpaqueBytes V2 stage lacks binding"}
    | .beginPagedOpaqueV2 .. =>
      unless e.pagedBindingsV2.length == 1 do
        throw {span := e.span, message := "paged OpaqueBytes V2 begin requires one binding"}
      v2Begins := v2Begins + 1
    | .finalizePagedOpaqueV2 root pages .. =>
      unless e.pagedBindingsV2.any (fun b => b.root == root && b.pages == pages) do
        throw {span := e.span, message := "paged OpaqueBytes V2 finalization lacks binding"}
      v2Finalizations := v2Finalizations + 1
    | .writeCell root .. =>
      if e.pagedBindings.any (fun b => b.root == root || b.marker == root) then
        throw {span := e.span, message := "ordinary write to paged OpaqueBytes root or marker"}
    | _ => pure ()
    if let some target := effect.writeTarget then
      for binding in e.pagedBindings do
        if target == binding.pages then
          match effect with
          | .writeMap .. =>
            if (e.effectGuards[index]?.getD none).isSome then
              throw {span := e.span, message := "guarded paged OpaqueBytes Map writes unsupported"}
          | _ => throw {span := e.span, message := "paged OpaqueBytes Map supports only direct unguarded page writes"}
        if target == binding.marker then
          throw {span := e.span, message := "ordinary write to paged OpaqueBytes marker"}
        if target == binding.root then
          match effect with
          | .publishPagedOpaque .. => pure ()
          | _ => throw {span := e.span, message := "ordinary write to paged OpaqueBytes root"}
    for binding in e.pagedBindingsV2 do
      if let some target := effect.writeTarget then
        if binding.names.contains target then
          match effect with
          | .stagePagedOpaqueV2 root pages .. =>
            unless root == binding.root && pages == binding.pages &&
                target != binding.root && target != binding.marker do
              throw {span := e.span, message := "invalid paged OpaqueBytes V2 stage target"}
          | .finalizePagedOpaqueV2 root pages .. =>
            unless root == binding.root && pages == binding.pages &&
                (target == binding.root || target == binding.pages || target == binding.marker) do
              throw {span := e.span, message := "invalid paged OpaqueBytes V2 finalization target"}
          | _ =>
            throw {span := e.span, message := "ordinary write to paged OpaqueBytes V2 state"}
  unless publications ≤ 1 do
    throw {span := e.span, message := "multiple paged OpaqueBytes publications"}
  unless v2Begins ≤ 1 do
    throw {span := e.span, message := "multiple paged OpaqueBytes V2 begins"}
  unless v2Finalizations ≤ 1 do
    throw {span := e.span, message := "multiple paged OpaqueBytes V2 finalizations"}

/-- A successful entrypoint precheck proves every declared native call
argument names a private circuit input. -/
theorem Entrypoint.validateEffectPrechecks_callInputs_private (caps : Capabilities)
    (decls : List StateDecl) (e : Entrypoint)
    (inputNamesNodup : (e.circuit.inputs.map (·.name)).Nodup)
    (accepted : Entrypoint.validateEffectPrechecks caps decls e = .ok ()) :
    ∀ input ∈ e.circuit.inputs, input.name ∈ e.callInputs →
      input.visibility = .private := by
  unfold Entrypoint.validateEffectPrechecks at accepted
  simp only [except_bind_ok] at accepted
  rcases accepted with ⟨_, _, accepted⟩
  rcases accepted with ⟨_, circuitAccepted, accepted⟩
  rcases accepted with ⟨_, callArgumentsAccepted, _⟩
  exact validateCallArguments_members_private e.circuit.inputs e.callInputs e.span
    inputNamesNodup callArgumentsAccepted

/-- Validate one output binding in the source environment. -/
def Entrypoint.validateOutputStep (e : Entrypoint) (output : Output) (env : TypeEnv) :
    Except Diagnostic (ForInStep TypeEnv) := do
  if (e.circuit.inputs.find? (·.name == output.name)).isSome then
    throw {span := output.span, message := s!"output '{output.name}' shadows a circuit input"}
  pure (.yield (env ++ [(output.name, output.ty)]))

/-- A successful output binding appends its name and type exactly once. -/
theorem Entrypoint.validateOutputStep_succeeded (e : Entrypoint) (output : Output)
    (env : TypeEnv) (step : ForInStep TypeEnv)
    (success : Entrypoint.validateOutputStep e output env = .ok step) :
    step = .yield (env ++ [(output.name, output.ty)]) := by
  unfold Entrypoint.validateOutputStep at success
  split at success
  · simp [throw, throwThe, Bind.bind, Except.bind] at success
  · exact (Except.ok.inj success).symm

/-- Validate and append the output bindings used by source effects. -/
def Entrypoint.validateOutputEnvironment (e : Entrypoint) : Except Diagnostic TypeEnv := do
  -- Typing permits private operands. Mandatory disclosure analysis decides
  -- whether their value/control dependence is authorized at a public sink.
  let env := e.circuit.inputs.map fun i => (i.name, i.ty)
  forIn e.circuit.outputs env (fun output env => Entrypoint.validateOutputStep e output env)

/-- Run pre-effect checks and build the source input/output type environment. -/
def Entrypoint.validateEffectPrefix (caps : Capabilities) (decls : List StateDecl)
    (e : Entrypoint) : Except Diagnostic TypeEnv := do
  Entrypoint.validateEffectPrechecks caps decls e
  Entrypoint.validateOutputEnvironment e

/-- Validate one effect's declaration and typed expression operands using the
same cases and checks used by entrypoint admission. -/
def Entrypoint.validateEffectBindings (caps : Capabilities) (decls : List StateDecl)
    (effect : Effect) (env : TypeEnv) : Except String (List (String × Ty)) := do
  match effect with
  | .readCell state destination ty =>
    if !caps.stateCells then throw "target lacks state cells"
    Entrypoint.requireState decls state (.cell ty)
    pure [(destination, ty)]
  | .readPublishedOpaque root pages destination =>
    if !caps.poseidonPermutationV1 || !caps.stateCells || !caps.stateMaps then
      throw "published OpaqueBytes read requires target 330"
    Entrypoint.requireState decls root (.cell .opaqueBytes)
    Entrypoint.requireState decls pages (.map .native (.bytes 31))
    pure [(destination, .opaqueBytes)]
  | .readMap state destination keyTy valueTy key =>
    if !caps.stateMaps then throw "target lacks state maps"
    Entrypoint.requireState decls state (.map keyTy valueTy)
    key.validate caps env
    pure [(destination, valueTy)]
  | .readMember state destination keyTy valueTy key =>
    if !caps.stateMaps then throw "target lacks state maps"
    Entrypoint.requireState decls state (.map keyTy valueTy)
    key.validate caps env
    pure [(destination, .bool)]
  | .readRecordMap state destination valueTy values parentKeys => do
    if !caps.stateMaps then throw "target lacks state maps"
    let (_, fields, foundValueTy) ← resolveRecordMap decls state values parentKeys
    unless foundValueTy == valueTy do throw "record Map value type mismatch"
    for key in parentKeys do key.validate caps env
    for (_, ty) in fields do ty.validate caps
    for value in values do match value with
      | .mk ty expression => ty.validate caps; expression.validate caps env
    pure [(destination, valueTy)]
  | .readRecordMapComposite state _destination valueType values destinations parentKeys => do
    if !caps.stateMaps then throw "target lacks state maps"
    let (_, _, keyFields) ← resolveRecordMapCompositeKey decls state values parentKeys
    let (_, foundValueType, valueFields) ←
      resolveRecordMapCompositeValue decls state parentKeys
    unless foundValueType == valueType do throw "record Map value type mismatch"
    for key in parentKeys do key.validate caps env
    for (_, ty) in keyFields ++ valueFields do ty.validate caps
    for value in values do match value with
      | .mk ty expression => ty.validate caps; expression.validate caps env
    unless destinations.map Prod.snd == valueFields.map Prod.snd do
      throw "record Map read destination field type mismatch"
    pure destinations
  | .memberRecordMap state destination values parentKeys => do
    if !caps.stateMaps then throw "target lacks state maps"
    let fields ← resolveAnyRecordMapKeyFields decls state values parentKeys
    for key in parentKeys do key.validate caps env
    for (_, ty) in fields do ty.validate caps
    for value in values do match value with
      | .mk ty expression => ty.validate caps; expression.validate caps env
    pure [(destination, .bool)]
  | .readContractAddress destination => do
    (.bytes 32 : Ty).validate caps
    pure [(destination, .bytes 32)]
  | .require condition =>
    condition.validate caps env
    pure []
  | .claimContractCall address entryPointHash commitment => do
    address.validate caps env
    entryPointHash.validate caps env
    commitment.validate caps env
    pure []
  | .shielded action nonce color amount address => do
    nonce.validate caps env
    color.validate caps env
    amount.validate caps env
    address.validate caps env
    match action with
    | .receive => pure ()
    | .input index immediate =>
      index.validate caps env
      if immediate then
        let .uint _ 0 := index | throw "immediate shielded input requires index zero"
    | .output isContract => isContract.validate caps env
    pure []
  | .claimShielded _ digest => do
    digest.validate caps env
    pure []
  | .mintShielded domain amount | .mintUnshielded domain amount => do
    domain.validate caps env
    amount.validate caps env
    pure []
  | .receiveShieldedToMap state nonce color amount selfAddress keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown shielded coin map '{state}'"
    unless keys.length ≤ 1 do
      throw "shielded coin receive supports at most one Bytes32 parent Map key"
    unless keys.all (fun parent => parent.ty == .bytes 32) do
      throw "shielded coin Map parent keys must be Bytes32"
    let .tree treeSchema := declaration.kind
      | throw s!"shielded coin receive requires a typed Bytes32-keyed tree Map '{state}'"
    let selected ← treeSchema.resolvePath keys
    let .map keyTy (.composite compositeEnv recordType) := selected
      | throw s!"shielded coin receive path must select a Bytes32-keyed coin Map '{state}'"
    unless keyTy == .bytes 32 do
      throw "shielded coin map key must be Bytes32"
    for key in keys do key.validate caps env
    discard (LedgerValueType.shieldedCoinRecordFields compositeEnv recordType)
    nonce.validate caps env
    color.validate caps env
    amount.validate caps env
    selfAddress.validate caps env
    pure []
  | .writeShieldedCoinCell state nonce color amount selfAddress => do
    if !caps.stateCells then throw "target lacks state cells"
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown qualified shielded coin Cell '{state}'"
    let .tree (.composite compositeEnv recordType) := declaration.kind
      | throw s!"qualified shielded coin write requires a root composite Cell '{state}'"
    discard (LedgerValueType.shieldedCoinRecordFields compositeEnv recordType)
    nonce.validate caps env
    color.validate caps env
    amount.validate caps env
    selfAddress.validate caps env
    pure []
  | .writeShieldedCoinCellTo state nonce color amount isContract recipient => do
    if !caps.stateCells then throw "target lacks state cells"
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown qualified shielded coin Cell '{state}'"
    let .tree (.composite compositeEnv recordType) := declaration.kind
      | throw s!"qualified shielded coin write requires a root composite Cell '{state}'"
    discard (LedgerValueType.shieldedCoinRecordFields compositeEnv recordType)
    nonce.validate caps env
    color.validate caps env
    amount.validate caps env
    isContract.validate caps env
    recipient.validate caps env
    pure []
  | .pushFrontCoin state nonce color amount selfAddress keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown qualified shielded coin List '{state}'"
    let .tree treeSchema := declaration.kind
      | throw s!"qualified shielded coin push requires a root List or nested List '{state}'"
    unless keys.length ≤ 13 do
      throw s!"qualified shielded coin push supports a List under at most 13 Maps '{state}'"
    let (compositeEnv, recordType, _) ← treeSchema.listPath keys
    discard (LedgerValueType.shieldedCoinRecordFields compositeEnv recordType)
    nonce.validate caps env
    color.validate caps env
    amount.validate caps env
    selfAddress.validate caps env
    pure []
  | .pushFrontCoinTo state nonce color amount isContract recipient keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown qualified shielded coin List '{state}'"
    let .tree treeSchema := declaration.kind
      | throw s!"qualified shielded coin push requires a root List or nested List '{state}'"
    unless keys.length ≤ 13 do
      throw s!"qualified shielded coin push supports a List under at most 13 Maps '{state}'"
    let (compositeEnv, recordType, _) ← treeSchema.listPath keys
    discard (LedgerValueType.shieldedCoinRecordFields compositeEnv recordType)
    nonce.validate caps env
    color.validate caps env
    amount.validate caps env
    isContract.validate caps env
    recipient.validate caps env
    pure []
  | .insertShieldedCoinSet state nonce color amount selfAddress keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    validateQualifiedCoinSetTarget decls state keys
    for key in keys do key.validate caps env
    nonce.validate caps env
    color.validate caps env
    amount.validate caps env
    selfAddress.validate caps env
    pure []
  | .insertShieldedCoinSetTo state nonce color amount isContract recipient keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    validateQualifiedCoinSetTarget decls state keys
    for key in keys do key.validate caps env
    nonce.validate caps env
    color.validate caps env
    amount.validate caps env
    isContract.validate caps env
    recipient.validate caps env
    pure []
  | @Effect.insertShieldedCoinMap state keyTy key nonce color amount isContract recipient keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    validateQualifiedCoinMapTarget decls state keyTy keys
    for pathKey in keys do pathKey.validate caps env
    key.validate caps env
    nonce.validate caps env
    color.validate caps env
    amount.validate caps env
    isContract.validate caps env
    recipient.validate caps env
    pure []
  | .insertShieldedCoinRecordMap state fields nonce color amount isContract recipient keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown qualified shielded coin Map '{state}'"
    let .tree schema := declaration.kind
      | throw s!"qualified coin insertion requires a recursive tree '{state}'"
    let expected ← (← schema.resolvePath keys).bookedRecordMapKeyFields keys.length
    unless expected.map Prod.snd == fields.map LedgerFieldExpr.ty do
      throw "record Map key field type mismatch"
    for pathKey in keys do pathKey.validate caps env
    for field in fields do match field with
      | .mk ty expression => ty.validate caps; expression.validate caps env
    nonce.validate caps env
    color.validate caps env
    amount.validate caps env
    isContract.validate caps env
    recipient.validate caps env
    pure []
  | .spendShieldedFromMap state nonce color amount recipient selfAddress => do
    if !caps.stateMaps then throw "target lacks state maps"
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown shielded coin map '{state}'"
    let .tree (.map keyTy (.composite compositeEnv recordType)) := declaration.kind
      | throw s!"shielded coin spend requires a root Bytes32-keyed tree Map '{state}'"
    unless keyTy == .bytes 32 do
      throw "shielded coin map key must be Bytes32"
    discard (LedgerValueType.shieldedCoinRecordFields compositeEnv recordType)
    nonce.validate caps env
    color.validate caps env
    amount.validate caps env
    recipient.validate caps env
    selfAddress.validate caps env
    pure []
  | .mergeShieldedFromMap state nonceA colorA amountA nonceB colorB amountB selfAddress _staged => do
    if !caps.stateMaps then throw "target lacks state maps"
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown shielded coin map '{state}'"
    let .tree (.map keyTy (.composite compositeEnv recordType)) := declaration.kind
      | throw s!"shielded coin merge requires a root Bytes32-keyed tree Map '{state}'"
    unless keyTy == .bytes 32 do
      throw "shielded coin map key must be Bytes32"
    discard (LedgerValueType.shieldedCoinRecordFields compositeEnv recordType)
    nonceA.validate caps env
    colorA.validate caps env
    amountA.validate caps env
    nonceB.validate caps env
    colorB.validate caps env
    amountB.validate caps env
    selfAddress.validate caps env
    pure []
  | .sendShieldedFromMap state nonce color inputAmount sendAmount recipient selfAddress _ => do
    if !caps.stateMaps then throw "target lacks state maps"
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown shielded coin map '{state}'"
    let .tree (.map keyTy (.composite compositeEnv recordType)) := declaration.kind
      | throw s!"shielded coin send requires a root Bytes32-keyed tree Map '{state}'"
    unless keyTy == .bytes 32 do
      throw "shielded coin map key must be Bytes32"
    discard (LedgerValueType.shieldedCoinRecordFields compositeEnv recordType)
    nonce.validate caps env
    color.validate caps env
    inputAmount.validate caps env
    sendAmount.validate caps env
    recipient.validate caps env
    selfAddress.validate caps env
    pure []
  | .relayShieldedImmediate nonce color amount recipient selfAddress => do
    nonce.validate caps env
    color.validate caps env
    amount.validate caps env
    recipient.validate caps env
    selfAddress.validate caps env
    pure []
  | .incUnshieldedInputs color amount isUnshielded
  | .incUnshieldedOutputs color amount isUnshielded => do
    color.validate caps env
    amount.validate caps env
    isUnshielded.validate caps env
    pure []
  | .claimUnshieldedCoinSpend color amount isUnshielded isContract recipient => do
    color.validate caps env
    amount.validate caps env
    isUnshielded.validate caps env
    isContract.validate caps env
    recipient.validate caps env
    pure []
  | .requireContractCaller address => do
    address.validate caps env
    pure []
  | .checkpoint => pure []
  | .readCaller destinations => do
    (.bytes 32 : Ty).validate caps
    pure destinations.types
  | .readTokenBalance destination color isUnshielded query => do
    color.validate caps env
    isUnshielded.validate caps env
    match query with
    | .exact => pure ()
    | .compare _ limit => limit.validate caps env
    pure [(destination, query.resultType)]
  | .blockTimeCompare destination _ deadline => do
    deadline.validate caps env
    pure [(destination, .bool)]
  | .emitEvent _ payload =>
    payload.validate caps env
    pure []
  | .writeCell state ty value =>
    if !caps.stateCells then throw "target lacks state cells"
    Entrypoint.requireState decls state (.cell ty)
    value.validate caps env
    pure []
  | .publishPagedOpaque root pages raw rootField =>
    if !caps.poseidonPermutationV1 || !caps.stateCells || !caps.stateMaps then
      throw "paged OpaqueBytes publication requires target 330"
    Entrypoint.requireState decls root (.cell .opaqueBytes)
    Entrypoint.requireState decls pages (.map .native (.bytes 31))
    raw.validate caps env
    rootField.validate caps env
    pure []
  | .beginPagedOpaqueV2 owner session logicalLength expectedRoot => do
    if !caps.poseidonPermutationV1 || !caps.stateCells || !caps.stateMaps then
      throw "paged OpaqueBytes V2 begin requires target 330"
    owner.validate caps env
    session.validate caps env
    logicalLength.validate caps env
    expectedRoot.validate caps env
    pure []
  | .stagePagedOpaqueV2 root pages chunk0 chunk1 chunk2 chunk3 owner session
      cursor logicalLength lane0 lane1 lane2 pendingRatePresent pendingRateField
      rawCarry carryLength expectedRoot => do
    if !caps.poseidonPermutationV1 || !caps.stateCells || !caps.stateMaps then
      throw "paged OpaqueBytes V2 stage requires target 330"
    Entrypoint.requireState decls root (.cell .opaqueBytes)
    Entrypoint.requireState decls pages (.map .native (.bytes 1023))
    for chunk in [chunk0, chunk1, chunk2, chunk3] do chunk.validate caps env
    owner.validate caps env
    session.validate caps env
    cursor.validate caps env
    logicalLength.validate caps env
    lane0.validate caps env
    lane1.validate caps env
    lane2.validate caps env
    pendingRatePresent.validate caps env
    pendingRateField.validate caps env
    rawCarry.validate caps env
    carryLength.validate caps env
    expectedRoot.validate caps env
    pure []
  | .finalizePagedOpaqueV2 root pages chunk0 chunk1 chunk2 chunk3 computedRoot => do
    if !caps.poseidonPermutationV1 || !caps.stateCells || !caps.stateMaps then
      throw "paged OpaqueBytes V2 finalization requires target 330"
    Entrypoint.requireState decls root (.cell .opaqueBytes)
    Entrypoint.requireState decls pages (.map .native (.bytes 1023))
    for chunk in [chunk0, chunk1, chunk2, chunk3] do chunk.validate caps env
    computedRoot.validate caps env
    pure []
  | .writeMap state keyTy valueTy key value =>
    if !caps.stateMaps then throw "target lacks state maps"
    Entrypoint.requireState decls state (.map keyTy valueTy)
    key.validate caps env
    value.validate caps env
    pure []
  | .writeRecordMap state values valueTy value parentKeys => do
    if !caps.stateMaps then throw "target lacks state maps"
    let (_, fields, foundValueTy) ← resolveRecordMap decls state values parentKeys
    unless foundValueTy == valueTy do throw "record Map value type mismatch"
    for key in parentKeys do key.validate caps env
    for (_, ty) in fields do ty.validate caps
    for field in values do match field with
      | .mk ty expression => ty.validate caps; expression.validate caps env
    valueTy.validate caps
    value.validate caps env
    pure []
  | .writeRecordMapComposite state valueType keyValues valueValues parentKeys => do
    if !caps.stateMaps then throw "target lacks state maps"
    let (_, _, keyFields) ← resolveRecordMapCompositeKey decls state keyValues parentKeys
    let (_, foundValueType, valueFields) ←
      resolveRecordMapCompositeValue decls state parentKeys
    unless foundValueType == valueType do throw "record Map value type mismatch"
    unless valueFields.map Prod.snd == valueValues.map LedgerFieldExpr.ty do
      throw "record Map value field type mismatch"
    for key in parentKeys do key.validate caps env
    for (_, ty) in keyFields ++ valueFields do ty.validate caps
    for field in keyValues ++ valueValues do match field with
      | .mk ty expression => ty.validate caps; expression.validate caps env
    pure []
  | .removeRecordMap state values parentKeys => do
    if !caps.stateMaps then throw "target lacks state maps"
    let fields ← resolveAnyRecordMapKeyFields decls state values parentKeys
    for key in parentKeys do key.validate caps env
    for (_, ty) in fields do ty.validate caps
    for field in values do match field with
      | .mk ty expression => ty.validate caps; expression.validate caps env
    pure []
  | .requireAbsent state keyTy key =>
    if !caps.stateMaps then throw "target lacks state maps"
    match decls.find? (·.name == state) with
    | some {kind := .map found _, ..} =>
      if found != keyTy then throw s!"state key type mismatch for '{state}'"
    | _ => throw s!"unknown map state '{state}'"
    key.validate caps env
    pure []
  | .readPath state destination keys valueTy => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let .scalar found ← resolveTreeState decls state keys
      | throw "nested map read must select a scalar value"
    unless found == valueTy do throw "nested map read value type mismatch"
    valueTy.validate caps
    pure [(destination, valueTy)]
  | .memberPath state destination keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let some decl := decls.find? (·.name == state)
      | throw s!"unknown map or set state '{state}'"
    let some schema := decl.kind.pathSchema
      | throw s!"state '{state}' is not a map or set"
    discard (schema.entryParent keys)
    pure [(destination, .bool)]
  | .memberRecordSet state destination keys values => do
    if !caps.stateMaps then throw "target lacks state maps"
    let fields ← resolveRecordSetFields decls state keys values
    for key in keys do key.validate caps env
    for (_, ty) in fields do ty.validate caps
    for value in values do
      match value with
      | .mk ty expression => do
        ty.validate caps
        expression.validate caps env
    pure [(destination, .bool)]
  | .mapIsEmpty state destination keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let some decl := decls.find? (·.name == state)
      | throw s!"unknown map or set state '{state}'"
    decl.kind.validateCollectionPath keys
    pure [(destination, .bool)]
  | .mapSize state destination keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let some decl := decls.find? (·.name == state)
      | throw s!"unknown map or set state '{state}'"
    decl.kind.validateCollectionPath keys
    pure [(destination, .uint (2 ^ 64 - 1))]
  | .counterRead state destination keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    validateCounterEffect decls state keys
    pure [(destination, .uint (2 ^ 64 - 1))]
  | .counterLessThan state destination keys threshold => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    validateCounterEffect decls state keys
    threshold.validate caps env
    pure [(destination, .bool)]
  | .counterAdjust state keys _ amount => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    validateCounterEffect decls state keys
    amount.validate caps env
    pure []
  | .counterReset state keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    validateCounterEffect decls state keys
    pure []
  | .listLength state destination keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    discard (resolveListState decls state keys)
    pure [(destination, .uint (2 ^ 64 - 1))]
  | .listHead state _ keys type destinations => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let (_, foundType, fields) ← resolveListState decls state keys
    unless foundType == type do throw "list head record type mismatch"
    unless fields.map Prod.snd == destinations.map Prod.snd do
      throw "list head destination count mismatch"
    unless uniqueNames (destinations.map Prod.fst) do throw "duplicate list head destination"
    for (_, ty) in fields do ty.validate caps
    pure destinations
  | .listPushFront state keys type values => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let (_, foundType, fields) ← resolveListState decls state keys
    unless foundType == type do throw "list push record type mismatch"
    unless fields.map Prod.snd == values.map LedgerFieldExpr.ty do
      throw "list push record field type mismatch"
    for (_, ty) in fields do ty.validate caps
    for value in values do
      match value with
      | .mk ty expression => do
        ty.validate caps
        expression.validate caps env
    pure []
  | .listPopFront state keys | .listReset state keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    discard (resolveListState decls state keys)
    pure []
  | .merkleTreeIsFull state destination => do
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown MerkleTree state '{state}'"
    let some depth := declaration.kind.merkleTreeDepth?
      | throw s!"unknown MerkleTree state '{state}'"
    unless 2 ≤ depth && depth ≤ 32 do
      throw "MerkleTree depth must be between 2 and 32"
    pure [(destination, .bool)]
  | .merkleTreeCheckRoot state expected destination => do
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown MerkleTree state '{state}'"
    let some depth := declaration.kind.merkleTreeDepth?
      | throw s!"unknown MerkleTree state '{state}'"
    unless 2 ≤ depth && depth ≤ 32 do
      throw "MerkleTree depth must be between 2 and 32"
    expected.validate caps env
    pure [(destination, .bool)]
  | .merkleTreeInsertHash state hash => do
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown MerkleTree state '{state}'"
    let some depth := declaration.kind.merkleTreeDepth?
      | throw s!"unknown MerkleTree state '{state}'"
    unless 2 ≤ depth && depth ≤ 32 do
      throw "MerkleTree depth must be between 2 and 32"
    hash.validate caps env
    pure []
  | .merkleTreeInsertHashIndex state hash index => do
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown MerkleTree state '{state}'"
    let some depth := declaration.kind.merkleTreeDepth?
      | throw s!"unknown MerkleTree state '{state}'"
    unless 2 ≤ depth && depth ≤ 32 do
      throw "MerkleTree depth must be between 2 and 32"
    hash.validate caps env
    index.validate caps env
    pure []
  | .merkleTreeReset state => do
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown MerkleTree state '{state}'"
    let some depth := declaration.kind.merkleTreeDepth?
      | throw s!"unknown MerkleTree state '{state}'"
    unless 2 ≤ depth && depth ≤ 32 do
      throw "MerkleTree depth must be between 2 and 32"
    pure []
  | .merkleTreeResetHistory state => do
    let some declaration := decls.find? (·.name == state)
      | throw s!"unknown MerkleTree state '{state}'"
    let .historicMerkleTree depth := declaration.kind
      | throw "resetHistory requires a HistoricMerkleTree"
    unless 2 ≤ depth && depth ≤ 32 do
      throw "HistoricMerkleTree depth must be between 2 and 32"
    pure []
  | .merkleTreeIsFullAt state keys destination => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    discard (resolveMerkleTreePath decls state keys)
    pure [(destination, .bool)]
  | .merkleTreeCheckRootAt state keys expected destination => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    discard (resolveMerkleTreePath decls state keys)
    expected.validate caps env
    pure [(destination, .bool)]
  | .merkleTreeInsertHashAt state keys hash => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    discard (resolveMerkleTreePath decls state keys)
    hash.validate caps env
    pure []
  | .merkleTreeInsertHashIndexAt state keys hash index => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    discard (resolveMerkleTreePath decls state keys)
    hash.validate caps env
    index.validate caps env
    pure []
  | .merkleTreeResetAt state keys depth historic emptyHistory => do
    if !caps.stateMaps then throw "target lacks state maps"
    if emptyHistory && keys.isEmpty then
      throw "empty-history reset requires a nested HistoricMerkleTree"
    for key in keys do key.validate caps env
    let (foundDepth, foundHistoric) ← resolveMerkleTreePath decls state keys
    unless depth == foundDepth && historic == foundHistoric do
      throw "nested MerkleTree reset schema mismatch"
    if emptyHistory && !historic then
      throw "empty-history reset requires a HistoricMerkleTree"
    pure []
  | .merkleTreeResetHistoryAt state keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let (_, historic) ← resolveMerkleTreePath decls state keys
    unless historic do throw "resetHistory requires a HistoricMerkleTree"
    pure []
  | .insertPath state keys valueTy value
  | .writePath state keys valueTy value => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let .scalar found ← resolveTreeState decls state keys
      | throw "nested scalar write must select a scalar value"
    unless found == valueTy do throw "nested scalar write value type mismatch"
    value.validate caps env
    pure []
  | .readCompositePath state _ keys type destinations => do
    for key in keys do key.validate caps env
    let (compositeEnv, foundType) ← if keys.isEmpty then do
      if !caps.stateCells then throw "target lacks state cells"
      let some declaration := decls.find? (·.name == state)
        | throw s!"unknown root composite Cell '{state}'"
      let .tree (.composite compositeEnv foundType) := declaration.kind
        | throw "root composite read must target a checked record Cell"
      pure (compositeEnv, foundType)
    else do
      if !caps.stateMaps then throw "target lacks state maps"
      let .composite compositeEnv foundType ← resolveTreeState decls state keys
        | throw "nested composite read must select a composite value"
      pure (compositeEnv, foundType)
    unless foundType == type do throw "nested composite read type mismatch"
    let fields ← if keys.isEmpty then
      LedgerValueType.cellRecordFields compositeEnv type
    else LedgerValueType.mapRecordFields compositeEnv type
    unless fields.map Prod.snd == destinations.map Prod.snd do
      throw "nested composite read destination count mismatch"
    unless uniqueNames (destinations.map Prod.fst) do throw "duplicate nested composite read destination"
    for (_, ty) in fields do ty.validate caps
    pure destinations
  | .writeCompositePath state keys type values => do
    for key in keys do key.validate caps env
    let fields ← if keys.isEmpty then do
      if !caps.stateCells then throw "target lacks state cells"
      let some declaration := decls.find? (·.name == state)
        | throw s!"unknown root composite Cell '{state}'"
      let .tree (.composite compositeEnv foundType) := declaration.kind
        | throw "root composite write must target a checked record Cell"
      unless foundType == type do throw "nested composite write type mismatch"
      LedgerValueType.cellWriteEffectFields compositeEnv type values
    else do
      if !caps.stateMaps then throw "target lacks state maps"
      let .composite compositeEnv foundType ← resolveTreeState decls state keys
        | throw "nested composite write must select a composite value"
      unless foundType == type do throw "nested composite write type mismatch"
      LedgerValueType.mapRecordWriteFields compositeEnv type
    unless fields.map Prod.snd == values.map LedgerFieldExpr.ty do
      throw "nested composite write field type mismatch"
    for (_, ty) in fields do ty.validate caps
    for value in values do
      match value with
      | .mk ty expression => do
        ty.validate caps
        expression.validate caps env
    pure []
  | .emptyMapPath state keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let some decl := decls.find? (·.name == state)
      | throw s!"unknown map or set state '{state}'"
    decl.kind.validateCollectionPath keys
    pure []
  | .setInsert state keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let some decl := decls.find? (·.name == state)
      | throw s!"unknown set state '{state}'"
    let some schema := decl.kind.pathSchema
      | throw s!"state '{state}' is not a set"
    let .set _ ← schema.entryParent keys
      | throw "set insertion path must select a Set"
    pure []
  | .setInsertRecord state keys values | .removeRecordSet state keys values => do
    if !caps.stateMaps then throw "target lacks state maps"
    let fields ← resolveRecordSetFields decls state keys values
    for key in keys do key.validate caps env
    for (_, ty) in fields do ty.validate caps
    for value in values do
      match value with
      | .mk ty expression => do
        ty.validate caps
        expression.validate caps env
    pure []
  | .removePath state keys => do
    if !caps.stateMaps then throw "target lacks state maps"
    for key in keys do key.validate caps env
    let some decl := decls.find? (·.name == state)
      | throw s!"unknown map or set state '{state}'"
    let some schema := decl.kind.pathSchema
      | throw s!"state '{state}' is not a map or set"
    schema.removalPath keys
    pure []

/-- Run source write gating before guard and operand validation. -/
def Entrypoint.validateEffectWriteGate (decls : List StateDecl) (e : Entrypoint)
    (effect : Effect) (index : Nat) : Except Diagnostic Unit := do
  let span := e.effectSpans[index]?.getD e.span
  if let some stateName := effect.writeTarget then
    if let some state := decls.find? (·.name == stateName) then
      if state.sealed then
        throw {span, message := s!"sealed state '{stateName}' cannot be written by an entrypoint"}

/-- Validate a source effect guard and its supported effect class. -/
def Entrypoint.validateEffectGuard (caps : Capabilities) (e : Entrypoint)
    (effect : Effect) (index : Nat) (env : TypeEnv) : Except Diagnostic Unit := do
  let span := e.effectSpans[index]?.getD e.span
  if let some condition := e.effectGuardAt index then
    match condition.validate caps env with
    | .error message => throw {span, message}
    | .ok _ => pure ()
    match effect with
    | .readCell .. | .readMap .. | .readMember .. | .writeCell .. | .writeMap .. |
        .claimContractCall .. | .claimShielded .. | .shielded .receive .. | .shielded (.output ..) .. |
        .requireContractCaller .. | .checkpoint | .emitEvent .. |
        .readContractAddress .. | .readTokenBalance .. | .mintShielded .. | .mintUnshielded .. |
        .incUnshieldedInputs .. | .incUnshieldedOutputs .. | .claimUnshieldedCoinSpend .. |
        .readPath .. | .memberPath .. | .memberRecordSet .. | .readRecordMap .. |
        .readRecordMapComposite .. | .memberRecordMap .. | .writeRecordMap .. |
        .writeRecordMapComposite .. | .removeRecordMap .. |
        .mapIsEmpty .. | .mapSize .. |
        .insertPath .. | .writePath .. | .emptyMapPath .. | .setInsert .. |
        .setInsertRecord .. | .removeRecordSet .. |
        .readCompositePath .. | .writeCompositePath .. | .counterRead .. | .counterLessThan .. |
        .counterAdjust .. | .counterReset .. | .listLength .. | .listHead .. |
        .listPushFront .. | .listPopFront .. | .listReset .. | .removePath .. |
        .readCaller .. | .blockTimeCompare .. | .merkleTreeIsFull .. | .merkleTreeCheckRoot .. |
        .merkleTreeInsertHash .. | .merkleTreeInsertHashIndex .. | .merkleTreeReset .. |
        .merkleTreeResetHistory .. | .merkleTreeIsFullAt .. |
        .merkleTreeCheckRootAt .. | .merkleTreeInsertHashAt .. |
        .merkleTreeInsertHashIndexAt .. | .merkleTreeResetAt .. |
        .merkleTreeResetHistoryAt .. => pure ()
    | .require _ => pure ()
    | _ =>
      throw {span := span, message := "native guards are supported only on ledger reads, writes, and require effects"}

/-- Preserve the source diagnostic span when typed effect validation fails. -/
def Entrypoint.validateEffectBindingsDiagnostic (caps : Capabilities)
    (decls : List StateDecl) (e : Entrypoint) (effect : Effect) (env : TypeEnv) :
    Except Diagnostic (List (String × Ty)) :=
  match Entrypoint.validateEffectBindings caps decls effect env with
  | .error message => .error {span := e.span, message}
  | .ok bindings => .ok bindings

/-- Check and append the bindings produced by one source effect in order. -/
private def validateEffectBindingEnvironment (span : SourceSpan) (incoming : TypeEnv)
    (bindings : List (String × Ty)) : Except Diagnostic TypeEnv :=
  match bindings with
  | [] => .ok incoming
  | (name, ty) :: rest =>
    if (incoming.lookup name).isSome then
      .error {span, message := s!"state read shadows '{name}'"}
    else
      validateEffectBindingEnvironment span (incoming ++ [(name, ty)]) rest

/-- Validate one ordered source effect using the production entrypoint rules. -/
def Entrypoint.validateEffectStep (caps : Capabilities) (decls : List StateDecl)
    (e : Entrypoint) (effect : Effect) (index : Nat) (incoming : TypeEnv) :
    Except Diagnostic (ForInStep TypeEnv) := do
  Entrypoint.validateEffectWriteGate decls e effect index
  Entrypoint.validateEffectGuard caps e effect index incoming
  let bindings ← Entrypoint.validateEffectBindingsDiagnostic caps decls e effect incoming
  let env ← validateEffectBindingEnvironment e.span incoming bindings
  pure (.yield env)

/-- Run the production source effect checks in their original order. -/
def Entrypoint.validateEffectLoop (caps : Capabilities) (decls : List StateDecl)
    (e : Entrypoint) (initial : TypeEnv) : Except Diagnostic TypeEnv :=
  forIn e.effects.zipIdx initial (fun item env =>
    Entrypoint.validateEffectStep caps decls e item.1 item.2 env)

/-- Validate entrypoint return values after all source effects. -/
def Entrypoint.validateEffectSuffix (caps : Capabilities) (e : Entrypoint)
    (env : TypeEnv) : Except Diagnostic Unit := do
  unless uniqueNames (e.returns.map (·.name)) do
    throw {span := e.span, message := "duplicate entrypoint return label"}
  unless (e.returns.map Output.nativeReturnFieldCount).sum ≤ maxEntrypointReturnFields do
    throw {span := e.span, message := "entrypoint return field limit exceeded"}
  for output in e.returns do
    if (env.lookup output.name).isSome then
      throw {span := output.span, message := s!"entrypoint return '{output.name}' shadows a source binding"}
    match output.ty.validatePublicReturn caps with
    | .error message => throw {span := output.span, message}
    | .ok _ => pure ()
    match output.value.validate caps env with
    | .error message => throw {span := output.span, message}
    | .ok _ => pure ()
  unless uniqueNames (e.returnViews.map (·.name)) do
    throw {span := e.span, message := "duplicate logical entrypoint return name"}
  unless e.returnViews.length ≤ maxEntrypointReturnFields do
    throw {span := e.span, message := "entrypoint logical return view limit exceeded"}
  let mut groupedFields : List String := []
  for view in e.returnViews do
    unless !view.name.isEmpty do
      throw {span := e.span, message := "logical entrypoint return name must not be empty"}
    if (e.returns.any (·.name == view.name)) then
      throw {span := e.span, message := s!"logical return '{view.name}' conflicts with a physical return field"}
    unless uniqueNames view.fields do
      throw {span := e.span, message := s!"duplicate physical field in logical return '{view.name}'"}
    let checked ← match Types.checkedExpansion Types.defaultLimits view.environment view.type e.span with
      | .ok checked => pure checked
      | .error diagnostic => throw {span := e.span, message := diagnostic.message}
    let byteRanges := layoutByteRanges checked.value
    unless uniqueNames (view.packedBytesFields.map (fun field => toString field.leafOffset)) do
      throw {span := e.span, message := s!"duplicate packed byte return leaf offset in '{view.name}'"}
    let mut packedReduction := 0
    let mut packedNames : List String := []
    let mut previousEnd := 0
    let mut firstPacked := true
    for packed in view.packedBytesFields do
      unless packed.byteLength > 0 && byteRanges.contains (packed.leafOffset, packed.byteLength) do
        throw {span := e.span, message := s!"packed return '{view.name}' does not select a Bytes field"}
      unless packed.chunkWidths == fabChunkWidths packed.byteLength &&
          packed.fields.length == packed.chunkWidths.length do
        throw {span := e.span, message := s!"packed return '{view.name}' has invalid FAB chunk widths"}
      unless firstPacked || previousEnd ≤ packed.leafOffset do
        throw {span := e.span, message := s!"packed return '{view.name}' fields overlap or are out of logical order"}
      firstPacked := false
      previousEnd := packed.leafOffset + packed.byteLength
      unless uniqueNames packed.fields do
        throw {span := e.span, message := s!"duplicate packed return field in '{view.name}'"}
      unless uniqueNames (packedNames ++ packed.fields) do
        throw {span := e.span, message := s!"packed return field is used more than once in '{view.name}'"}
      packedNames := packedNames ++ packed.fields
      let contiguous := (view.fields.dropWhile (· != packed.fields.headD "")).take packed.fields.length
      unless contiguous == packed.fields do
        throw {span := e.span, message := s!"packed return '{view.name}' chunks must be contiguous"}
      packedReduction := packedReduction + packed.byteLength - packed.fields.length
    unless packedReduction ≤ checked.expandedLeaves &&
        view.fields.length == view.physicalFieldCount checked.expandedLeaves do
      throw {span := e.span, message := s!"logical return '{view.name}' field count does not match its type"}
    unless view.fields.length ≤ maxEntrypointReturnFields do
      throw {span := e.span, message := "entrypoint return field limit exceeded"}
    let fieldsInEntryOrder := e.returns.filterMap fun output =>
      if view.fields.contains output.name then some output.name else none
    unless fieldsInEntryOrder == view.fields do
      throw {span := e.span, message := s!"logical return '{view.name}' fields do not follow physical return order"}
    for fieldName in view.fields do
      if groupedFields.contains fieldName then
        throw {span := e.span, message := s!"physical return field '{fieldName}' belongs to multiple logical returns"}
      groupedFields := groupedFields ++ [fieldName]
    unless packedNames.all view.fields.contains do
      throw {span := e.span, message := s!"packed return '{view.name}' references a field outside its view"}
    let mut logicalIndex := 0
    let mut physicalIndex := 0
    let logicalTypes := layoutReturnFieldTypes checked.value
    let mut physicalTypes : List Ty := []
    while logicalIndex < checked.expandedLeaves do
      if let some packed := view.packedBytesFields.find? (·.leafOffset == logicalIndex) then
        unless (view.fields.drop physicalIndex).take packed.fields.length == packed.fields do
          throw {span := e.span, message := s!"packed return '{view.name}' fields do not follow schema order"}
        logicalIndex := logicalIndex + packed.byteLength
        physicalIndex := physicalIndex + packed.fields.length
        physicalTypes := physicalTypes ++ List.replicate packed.fields.length .native
      else
        let some type := logicalTypes[logicalIndex]?
          | throw {span := e.span, message := s!"logical return '{view.name}' is missing a field type"}
        logicalIndex := logicalIndex + 1
        physicalIndex := physicalIndex + 1
        physicalTypes := physicalTypes ++ [type]
    unless physicalIndex == view.fields.length do
      throw {span := e.span, message := s!"logical return '{view.name}' mapping leaves physical fields unused"}
    for (fieldName, type) in view.fields.zip physicalTypes do
      let some output := e.returns.find? (·.name == fieldName)
        | throw {span := e.span, message := s!"logical return '{view.name}' references missing physical field '{fieldName}'"}
      unless output.ty == type do
        throw {span := output.span, message := s!"logical return field '{fieldName}' does not match its physical type"}

/-- Validate state names, typed reads, guards and writes in execution order. -/
def Entrypoint.validate (caps : Capabilities) (decls : List StateDecl)
    (e : Entrypoint) : Except Diagnostic Unit := do
  let env ← Entrypoint.validateEffectPrefix caps decls e
  let final ← Entrypoint.validateEffectLoop caps decls e env
  Entrypoint.validateEffectSuffix caps e final

/-- A successful entrypoint validation proves every declared native call
argument names a private circuit input. -/
theorem Entrypoint.validate_callInputs_private (caps : Capabilities)
    (decls : List StateDecl) (e : Entrypoint)
    (inputNamesNodup : (e.circuit.inputs.map (·.name)).Nodup)
    (accepted : Entrypoint.validate caps decls e = .ok ()) :
    ∀ input ∈ e.circuit.inputs, input.name ∈ e.callInputs →
      input.visibility = .private := by
  unfold Entrypoint.validate at accepted
  rcases except_bind_ok.mp accepted with ⟨initial, prefixAccepted, _⟩
  unfold Entrypoint.validateEffectPrefix at prefixAccepted
  rcases except_bind_ok.mp prefixAccepted with ⟨_, prechecksAccepted, _⟩
  exact Entrypoint.validateEffectPrechecks_callInputs_private caps decls e
    inputNamesNodup prechecksAccepted

private theorem validateEffectBindingEnvironment_succeeded (e : Entrypoint)
    (incoming : TypeEnv) (bindings : List (String × Ty)) (final : TypeEnv)
    (success : validateEffectBindingEnvironment e.span incoming bindings = .ok final) :
    final = incoming ++ bindings ∧
      (∀ binding, bindings.head? = some binding → incoming.lookup binding.1 = none) := by
  induction bindings generalizing incoming final with
  | nil =>
    simp [validateEffectBindingEnvironment] at success
    cases success
    constructor
    · simp
    · intro binding head
      simp at head
  | cons binding rest ih =>
    cases binding with
    | mk name ty =>
      cases lookup : incoming.lookup name with
      | none =>
        simp [validateEffectBindingEnvironment, lookup] at success
        obtain ⟨shape, _⟩ := ih (incoming ++ [(name, ty)]) final success
        constructor
        · simpa [List.append_assoc] using shape
        · intro binding head
          simp only [List.head?_cons] at head
          cases head
          exact lookup
      | some value =>
        simp [validateEffectBindingEnvironment, lookup] at success

/-- Successful source-effect execution exposes the validated operand bindings,
their ordered type-environment extension, and the first-binding freshness check. -/
theorem Entrypoint.validateEffectStep_succeeded (caps : Capabilities)
    (decls : List StateDecl) (e : Entrypoint) (effect : Effect) (index : Nat)
    (incoming : TypeEnv) (step : ForInStep TypeEnv)
    (success : Entrypoint.validateEffectStep caps decls e effect index incoming = .ok step) :
    ∃ bindings,
      Entrypoint.validateEffectBindings caps decls effect incoming = .ok bindings ∧
      (∀ binding, bindings.head? = some binding → incoming.lookup binding.1 = none) ∧
      step = .yield (incoming ++ bindings) := by
  unfold Entrypoint.validateEffectStep at success
  rcases except_bind_ok.mp success with ⟨_, _, afterWriteGate⟩
  rcases except_bind_ok.mp afterWriteGate with ⟨_, _, afterGuard⟩
  rcases except_bind_ok.mp afterGuard with ⟨bindings, diagnosticAccepted, afterBindings⟩
  rcases except_bind_ok.mp afterBindings with ⟨final, environmentAccepted, yielded⟩
  have rawBindings :
      Entrypoint.validateEffectBindings caps decls effect incoming = .ok bindings := by
    unfold Entrypoint.validateEffectBindingsDiagnostic at diagnosticAccepted
    cases checked : Entrypoint.validateEffectBindings caps decls effect incoming with
    | error message => simp [checked] at diagnosticAccepted
    | ok actual =>
      have same : actual = bindings := by
        simpa [checked] using diagnosticAccepted
      cases same
      rfl
  obtain ⟨finalShape, firstFresh⟩ := validateEffectBindingEnvironment_succeeded e
    incoming bindings final environmentAccepted
  have stepShape : step = .yield final := (Except.ok.inj yielded).symm
  refine ⟨bindings, rawBindings, ?_, ?_⟩
  · intro binding head
    exact firstFresh binding head
  rw [finalShape] at stepShape
  exact stepShape

/-- Successful entrypoint validation exposes the exact source effect loop it
ran, with the same prefix environment and ordered effect list. -/
theorem Entrypoint.validate_effect_loop_of_success
    (caps : Capabilities) (decls : List StateDecl) (e : Entrypoint)
    (accepted : e.validate caps decls = .ok ()) :
    ∃ initial final,
      Entrypoint.validateEffectPrefix caps decls e = .ok initial ∧
      Entrypoint.validateEffectLoop caps decls e initial = .ok final := by
  unfold Entrypoint.validate at accepted
  rcases except_bind_ok.mp accepted with ⟨initial, prefixAccepted, afterPrefix⟩
  rcases except_bind_ok.mp afterPrefix with ⟨final, effectsAccepted, _⟩
  exact ⟨initial, final, prefixAccepted, effectsAccepted⟩

def Contract.validate (caps : Capabilities) (c : Contract) : Except Diagnostic Unit := do
  if !uniqueNames (c.state.map (·.name)) then
    throw {span := c.span, message := "duplicate state declaration"}
  if !uniqueNames (c.entrypoints.map (·.name)) then
    throw {span := c.span, message := "duplicate contract entrypoint"}
  if let some first := c.entrypoints.head? then
    unless c.entrypoints.all (fun entry => entry.pagedBindingsV2 == first.pagedBindingsV2) do
      throw {span := c.span, message :=
        "all entrypoints must share the contract's paged OpaqueBytes V2 bindings"}
    if !first.pagedBindingsV2.isEmpty then
      unless c.state.length == 16 &&
          c.entrypoints.all (fun entry => entry.pagedBindings.isEmpty) do
        throw {span := c.span, message :=
          "paged OpaqueBytes V2 requires exactly 16 state slots and no V1 binding"}
  for decl in c.state do
    if decl.sealed && !(match decl.kind with
        | .cell _ | .map .. | .opaqueString | .tree (.composite ..) => true
        | kind => kind.isDefaultEmptyRoot) then
      throw {span := decl.span, message := "only cells, maps, checked record Cells, root Counters, root scalar Lists and root Sets can be sealed"}
    if decl.kind == .opaqueString && !decl.sealed then
      throw {span := decl.span, message := "OpaqueString state must be sealed"}
    if let some alignment := decl.cellAlignment? then
      match alignment, decl.kind with
      | .u128, .cell (.uint maximum) =>
        unless maximum == 2 ^ 128 - 1 do
          throw {span := decl.span, message := "u128 cell alignment requires UInt 128"}
      | _, _ =>
        throw {span := decl.span, message := "cell alignment applies only to UInt 128 cells"}
    let types := match decl.kind with
      | .cell ty => [ty]
      | .map keyTy valueTy => [keyTy, valueTy]
      | .tree _ => []
      | .merkleTree _ | .historicMerkleTree _ => []
      | .opaqueString => []
    for ty in types do
      let validation := match decl.kind with
        | .cell _ => validateCellStateScalar caps ty
        | _ => validateStateScalar caps ty
      match validation with
      | .error message => throw {span := decl.span, message}
      | .ok _ => pure ()
    if let .tree schema := decl.kind then
      match schema.validateCellRoot caps with
      | .error message => throw {span := decl.span, message}
      | .ok _ => pure ()
    if let some depth := decl.kind.merkleTreeDepth? then
      unless 2 ≤ depth && depth ≤ 32 do
        throw {span := decl.span, message := "MerkleTree depth must be between 2 and 32"}
  if let some constructor := c.constructor then
    Constructor.validate caps c.state constructor c.span
  for entry in c.entrypoints do entry.validate caps c.state

end Noctium
