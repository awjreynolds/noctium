import Noctium.Core
import Noctium.Limits
import Noctium.Types.Composite

namespace Noctium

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
  | ult (a : Expr (.uint m)) (b : Expr (.uint n)) : Expr .bool
  deriving Repr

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

end Noctium
