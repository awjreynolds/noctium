import Noctium.Disclosure
import Noctium.Merkle
import Noctium.Wire

namespace Noctium

abbrev Ty.Denote : Ty → Type
  | .native => Nat
  | .bool => Bool
  | .uint _ => Nat
  | .bytes _ => List Nat
  | .opaqueBytes => List Nat
  | .opaqueString => String
  | .jubjubScalar => Nat
  | .jubjubPoint => Nat × Nat
  | .foreign kind => kind.Denote

inductive Value where
  | native (value : Nat)
  | bool (value : Bool)
  | uint (maximum value : Nat)
  | bytes (length : Nat) (value : List Nat)
  | opaqueBytes (value : List Nat)
  | opaqueString (value : String)
  | jubjubScalar (value : Nat)
  | jubjubPoint (x y : Nat)
  | foreignBase (curve : Foreign.Curve) (value : Nat)
  | foreignScalar (curve : Foreign.Curve) (value : Nat)
  | foreignPoint (curve : Foreign.Curve) (value : Foreign.Point)
  /-- One record key in declaration order, with canonical field payloads. -/
  | record (fields : List (Ty × List Nat))
  deriving Repr, BEq, DecidableEq

/-- Logical OpaqueBytes payloads retain the 1 MiB budget. Their nonempty
Compress atom adds one terminator byte. Fixed-width bytes have another limit. -/
def maxOpaqueBytesLength : Nat := maxOpaqueStringBytes

/-- Logical OpaqueBytes are distinct from the canonical FAB atom. The marker
preserves trailing zero bytes and makes every nonempty atom end in nonzero. -/
def encodeOpaqueBytes (bytes : List Nat) : List Nat :=
  if bytes.isEmpty then [] else bytes ++ [1]

/-- Reverse the logical envelope. A single marker has no nonempty payload and
is rejected; the empty atom is the only encoding of the empty value. -/
def decodeOpaqueBytes (atom : List Nat) : Option (List Nat) :=
  if atom.isEmpty then some []
  else if atom.length > 1 && atom.getLast? == some 1 then some atom.dropLast
  else none

theorem decodeOpaqueBytes_encode (bytes : List Nat) :
    decodeOpaqueBytes (encodeOpaqueBytes bytes) = some bytes := by
  cases bytes with
  | nil => rfl
  | cons first rest =>
    change decodeOpaqueBytes ((first :: rest) ++ [1]) = some (first :: rest)
    have last : (((first :: rest) ++ [1]).getLast?) = some 1 :=
      List.getLast?_concat
    have width : (((first :: rest) ++ [1]).length > 1) := by simp
    have drop : (((first :: rest) ++ [1]).dropLast) = first :: rest :=
      List.dropLast_concat
    unfold decodeOpaqueBytes
    simp_all

def Value.as : (ty : Ty) → Value → Option ty.Denote
  | .native, .native n => some n
  | .bool, .bool b => some b
  | .uint maximum, .uint found n => if maximum == found then some n else none
  | .bytes length, .bytes found values =>
    if length == found && values.length == length && values.all (· ≤ 255) then some values else none
  | .opaqueBytes, .opaqueBytes values =>
    if values.length ≤ maxOpaqueBytesLength && values.all (· ≤ 255) then some values else none
  | .opaqueString, .opaqueString text =>
    if text.utf8ByteSize ≤ maxOpaqueStringBytes &&
        (text.toUTF8.data.isEmpty || text.toUTF8.data.back! != 0) then some text else none
  | .jubjubScalar, .jubjubScalar scalar => some scalar
  | .jubjubPoint, .jubjubPoint x y => some (x, y)
  | .foreign (.base curve), .foreignBase found value =>
    if curve == found && value < curve.baseModulus then some value else none
  | .foreign (.scalar curve), .foreignScalar found value =>
    if curve == found && value < curve.scalarModulus then some value else none
  | .foreign (.point curve), .foreignPoint found value =>
    if curve == found && Foreign.pointValid curve value then some value else none
  | _, _ => none

def Value.pack : (ty : Ty) → ty.Denote → Value
  | .native, n => .native n
  | .bool, b => .bool b
  | .uint maximum, n => .uint maximum n
  | .bytes length, values => .bytes length values
  | .opaqueBytes, values => .opaqueBytes values
  | .opaqueString, text => .opaqueString text
  | .jubjubScalar, scalar => .jubjubScalar scalar
  | .jubjubPoint, (x, y) => .jubjubPoint x y
  | .foreign (.base curve), value => .foreignBase curve value
  | .foreign (.scalar curve), value => .foreignScalar curve value
  | .foreign (.point curve), value => .foreignPoint curve value

/-- Recursive semantic form used by the nested-map source effects. -/
inductive LedgerValue where
  | null
  | scalar (value : Value)
  | map (entries : List (Value × LedgerValue))
  | composite (type : Types.CompositeType) (fields : List Value)
  | list (entries : List (List Value))
  | merkleTree (depth count : Nat)
  | merkleTreeKnown (depth count : Nat) (tree : Noctium.Merkle.Tree)
  | historicMerkleTree (depth count : Nat) (history : List Nat)
  | historicMerkleTreeKnown (depth count : Nat) (tree : Noctium.Merkle.Tree)
      (history : List Nat)
  deriving Repr, BEq

def LedgerValue.emptyHistoricMerkleTree (depth : Nat) : LedgerValue :=
  .historicMerkleTree depth 0 [0]

abbrev EvalEnv := List (String × Value)

structure JubjubOracle where
  pointValid : Nat × Nat → Except String Unit :=
    fun _ => .error "qualified Jubjub point-validation oracle is unavailable"
  fromCoordinates : Nat → Nat → Except String (Nat × Nat) :=
    fun _ _ => .error "qualified Jubjub coordinate oracle is unavailable"
  mulGenerator : Nat → Except String (Nat × Nat) :=
    fun _ => .error "qualified Jubjub generator-multiplication oracle is unavailable"
  mul : (Nat × Nat) → Nat → Except String (Nat × Nat) :=
    fun _ _ => .error "qualified Jubjub multiplication oracle is unavailable"
  add : (Nat × Nat) → (Nat × Nat) → Except String (Nat × Nat) :=
    fun _ _ => .error "qualified Jubjub addition oracle is unavailable"
  neg : (Nat × Nat) → Except String (Nat × Nat) :=
    fun _ => .error "qualified Jubjub negation oracle is unavailable"
  /-- Qualified native hash-to-curve oracle. -/
  hashToCurve : List Nat → Except String (Nat × Nat) :=
    fun _ => .error "qualified hash_to_curve oracle is unavailable"

/-- Point operations and compressed SEC1 byte conversion fail closed until a
qualified implementation supplies the pinned curve backend. Field arithmetic
and field byte conversion use the checked Nat definitions below. -/
structure ForeignOracle where
  pointAdd : Foreign.Curve → Foreign.Point → Foreign.Point → Except String Foreign.Point :=
    fun _ _ _ => .error "qualified foreign point-addition oracle is unavailable"
  pointMul : Foreign.Curve → Foreign.Point → Nat → Except String Foreign.Point :=
    fun _ _ _ => .error "qualified foreign point-multiplication oracle is unavailable"
  mulGenerator : Foreign.Curve → Nat → Except String Foreign.Point :=
    fun _ _ => .error "qualified foreign generator-multiplication oracle is unavailable"
  pointToBytes : Foreign.Curve → Foreign.Point → Except String (List Nat) :=
    fun _ _ => .error "qualified foreign point-serialization oracle is unavailable"
  pointFromBytes : Foreign.Curve → List Nat → Except String Foreign.Point :=
    fun _ _ => .error "qualified foreign point-decoding oracle is unavailable"

inductive EvaluationIssue where
  | guardFailed | constraint | expressionAssertion | duplicateKey | emptyList | counterUnderflow
  | missingTime | claim | address | unsupportedKey | unsupportedField
  | missingKey (name : String) | missingMap (name : String)
  | mapType (name : String) | mapValue (name : String) | missingInput (name : String)
  deriving BEq, Lean.ToJson, Lean.FromJson

def EvaluationIssue.message : EvaluationIssue → String
  | .unsupportedKey => "unsupported record Set key field"
  | .unsupportedField => "unsupported mixed FAB field during evaluation"
  | .guardFailed => "state transition guard failed"
  | .constraint => "circuit constraint failed"
  | .expressionAssertion => "helper assertion failed"
  | .duplicateKey => "state map key already present"
  | .emptyList => "cannot read the head of an empty List"
  | .counterUnderflow => "Counter subtraction underflow"
  | .missingTime => "missing execution block time"
  | .claim => "reference evaluator does not execute cross-contract claims"
  | .address => "missing execution contract address"
  | .missingKey name => s!"missing map key in '{name}'"
  | .missingMap name => s!"missing state map '{name}'"
  | .mapType name => s!"state map value type mismatch '{name}'"
  | .mapValue name => s!"noncanonical state map value '{name}'"
  | .missingInput name => s!"missing input '{name}'"

inductive CallerAddress where
  | contract (address : List Nat)
  | user (address : List Nat)
  deriving Repr, BEq

/-- Crypto oracles have fail-closed defaults. A backend must supply pinned hash
and Jubjub operations before semantic evaluation can execute those expressions. -/
structure EvalContext where
  modulus : Nat
  poseidon2 : Nat → Nat → Nat → Except String Nat
  /-- Qualified pinned native transient_hash oracle. -/
  transientHash : List Nat → Except String Nat :=
    fun _ => .error "qualified transient_hash oracle is unavailable"
  /-- Qualified host implementation of the pinned Bytes32 persistent hash.
  The default rejects, so evaluation never substitutes a placeholder hash. -/
  persistentHash32 : List Nat → Except String (List Nat) :=
    fun _ => .error "qualified Bytes32 persistent-hash oracle is unavailable"
  compactBinaryKeys : Bool := false
  /-- Qualified FAB Compress projection for canonical raw opaque bytes. -/
  opaqueBytesCompress : List Nat → Except String Nat :=
    fun _ => .error "qualified FAB Compress oracle is unavailable"
  /-- Qualified SHA-512 oracle for source byte strings. -/
  sha512 : List Nat → Except String (List Nat) :=
    fun _ => .error "qualified SHA-512 oracle is unavailable"
  /-- Qualified Keccak-256 oracle for source byte strings. -/
  keccak256 : List Nat → Except String (List Nat) :=
    fun _ => .error "qualified Keccak-256 oracle is unavailable"
  jubjub : JubjubOracle := {}
  foreign : ForeignOracle := {}
  /-- Pinned native serialization of validated Jubjub affine points. -/
  jubjubToBytes32 : (Nat × Nat) → Except String (List Nat) :=
    fun _ => .error "qualified Jubjub byte-serialization oracle is unavailable"
  /-- Pinned strict compressed Jubjub decoder, including subgroup checks. -/
  jubjubFromBytes32 : List Nat → Except String (Nat × Nat) :=
    fun _ => .error "qualified Jubjub byte-decoding oracle is unavailable"
  /-- Caller kind and address supplied by the native execution context. -/
  caller : Option CallerAddress := none
  /-- Legacy contract-only caller input. Used when `caller` is unavailable. -/
  contractCaller : Option (List Nat) := none
  /-- Address of the contract executing this entrypoint. -/
  ownContractAddress : Option (List Nat) := none
  unshieldedBalances : List (List Nat × Nat) := []
  shieldedBalances : List (List Nat × Nat) := []
  /-- Block timestamp in seconds from the native ledger transcript. -/
  blockTimeSeconds : Option Nat := none
  reportUnsupported : EvaluationIssue → String := EvaluationIssue.message

def sameValue : (ty : Ty) → ty.Denote → ty.Denote → Bool
  | .native, a, b => a == b
  | .bool, a, b => a == b
  | .uint _, a, b => a == b
  | .bytes _, a, b => a == b
  | .opaqueBytes, a, b => a == b
  | .opaqueString, a, b => a == b
  | .jubjubScalar, a, b => a == b
  | .jubjubPoint, a, b => a == b
  | .foreign _, a, b => a == b

/-- Native equality reduces to equality of the underlying field values. -/
theorem sameValue_native_eq (a b : Nat) : sameValue .native a b = (a == b) := rfl

def canonical (ctx : EvalContext) (ty : Ty) (v : ty.Denote) : Bool :=
  match ty with
  | .native => v < ctx.modulus
  | .bool => true
  | .uint maximum => maximum ≤ ScalarPolicy.maxUint && v ≤ maximum && v < ctx.modulus
  | .bytes length => v.length == length && v.all (· ≤ 255)
  | .opaqueBytes => v.length ≤ maxOpaqueBytesLength && v.all (· ≤ 255)
  | .opaqueString => v.utf8ByteSize ≤ maxOpaqueStringBytes &&
      (v.toUTF8.data.isEmpty || v.toUTF8.data.back! != 0)
  | .jubjubScalar => v < Jubjub.scalarOrder
  | .jubjubPoint => v.1 < ctx.modulus && v.2 < ctx.modulus &&
      (ctx.jubjub.pointValid v).isOk
  | .foreign kind => kind.canonical v

def defaultDenote : (ty : Ty) → ty.Denote
  | .native => 0
  | .bool => false
  | .uint _ => 0
  | .bytes length => List.replicate length 0
  | .opaqueBytes => []
  | .opaqueString => ""
  | .jubjubScalar => 0
  | .jubjubPoint => (0, 1)
  | .foreign (.base _) | .foreign (.scalar _) => 0
  | .foreign (.point _) => .identity

def defaultValue (ty : Ty) : Except String Value := do
  if let .bytes length := ty then
    unless length ≤ maxByteOperationLength do throw "ledger byte type exceeds the storage limit"
  pure (Value.pack ty (defaultDenote ty))

def defaultBindings (destinations : List (String × Ty)) : Except String EvalEnv :=
  destinations.mapM fun (destination, ty) => do
    pure (destination, ← defaultValue ty)

def contractAddressValue (ctx : EvalContext)
    (report : EvaluationIssue → String := EvaluationIssue.message) : Except String Value := do
  let some address := ctx.ownContractAddress | throw (report .address)
  unless address.length == 32 && address.all (· < 256) do
    throw "invalid execution contract address"
  pure (.bytes 32 address)

/-- Public reduction equation for input-admission and preservation proofs. -/
theorem canonical_eq (ctx : EvalContext) (ty : Ty) (value : ty.Denote) :
    canonical ctx ty value = match ty with
      | .native => value < ctx.modulus
      | .bool => true
      | .uint maximum => maximum ≤ ScalarPolicy.maxUint && value ≤ maximum && value < ctx.modulus
      | .bytes length => value.length == length && value.all (· ≤ 255)
      | .opaqueBytes => value.length ≤ maxOpaqueBytesLength && value.all (· ≤ 255)
      | .opaqueString => value.utf8ByteSize ≤ maxOpaqueStringBytes &&
          (value.toUTF8.data.isEmpty || value.toUTF8.data.back! != 0)
      | .jubjubScalar => value < Jubjub.scalarOrder
      | .jubjubPoint => value.1 < ctx.modulus && value.2 < ctx.modulus &&
          (ctx.jubjub.pointValid value).isOk
      | .foreign kind => kind.canonical value := rfl

def scalarNumber : (ty : Ty) → ty.Denote → Except String Nat
  | .native, n | .uint _, n => pure n
  | .bool, b => pure (if b then 1 else 0)
  | .bytes _, _ => .error "byte strings do not support scalar conversion"
  | .opaqueBytes, _ => .error "opaque byte strings do not support scalar conversion"
  | .opaqueString, _ => .error "opaque strings do not support scalar conversion"
  | .jubjubScalar, _ => .error "Jubjub scalars do not support scalar conversion"
  | .jubjubPoint, _ => .error "Jubjub points do not support scalar conversion"
  | .foreign _, _ => .error "foreign values do not support scalar conversion"

def scalarCast (ctx : EvalContext) (target : Ty) (number : Nat) : Except String target.Denote :=
  match target with
  | .native => if number < ctx.modulus then pure number else .error "noncanonical scalar conversion"
  | .bool => pure (number != 0)
  | .uint maximum =>
    if maximum ≤ ScalarPolicy.maxUint && number ≤ maximum && number < ctx.modulus then pure number
    else .error "scalar conversion exceeds unsigned bound"
  | .bytes _ => .error "byte strings do not support scalar conversion"
  | .opaqueBytes => .error "opaque byte strings do not support scalar conversion"
  | .opaqueString => .error "opaque strings do not support scalar conversion"
  | .jubjubScalar | .jubjubPoint => .error "Jubjub values do not support scalar conversion"
  | .foreign _ => .error "foreign values do not support scalar conversion"

def checkedJubjubPoint (ctx : EvalContext) (point : Nat × Nat) :
    Except String (Nat × Nat) := do
  if point.1 >= ctx.modulus || point.2 >= ctx.modulus then
    throw "noncanonical Jubjub coordinate"
  ctx.jubjub.pointValid point
  pure point

/-- Pinned native Bytes field packing: little-endian bytes within each
FR_BYTES_STORED-sized chunk, with the chunk sequence reversed. For Bytes32 the
two chunks are byte 31 first, followed by bytes 0 through 30. -/
def bytesFieldChunk (length chunkIndex : Nat) (values : List Nat) : Nat := Id.run do
  let chunks := (length + 30) / 31
  let rawIndex := chunks - 1 - chunkIndex
  let start := rawIndex * 31
  let size := min 31 (length - start)
  let part := values.drop start |>.take size
  let mut result := 0
  for (value, index) in part.zipIdx do
    result := result + value * 256 ^ index
  return result

def nativeFieldBytesLE (value : Nat) : List Nat :=
  go value 32
where
  go (remaining : Nat) : Nat → List Nat
    | 0 => []
    | count + 1 => remaining % 256 :: go (remaining / 256) count

def evaluatePersistentHash (ctx : EvalContext) (preimage : List Nat) :
    Except String (List Nat) := do
  let result ← ctx.persistentHash32 preimage
  if result.length != 32 || !result.all (· ≤ 255) then
    throw "persistent-hash oracle returned a malformed Bytes32 digest"
  pure result

end Noctium
