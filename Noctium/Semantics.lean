import Init.Data.Nat.PowMod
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

private def canonicalOpaqueBytes (bytes : List Nat) : Bool :=
  bytes.length ≤ maxOpaqueBytesLength && bytes.all (· ≤ 255)

def Value.as : (ty : Ty) → Value → Option ty.Denote
  | .native, .native n => some n
  | .bool, .bool b => some b
  | .uint maximum, .uint found n => if maximum == found then some n else none
  | .bytes length, .bytes found values =>
    if length == found && values.length == length && values.all (· ≤ 255) then some values else none
  | .opaqueBytes, .opaqueBytes values =>
    if canonicalOpaqueBytes values then some values else none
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

private structure MerkleTreeState where
  depth : Nat
  count : Nat
  tree : Option Noctium.Merkle.Tree
  history : Option (List Nat) := none

private def merkleTreeState? : LedgerValue → Option MerkleTreeState
  | .merkleTree depth count =>
    some {depth, count, tree := if count == 0 then some .empty else none}
  | .merkleTreeKnown depth count tree => some {depth, count, tree := some tree}
  | .historicMerkleTree depth count history =>
    some {depth, count, tree := if count == 0 then some .empty else none, history := some history}
  | .historicMerkleTreeKnown depth count tree history =>
    some {depth, count, tree := some tree, history := some history}
  | _ => none

def LedgerValue.emptyHistoricMerkleTree (depth : Nat) : LedgerValue :=
  .historicMerkleTree depth 0 [0]

private def checkedMerkleTreeState (state : LedgerValue) : Except String MerkleTreeState := do
  let some view := merkleTreeState? state | throw "missing or malformed MerkleTree state"
  unless 2 ≤ view.depth && view.depth ≤ 32 do throw "MerkleTree depth must be between 2 and 32"
  if view.count > 2 ^ view.depth then throw "MerkleTree count exceeds its capacity"
  pure view

private def MerkleTreeState.withTree (state : MerkleTreeState) (count : Nat)
    (tree : Noctium.Merkle.Tree) : LedgerValue :=
  match state.history with
  | some history =>
    let updated := if history.contains tree.root then history else tree.root :: history
    .historicMerkleTreeKnown state.depth count tree updated
  | none => .merkleTreeKnown state.depth count tree

private def MerkleTreeState.reset (state : MerkleTreeState) : LedgerValue :=
  if state.history.isSome then LedgerValue.emptyHistoricMerkleTree state.depth
  else .merkleTree state.depth 0

private def resetMerkleTreeHistory (state : LedgerValue) : Except String LedgerValue := do
  let view ← checkedMerkleTreeState state
  unless view.history.isSome do throw "resetHistory requires a HistoricMerkleTree"
  let some tree := view.tree | throw "MerkleTree root is unavailable for a nonempty count-only state"
  if view.count == 0 then
    pure (LedgerValue.emptyHistoricMerkleTree view.depth)
  else
    pure (.historicMerkleTreeKnown view.depth view.count tree [tree.root])

private def checkMerkleTreeRoot (state : LedgerValue) (digest modulus : Nat) :
    Except String Bool := do
  let view ← checkedMerkleTreeState state
  unless digest < modulus do throw "MerkleTree expected root is noncanonical"
  match view.history with
  | some history => pure (history.contains digest)
  | none => do
    let some tree := view.tree | throw "MerkleTree root is unavailable for a nonempty count-only state"
    pure (tree.root == digest)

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

inductive CallerAddress where
  | contract (address : List Nat)
  | user (address : List Nat)
  deriving Repr, BEq

/-- Crypto oracles have fail-closed defaults. A backend must supply pinned hash
and Jubjub operations before semantic evaluation can execute those expressions. -/
structure EvalContext where
  pagedBindings : List PagedOpaqueBinding := []
  /-- Contract-wide full-width OpaqueBytes state layouts selected by the
  entrypoint currently being evaluated. -/
  pagedBindingsV2 : List PagedOpaqueV2Binding := []
  modulus : Nat
  poseidon2 : Nat → Nat → Nat → Except String Nat
  /-- Raw width-three permutation oracle for the local continuation target. -/
  poseidonPermutationV1 : Nat → Nat → Nat → Except String (Array Nat) :=
    fun _ _ _ => .error "raw Poseidon permutation oracle is unavailable"
  /-- Source circuit evaluation rejects the raw permutation by default. Set
  this only when evaluating a program admitted by the local 3.3 continuation
  target. The presence of an oracle alone does not enable the capability. -/
  enablePoseidonPermutationV1 : Bool := false
  /-- Qualified pinned native transient_hash oracle. -/
  transientHash : List Nat → Except String Nat :=
    fun _ => .error "qualified transient_hash oracle is unavailable"
  /-- Qualified host implementation of the pinned Bytes32 persistent hash.
  The default rejects, so evaluation never substitutes a placeholder hash. -/
  persistentHash32 : List Nat → Except String (List Nat) :=
    fun _ => .error "qualified Bytes32 persistent-hash oracle is unavailable"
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

private def contractCallerAddress (ctx : EvalContext) : Option (List Nat) :=
  match ctx.caller with
  | some (.contract address) => some address
  | some (.user _) => none
  | none => ctx.contractCaller

private def sameValue : (ty : Ty) → ty.Denote → ty.Denote → Bool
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

private def canonical (ctx : EvalContext) (ty : Ty) (v : ty.Denote) : Bool :=
  match ty with
  | .native => v < ctx.modulus
  | .bool => true
  | .uint maximum => maximum ≤ ScalarPolicy.maxUint && v ≤ maximum && v < ctx.modulus
  | .bytes length => v.length == length && v.all (· ≤ 255)
  | .opaqueBytes => canonicalOpaqueBytes v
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

private def defaultBindings (destinations : List (String × Ty)) : Except String EvalEnv :=
  destinations.mapM fun (destination, ty) => do
    pure (destination, ← defaultValue ty)

private def contractAddressValue (ctx : EvalContext) : Except String Value := do
  let some address := ctx.ownContractAddress | throw "missing execution contract address"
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

private def scalarNumber : (ty : Ty) → ty.Denote → Except String Nat
  | .native, n | .uint _, n => pure n
  | .bool, b => pure (if b then 1 else 0)
  | .bytes _, _ => .error "byte strings do not support scalar conversion"
  | .opaqueBytes, _ => .error "opaque byte strings do not support scalar conversion"
  | .opaqueString, _ => .error "opaque strings do not support scalar conversion"
  | .jubjubScalar, _ => .error "Jubjub scalars do not support scalar conversion"
  | .jubjubPoint, _ => .error "Jubjub points do not support scalar conversion"
  | .foreign _, _ => .error "foreign values do not support scalar conversion"

private def scalarCast (ctx : EvalContext) (target : Ty) (number : Nat) : Except String target.Denote :=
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

private def checkedJubjubPoint (ctx : EvalContext) (point : Nat × Nat) :
    Except String (Nat × Nat) := do
  if point.1 >= ctx.modulus || point.2 >= ctx.modulus then
    throw "noncanonical Jubjub coordinate"
  ctx.jubjub.pointValid point
  pure point

/-- Pinned native Bytes field packing: little-endian bytes within each
FR_BYTES_STORED-sized chunk, with the chunk sequence reversed. For Bytes32 the
two chunks are byte 31 first, followed by bytes 0 through 30. -/
private def bytesFieldChunk (length chunkIndex : Nat) (values : List Nat) : Nat := Id.run do
  let chunks := (length + 30) / 31
  let rawIndex := chunks - 1 - chunkIndex
  let start := rawIndex * 31
  let size := min 31 (length - start)
  let part := values.drop start |>.take size
  let mut result := 0
  for (value, index) in part.zipIdx do
    result := result + value * 256 ^ index
  return result

private def nativeFieldBytesLE (value : Nat) : List Nat :=
  go value 32
where
  go (remaining : Nat) : Nat → List Nat
    | 0 => []
    | count + 1 => remaining % 256 :: go (remaining / 256) count

private def evaluatePersistentHash (ctx : EvalContext) (preimage : List Nat) :
    Except String (List Nat) := do
  let result ← ctx.persistentHash32 preimage
  if result.length != 32 || !result.all (· ≤ 255) then
    throw "persistent-hash oracle returned a malformed Bytes32 digest"
  pure result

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
  | _, _ => throw "unsupported mixed FAB field during evaluation"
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
  | _, _ => throw "unsupported mixed FAB field during evaluation"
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
    unless canonicalOpaqueBytes bytes do
      throw "invalid opaque byte input"
    let projected ← if bytes.isEmpty then pure 0 else ctx.opaqueBytesCompress (encodeOpaqueBytes bytes)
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
    unless (← condition.eval ctx env) do throw "helper assertion failed"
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
  | .poseidonPermutationLane lane a b c => do
    let left ← a.eval ctx env
    let middle ← b.eval ctx env
    let right ← c.eval ctx env
    if left >= ctx.modulus || middle >= ctx.modulus || right >= ctx.modulus then
      throw "raw Poseidon permutation input is noncanonical"
    let values ← ctx.poseidonPermutationV1 left middle right
    if values.size != 3 || values.any (· >= ctx.modulus) then
      throw "raw Poseidon permutation oracle returned a malformed lane vector"
    pure values[lane.val]!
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

private theorem fabHashFieldPreimage_pagedBindings (ctx : EvalContext)
    (env : EvalEnv) (bindings : List PagedOpaqueBinding)
    (bindingsV2 : List PagedOpaqueV2Binding)
    (layout : Types.Layout) (item : Sigma Expr)
    (same : item.2.eval {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env = item.2.eval ctx env) :
    fabHashFieldPreimage {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env layout item =
      fabHashFieldPreimage ctx env layout item := by
  unfold fabHashFieldPreimage
  repeat' first | split
  all_goals first | rfl | rw [same]

private theorem fabHashFieldsPreimage_pagedBindings (ctx : EvalContext)
    (env : EvalEnv) (bindings : List PagedOpaqueBinding)
    (bindingsV2 : List PagedOpaqueV2Binding)
    (layouts : List Types.Layout) (values : List (Sigma Expr))
    (same : ∀ item ∈ values,
      item.2.eval {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env = item.2.eval ctx env) :
    fabHashFieldsPreimage {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env layouts values =
      fabHashFieldsPreimage ctx env layouts values := by
  induction layouts generalizing values with
  | nil => cases values <;> simp [fabHashFieldsPreimage]
  | cons layout layouts ih =>
    cases values with
    | nil => simp [fabHashFieldsPreimage]
    | cons item values =>
      simp only [fabHashFieldsPreimage]
      rw [fabHashFieldPreimage_pagedBindings ctx env bindings bindingsV2 layout item
        (same item (by simp))]
      have tailSame : ∀ value ∈ values,
          value.2.eval {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env = value.2.eval ctx env := by
        intro value member
        exact same value (by simp [member])
      rw [ih values tailSame]

private theorem fabAlignedFieldValues_pagedBindings (ctx : EvalContext)
    (env : EvalEnv) (bindings : List PagedOpaqueBinding)
    (bindingsV2 : List PagedOpaqueV2Binding)
    (layout : Types.Layout) (item : Sigma Expr)
    (same : item.2.eval {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env = item.2.eval ctx env) :
    fabAlignedFieldValues {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env layout item =
      fabAlignedFieldValues ctx env layout item := by
  unfold fabAlignedFieldValues
  repeat' first | split
  all_goals first | rfl | rw [same]

private theorem fabAlignedFieldSequence_pagedBindings (ctx : EvalContext)
    (env : EvalEnv) (bindings : List PagedOpaqueBinding)
    (bindingsV2 : List PagedOpaqueV2Binding)
    (layouts : List Types.Layout) (values : List (Sigma Expr))
    (same : ∀ item ∈ values,
      item.2.eval {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env = item.2.eval ctx env) :
    fabAlignedFieldSequence {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env layouts values =
      fabAlignedFieldSequence ctx env layouts values := by
  induction layouts generalizing values with
  | nil => cases values <;> simp [fabAlignedFieldSequence]
  | cons layout layouts ih =>
    cases values with
    | nil => simp [fabAlignedFieldSequence]
    | cons item values =>
      simp only [fabAlignedFieldSequence]
      rw [fabAlignedFieldValues_pagedBindings ctx env bindings bindingsV2 layout item
        (same item (by simp))]
      have tailSame : ∀ value ∈ values,
          value.2.eval {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env = value.2.eval ctx env := by
        intro value member
        exact same value (by simp [member])
      rw [ih values tailSame]

/- Expression evaluation is independent of the paged-state bindings installed
by an entrypoint. State and effect evaluation still receives those bindings. -/
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem Expr.eval_pagedBindingMaps (ctx : EvalContext) (env : EvalEnv)
    (bindings : List PagedOpaqueBinding)
    (bindingsV2 : List PagedOpaqueV2Binding) (expression : Expr ty) :
    Expr.eval {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2} env expression = Expr.eval ctx env expression := by
  let updated : EvalContext := {ctx with pagedBindings := bindings, pagedBindingsV2 := bindingsV2}
  suffices h : ∀ env : EvalEnv,
      Expr.eval updated env expression = Expr.eval ctx env expression by
    exact h env
  apply Expr.rec
      (motive_1 := fun _ expression => ∀ env : EvalEnv,
        Expr.eval updated env expression = Expr.eval ctx env expression)
      (motive_2 := fun values => ∀ (env : EvalEnv),
        (∀ (α : Type) (step : α → Ty.Denote (.bytes 32) → Except String α) (init : α),
          List.foldlM (fun acc expression => do
            step acc (← Expr.eval updated env expression)) init values =
          List.foldlM (fun acc expression => do
            step acc (← Expr.eval ctx env expression)) init values) ∧
        (∀ (α : Type)
          (step : α → Expr (.bytes 32) → Ty.Denote (.bytes 32) → Except String (ForInStep α))
          (init : α),
          forIn values init (fun expression acc => do
            step acc expression (← Expr.eval updated env expression)) =
          forIn values init (fun expression acc => do
            step acc expression (← Expr.eval ctx env expression))) )
      (motive_3 := fun values => ∀ (env : EvalEnv),
        (∀ (α : Type) (step : α → Ty.Denote .native → Except String α) (init : α),
          List.foldlM (fun acc expression => do
            step acc (← Expr.eval updated env expression)) init values =
          List.foldlM (fun acc expression => do
            step acc (← Expr.eval ctx env expression)) init values) ∧
        (∀ (α : Type)
          (step : α → Expr .native → Ty.Denote .native → Except String (ForInStep α))
          (init : α),
          forIn values init (fun expression acc => do
            step acc expression (← Expr.eval updated env expression)) =
          forIn values init (fun expression acc => do
            step acc expression (← Expr.eval ctx env expression))) )
      (motive_4 := fun values => ∀ (env : EvalEnv),
        (∀ layouts, fabHashFieldsPreimage updated env layouts values =
          fabHashFieldsPreimage ctx env layouts values) ∧
        (∀ layouts, fabAlignedFieldSequence updated env layouts values =
          fabAlignedFieldSequence ctx env layouts values) ∧
        (∀ item ∈ values, item.2.eval updated env = item.2.eval ctx env))
      (motive_5 := fun item => ∀ env : EvalEnv,
        Expr.eval updated env item.2 = Expr.eval ctx env item.2)
  case persistentHashVector32 =>
    intros values values_ih env
    by_cases h : values = [] ∨ 32 < values.length
    · simp [Expr.eval, updated, h] <;> rfl
    ·
      simp only [Expr.eval, updated]
      let step : List Nat → Expr (.bytes 32) → List Nat → Except String (ForInStep (List Nat)) :=
        fun acc _ bytes => pure (.yield (acc ++ bytes))
      have hfor := (values_ih env).2 (List Nat) step []
      dsimp [step] at hfor
      rw [hfor]
      rfl
  case persistentHashNativeVector =>
    intros values values_ih env
    by_cases h : values = [] ∨ 32 < values.length
    · simp [Expr.eval, updated, h] <;> rfl
    ·
      simp only [Expr.eval, updated]
      let step : List Nat → Expr .native → Nat → Except String (ForInStep (List Nat)) :=
        fun acc _ value => pure (.yield (acc ++ nativeFieldBytesLE value))
      have hfor := (values_ih env).2 (List Nat) step []
      dsimp [step] at hfor
      rw [hfor]
      rfl
  case toBytes32 =>
    intros source value value_ih env
    cases source <;> simp only [Expr.eval] <;> try rw [value_ih env] <;> rfl
  case fromBytes32 =>
    intros target value value_ih env
    cases target <;> simp only [Expr.eval] <;> try rw [value_ih env] <;> rfl
  case fromBytes =>
    intros target length value value_ih env
    cases target <;> simp only [Expr.eval] <;> try rw [value_ih env] <;> rfl
  case foreignUnary =>
    intros operation value value_ih env
    cases operation with
    | neg kind => cases kind <;> simp only [Expr.eval] <;> try rw [value_ih env] <;> rfl
    | inv kind => cases kind <;> simp only [Expr.eval] <;> try rw [value_ih env] <;> rfl
    | mulGenerator curve => simp only [Expr.eval] <;> rw [value_ih env] <;> rfl
    | x curve => simp only [Expr.eval] <;> rw [value_ih env] <;> rfl
    | y curve => simp only [Expr.eval] <;> rw [value_ih env] <;> rfl
  case foreignBinary =>
    intros operation left right left_ih right_ih env
    cases operation with
    | add kind => cases kind <;> simp only [Expr.eval] <;> rw [left_ih env, right_ih env] <;> rfl
    | sub kind => cases kind <;> simp only [Expr.eval] <;> rw [left_ih env, right_ih env] <;> rfl
    | mul kind => cases kind <;> simp only [Expr.eval] <;> rw [left_ih env, right_ih env] <;> rfl
    | ecMul curve => simp only [Expr.eval] <;> rw [left_ih env, right_ih env] <;> rfl
    | fromCoordinates curve => simp only [Expr.eval] <;> rw [left_ih env, right_ih env] <;> rfl
  case foreignToBytes =>
    intros kind value value_ih env
    cases kind <;> simp only [Expr.eval] <;> try rw [value_ih env] <;> rfl
  case foreignFromBytes =>
    intros kind length value value_ih env
    cases kind <;> simp only [Expr.eval] <;> try rw [value_ih env] <;> rfl
  case inv =>
    intros ty value value_ih env
    cases ty <;> simp only [Expr.eval] <;> try rw [value_ih env] <;> rfl
  all_goals
    intros
    try dsimp [updated] at *
    try simp_all [Expr.eval, List.foldlM_cons, List.forIn_cons, canonical, scalarCast,
      checkedPrimeFieldInverse, checkedJubjubPoint, checkedForeignPoint,
      checkedForeignUnary, checkedForeignBinary, checkedForeignToBytes,
      checkedForeignFromBytes, fabHashFieldPreimage, fabHashFieldsPreimage,
      fabAlignedFieldValues, fabAlignedFieldSequence,
      fabHashFieldPreimage_pagedBindings, fabHashFieldsPreimage_pagedBindings,
      fabAlignedFieldValues_pagedBindings, fabAlignedFieldSequence_pagedBindings]
    try rfl

/-- Expression evaluation is independent of the legacy paged bindings. -/
theorem Expr.eval_pagedBindings (ctx : EvalContext) (env : EvalEnv)
    (bindings : List PagedOpaqueBinding) (expression : Expr ty) :
    Expr.eval {ctx with pagedBindings := bindings} env expression = Expr.eval ctx env expression := by
  simpa using Expr.eval_pagedBindingMaps ctx env bindings ctx.pagedBindingsV2 expression

/-- Expression evaluation is independent of the full-width paged bindings. -/
theorem Expr.eval_pagedBindingsV2 (ctx : EvalContext) (env : EvalEnv)
    (bindings : List PagedOpaqueV2Binding) (expression : Expr ty) :
    Expr.eval {ctx with pagedBindingsV2 := bindings} env expression = Expr.eval ctx env expression := by
  simpa using Expr.eval_pagedBindingMaps ctx env ctx.pagedBindings bindings expression

theorem Expr.eval_reverseBytes32_twice (ctx : EvalContext) (env : EvalEnv)
    (value : Expr (.bytes 32)) :
    (Expr.reverseBytes32 (Expr.reverseBytes32 value)).eval ctx env = value.eval ctx env := by
  simp [Expr.eval]

theorem Expr.eval_reverseBytes_twice (ctx : EvalContext) (env : EvalEnv)
    (value : Expr (.bytes length)) :
    (Expr.reverseBytes (Expr.reverseBytes value)).eval ctx env = value.eval ctx env := by
  simp [Expr.eval]

/-- Check constraints in source order, preserving the first evaluation error. -/
def runConstraints (ctx : EvalContext) (env : EvalEnv) : List (Expr .bool) → Except String Unit
  | [] => .ok ()
  | condition :: rest =>
    match condition.eval ctx env with
    | .error message => .error message
    | .ok false => .error "circuit constraint failed"
    | .ok true => runConstraints ctx env rest

theorem disclose_evaluation (ctx : EvalContext) (env : EvalEnv) (span : SourceSpan) (value : Expr ty) :
    (Expr.disclose span value).eval ctx env = value.eval ctx env := by
  simp [Expr.eval]

def evaluationCapabilities (ctx : EvalContext) : Capabilities :=
  {nativeModulus := ctx.modulus, typedBoolean := true, poseidon2 := true, persistentHash32 := true,
    persistentHashVector32 := true, persistentHashNative := true,
    sha512 := true, keccak256 := true,
    bytes32Conversions := true, hashToCurve := true,
    poseidonPermutationV1 := ctx.enablePoseidonPermutationV1,
    jubjub := true, foreignValues := true,
    foreignArithmetic := true, foreignByteConversions := true}

def Circuit.run (ctx : EvalContext) (c : Circuit) (env : EvalEnv) : Except String EvalEnv := do
  match c.validate (evaluationCapabilities ctx) with
  | .error diagnostic => throw diagnostic.message
  | .ok _ => pure ()
  if !uniqueNames (env.map Prod.fst) then throw "duplicate input value"
  for (name, _) in env do
    if !(c.inputs.any (·.name == name)) then throw s!"undeclared input value '{name}'"
  for input in c.inputs do
    let some raw := env.lookup input.name | throw s!"missing input '{input.name}'"
    let some value := raw.as input.ty | throw s!"input type mismatch for '{input.name}'"
    if !canonical ctx input.ty value then throw s!"noncanonical input '{input.name}'"
  runConstraints ctx env c.constraints
  c.outputs.mapM fun output => do
    pure (output.name, Value.pack output.ty (← output.value.eval ctx env))

/-- Pure transaction state. A failed transition returns no successor state. -/
structure TokenEffectKey where
  color : List Nat
  isUnshielded : Bool
  deriving Repr, BEq

structure SpendClaimKey where
  color : List Nat
  isUnshielded : Bool
  isContract : Bool
  recipient : List Nat
  deriving Repr, BEq

structure LedgerState where
  cells : List (String × Value) := []
  maps : List (String × List (Value × Value)) := []
  pagedPublished : List String := []
  trees : List (String × LedgerValue) := []
  events : List (EventKind × List Nat) := []
  shieldedClaims : List (ShieldedClaimKind × List Nat) := []
  shieldedMints : List (List Nat × Nat) := []
  unshieldedMints : List (List Nat × Nat) := []
  unshieldedInputs : List (TokenEffectKey × Nat) := []
  unshieldedOutputs : List (TokenEffectKey × Nat) := []
  unshieldedSpendClaims : List (SpendClaimKey × Nat) := []
  deriving Repr, BEq

/-- The source evaluator replaces an entry and places it first in the association list. -/
def updateAssoc [BEq α] (key : α) (value : β) (entries : List (α × β)) : List (α × β) :=
  (key, value) :: entries.filter (fun item => !(item.1 == key))

private def pagedRaw31 (state : LedgerState) (pages : String) : Except String (List Nat) := do
  let some entries := state.maps.lookup pages | throw "paged OpaqueBytes page Map missing"
  unless entries.length == 2 do throw "paged OpaqueBytes requires exactly two pages"
  let some (.bytes 31 suffix) := entries.lookup (.native 0)
    | throw "paged OpaqueBytes suffix page missing"
  let some (.bytes 31 raw) := entries.lookup (.native 1)
    | throw "paged OpaqueBytes raw page missing"
  unless suffix == [1] ++ List.replicate 30 0 do
    throw "paged OpaqueBytes suffix page is not canonical"
  unless raw.length == 31 && raw.all (· ≤ 255) do
    throw "paged OpaqueBytes raw page is not canonical"
  pure raw

private def pagedMarkerValue (state : LedgerState) (marker : String) : Except String Bool := do
  let some (.bool value) := state.cells.lookup marker
    | throw "paged OpaqueBytes marker Cell missing"
  pure value

private def v2ReadCell (state : LedgerState) (name : String) (ty : Ty) :
    Except String ty.Denote := do
  let foundCells := state.cells.filter (fun item => item.1 == name)
  unless foundCells.length == 1 do throw s!"paged OpaqueBytes V2 Cell '{name}' is missing or duplicated"
  let some raw := state.cells.lookup name
    | throw s!"paged OpaqueBytes V2 Cell '{name}' is missing"
  let some value := raw.as ty
    | throw s!"paged OpaqueBytes V2 Cell '{name}' has the wrong type"
  pure value

private def v2WriteCell (state : LedgerState) (name : String) (value : Value) : LedgerState :=
  {state with cells := updateAssoc name value state.cells}

private def v2ReadExpectedCell (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (name : String) (ty : Ty) (expected : Expr ty) : Except String ty.Denote := do
  let input ← expected.eval ctx env
  let stored ← v2ReadCell state name ty
  unless canonical ctx ty stored && sameValue ty stored input do
    throw s!"paged OpaqueBytes V2 witness differs from Cell '{name}'"
  pure stored

private def v2CallerIdentity (ctx : EvalContext) : Except String (Bool × List Nat) := do
  match ctx.caller with
  | some (.contract address) => pure (true, address)
  | some (.user address) => pure (false, address)
  | none => throw "paged OpaqueBytes V2 requires an authenticated caller"

private def v2AuthenticateOwner (ctx : EvalContext) (ownerIsContract : Bool)
    (owner : List Nat) : Except String Unit := do
  unless owner.length == 32 && owner.all (· ≤ 255) do
    throw "paged OpaqueBytes V2 owner is not canonical Bytes32"
  let (callerIsContract, caller) ← v2CallerIdentity ctx
  unless callerIsContract == ownerIsContract && caller == owner do
    throw "paged OpaqueBytes V2 caller does not own upload"

private def v2PageEntries (state : LedgerState) (pages : String) :
    Except String (List (Value × Value)) := do
  let some entries := state.maps.lookup pages
    | throw "paged OpaqueBytes V2 page Map is missing"
  pure entries

private def v2CheckExactKeys (entries : List (Value × Value)) (size : Nat) :
    Except String Unit := do
  unless entries.length == size do throw "paged OpaqueBytes V2 Map size mismatch"
  unless entries.all (fun (key, value) =>
      match key, value with
      | .native index, .bytes 1023 bytes => index < size && bytes.length == 1023 && bytes.all (· ≤ 255)
      | _, _ => false) do
    throw "paged OpaqueBytes V2 Map contains a noncanonical key or page"
  for index in List.range size do
    unless (entries.lookup (.native index)).isSome do
      throw "paged OpaqueBytes V2 Map keys are not contiguous"

private def v2LittleEndian (bytes : List Nat) : Nat :=
  bytes.foldr (fun byte rest => byte + 256 * rest) 0

private structure PagedOpaqueV2Sponge where
  lane0 : Nat
  lane1 : Nat
  lane2 : Nat
  pendingRate : Option Nat
  reversedCarry : List Nat
  deriving Repr

private def v2Permute (ctx : EvalContext) (lane0 lane1 lane2 : Nat) :
    Except String (Nat × Nat × Nat) := do
  unless ctx.enablePoseidonPermutationV1 do
    throw "paged OpaqueBytes V2 requires the qualified Poseidon permutation"
  unless ctx.modulus > 0 && lane0 < ctx.modulus && lane1 < ctx.modulus && lane2 < ctx.modulus do
    throw "paged OpaqueBytes V2 has a noncanonical sponge lane"
  let output ← ctx.poseidonPermutationV1 lane0 lane1 lane2
  unless output.size == 3 && output.all (· < ctx.modulus) do
    throw "paged OpaqueBytes V2 permutation returned malformed lanes"
  pure (output[0]!, output[1]!, output[2]!)

private def v2AbsorbField (ctx : EvalContext) (sponge : PagedOpaqueV2Sponge)
    (field : Nat) : Except String PagedOpaqueV2Sponge := do
  unless field < ctx.modulus do throw "paged OpaqueBytes V2 transcript field is noncanonical"
  match sponge.pendingRate with
  | none => pure {sponge with pendingRate := some field}
  | some first => do
    let lane0 := (sponge.lane0 + first) % ctx.modulus
    let lane1 := (sponge.lane1 + field) % ctx.modulus
    let (next0, next1, next2) ← v2Permute ctx lane0 lane1 sponge.lane2
    pure {sponge with lane0 := next0, lane1 := next1, lane2 := next2, pendingRate := none}

private def v2AbsorbReverseBytes (ctx : EvalContext) (sponge : PagedOpaqueV2Sponge)
    (bytes : List Nat) (fieldWidth : Nat) : Except String (PagedOpaqueV2Sponge × Nat) := do
  match bytes with
  | [] => pure (sponge, fieldWidth)
  | byte :: rest => do
    unless byte ≤ 255 do throw "paged OpaqueBytes V2 input has a non-byte value"
    let carry := sponge.reversedCarry ++ [byte]
    if carry.length == fieldWidth then
      let fieldBytes := carry.reverse
      let field := v2LittleEndian fieldBytes
      let next ← v2AbsorbField ctx {sponge with reversedCarry := []} field
      v2AbsorbReverseBytes ctx next rest 31
    else if carry.length < fieldWidth then
      v2AbsorbReverseBytes ctx {sponge with reversedCarry := carry} rest fieldWidth
    else
      throw "paged OpaqueBytes V2 carry exceeded its transcript field"
termination_by bytes.length
decreasing_by
  all_goals simp_wf
  all_goals change rest.length < Nat.succ rest.length
  all_goals exact Nat.lt_succ_self _

private def v2SpongeFromCells (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) (binding : PagedOpaqueV2Binding)
    (cursor logicalLength : Expr (.uint (2 ^ 64 - 1)))
    (lane0 lane1 lane2 : Expr .native) (pendingPresent : Expr .bool)
    (pendingField : Expr .native) (rawCarry : Expr (.bytes 30))
    (carryLength : Expr (.uint 255)) : Except String (Nat × Nat × PagedOpaqueV2Sponge) := do
  let currentCursor ← v2ReadExpectedCell ctx env state binding.cursor
    (.uint (2 ^ 64 - 1)) cursor
  let currentLength ← v2ReadExpectedCell ctx env state binding.logicalLength
    (.uint (2 ^ 64 - 1)) logicalLength
  let lane0 ← v2ReadExpectedCell ctx env state binding.lane0 .native lane0
  let lane1 ← v2ReadExpectedCell ctx env state binding.lane1 .native lane1
  let lane2 ← v2ReadExpectedCell ctx env state binding.lane2 .native lane2
  let pendingPresent ← v2ReadExpectedCell ctx env state binding.pendingRatePresent
    .bool pendingPresent
  let pendingField ← v2ReadExpectedCell ctx env state binding.pendingRateField
    .native pendingField
  let rawCarry ← v2ReadExpectedCell ctx env state binding.rawCarry (.bytes 30) rawCarry
  let carryLength ← v2ReadExpectedCell ctx env state binding.carryLength
    (.uint 255) carryLength
  unless carryLength ≤ 30 do throw "paged OpaqueBytes V2 carry length exceeds 30"
  let activeCarry := rawCarry.take carryLength
  unless (rawCarry.drop carryLength).all (· == 0) do
    throw "paged OpaqueBytes V2 carry padding is nonzero"
  unless pendingPresent do throw "paged OpaqueBytes V2 rate field is absent"
  unless pendingField < ctx.modulus && lane0 < ctx.modulus && lane1 < ctx.modulus && lane2 < ctx.modulus do
    throw "paged OpaqueBytes V2 current sponge state is noncanonical"
  pure (currentCursor, currentLength, {
    lane0 := lane0, lane1 := lane1, lane2 := lane2,
    pendingRate := some pendingField, reversedCarry := activeCarry})

private def v2UploadBytes : Nat := 1_048_576

private def v2TranscriptFieldCount (rawLength : Nat) : Nat :=
  1 + (rawLength + 1 + 30) / 31

private def v2InitialSponge (rawLength : Nat) : PagedOpaqueV2Sponge := {
  lane0 := 0
  lane1 := 0
  lane2 := v2TranscriptFieldCount rawLength
  pendingRate := some (rawLength + 1)
  reversedCarry := [1]
}

private def v2PaddedCarry (carry : List Nat) : List Nat :=
  carry ++ List.replicate (30 - carry.length) 0

private def v2WriteSpongeCells (state : LedgerState) (binding : PagedOpaqueV2Binding)
    (cursor logicalLength : Nat) (owner : List Nat) (ownerIsContract : Bool)
    (session : List Nat) (expectedRoot : Nat)
    (sponge : PagedOpaqueV2Sponge) : LedgerState := Id.run do
  let pending := sponge.pendingRate.getD 0
  let state := v2WriteCell state binding.owner (.bytes 32 owner)
  let state := v2WriteCell state binding.ownerIsContract (.bool ownerIsContract)
  let state := v2WriteCell state binding.session (.bytes 32 session)
  let state := v2WriteCell state binding.cursor (.uint (2 ^ 64 - 1) cursor)
  let state := v2WriteCell state binding.logicalLength
    (.uint (2 ^ 64 - 1) logicalLength)
  let state := v2WriteCell state binding.lane0 (.native sponge.lane0)
  let state := v2WriteCell state binding.lane1 (.native sponge.lane1)
  let state := v2WriteCell state binding.lane2 (.native sponge.lane2)
  let state := v2WriteCell state binding.pendingRatePresent
    (.bool sponge.pendingRate.isSome)
  let state := v2WriteCell state binding.pendingRateField (.native pending)
  let state := v2WriteCell state binding.rawCarry (.bytes 30 (v2PaddedCarry sponge.reversedCarry))
  let state := v2WriteCell state binding.carryLength
    (.uint 255 sponge.reversedCarry.length)
  return v2WriteCell state binding.expectedRoot (.native expectedRoot)

private def v2CheckCallerState (ctx : EvalContext) (state : LedgerState)
    (binding : PagedOpaqueV2Binding) : Except String (Bool × List Nat × List Nat × Nat) := do
  let owner ← v2ReadCell state binding.owner (.bytes 32)
  let ownerIsContract ← v2ReadCell state binding.ownerIsContract .bool
  let session ← v2ReadCell state binding.session (.bytes 32)
  let expectedRoot ← v2ReadCell state binding.expectedRoot .native
  v2AuthenticateOwner ctx ownerIsContract owner
  unless !session.all (· == 0) do throw "paged OpaqueBytes V2 session is empty"
  unless expectedRoot < ctx.modulus do throw "paged OpaqueBytes V2 expected root is noncanonical"
  pure (ownerIsContract, owner, session, expectedRoot)

private def v2StagePagedOpaque (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) (root pages : String)
    (chunk0 chunk1 chunk2 chunk3 : Expr (.bytes 1023))
    (ownerExpr sessionExpr : Expr (.bytes 32))
    (cursorExpr logicalLengthExpr : Expr (.uint (2 ^ 64 - 1)))
    (lane0Expr lane1Expr lane2Expr : Expr .native)
    (pendingPresentExpr : Expr .bool) (pendingFieldExpr : Expr .native)
    (rawCarryExpr : Expr (.bytes 30)) (carryLengthExpr : Expr (.uint 255))
    (expectedRootExpr : Expr .native) : Except String LedgerState := do
  unless ctx.enablePoseidonPermutationV1 do
    throw "paged OpaqueBytes V2 requires the qualified Poseidon permutation"
  let some binding := ctx.pagedBindingsV2.find? (fun item => item.root == root && item.pages == pages)
    | throw "paged OpaqueBytes V2 stage lacks binding"
  let owner ← v2ReadExpectedCell ctx env state binding.owner (.bytes 32) ownerExpr
  let ownerIsContract ← v2ReadCell state binding.ownerIsContract .bool
  let session ← v2ReadExpectedCell ctx env state binding.session (.bytes 32) sessionExpr
  v2AuthenticateOwner ctx ownerIsContract owner
  unless !session.all (· == 0) do
    throw "paged OpaqueBytes V2 session is empty"
  let expectedRoot ← v2ReadExpectedCell ctx env state binding.expectedRoot .native expectedRootExpr
  let (cursor, logicalLength, sponge) ← v2SpongeFromCells ctx env state binding
    cursorExpr logicalLengthExpr lane0Expr lane1Expr lane2Expr pendingPresentExpr
    pendingFieldExpr rawCarryExpr carryLengthExpr
  unless cursor < 256 && logicalLength == v2UploadBytes do
    throw "paged OpaqueBytes V2 stage cursor or logical length is invalid"
  let rootValue ← v2ReadCell state binding.root .opaqueBytes
  let marker ← v2ReadCell state binding.marker .bool
  unless rootValue.isEmpty && !marker && !state.pagedPublished.contains root do
    throw "paged OpaqueBytes V2 root is already published"
  let expectedCarry := if cursor == 0 then 1 else 30
  unless sponge.reversedCarry.length == expectedCarry do
    throw "paged OpaqueBytes V2 carry length does not match cursor"
  if cursor == 0 then
    let initial := v2InitialSponge logicalLength
    unless sponge.lane0 == initial.lane0 && sponge.lane1 == initial.lane1 &&
        sponge.lane2 == initial.lane2 && sponge.pendingRate == initial.pendingRate &&
        sponge.reversedCarry == initial.reversedCarry do
      throw "paged OpaqueBytes V2 first stage does not match initialized sponge"
  let entries ← v2PageEntries state pages
  v2CheckExactKeys entries (4 * cursor)
  let chunk0 ← chunk0.eval ctx env
  let chunk1 ← chunk1.eval ctx env
  let chunk2 ← chunk2.eval ctx env
  let chunk3 ← chunk3.eval ctx env
  let page := chunk0 ++ chunk1 ++ chunk2 ++ chunk3
  unless page.length == 4092 do throw "paged OpaqueBytes V2 stage page has the wrong length"
  let width := if cursor == 0 then 2 else 31
  let (nextSponge, nextWidth) ← v2AbsorbReverseBytes ctx sponge page.reverse width
  unless nextWidth == 31 && nextSponge.reversedCarry.length == 30 do
    throw "paged OpaqueBytes V2 stage did not end on its canonical field boundary"
  let mut nextEntries := entries
  for (value, offset) in [chunk0, chunk1, chunk2, chunk3].zipIdx do
    let index := cursor * 4 + offset
    unless (entries.lookup (.native index)).isNone do
      throw "paged OpaqueBytes V2 stage page key already exists"
    nextEntries := updateAssoc (.native index) (.bytes 1023 value) nextEntries
  v2CheckExactKeys nextEntries (4 * (cursor + 1))
  let nextState := {state with maps := updateAssoc pages nextEntries state.maps}
  pure (v2WriteSpongeCells nextState binding (cursor + 1) logicalLength owner
    ownerIsContract session expectedRoot nextSponge)

private def v2FinishSponge (ctx : EvalContext) (sponge : PagedOpaqueV2Sponge) :
    Except String Nat := do
  unless sponge.reversedCarry.isEmpty do
    throw "paged OpaqueBytes V2 transcript ends inside a field"
  let some finalRate := sponge.pendingRate
    | throw "paged OpaqueBytes V2 transcript lacks its final rate field"
  let lane0 := (sponge.lane0 + finalRate) % ctx.modulus
  let (digest, _, _) ← v2Permute ctx lane0 sponge.lane1 sponge.lane2
  pure digest

private def v2StoredRawBytes (entries : List (Value × Value)) :
    Except String (List Nat) := do
  let mut pages : List (List Nat) := []
  for pageIndex in List.range 256 do
    let mut page : List Nat := []
    for offset in List.range 4 do
      let some raw := entries.lookup (.native (pageIndex * 4 + offset))
        | throw "paged OpaqueBytes V2 staged page is missing"
      let some bytes := raw.as (.bytes 1023)
        | throw "paged OpaqueBytes V2 staged page is missing"
      page := page ++ bytes
    pages := pages ++ [page]
  unless pages.all (·.length == 4092) do
    throw "paged OpaqueBytes V2 staged page has the wrong length"
  pure pages.reverse.flatten

private def finalizePagedOpaqueV2 (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) (root pages : String)
    (chunk0 chunk1 chunk2 chunk3 : Expr (.bytes 1023))
    (computedRootExpr : Expr .native) : Except String LedgerState := do
  unless ctx.enablePoseidonPermutationV1 do
    throw "paged OpaqueBytes V2 requires the qualified Poseidon permutation"
  let some binding := ctx.pagedBindingsV2.find? (fun item => item.root == root && item.pages == pages)
    | throw "paged OpaqueBytes V2 finalization lacks binding"
  let (ownerIsContract, owner, session, expectedRoot) ← v2CheckCallerState ctx state binding
  let cursor ← v2ReadCell state binding.cursor (.uint (2 ^ 64 - 1))
  let logicalLength ← v2ReadCell state binding.logicalLength (.uint (2 ^ 64 - 1))
  let lane0 ← v2ReadCell state binding.lane0 .native
  let lane1 ← v2ReadCell state binding.lane1 .native
  let lane2 ← v2ReadCell state binding.lane2 .native
  let pendingPresent ← v2ReadCell state binding.pendingRatePresent .bool
  let pendingField ← v2ReadCell state binding.pendingRateField .native
  let rawCarry ← v2ReadCell state binding.rawCarry (.bytes 30)
  let carryLength ← v2ReadCell state binding.carryLength (.uint 255)
  unless cursor == 256 && logicalLength == v2UploadBytes do
    throw "paged OpaqueBytes V2 finalization cursor or length is invalid"
  unless lane0 < ctx.modulus && lane1 < ctx.modulus && lane2 < ctx.modulus &&
      pendingField < ctx.modulus && pendingPresent do
    throw "paged OpaqueBytes V2 final sponge state is noncanonical"
  unless carryLength == 30 && (rawCarry.drop carryLength).all (· == 0) do
    throw "paged OpaqueBytes V2 final carry is noncanonical"
  let sponge : PagedOpaqueV2Sponge := {
    lane0 := lane0, lane1 := lane1, lane2 := lane2,
    pendingRate := some pendingField, reversedCarry := rawCarry.take carryLength}
  let rootValue ← v2ReadCell state binding.root .opaqueBytes
  let marker ← v2ReadCell state binding.marker .bool
  unless rootValue.isEmpty && !marker && !state.pagedPublished.contains root do
    throw "paged OpaqueBytes V2 root is already published"
  let entries ← v2PageEntries state pages
  v2CheckExactKeys entries 1024
  let chunk0 ← chunk0.eval ctx env
  let chunk1 ← chunk1.eval ctx env
  let chunk2 ← chunk2.eval ctx env
  let chunk3 ← chunk3.eval ctx env
  for chunk in [chunk0, chunk1, chunk2, chunk3] do
    unless (chunk.drop 256).all (· == 0) do
      throw "paged OpaqueBytes V2 final chunk padding is nonzero"
  let finalRaw := (chunk0.take 256) ++ (chunk1.take 256) ++
    (chunk2.take 256) ++ (chunk3.take 256)
  unless finalRaw.length == 1024 do
    throw "paged OpaqueBytes V2 final chunk has the wrong logical length"
  let (finished, fieldWidth) ← v2AbsorbReverseBytes ctx sponge finalRaw.reverse 31
  unless fieldWidth == 31 do throw "paged OpaqueBytes V2 final field width is invalid"
  let digest ← v2FinishSponge ctx finished
  unless digest == expectedRoot do throw "paged OpaqueBytes V2 computed root differs from expected root"
  unless (← computedRootExpr.eval ctx env) == digest do
    throw "paged OpaqueBytes V2 public root differs from computed root"
  let stagedRaw ← v2StoredRawBytes entries
  let fullRaw := finalRaw ++ stagedRaw
  unless fullRaw.length == v2UploadBytes do
    throw "paged OpaqueBytes V2 reconstructed value has the wrong length"
  let oracle ← ctx.opaqueBytesCompress (encodeOpaqueBytes fullRaw)
  unless oracle < ctx.modulus && oracle == digest do
    throw "paged OpaqueBytes V2 streaming root differs from OpaqueBytes Compress"
  let mut nextEntries := entries
  for (value, offset) in [chunk0, chunk1, chunk2, chunk3].zipIdx do
    let index := 1024 + offset
    unless (entries.lookup (.native index)).isNone do
      throw "paged OpaqueBytes V2 final page key already exists"
    nextEntries := updateAssoc (.native index) (.bytes 1023 value) nextEntries
  v2CheckExactKeys nextEntries 1028
  let next := {state with maps := updateAssoc pages nextEntries state.maps}
  let next := v2WriteCell next binding.root (.opaqueBytes fullRaw)
  let next := v2WriteCell next binding.marker (.bool true)
  pure {next with pagedPublished := root :: next.pagedPublished}

private def beginPagedOpaqueV2 (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) (ownerExpr sessionExpr : Expr (.bytes 32))
    (logicalLengthExpr : Expr (.uint (2 ^ 64 - 1)))
    (expectedRootExpr : Expr .native) : Except String LedgerState := do
  unless ctx.enablePoseidonPermutationV1 do
    throw "paged OpaqueBytes V2 requires the qualified Poseidon permutation"
  unless ctx.pagedBindingsV2.length == 1 do
    throw "paged OpaqueBytes V2 begin requires exactly one binding"
  let some binding := ctx.pagedBindingsV2.head?
    | throw "paged OpaqueBytes V2 begin requires exactly one binding"
  let owner ← ownerExpr.eval ctx env
  let session ← sessionExpr.eval ctx env
  let logicalLength ← logicalLengthExpr.eval ctx env
  let expectedRoot ← expectedRootExpr.eval ctx env
  let (ownerIsContract, _) ← v2CallerIdentity ctx
  v2AuthenticateOwner ctx ownerIsContract owner
  unless !owner.all (· == 0) && !session.all (· == 0) do
    throw "paged OpaqueBytes V2 owner and session must be nonzero"
  unless logicalLength == v2UploadBytes do
    throw "paged OpaqueBytes V2 upload length must be exactly one MiB"
  unless expectedRoot < ctx.modulus do
    throw "paged OpaqueBytes V2 expected root is noncanonical"
  let rootValue ← v2ReadCell state binding.root .opaqueBytes
  unless rootValue.isEmpty do throw "paged OpaqueBytes V2 root is not pristine"
  let marker ← v2ReadCell state binding.marker .bool
  unless !marker && !state.pagedPublished.contains binding.root do
    throw "paged OpaqueBytes V2 root is already published"
  let entries ← v2PageEntries state binding.pages
  unless entries.isEmpty do throw "paged OpaqueBytes V2 page Map is not empty"
  let ownerCell ← v2ReadCell state binding.owner (.bytes 32)
  let ownerKindCell ← v2ReadCell state binding.ownerIsContract .bool
  let sessionCell ← v2ReadCell state binding.session (.bytes 32)
  let cursorCell ← v2ReadCell state binding.cursor (.uint (2 ^ 64 - 1))
  let lengthCell ← v2ReadCell state binding.logicalLength (.uint (2 ^ 64 - 1))
  let lane0Cell ← v2ReadCell state binding.lane0 .native
  let lane1Cell ← v2ReadCell state binding.lane1 .native
  let lane2Cell ← v2ReadCell state binding.lane2 .native
  let pendingPresentCell ← v2ReadCell state binding.pendingRatePresent .bool
  let pendingFieldCell ← v2ReadCell state binding.pendingRateField .native
  let carryCell ← v2ReadCell state binding.rawCarry (.bytes 30)
  let carryLengthCell ← v2ReadCell state binding.carryLength (.uint 255)
  let expectedRootCell ← v2ReadCell state binding.expectedRoot .native
  unless ownerCell == List.replicate 32 0 && !ownerKindCell &&
      sessionCell == List.replicate 32 0 &&
      cursorCell == 0 && lengthCell == 0 && lane0Cell == 0 && lane1Cell == 0 &&
      lane2Cell == 0 && !pendingPresentCell && pendingFieldCell == 0 &&
      carryCell == List.replicate 30 0 && carryLengthCell == 0 && expectedRootCell == 0 do
    throw "paged OpaqueBytes V2 continuation state is not pristine"
  let sponge := v2InitialSponge logicalLength
  unless sponge.lane2 < ctx.modulus && logicalLength + 1 < ctx.modulus do
    throw "paged OpaqueBytes V2 transcript length is noncanonical"
  pure (v2WriteSpongeCells state binding 0 logicalLength owner ownerIsContract
    session expectedRoot sponge)

private def protectPagedV2Binding (state : LedgerState) (effect : Effect)
    (target : String) (binding : PagedOpaqueV2Binding) : Except String Unit := do
  if binding.names.contains target then
    match effect with
    | .stagePagedOpaqueV2 root pages .. =>
      unless root == binding.root && pages == binding.pages && target == binding.pages do
        throw "invalid paged OpaqueBytes V2 stage target"
      if state.pagedPublished.contains root then
        throw "paged OpaqueBytes V2 page Map changed after publication"
    | .finalizePagedOpaqueV2 root pages .. =>
      unless root == binding.root && pages == binding.pages && target == binding.root do
        throw "invalid paged OpaqueBytes V2 finalization target"
    | _ => throw "ordinary write to paged OpaqueBytes V2 state"

private def protectPagedV2Bindings (state : LedgerState) (effect : Effect)
    (target : String) : List PagedOpaqueV2Binding → Except String Unit
  | [] => pure ()
  | binding :: rest => do
    protectPagedV2Binding state effect target binding
    protectPagedV2Bindings state effect target rest

private def protectPagedV2Effect (ctx : EvalContext) (state : LedgerState)
    (effect : Effect) : Except String Unit := do
  if let some target := effect.writeTarget then
    protectPagedV2Bindings state effect target ctx.pagedBindingsV2

private def protectPagedBinding (ctx : EvalContext) (state : LedgerState)
    (effect : Effect) (target : String) (binding : PagedOpaqueBinding) :
    Except String Unit := do
  if target == binding.marker then
    throw "ordinary paged OpaqueBytes marker mutation"
  if target == binding.root then
    match effect with
    | .publishPagedOpaque .. => pure ()
    | _ => throw "ordinary paged OpaqueBytes root mutation"
  if target == binding.pages then
    match effect with
    | .writeMap .. =>
      if ← pagedMarkerValue state binding.marker then
        throw "paged OpaqueBytes page Map changed after publication"
    | _ => throw "unsupported paged OpaqueBytes Map mutation"

private def protectPagedBindings (ctx : EvalContext) (state : LedgerState)
    (effect : Effect) (target : String) : List PagedOpaqueBinding → Except String Unit
  | [] => pure ()
  | binding :: rest => do
    protectPagedBinding ctx state effect target binding
    protectPagedBindings ctx state effect target rest

private def protectPagedEffect (ctx : EvalContext) (state : LedgerState)
    (effect : Effect) : Except String Unit := do
  if let some target := effect.writeTarget then
    protectPagedBindings ctx state effect target ctx.pagedBindings
    protectPagedV2Effect ctx state effect

private def publishPagedOpaque (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) (root pages : String) (rawExpr : Expr (.bytes 31))
    (rootExpr : Expr .native) : Except String LedgerState := do
  unless ctx.pagedBindings.any (fun b => b.root == root && b.pages == pages) do
    throw "paged OpaqueBytes publication lacks binding"
  let some binding := ctx.pagedBindings.find? (fun b => b.root == root && b.pages == pages)
    | throw "paged OpaqueBytes publication lacks binding"
  if ← pagedMarkerValue state binding.marker then
    throw "paged OpaqueBytes root already published"
  if state.pagedPublished.contains root then throw "paged OpaqueBytes root already published"
  let some (.opaqueBytes _) := state.cells.lookup root
    | throw "paged OpaqueBytes logical root missing"
  let raw ← pagedRaw31 state pages
  unless raw == (← rawExpr.eval ctx env) do throw "paged OpaqueBytes raw input mismatch"
  let expected ← (Expr.pagedOpaque31Root rawExpr).eval ctx env
  let oracle ← ctx.opaqueBytesCompress (encodeOpaqueBytes raw)
  unless oracle < ctx.modulus && oracle == expected do
    throw "paged OpaqueBytes oracle differs from raw Poseidon root"
  unless (← rootExpr.eval ctx env) == expected do throw "paged OpaqueBytes root mismatch"
  let nextCells := updateAssoc binding.marker (.bool true)
    (updateAssoc root (.opaqueBytes raw) state.cells)
  let state := {state with cells := nextCells}
  pure {state with pagedPublished := root :: state.pagedPublished}

private def readPublishedOpaque (ctx : EvalContext) (state : LedgerState)
    (root pages : String) : Except String Value := do
  unless ctx.pagedBindings.any (fun b => b.root == root && b.pages == pages) &&
      state.pagedPublished.contains root do
    throw "paged OpaqueBytes root is not published"
  let some binding := ctx.pagedBindings.find? (fun b => b.root == root && b.pages == pages)
    | throw "paged OpaqueBytes read lacks binding"
  unless (← pagedMarkerValue state binding.marker) do
    throw "paged OpaqueBytes marker is not published"
  let raw ← pagedRaw31 state pages
  let some (.opaqueBytes stored) := state.cells.lookup root
    | throw "paged OpaqueBytes logical root missing"
  unless stored == raw do throw "paged OpaqueBytes pages changed after publication"
  pure (.opaqueBytes raw)

private def accumulateMintAmount (entries : List (List Nat × Nat))
    (domain : List Nat) (amount : Nat) : Except String (List (List Nat × Nat)) := do
  let total := (entries.lookup domain).getD 0 + amount
  unless total < 2 ^ 64 do throw "accumulated token effects exceed the native UInt64 sum"
  pure (updateAssoc domain total entries)

/-- The VM accepts a UInt128 value when a token-effect key is first inserted.
For an existing key, its Add instruction takes UInt64 operands and returns a
UInt64 sum. -/
private def accumulateTaggedAmount [BEq α] (entries : List (α × Nat))
    (key : α) (amount : Nat) : Except String (List (α × Nat)) := do
  match entries.lookup key with
  | none => pure (updateAssoc key amount entries)
  | some previous => do
    unless previous < 2 ^ 64 && amount < 2 ^ 64 do
      throw "existing token-effect key requires UInt64 operands"
    let total := previous + amount
    unless total < 2 ^ 64 do
      throw "accumulated token effects exceed the native UInt64 sum"
    pure (updateAssoc key total entries)

private def mintShielded (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (domain : Expr (.bytes 32)) (amount : Expr (.uint (2 ^ 64 - 1))) :
    Except String LedgerState := do
  let mints ← accumulateMintAmount state.shieldedMints
    (← domain.eval ctx env) (← amount.eval ctx env)
  pure {state with shieldedMints := mints}

private def claimShielded (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (kind : ShieldedClaimKind) (digest : Expr (.bytes 32)) : Except String LedgerState := do
  let claim := (kind, ← digest.eval ctx env)
  pure (if state.shieldedClaims.contains claim then state
    else {state with shieldedClaims := state.shieldedClaims ++ [claim]})

private def mintUnshielded (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (domain : Expr (.bytes 32)) (amount : Expr (.uint (2 ^ 64 - 1))) :
    Except String LedgerState := do
  let mints ← accumulateMintAmount state.unshieldedMints
    (← domain.eval ctx env) (← amount.eval ctx env)
  pure {state with unshieldedMints := mints}

private def incUnshieldedInputs (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (color : Expr (.bytes 32)) (amount : Expr (.uint balanceMaximum))
    (isUnshielded : Expr .bool) : Except String LedgerState := do
  let key : TokenEffectKey := {
    color := ← color.eval ctx env
    isUnshielded := ← isUnshielded.eval ctx env
  }
  let inputs ← accumulateTaggedAmount state.unshieldedInputs key (← amount.eval ctx env)
  pure {state with unshieldedInputs := inputs}

private def incUnshieldedOutputs (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (color : Expr (.bytes 32)) (amount : Expr (.uint balanceMaximum))
    (isUnshielded : Expr .bool) : Except String LedgerState := do
  let key : TokenEffectKey := {
    color := ← color.eval ctx env
    isUnshielded := ← isUnshielded.eval ctx env
  }
  let outputs ← accumulateTaggedAmount state.unshieldedOutputs key (← amount.eval ctx env)
  pure {state with unshieldedOutputs := outputs}

private def claimUnshieldedCoinSpend (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (color : Expr (.bytes 32)) (amount : Expr (.uint balanceMaximum))
    (isUnshielded isContract : Expr .bool) (recipient : Expr (.bytes 32)) :
    Except String LedgerState := do
  let key : SpendClaimKey := {
    color := ← color.eval ctx env
    isUnshielded := ← isUnshielded.eval ctx env
    isContract := ← isContract.eval ctx env
    recipient := ← recipient.eval ctx env
  }
  let claims ← accumulateTaggedAmount state.unshieldedSpendClaims key (← amount.eval ctx env)
  pure {state with unshieldedSpendClaims := claims}

private def evalLedgerField (ctx : EvalContext) (env : EvalEnv) :
    LedgerFieldExpr → Except String Value
  | .mk ty expression => do
    let value ← expression.eval ctx env
    unless canonical ctx ty value do throw "noncanonical ledger record field"
    pure (Value.pack ty value)

private def evaluateRecordKey (ctx : EvalContext) (env : EvalEnv)
    (values : List LedgerFieldExpr) : Except String Value := do
  let fields ← values.mapM fun value => do
    let payload ← match ← evalLedgerField ctx env value with
      | .native n | .uint _ n => pure [n]
      | .bool b => pure [if b then 1 else 0]
      | .bytes _ bytes => pure bytes
      | .jubjubPoint x y => pure [x, y]
      | _ => throw "unsupported record Set key field"
    pure (value.ty, payload)
  pure (.record fields)

private def checkedRecordBindings (ctx : EvalContext) (destinations : List (String × Ty))
    (values : List Value) (typeError canonicalError : String) :
    Except String (List (String × Value)) := do
  unless values.length == destinations.length do throw typeError
  destinations.zip values |>.mapM fun ((destination, ty), raw) => do
    let some value := raw.as ty | throw typeError
    unless canonical ctx ty value do throw canonicalError
    pure (destination, Value.pack ty value)

private def evaluatePath (ctx : EvalContext) (env : EvalEnv) (keys : List PathKey) :
    Except String (List Value) := keys.mapM fun key => match key with
  | .mk ty expression => do
    let value ← expression.eval ctx env
    if !canonical ctx ty value then throw "noncanonical nested map key"
    pure (Value.pack ty value)

private def treeLookup (root : LedgerValue) : List Value → Option LedgerValue
  | [] => some root
  | key :: rest => match root with
    | .scalar _ => none
    | .null => none
    | .composite .. => none
    | .list _ => none
    | .merkleTree .. | .merkleTreeKnown .. |
        .historicMerkleTree .. | .historicMerkleTreeKnown .. => none
    | .map entries => (entries.lookup key).bind fun value => treeLookup value rest

private def treeMember (root : LedgerValue) (keys : List Value) : Except String Bool := do
  if keys.isEmpty then throw "nested membership path must contain at least one key"
  let parent ← match treeLookup root (keys.take (keys.length - 1)) with
    | some parent => pure parent
    | none => throw "nested membership parent is missing"
  let .map entries := parent | throw "nested membership parent is not a map"
  let some key := keys.getLast? | throw "nested membership path must contain at least one key"
  pure (entries.lookup key).isSome

private def treeSet (root : LedgerValue) (keys : List Value) (value : LedgerValue) :
    Option LedgerValue := do
  match keys with
  | [] => pure value
  | key :: rest =>
    match root with
    | .scalar _ => none
    | .null => none
    | .composite .. => none
    | .list _ => none
    | .merkleTree .. | .merkleTreeKnown .. |
        .historicMerkleTree .. | .historicMerkleTreeKnown .. => none
    | .map entries =>
      if rest.isEmpty then
        pure (.map (updateAssoc key value entries))
      else do
        let child ← entries.lookup key
        let next ← treeSet child rest value
        pure (.map (updateAssoc key next entries))

private def readMerkleTreeAt (state : LedgerState) (name : String) (keys : List Value) :
    Except String LedgerValue := do
  if keys.isEmpty then throw "nested MerkleTree path must contain at least one map key"
  let some root := state.trees.lookup name | throw s!"missing recursive MerkleTree state '{name}'"
  let some selected := treeLookup root keys | throw s!"missing nested MerkleTree value '{name}'"
  pure selected

private def writeMerkleTreeAt (state : LedgerState) (name : String) (keys : List Value)
    (value : LedgerValue) : Except String LedgerState := do
  if keys.isEmpty then throw "nested MerkleTree path must contain at least one map key"
  let some root := state.trees.lookup name | throw s!"missing recursive MerkleTree state '{name}'"
  let some updated := treeSet root keys value
    | throw s!"nested MerkleTree parent is missing or not a map '{name}'"
  pure {state with trees := updateAssoc name updated state.trees}

private def resetMerkleTreeAt (state : LedgerState) (name : String) (keys : List Value)
    (depth : Nat) (historic emptyHistory : Bool) : Except String LedgerState := do
  if emptyHistory && !historic then throw "empty-history reset requires a HistoricMerkleTree"
  unless 2 ≤ depth && depth ≤ 32 do throw "MerkleTree depth must be between 2 and 32"
  let some root := state.trees.lookup name | throw s!"missing recursive MerkleTree state '{name}'"
  if let some existing := treeLookup root keys then
    let view ← checkedMerkleTreeState existing
    unless view.depth == depth && view.history.isSome == historic do
      throw "nested MerkleTree value does not match its declared type"
  let replacement : LedgerValue := if historic then .historicMerkleTree depth 0 (if emptyHistory then [] else [0])
    else .merkleTree depth 0
  writeMerkleTreeAt state name keys replacement

/-- Remove a final map entry while preserving ancestor maps. A missing final key
is an unchanged map, matching the ledger VM's Map.remove behavior. -/
private def treeRemove (root : LedgerValue) : List Value → Option LedgerValue
  | [] => none
  | [key] => match root with
    | .map entries => some (.map (entries.filter fun (oldKey, _) => oldKey != key))
    | _ => none
  | key :: rest => match root with
    | .map entries => do
      let child ← entries.lookup key
      let updated ← treeRemove child rest
      pure (.map (updateAssoc key updated entries))
    | _ => none

private def mapSizeAt (state : LedgerState) (name : String) (keys : List Value) :
    Except String Value := do
  let size ← if keys.isEmpty then
      match state.maps.lookup name with
      | some entries => pure entries.length
      | none => do
        let selected := (state.trees.lookup name).bind fun root => treeLookup root keys
        let some (.map entries) := selected
          | throw s!"size path does not address a map or set '{name}'"
        pure entries.length
    else do
      let selected := (state.trees.lookup name).bind fun root => treeLookup root keys
      let some (.map entries) := selected
        | throw s!"size path does not address a map or set '{name}'"
      pure entries.length
  let maximum := 2 ^ 64 - 1
  if size > maximum then throw "map or set size exceeds u64"
  pure (.uint maximum size)

private def mapIsEmptyAt (state : LedgerState) (name : String) (keys : List Value) :
    Except String Bool := do
  let .uint _ size ← mapSizeAt state name keys
    | throw s!"map emptiness path does not address a map or set '{name}'"
  pure (size == 0)

private def resetMapAt (state : LedgerState) (name : String) (keys : List Value) :
    Except String LedgerState := do
  if keys.isEmpty && (state.maps.lookup name).isSome then
    return {state with maps := updateAssoc name [] state.maps}
  let some root := state.trees.lookup name | throw s!"missing state map or set '{name}'"
  let some updated := treeSet root keys (.map [])
    | throw s!"nested map or set parent is missing or not a map '{name}'"
  pure {state with trees := updateAssoc name updated state.trees}

private def removeMapAt (state : LedgerState) (name : String) (keys : List Value) :
    Except String LedgerState := do
  if let ([key], some entries) := (keys, state.maps.lookup name) then
    let retained := entries.filter fun (oldKey, _) => oldKey != key
    return {state with maps := updateAssoc name retained state.maps}
  let some root := state.trees.lookup name | throw s!"missing state map or set '{name}'"
  let some updated := treeRemove root keys
    | throw s!"nested map or set parent is missing or not a map '{name}'"
  pure {state with trees := updateAssoc name updated state.trees}

private def insertSetAt (state : LedgerState) (name : String) (keys : List Value) :
    Except String LedgerState := do
  let some root := state.trees.lookup name | throw s!"missing set state '{name}'"
  let some updated := treeSet root keys .null
    | throw s!"set parent is missing or not a map '{name}'"
  pure {state with trees := updateAssoc name updated state.trees}

private def counterValueAt (ctx : EvalContext) (root : LedgerValue)
    (keys : List Value) : Except String Nat := do
  let maximum := 2 ^ 64 - 1
  let some (.scalar raw) := treeLookup root keys
    | throw "missing nested Counter value"
  let some value := raw.as (.uint maximum)
    | throw "nested Counter value type mismatch"
  if !canonical ctx (.uint maximum) value then throw "noncanonical nested Counter value"
  pure value

private def counterLessThanValue (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (name : String) (keys : List PathKey) (threshold : Expr (.uint (2 ^ 64 - 1))) :
    Except String Value := do
  let evaluated ← evaluatePath ctx env keys
  let limit ← threshold.eval ctx env
  unless canonical ctx (.uint (2 ^ 64 - 1)) limit do
    throw "noncanonical Counter comparison threshold"
  let some root := state.trees.lookup name | throw s!"missing recursive Counter state '{name}'"
  let value ← counterValueAt ctx root evaluated
  pure (.bool (value < limit))

private def adjustCounter (current amount : Nat) (subtract : Bool) : Except String Nat := do
  let maximum := 2 ^ 64 - 1
  if subtract then
    if current < amount then throw "Counter subtraction underflow"
    pure (current - amount)
  else
    if current > maximum - amount then throw "Counter addition overflow"
    pure (current + amount)

private def callerValues (names : CallerBindings) (caller : Option CallerAddress) : Except String EvalEnv := do
  let blank := List.replicate 32 0
  let (present, isContract, contract, user) ← match caller with
    | none => pure (false, false, blank, blank)
    | some (.contract address) => do
      unless address.length == 32 && address.all (· ≤ 255) do throw "invalid caller address"
      pure (true, true, address, blank)
    | some (.user address) => do
      unless address.length == 32 && address.all (· ≤ 255) do throw "invalid caller address"
      pure (true, false, blank, address)
  pure [(names.present, .bool present), (names.isContract, .bool isContract),
    (names.contractAddress, .bytes 32 contract), (names.userAddress, .bytes 32 user)]

private def listPayloadAt (root : LedgerValue) (keys : List Value) :
    Except String (List (List Value)) := do
  let some (.list entries) := treeLookup root keys
    | throw "missing or non-list state value"
  pure entries

private def tokenBalanceValue (ctx : EvalContext) (env : EvalEnv)
    (color : Expr (.bytes 32)) (isUnshielded : Expr .bool)
    (query : BalanceQuery) : Except String Value := do
  let color ← color.eval ctx env
  let unshielded ← isUnshielded.eval ctx env
  let balances := if unshielded then ctx.unshieldedBalances else ctx.shieldedBalances
  let amount := (balances.lookup color).getD 0
  unless amount ≤ balanceMaximum do throw "invalid token balance"
  match query with
  | .exact => pure (.uint balanceMaximum amount)
  | .compare less limit => do
    let limit ← limit.eval ctx env
    unless amount < 2 ^ 64 && limit < 2 ^ 64 do
      throw "native balance comparisons require UInt64 operands"
    pure (.bool (if less then amount < limit else amount > limit))

private def blockTimeResult (ctx : EvalContext) (env : EvalEnv) (before : Bool)
    (deadline : Expr (.uint (2 ^ 64 - 1))) : Except String Value := do
  let some time := ctx.blockTimeSeconds | throw "missing execution block time"
  unless time < 2 ^ 64 do throw "block time exceeds u64"
  let seconds ← deadline.eval ctx env
  unless seconds < 2 ^ 64 do throw "block time deadline exceeds u64"
  pure (.bool (if before then time < seconds else seconds < time))

/-- Execute one ordered source effect, preserving its environment and exact
error behavior. The list evaluator below folds this worker from left to right. -/
def runEffectWithEnv (ctx : EvalContext) (effect : Effect) (env : EvalEnv)
    (state : LedgerState) : Except String (EvalEnv × LedgerState) := do
  let mut env := env
  let mut next := state
  do
    match effect with
    | .readCell name destination ty =>
      if next.pagedPublished.contains name &&
          (ctx.pagedBindings.any (fun b => b.root == name) ||
            ctx.pagedBindingsV2.any (fun b => b.root == name)) then
        throw "ordinary read of published OpaqueBytes root"
      let some raw := next.cells.lookup name | throw s!"missing state cell '{name}'"
      let some value := raw.as ty | throw s!"state cell type mismatch '{name}'"
      if !canonical ctx ty value then throw s!"noncanonical state cell '{name}'"
      env := (destination, Value.pack ty value) :: env
    | .readPublishedOpaque root pages destination =>
      env := (destination, ← readPublishedOpaque ctx next root pages) :: env
    | .readMap name destination keyTy valueTy key =>
      let key := Value.pack keyTy (← key.eval ctx env)
      let some entries := next.maps.lookup name | throw s!"missing state map '{name}'"
      let some raw := entries.lookup key | throw s!"missing map key in '{name}'"
      let some value := raw.as valueTy | throw s!"state map value type mismatch '{name}'"
      if !canonical ctx valueTy value then throw s!"noncanonical state map value '{name}'"
      env := (destination, Value.pack valueTy value) :: env
    | .readMember name destination keyTy valueTy key =>
      let key := Value.pack keyTy (← key.eval ctx env)
      let some entries := next.maps.lookup name | throw s!"missing state map '{name}'"
      for (oldKey, oldValue) in entries do
        let some keyValue := oldKey.as keyTy | throw s!"state map key type mismatch '{name}'"
        let some value := oldValue.as valueTy | throw s!"state map value type mismatch '{name}'"
        if !canonical ctx keyTy keyValue || !canonical ctx valueTy value then
          throw s!"noncanonical state map entry '{name}'"
      env := (destination, Value.bool (entries.lookup key).isSome) :: env
    | .readContractAddress destination =>
      env := (destination, ← contractAddressValue ctx) :: env
    | .require condition =>
      if !(← condition.eval ctx env) then throw "state transition guard failed"
    | .claimContractCall .. =>
      throw "reference evaluator does not execute cross-contract claims"
    | .claimShielded kind digest =>
      next ← claimShielded ctx env next kind digest
    | .shielded action nonce color amount address =>
      next ← claimShielded ctx env next action.kind (Wire.shieldedActionDigest action nonce color amount address)
    | .receiveShieldedToMap .. =>
      throw "reference evaluator cannot determine the native shielded receive index"
    | .insertShieldedCoinMap .. | .insertShieldedCoinRecordMap .. | .insertShieldedCoinSet .. | .insertShieldedCoinSetTo .. =>
      throw "reference evaluator cannot determine the booked shielded coin index"
    | .writeShieldedCoinCell .. =>
      throw "reference evaluator cannot determine the booked shielded coin index"
    | .writeShieldedCoinCellTo .. =>
      throw "reference evaluator cannot determine the booked shielded coin index"
    | .pushFrontCoin .. =>
      throw "reference evaluator cannot determine the booked shielded coin index"
    | .pushFrontCoinTo .. =>
      throw "reference evaluator cannot determine the booked shielded coin index"
    | .spendShieldedFromMap .. =>
      throw "reference evaluator cannot determine the native shielded spend commitment"
    | .mergeShieldedFromMap .. =>
      throw "reference evaluator cannot determine the native shielded merge commitments"
    | .sendShieldedFromMap .. =>
      throw "reference evaluator cannot determine the native shielded change index"
    | .relayShieldedImmediate .. =>
      throw "reference evaluator cannot determine the native shielded relay commitments"
    | .mintShielded domain amount =>
      next ← mintShielded ctx env next domain amount
    | .mintUnshielded domain amount =>
      next ← mintUnshielded ctx env next domain amount
    | .checkpoint => pure () -- Native transcript partitioning leaves successful source state unchanged.
    | .incUnshieldedInputs color amount isUnshielded =>
      next ← incUnshieldedInputs ctx env next color amount isUnshielded
    | .incUnshieldedOutputs color amount isUnshielded =>
      next ← incUnshieldedOutputs ctx env next color amount isUnshielded
    | .claimUnshieldedCoinSpend color amount isUnshielded isContract recipient =>
      next ← claimUnshieldedCoinSpend ctx env next color amount isUnshielded isContract recipient
    | .emitEvent kind payload =>
      next := {next with events := next.events ++ [(kind, ← payload.eval ctx env)]}
    | .requireContractCaller address =>
      unless contractCallerAddress ctx == some (← address.eval ctx env) do throw "required contract caller mismatch"
    | .readCaller destinations =>
      env := (← callerValues destinations ctx.caller) ++ env
    | .readTokenBalance destination color isUnshielded query =>
      env := (destination, ← tokenBalanceValue ctx env color isUnshielded query) :: env
    | .blockTimeCompare destination before deadline =>
      env := (destination, ← blockTimeResult ctx env before deadline) :: env
    | .writeCell name ty value =>
      if ctx.pagedBindings.any (fun b => b.root == name) then
        throw "ordinary write to paged OpaqueBytes root"
      let some existing := next.cells.lookup name | throw s!"missing state cell '{name}'"
      if (existing.as ty).isNone then throw s!"state cell type mismatch '{name}'"
      next := {next with cells := updateAssoc name (Value.pack ty (← value.eval ctx env)) next.cells}
    | .publishPagedOpaque root pages raw rootField =>
      next ← publishPagedOpaque ctx env next root pages raw rootField
    | .beginPagedOpaqueV2 owner session logicalLength expectedRoot =>
      next ← beginPagedOpaqueV2 ctx env next owner session logicalLength expectedRoot
    | .stagePagedOpaqueV2 root pages chunk0 chunk1 chunk2 chunk3 owner session
        cursor logicalLength lane0 lane1 lane2 pendingPresent pendingField rawCarry
        carryLength expectedRoot =>
      next ← v2StagePagedOpaque ctx env next root pages chunk0 chunk1 chunk2 chunk3
        owner session cursor logicalLength lane0 lane1 lane2 pendingPresent pendingField
        rawCarry carryLength expectedRoot
    | .finalizePagedOpaqueV2 root pages chunk0 chunk1 chunk2 chunk3 computedRoot =>
      next ← finalizePagedOpaqueV2 ctx env next root pages chunk0 chunk1 chunk2 chunk3
        computedRoot
    | .writeMap name keyTy valueTy key value =>
      if ctx.pagedBindings.any (fun b => b.pages == name &&
          next.pagedPublished.contains b.root) then
        throw "paged OpaqueBytes page Map changed after publication"
      let key := Value.pack keyTy (← key.eval ctx env)
      let value := Value.pack valueTy (← value.eval ctx env)
      let some entries := next.maps.lookup name | throw s!"missing state map '{name}'"
      for (oldKey, oldValue) in entries do
        if (oldKey.as keyTy).isNone || (oldValue.as valueTy).isNone then
          throw s!"state map type mismatch '{name}'"
      next := {next with maps := updateAssoc name (updateAssoc key value entries) next.maps}
    | .requireAbsent name keyTy key =>
      let key := Value.pack keyTy (← key.eval ctx env)
      let some entries := next.maps.lookup name | throw s!"missing state map '{name}'"
      if (entries.lookup key).isSome then throw "state map key already present"
    | .readPath name destination keys ty => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive state map '{name}'"
      let some (.scalar raw) := treeLookup root evaluated
        | throw s!"missing or non-scalar nested map value '{name}'"
      let some value := raw.as ty | throw s!"nested map value type mismatch '{name}'"
      if !canonical ctx ty value then throw s!"noncanonical nested map value '{name}'"
      env := (destination, Value.pack ty value) :: env
    | .readCompositePath name _ keys type destinations => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive state map '{name}'"
      let some (.composite found leaves) := treeLookup root evaluated
        | throw s!"missing or non-composite nested map value '{name}'"
      unless found == type do
        throw s!"nested composite state type mismatch '{name}'"
      env := env ++ (← checkedRecordBindings ctx destinations leaves
        s!"nested composite state type mismatch '{name}'"
        s!"noncanonical nested composite value '{name}'")
    | .memberPath name destination keys => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive state map '{name}'"
      env := (destination, .bool (← treeMember root evaluated)) :: env
    | .memberRecordSet name destination keys values => do
      let evaluatedKeys ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing record Set '{name}'"
      let some selected := treeLookup root evaluatedKeys
        | throw s!"missing record Set parent '{name}'"
      let key ← evaluateRecordKey ctx env values
      env := (destination, .bool (← treeMember selected [key])) :: env
    | .readRecordMap name destination valueTy values parentKeys => do
      let some root := next.trees.lookup name | throw s!"missing record Map '{name}'"
      let evaluatedKeys ← evaluatePath ctx env parentKeys
      let key ← evaluateRecordKey ctx env values
      let some (.scalar raw) := treeLookup root (evaluatedKeys ++ [key])
        | throw s!"missing record Map key in '{name}'"
      let some value := raw.as valueTy | throw s!"record Map value type mismatch '{name}'"
      if !canonical ctx valueTy value then throw s!"noncanonical record Map value '{name}'"
      env := (destination, Value.pack valueTy value) :: env
    | .readRecordMapComposite name _destination valueType values destinations parentKeys => do
      let some root := next.trees.lookup name | throw s!"missing record Map '{name}'"
      let evaluatedKeys ← evaluatePath ctx env parentKeys
      let key ← evaluateRecordKey ctx env values
      let some (.composite foundType leaves) := treeLookup root (evaluatedKeys ++ [key])
        | throw s!"missing record Map key in '{name}'"
      unless foundType == valueType do throw s!"record Map value type mismatch '{name}'"
      env := env ++ (← checkedRecordBindings ctx destinations leaves
        s!"record Map value type mismatch '{name}'"
        s!"noncanonical record Map value '{name}'")
    | .memberRecordMap name destination values parentKeys => do
      let some root := next.trees.lookup name | throw s!"missing record Map '{name}'"
      let evaluatedKeys ← evaluatePath ctx env parentKeys
      let key ← evaluateRecordKey ctx env values
      env := (destination, .bool (← treeMember root (evaluatedKeys ++ [key]))) :: env
    | .mapIsEmpty name destination keys => do
      let empty ← mapIsEmptyAt next name (← evaluatePath ctx env keys)
      env := (destination, .bool empty) :: env
    | .mapSize name destination keys => do
      let size ← mapSizeAt next name (← evaluatePath ctx env keys)
      env := (destination, size) :: env
    | .counterRead name destination keys => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive Counter state '{name}'"
      let value ← counterValueAt ctx root evaluated
      env := (destination, .uint (2 ^ 64 - 1) value) :: env
    | .counterLessThan name destination keys threshold =>
      env := (destination, ← counterLessThanValue ctx env next name keys threshold) :: env
    | .counterAdjust name keys subtract amount => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive Counter state '{name}'"
      let current ← counterValueAt ctx root evaluated
      let amount ← amount.eval ctx env
      let value ← adjustCounter current amount subtract
      let some updated := treeSet root evaluated (.scalar (.uint (2 ^ 64 - 1) value))
        | throw s!"nested Counter parent is missing or not a map '{name}'"
      next := {next with trees := updateAssoc name updated next.trees}
    | .counterReset name keys => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive Counter state '{name}'"
      let some updated := treeSet root evaluated (.scalar (.uint (2 ^ 64 - 1) 0))
        | throw s!"nested Counter parent is missing or not a map '{name}'"
      next := {next with trees := updateAssoc name updated next.trees}
    | .listLength name destination keys => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive List state '{name}'"
      let entries ← listPayloadAt root evaluated
      let maximum := 2 ^ 64 - 1
      if entries.length > maximum then throw "List length exceeds u64"
      env := (destination, .uint maximum entries.length) :: env
    | .listHead name _ keys _type destinations => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive List state '{name}'"
      let entries ← listPayloadAt root evaluated
      let some leaves := entries.head? | throw "cannot read the head of an empty List"
      env := env ++ (← checkedRecordBindings ctx destinations leaves
        "List head record field count or type mismatch" "noncanonical List record field")
    | .listPushFront name keys _type values => do
      let evaluated ← evaluatePath ctx env keys
      let leaves ← values.mapM (evalLedgerField ctx env)
      if leaves.isEmpty then throw "List record must contain at least one field"
      let some root := next.trees.lookup name | throw s!"missing recursive List state '{name}'"
      let entries ← listPayloadAt root evaluated
      let maximum := 2 ^ 64 - 1
      if entries.length ≥ maximum then throw "List length overflow"
      let some updated := treeSet root evaluated (.list (leaves :: entries))
        | throw s!"nested List parent is missing or not a map '{name}'"
      next := {next with trees := updateAssoc name updated next.trees}
    | .listPopFront name keys => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive List state '{name}'"
      let entries ← listPayloadAt root evaluated
      let updatedValue := match entries with
        | [] => LedgerValue.null
        | _ :: rest => .list rest
      let some updated := treeSet root evaluated updatedValue
        | throw s!"nested List parent is missing or not a map '{name}'"
      next := {next with trees := updateAssoc name updated next.trees}
    | .listReset name keys => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive List state '{name}'"
      let some updated := treeSet root evaluated (.list [])
        | throw s!"nested List parent is missing or not a map '{name}'"
      next := {next with trees := updateAssoc name updated next.trees}
    | .merkleTreeIsFull name destination => do
      let some raw := next.trees.lookup name | throw s!"missing or malformed MerkleTree state '{name}'"
      let view ← checkedMerkleTreeState raw
      env := (destination, .bool (view.count == 2 ^ view.depth)) :: env
    | .merkleTreeCheckRoot name expected destination => do
      let some raw := next.trees.lookup name | throw s!"missing or malformed MerkleTree state '{name}'"
      let result ← checkMerkleTreeRoot raw (← expected.eval ctx env) ctx.modulus
      env := (destination, .bool result) :: env
    | .merkleTreeInsertHash name hash => do
      let some raw := next.trees.lookup name | throw s!"missing or malformed MerkleTree state '{name}'"
      let view ← checkedMerkleTreeState raw
      let capacity := 2 ^ view.depth
      if view.count == capacity then throw "MerkleTree is full"
      let some tree := view.tree | throw "MerkleTree root is unavailable for a nonempty count-only state"
      let bytes ← hash.eval ctx env
      let updated ← Noctium.Merkle.Tree.insertHash ctx.transientHash ctx.modulus
        view.depth view.count bytes tree
      let newTree := view.withTree (view.count + 1) updated
      next := {next with trees := updateAssoc name newTree next.trees}
    | .merkleTreeInsertHashIndex name hash index => do
      let bytes ← hash.eval ctx env
      unless bytes.length == 32 && bytes.all (· < 256) do
        throw "MerkleTree inserted hash must be Bytes32"
      let index ← index.eval ctx env
      let some raw := next.trees.lookup name
        | throw s!"missing or malformed MerkleTree state '{name}'"
      let view ← checkedMerkleTreeState raw
      let capacity := 2 ^ view.depth
      if index ≥ capacity then throw "MerkleTree index is outside its capacity"
      let some tree := view.tree
        | throw "MerkleTree root is unavailable for a nonempty count-only state"
      let updated ← Noctium.Merkle.Tree.setHash ctx.transientHash ctx.modulus
        view.depth index bytes tree
      let newTree := view.withTree (max view.count (index + 1)) updated
      next := {next with trees := updateAssoc name newTree next.trees}
    | .merkleTreeReset name => do
      let some raw := next.trees.lookup name | throw s!"missing or malformed MerkleTree state '{name}'"
      let view ← checkedMerkleTreeState raw
      next := {next with trees := updateAssoc name view.reset next.trees}
    | .merkleTreeResetHistory name => do
      let some raw := next.trees.lookup name | throw s!"missing or malformed HistoricMerkleTree state '{name}'"
      let updated ← resetMerkleTreeHistory raw
      next := {next with trees := updateAssoc name updated next.trees}
    | .merkleTreeIsFullAt name keys destination => do
      let evaluated ← evaluatePath ctx env keys
      let view ← checkedMerkleTreeState (← readMerkleTreeAt next name evaluated)
      env := (destination, .bool (view.count == 2 ^ view.depth)) :: env
    | .merkleTreeCheckRootAt name keys expected destination => do
      let evaluated ← evaluatePath ctx env keys
      let raw ← readMerkleTreeAt next name evaluated
      let result ← checkMerkleTreeRoot raw (← expected.eval ctx env) ctx.modulus
      env := (destination, .bool result) :: env
    | .merkleTreeInsertHashAt name keys hash => do
      let evaluated ← evaluatePath ctx env keys
      let view ← checkedMerkleTreeState (← readMerkleTreeAt next name evaluated)
      if view.count == 2 ^ view.depth then throw "MerkleTree is full"
      let some tree := view.tree
        | throw "MerkleTree root is unavailable for a nonempty count-only state"
      let bytes ← hash.eval ctx env
      let updated ← Noctium.Merkle.Tree.insertHash ctx.transientHash ctx.modulus
        view.depth view.count bytes tree
      next ← writeMerkleTreeAt next name evaluated (view.withTree (view.count + 1) updated)
    | .merkleTreeInsertHashIndexAt name keys hash index => do
      let bytes ← hash.eval ctx env
      unless bytes.length == 32 && bytes.all (· < 256) do
        throw "MerkleTree inserted hash must be Bytes32"
      let index ← index.eval ctx env
      let evaluated ← evaluatePath ctx env keys
      let view ← checkedMerkleTreeState (← readMerkleTreeAt next name evaluated)
      if index ≥ 2 ^ view.depth then throw "MerkleTree index is outside its capacity"
      let some tree := view.tree
        | throw "MerkleTree root is unavailable for a nonempty count-only state"
      let updated ← Noctium.Merkle.Tree.setHash ctx.transientHash ctx.modulus
        view.depth index bytes tree
      next ← writeMerkleTreeAt next name evaluated (view.withTree (max view.count (index + 1)) updated)
    | .merkleTreeResetAt name keys depth historic emptyHistory => do
      let evaluated ← evaluatePath ctx env keys
      next ← resetMerkleTreeAt next name evaluated depth historic emptyHistory
    | .merkleTreeResetHistoryAt name keys => do
      let evaluated ← evaluatePath ctx env keys
      let raw ← readMerkleTreeAt next name evaluated
      let updated ← resetMerkleTreeHistory raw
      next ← writeMerkleTreeAt next name evaluated updated
    | .insertPath name keys ty value | .writePath name keys ty value => do
      let evaluated ← evaluatePath ctx env keys
      let payload := LedgerValue.scalar (Value.pack ty (← value.eval ctx env))
      let some root := next.trees.lookup name | throw s!"missing recursive state map '{name}'"
      let some updated := treeSet root evaluated payload
        | throw s!"nested map parent is missing or not a map '{name}'"
      next := {next with trees := updateAssoc name updated next.trees}
    | .writeCompositePath name keys type values => do
      let evaluated ← evaluatePath ctx env keys
      let leaves ← values.mapM (evalLedgerField ctx env)
      let some root := next.trees.lookup name | throw s!"missing recursive state map '{name}'"
      let some updated := treeSet root evaluated (.composite type leaves)
        | throw s!"nested map parent is missing or not a map '{name}'"
      next := {next with trees := updateAssoc name updated next.trees}
    | .emptyMapPath name keys => do
      let evaluated ← evaluatePath ctx env keys
      next ← resetMapAt next name evaluated
    | .setInsert name keys => do
      next ← insertSetAt next name (← evaluatePath ctx env keys)
    | .setInsertRecord name keys values => do
      let evaluatedKeys ← evaluatePath ctx env keys
      let key ← evaluateRecordKey ctx env values
      next ← insertSetAt next name (evaluatedKeys ++ [key])
    | .removeRecordSet name keys values => do
      let evaluatedKeys ← evaluatePath ctx env keys
      let key ← evaluateRecordKey ctx env values
      next ← removeMapAt next name (evaluatedKeys ++ [key])
    | .writeRecordMap name values valueTy value parentKeys => do
      let evaluatedKeys ← evaluatePath ctx env parentKeys
      let key ← evaluateRecordKey ctx env values
      let payload := LedgerValue.scalar (Value.pack valueTy (← value.eval ctx env))
      let some root := next.trees.lookup name | throw s!"missing record Map '{name}'"
      let some updated := treeSet root (evaluatedKeys ++ [key]) payload
        | throw s!"record Map root is not a map '{name}'"
      next := {next with trees := updateAssoc name updated next.trees}
    | .writeRecordMapComposite name valueType keyValues valueValues parentKeys => do
      let evaluatedKeys ← evaluatePath ctx env parentKeys
      let key ← evaluateRecordKey ctx env keyValues
      let leaves ← valueValues.mapM (evalLedgerField ctx env)
      let some root := next.trees.lookup name | throw s!"missing record Map '{name}'"
      let some updated := treeSet root (evaluatedKeys ++ [key]) (.composite valueType leaves)
        | throw s!"record Map root is not a map '{name}'"
      next := {next with trees := updateAssoc name updated next.trees}
    | .removeRecordMap name values parentKeys => do
      let evaluatedKeys ← evaluatePath ctx env parentKeys
      let key ← evaluateRecordKey ctx env values
      next ← removeMapAt next name (evaluatedKeys ++ [key])
    | .removePath name keys => do
      next ← removeMapAt next name (← evaluatePath ctx env keys)

  pure (env, next)

/-- A single Bytes32-keyed List reset updates only that map entry. Keep this
equation named and explicit so source proofs can project the changed tree
without expanding the private recursive tree writer globally. -/
theorem runEffectWithEnv_listReset_bytes32
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (name : String) (span : SourceSpan) (bytes : List Nat)
    (entries : List (Value × LedgerValue))
    (accountIdBinding : env.lookup "accountId" = some (.bytes 32 bytes))
    (bytesLength : bytes.length = 32)
    (bytesInRange : ∀ byte ∈ bytes, byte ≤ 255)
    (rootLookup : state.trees.lookup name = some (.map entries)) :
    runEffectWithEnv ctx (.listReset name
      [.mk (.bytes 32) (.disclose span (.ref "accountId"))]) env state =
      .ok (env, {state with trees := updateAssoc name (.map (updateAssoc
        (.bytes 32 bytes) (.list []) entries)) state.trees}) := by
  have noOutOfRange : ¬ ∃ byte, byte ∈ bytes ∧ 255 < byte := by
    rintro ⟨byte, member, tooLarge⟩
    exact (Nat.not_lt_of_ge (bytesInRange byte member)) tooLarge
  have allBytes : bytes.all (· ≤ 255) = true := by
    apply List.all_eq_true.mpr
    intro byte member
    simp [bytesInRange byte member]
  have keyEval : (Expr.disclose span (.ref "accountId") : Expr (.bytes 32)).eval ctx env =
      .ok bytes := by
    simp [Expr.eval, Value.as, canonical, accountIdBinding, bytesLength, allBytes]
    have pureBytes : (pure bytes : Except String (List Nat)) = .ok bytes := rfl
    exact pureBytes
  have pathEval : evaluatePath ctx env
      [.mk (.bytes 32) (.disclose span (.ref "accountId"))] =
      .ok [.bytes 32 bytes] := by
    have packed : (pure (Value.pack (.bytes 32) bytes) : Except String Value) =
        .ok (.bytes 32 bytes) := rfl
    simp [evaluatePath, keyEval, bytesLength, canonical, noOutOfRange, packed,
      List.mapM_cons, List.mapM_nil, Except.bind, Bind.bind]
    have empty : (pure ([] : List Value) : Except String (List Value)) = .ok [] := rfl
    rw [empty]
    have one : (pure ([Value.bytes 32 bytes] : List Value) : Except String (List Value)) =
        .ok [Value.bytes 32 bytes] := rfl
    change (pure ([Value.bytes 32 bytes] : List Value) : Except String (List Value)) =
      .ok [Value.bytes 32 bytes]
    exact one
  have treeUpdate : treeSet (.map entries) [.bytes 32 bytes] (.list []) =
      some (.map (updateAssoc (.bytes 32 bytes) (.list []) entries)) := by
    simp [treeSet, updateAssoc]
  simp [runEffectWithEnv,
    pathEval, rootLookup, treeUpdate, updateAssoc,
    Except.bind, Bind.bind]
  rfl

/-- Execute ordered effects against a private tentative state and retain the
ordered read environment for expressions evaluated after the effects. Returning
an error never exposes that tentative state. -/
def runEffectsWithEnv (ctx : EvalContext) (effects : List Effect) (env : EvalEnv)
    (state : LedgerState) : Except String (EvalEnv × LedgerState) :=
  effects.foldlM (fun frame effect => do
    protectPagedEffect ctx frame.2 effect
    runEffectWithEnv ctx effect frame.1 frame.2)
    (env, state)

/-- A singleton effect without a write target has no paged-state preflight.
This exposes the production evaluator equation without exporting its private
protection helper. -/
private theorem protectPagedBindings_preflightAllowed_writeMap (ctx : EvalContext)
    (state : LedgerState) (name : String) (keyTy valueTy : Ty)
    (key : Expr keyTy) (value : Expr valueTy)
    (bindings : List PagedOpaqueBinding)
    (allowed : ∀ binding ∈ bindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧
        (name ≠ binding.pages ∨
          state.cells.lookup binding.marker = some (.bool false))) :
    protectPagedBindings ctx state (.writeMap name keyTy valueTy key value) name bindings = .ok () := by
  induction bindings with
  | nil => rfl
  | cons binding rest ih =>
    have current := allowed binding (by simp)
    have restAllowed : ∀ item ∈ rest,
        name ≠ item.marker ∧ name ≠ item.root ∧
          (name ≠ item.pages ∨
            state.cells.lookup item.marker = some (.bool false)) := by
      intro item member
      exact allowed item (by simp [member])
    have currentAllowed :
        protectPagedBinding ctx state (.writeMap name keyTy valueTy key value)
          name binding = .ok () := by
      by_cases hpages : name = binding.pages
      · have markerFalse := current.2.2.resolve_left (fun notPages => notPages hpages)
        have pagesNeMarker : binding.pages ≠ binding.marker := by
          intro equal
          exact current.1 (hpages.trans equal)
        have pagesNeRoot : binding.pages ≠ binding.root := by
          intro equal
          exact current.2.1 (hpages.trans equal)
        simp [protectPagedBinding, pagedMarkerValue, hpages, markerFalse,
          pagesNeMarker, pagesNeRoot]
        rfl
      · simp [protectPagedBinding, current.1, current.2.1, hpages]
        rfl
    simp [protectPagedBindings, currentAllowed, ih restAllowed, Except.bind, Bind.bind]

theorem runEffectsWithEnv_singleton_no_writeTarget (ctx : EvalContext)
    (effect : Effect) (env : EvalEnv) (state : LedgerState)
    (noWriteTarget : effect.writeTarget = none) :
    runEffectsWithEnv ctx [effect] env state = runEffectWithEnv ctx effect env state := by
  simp [runEffectsWithEnv, protectPagedEffect, noWriteTarget]

/-- An ordinary write to a name outside every paged marker, root, and page map
passes the paged-state preflight, even when the entrypoint has unrelated paged
bindings. -/

private theorem protectPagedBindings_unbound (ctx : EvalContext)
    (state : LedgerState) (effect : Effect) (name : String)
    (bindings : List PagedOpaqueBinding)
    (unbound : ∀ binding ∈ bindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages) :
    protectPagedBindings ctx state effect name bindings = .ok () := by
  induction bindings with
  | nil => rfl
  | cons binding rest ih =>
    have current := unbound binding (by simp)
    have restUnbound : ∀ item ∈ rest,
        name ≠ item.marker ∧ name ≠ item.root ∧ name ≠ item.pages := by
      intro item member
      exact unbound item (by simp [member])
    simp [protectPagedBindings, protectPagedBinding,
      current.1, current.2.1, current.2.2, ih restUnbound]

private theorem protectPagedV2Bindings_unbound (state : LedgerState)
    (effect : Effect) (name : String) (bindings : List PagedOpaqueV2Binding)
    (unbound : ∀ binding ∈ bindings, binding.names.contains name = false) :
    protectPagedV2Bindings state effect name bindings = .ok () := by
  induction bindings with
  | nil => rfl
  | cons binding rest ih =>
    have current := unbound binding (by simp)
    have currentNotMem : name ∉ binding.names := by
      intro member
      have contradiction := current
      simp [List.contains_eq_mem, member] at contradiction
    have restUnbound : ∀ item ∈ rest, item.names.contains name = false := by
      intro item member
      exact unbound item (by simp [member])
    simp [protectPagedV2Bindings, protectPagedV2Binding, List.contains_eq_mem,
      currentNotMem, ih restUnbound]

private theorem protectPagedV2Effect_unbound_writeTarget (ctx : EvalContext)
    (effect : Effect) (state : LedgerState) (name : String)
    (writeTarget : effect.writeTarget = some name)
    (unbound : ∀ binding ∈ ctx.pagedBindingsV2, binding.names.contains name = false) :
    protectPagedV2Effect ctx state effect = .ok () := by
  simp [protectPagedV2Effect, writeTarget,
    protectPagedV2Bindings_unbound state effect name ctx.pagedBindingsV2 unbound]

private theorem protectPagedEffect_unbound_writeTarget (ctx : EvalContext)
    (effect : Effect) (state : LedgerState) (name : String)
    (writeTarget : effect.writeTarget = some name)
    (unbound : ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages)
    (v2Unbound : ∀ binding ∈ ctx.pagedBindingsV2,
      binding.names.contains name = false) :
    protectPagedEffect ctx state effect = .ok () := by
  have legacy := protectPagedBindings_unbound ctx state effect name ctx.pagedBindings unbound
  have v2 := protectPagedV2Effect_unbound_writeTarget ctx effect state name writeTarget v2Unbound
  simp [protectPagedEffect, writeTarget, legacy, v2, Bind.bind, Except.bind]

theorem runEffectsWithEnv_singleton_unbound_writeTarget (ctx : EvalContext)
    (effect : Effect) (env : EvalEnv) (state : LedgerState) (name : String)
    (writeTarget : effect.writeTarget = some name)
    (unbound : ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages)
    (v2Unbound : ∀ binding ∈ ctx.pagedBindingsV2,
      binding.names.contains name = false) :
    runEffectsWithEnv ctx [effect] env state = runEffectWithEnv ctx effect env state := by
  have preflight := protectPagedEffect_unbound_writeTarget ctx effect state name
    writeTarget unbound v2Unbound
  simp only [runEffectsWithEnv, List.foldlM_cons, List.foldlM_nil,
    preflight, Bind.bind, Except.bind]
  cases runResult : runEffectWithEnv ctx effect env state <;> rfl

/-- A singleton Map write passes paged-state preflight when it avoids every
marker and root, and any targeted page Map has an explicitly unpublished
marker. The write still runs through `runEffectWithEnv`, which enforces its
own published-page check. -/
theorem runEffectsWithEnv_singleton_preflightAllowed_writeMap
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (allowed : ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧
        (name ≠ binding.pages ∨
          state.cells.lookup binding.marker = some (.bool false)))
    (v2Unbound : ∀ binding ∈ ctx.pagedBindingsV2,
      binding.names.contains name = false) :
    runEffectsWithEnv ctx [.writeMap name keyTy valueTy key value] env state =
      runEffectWithEnv ctx (.writeMap name keyTy valueTy key value) env state := by
  have preflight := protectPagedBindings_preflightAllowed_writeMap ctx state name
    keyTy valueTy key value ctx.pagedBindings allowed
  have v2Preflight := protectPagedV2Bindings_unbound state
    (.writeMap name keyTy valueTy key value) name ctx.pagedBindingsV2 v2Unbound
  have v2PreflightEffect : protectPagedV2Effect ctx state
      (.writeMap name keyTy valueTy key value) = .ok () := by
    simp [protectPagedV2Effect, Effect.writeTarget, v2Preflight]
  have fullPreflight : protectPagedEffect ctx state
      (.writeMap name keyTy valueTy key value) = .ok () := by
    simp [protectPagedEffect, Effect.writeTarget, preflight, v2PreflightEffect,
      Bind.bind, Except.bind]
  simp only [runEffectsWithEnv, List.foldlM_cons, List.foldlM_nil,
    Bind.bind, Except.bind]
  rw [fullPreflight]
  cases runResult : runEffectWithEnv ctx (.writeMap name keyTy valueTy key value) env state <;> rfl

private theorem protectPagedBinding_writeMap_success_allowed (ctx : EvalContext)
    (state : LedgerState) (name : String) (keyTy valueTy : Ty)
    (key : Expr keyTy) (value : Expr valueTy) (binding : PagedOpaqueBinding)
    (successful : protectPagedBinding ctx state
      (.writeMap name keyTy valueTy key value) name binding = .ok ()) :
    name ≠ binding.marker ∧ name ≠ binding.root ∧
      (name ≠ binding.pages ∨
        state.cells.lookup binding.marker = some (.bool false)) := by
  cases markerTest : name == binding.marker with
  | true =>
      have markerEq := beq_iff_eq.mp markerTest
      subst name
      simp [protectPagedBinding, Bind.bind, Except.bind] at successful ⊢
  | false =>
      have markerNe : name ≠ binding.marker := by
        intro markerEq
        have markerTrue := beq_iff_eq.mpr markerEq
        rw [markerTest] at markerTrue
        cases markerTrue
      cases rootTest : name == binding.root with
      | true =>
          have rootEq := beq_iff_eq.mp rootTest
          subst name
          simp [protectPagedBinding, markerTest, Bind.bind, Except.bind] at successful ⊢
      | false =>
          have rootNe : name ≠ binding.root := by
            intro rootEq
            have rootTrue := beq_iff_eq.mpr rootEq
            rw [rootTest] at rootTrue
            cases rootTrue
          cases pagesTest : name == binding.pages with
          | false =>
              have pagesNe : name ≠ binding.pages := by
                intro pagesEq
                have pagesTrue := beq_iff_eq.mpr pagesEq
                rw [pagesTest] at pagesTrue
                cases pagesTrue
              exact ⟨markerNe, rootNe, Or.inl pagesNe⟩
          | true =>
              have pagesEq := beq_iff_eq.mp pagesTest
              subst name
              cases markerLookup : state.cells.lookup binding.marker with
              | none =>
                  simp [protectPagedBinding, markerTest, rootTest, pagesTest,
                    pagedMarkerValue, markerLookup, Bind.bind, Except.bind] at successful ⊢
              | some markerValue =>
                  cases markerValue with
                  | bool published =>
                      cases published with
                      | false => exact ⟨markerNe, rootNe, Or.inr rfl⟩
                      | true =>
                          unfold protectPagedBinding at successful
                          split at successful <;>
                            simp_all [pagedMarkerValue, markerLookup]
                  | _ =>
                      simp [protectPagedBinding, markerTest, rootTest, pagesTest,
                        pagedMarkerValue, markerLookup, Bind.bind, Except.bind] at successful ⊢

private theorem protectPagedBindings_writeMap_success_allowed (ctx : EvalContext)
    (state : LedgerState) (name : String) (keyTy valueTy : Ty)
    (key : Expr keyTy) (value : Expr valueTy) (bindings : List PagedOpaqueBinding)
    (successful : protectPagedBindings ctx state
      (.writeMap name keyTy valueTy key value) name bindings = .ok ()) :
    ∀ binding ∈ bindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧
        (name ≠ binding.pages ∨
          state.cells.lookup binding.marker = some (.bool false)) := by
  induction bindings with
  | nil => simp
  | cons binding rest ih =>
      have headOk : protectPagedBinding ctx state
          (.writeMap name keyTy valueTy key value) name binding = .ok () := by
        cases head : protectPagedBinding ctx state
            (.writeMap name keyTy valueTy key value) name binding with
        | error err => simp [protectPagedBindings, head, Bind.bind, Except.bind] at successful
        | ok u => cases u; rfl
      have tailOk : protectPagedBindings ctx state
          (.writeMap name keyTy valueTy key value) name rest = .ok () := by
        simpa [protectPagedBindings, headOk, Bind.bind, Except.bind] using successful
      have headAllowed := protectPagedBinding_writeMap_success_allowed ctx state
        name keyTy valueTy key value binding headOk
      have tailAllowed := ih tailOk
      intro item member
      rcases List.mem_cons.mp member with same | member
      · subst item
        exact headAllowed
      · exact tailAllowed item member

theorem runEffectsWithEnv_singleton_writeMap_success_preflightAllowed
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (successful : ∃ finalEnv finalState,
      runEffectsWithEnv ctx [.writeMap name keyTy valueTy key value] env state =
        .ok (finalEnv, finalState)) :
    ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧
        (name ≠ binding.pages ∨
          state.cells.lookup binding.marker = some (.bool false)) := by
  rcases successful with ⟨finalEnv, finalState, result⟩
  have preflightOk : protectPagedEffect ctx state
      (.writeMap name keyTy valueTy key value) = .ok () := by
    unfold runEffectsWithEnv at result
    simp only [List.foldlM_cons, List.foldlM_nil,
      Bind.bind, Except.bind] at result
    cases preflight : protectPagedEffect ctx state
        (.writeMap name keyTy valueTy key value) with
    | error err => simp [preflight] at result
    | ok u => cases u; rfl
  have bindingsOk : protectPagedBindings ctx state
      (.writeMap name keyTy valueTy key value) name ctx.pagedBindings = .ok () := by
    unfold protectPagedEffect at preflightOk
    rw [show (Effect.writeMap name keyTy valueTy key value).writeTarget = some name from rfl]
      at preflightOk
    cases legacy : protectPagedBindings ctx state
        (.writeMap name keyTy valueTy key value) name ctx.pagedBindings with
    | error err => simp [legacy, Bind.bind, Except.bind] at preflightOk
    | ok unit => cases unit; rfl
  exact protectPagedBindings_writeMap_success_allowed ctx state name
    keyTy valueTy key value ctx.pagedBindings bindingsOk

private theorem protectPagedV2Binding_writeMap_success_unbound
    (state : LedgerState) (name : String) (keyTy valueTy : Ty)
    (key : Expr keyTy) (value : Expr valueTy) (binding : PagedOpaqueV2Binding)
    (successful : protectPagedV2Binding state
      (.writeMap name keyTy valueTy key value) name binding = .ok ()) :
    binding.names.contains name = false := by
  cases namesTest : binding.names.contains name with
  | false => rfl
  | true =>
      have nameMem : name ∈ binding.names := by
        have containsTrue := namesTest
        simpa [List.contains_eq_mem] using containsTrue
      simp [protectPagedV2Binding, nameMem] at successful

private theorem protectPagedV2Binding_writeCell_success_unbound
    (state : LedgerState) (name : String) (ty : Ty) (value : Expr ty)
    (binding : PagedOpaqueV2Binding)
    (successful : protectPagedV2Binding state
      (.writeCell name ty value) name binding = .ok ()) :
    binding.names.contains name = false := by
  cases namesTest : binding.names.contains name with
  | false => rfl
  | true =>
      have nameMem : name ∈ binding.names := by
        have containsTrue := namesTest
        simpa [List.contains_eq_mem] using containsTrue
      simp [protectPagedV2Binding, nameMem] at successful

private theorem protectPagedV2Bindings_writeCell_success_unbound
    (state : LedgerState) (name : String) (ty : Ty) (value : Expr ty)
    (bindings : List PagedOpaqueV2Binding)
    (successful : protectPagedV2Bindings state
      (.writeCell name ty value) name bindings = .ok ()) :
    ∀ binding ∈ bindings, binding.names.contains name = false := by
  induction bindings with
  | nil => simp
  | cons binding rest ih =>
      have headOk : protectPagedV2Binding state
          (.writeCell name ty value) name binding = .ok () := by
        cases head : protectPagedV2Binding state
            (.writeCell name ty value) name binding with
        | error err => simp [protectPagedV2Bindings, head, Bind.bind, Except.bind] at successful
        | ok unit => cases unit; rfl
      have tailOk : protectPagedV2Bindings state
          (.writeCell name ty value) name rest = .ok () := by
        simpa [protectPagedV2Bindings, headOk, Bind.bind, Except.bind] using successful
      have headUnbound := protectPagedV2Binding_writeCell_success_unbound
        state name ty value binding headOk
      have tailUnbound := ih tailOk
      intro item member
      rcases List.mem_cons.mp member with same | member
      · subst item
        exact headUnbound
      · exact tailUnbound item member

private theorem protectPagedV2Bindings_writeMap_success_unbound
    (state : LedgerState) (name : String) (keyTy valueTy : Ty)
    (key : Expr keyTy) (value : Expr valueTy)
    (bindings : List PagedOpaqueV2Binding)
    (successful : protectPagedV2Bindings state
      (.writeMap name keyTy valueTy key value) name bindings = .ok ()) :
    ∀ binding ∈ bindings, binding.names.contains name = false := by
  induction bindings with
  | nil => simp
  | cons binding rest ih =>
      have headOk : protectPagedV2Binding state
          (.writeMap name keyTy valueTy key value) name binding = .ok () := by
        cases head : protectPagedV2Binding state
            (.writeMap name keyTy valueTy key value) name binding with
        | error err => simp [protectPagedV2Bindings, head, Bind.bind, Except.bind] at successful
        | ok unit => cases unit; rfl
      have tailOk : protectPagedV2Bindings state
          (.writeMap name keyTy valueTy key value) name rest = .ok () := by
        simpa [protectPagedV2Bindings, headOk, Bind.bind, Except.bind] using successful
      have headUnbound := protectPagedV2Binding_writeMap_success_unbound
        state name keyTy valueTy key value binding headOk
      have tailUnbound := ih tailOk
      intro item member
      rcases List.mem_cons.mp member with same | member
      · subst item
        exact headUnbound
      · exact tailUnbound item member

/-- Successful production Map execution proves its target is unbound by all
active full-width paged bindings. -/
theorem runEffectsWithEnv_singleton_writeMap_success_v2Unbound
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (successful : ∃ finalEnv finalState,
      runEffectsWithEnv ctx [.writeMap name keyTy valueTy key value] env state =
        .ok (finalEnv, finalState)) :
    ∀ binding ∈ ctx.pagedBindingsV2, binding.names.contains name = false := by
  rcases successful with ⟨finalEnv, finalState, result⟩
  have preflightOk : protectPagedEffect ctx state
      (.writeMap name keyTy valueTy key value) = .ok () := by
    unfold runEffectsWithEnv at result
    simp only [List.foldlM_cons, List.foldlM_nil,
      Bind.bind, Except.bind] at result
    cases preflight : protectPagedEffect ctx state
        (.writeMap name keyTy valueTy key value) with
    | error err => simp [preflight] at result
    | ok unit => cases unit; rfl
  have v2Ok : protectPagedV2Effect ctx state
      (.writeMap name keyTy valueTy key value) = .ok () := by
    unfold protectPagedEffect at preflightOk
    rw [show (Effect.writeMap name keyTy valueTy key value).writeTarget = some name from rfl]
      at preflightOk
    cases legacy : protectPagedBindings ctx state
        (.writeMap name keyTy valueTy key value) name ctx.pagedBindings with
    | error err => simp [legacy, Bind.bind, Except.bind] at preflightOk
    | ok unit => simpa [legacy, Bind.bind, Except.bind] using preflightOk
  have bindingsOk : protectPagedV2Bindings state
      (.writeMap name keyTy valueTy key value) name ctx.pagedBindingsV2 = .ok () := by
    simpa [protectPagedV2Effect, Effect.writeTarget] using v2Ok
  exact protectPagedV2Bindings_writeMap_success_unbound state name keyTy valueTy key value
    ctx.pagedBindingsV2 bindingsOk

private theorem runEffectWithEnv_writeMap_success_pagesUnpublished
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (successful : ∃ finalEnv finalState,
      runEffectWithEnv ctx (.writeMap name keyTy valueTy key value) env state =
        .ok (finalEnv, finalState)) :
    ∀ binding ∈ ctx.pagedBindings, name = binding.pages →
      ¬ state.pagedPublished.contains binding.root := by
  rcases successful with ⟨finalEnv, finalState, result⟩
  have noPublishedTarget :
      ¬ ∃ binding ∈ ctx.pagedBindings,
        name = binding.pages ∧ state.pagedPublished.contains binding.root := by
    intro publishedTarget
    rcases publishedTarget with ⟨binding, member, targetEq, published⟩
    have publishedMember : binding.root ∈ state.pagedPublished :=
      List.contains_iff_mem.mp published
    have checkedTarget : ∃ item, item ∈ ctx.pagedBindings ∧
        item.pages = name ∧ item.root ∈ state.pagedPublished :=
      ⟨binding, member, targetEq.symm, publishedMember⟩
    simp [runEffectWithEnv, checkedTarget] at result
    cases result
  intro binding member targetEq published
  exact noPublishedTarget ⟨binding, member, targetEq, published⟩

/-- Successful Map execution gives the exact preflight predicate and the
published-root exclusion enforced by `runEffectWithEnv`. -/
theorem runEffectsWithEnv_singleton_writeMap_success_sourceTargetAllowed
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (successful : ∃ finalEnv finalState,
      runEffectsWithEnv ctx [.writeMap name keyTy valueTy key value] env state =
        .ok (finalEnv, finalState)) :
    ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧
        (name ≠ binding.pages ∨
          (state.cells.lookup binding.marker = some (.bool false) ∧
            ¬ state.pagedPublished.contains binding.root)) := by
  rcases successful with ⟨finalEnv, finalState, result⟩
  have preflightAllowed :=
    runEffectsWithEnv_singleton_writeMap_success_preflightAllowed ctx env state name
      keyTy valueTy key value ⟨finalEnv, finalState, result⟩
  have v2Unbound := runEffectsWithEnv_singleton_writeMap_success_v2Unbound ctx env state name
    keyTy valueTy key value ⟨finalEnv, finalState, result⟩
  have rawEquation := runEffectsWithEnv_singleton_preflightAllowed_writeMap
    ctx env state name keyTy valueTy key value preflightAllowed v2Unbound
  have rawSuccess : runEffectWithEnv ctx
      (.writeMap name keyTy valueTy key value) env state = .ok (finalEnv, finalState) :=
    rawEquation.symm.trans result
  have noPublished := runEffectWithEnv_writeMap_success_pagesUnpublished
    ctx env state name keyTy valueTy key value ⟨finalEnv, finalState, rawSuccess⟩
  intro binding member
  have allowed := preflightAllowed binding member
  refine ⟨allowed.1, allowed.2.1, ?_⟩
  rcases allowed.2.2 with pagesNe | markerFalse
  · exact Or.inl pagesNe
  · by_cases isPage : name = binding.pages
    · exact Or.inr ⟨markerFalse, noPublished binding member isPage⟩
    · exact Or.inl isPage

private theorem protectPagedBinding_writeCell_success_unbound
    (ctx : EvalContext) (state : LedgerState) (name : String) (ty : Ty)
    (value : Expr ty) (binding : PagedOpaqueBinding)
    (successful : protectPagedBinding ctx state (.writeCell name ty value)
      name binding = .ok ()) :
    name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages := by
  have markerNe : name ≠ binding.marker := by
    intro equal
    subst name
    have rejected : protectPagedBinding ctx state
        (.writeCell binding.marker ty value) binding.marker binding =
          .error "ordinary paged OpaqueBytes marker mutation" := by
      simp [protectPagedBinding]
      rfl
    rw [rejected] at successful
    cases successful
  have rootNe : name ≠ binding.root := by
    intro equal
    subst name
    by_cases markerTest : binding.root == binding.marker
    · have rejected : protectPagedBinding ctx state
          (.writeCell binding.root ty value) binding.root binding =
            .error "ordinary paged OpaqueBytes marker mutation" := by
        simp [protectPagedBinding, markerTest]
        rfl
      rw [rejected] at successful
      cases successful
    · have rejected : protectPagedBinding ctx state
          (.writeCell binding.root ty value) binding.root binding =
            .error "ordinary paged OpaqueBytes root mutation" := by
        simp [protectPagedBinding, markerTest]
        rfl
      rw [rejected] at successful
      cases successful
  have pagesNe : name ≠ binding.pages := by
    intro equal
    subst name
    by_cases markerTest : binding.pages == binding.marker
    · have rejected : protectPagedBinding ctx state
          (.writeCell binding.pages ty value) binding.pages binding =
            .error "ordinary paged OpaqueBytes marker mutation" := by
        simp [protectPagedBinding, markerTest]
        rfl
      rw [rejected] at successful
      cases successful
    · by_cases rootTest : binding.pages == binding.root
      · have rejected : protectPagedBinding ctx state
            (.writeCell binding.pages ty value) binding.pages binding =
              .error "ordinary paged OpaqueBytes root mutation" := by
          simp [protectPagedBinding, markerTest, rootTest]
          rfl
        rw [rejected] at successful
        cases successful
      · have rejected : protectPagedBinding ctx state
            (.writeCell binding.pages ty value) binding.pages binding =
              .error "unsupported paged OpaqueBytes Map mutation" := by
          simp [protectPagedBinding, markerTest, rootTest]
          rfl
        rw [rejected] at successful
        cases successful
  exact ⟨markerNe, rootNe, pagesNe⟩

private theorem protectPagedBindings_writeCell_success_unbound
    (ctx : EvalContext) (state : LedgerState) (name : String) (ty : Ty)
    (value : Expr ty) (bindings : List PagedOpaqueBinding)
    (successful : protectPagedBindings ctx state (.writeCell name ty value)
      name bindings = .ok ()) :
    ∀ binding ∈ bindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages := by
  induction bindings with
  | nil => simp
  | cons binding rest ih =>
      have headOk : protectPagedBinding ctx state (.writeCell name ty value)
          name binding = .ok () := by
        cases head : protectPagedBinding ctx state (.writeCell name ty value)
            name binding with
        | error err => simp [protectPagedBindings, head, Bind.bind, Except.bind] at successful
        | ok unit => cases unit; rfl
      have tailOk : protectPagedBindings ctx state (.writeCell name ty value)
          name rest = .ok () := by
        simpa [protectPagedBindings, headOk, Bind.bind, Except.bind] using successful
      have headUnbound := protectPagedBinding_writeCell_success_unbound
        ctx state name ty value binding headOk
      have tailUnbound := ih tailOk
      intro item member
      rcases List.mem_cons.mp member with same | member
      · subst item
        exact headUnbound
      · exact tailUnbound item member

/-- Successful singleton Cell execution implies its target avoids every
paged marker, root, and pages Map, as required by the production preflight. -/
theorem runEffectsWithEnv_singleton_writeCell_success_unboundTarget
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (ty : Ty) (value : Expr ty)
    (successful : ∃ finalEnv finalState,
      runEffectsWithEnv ctx [.writeCell name ty value] env state =
        .ok (finalEnv, finalState)) :
    ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages := by
  rcases successful with ⟨finalEnv, finalState, result⟩
  have preflightOk : protectPagedEffect ctx state
      (.writeCell name ty value) = .ok () := by
    unfold runEffectsWithEnv at result
    simp only [List.foldlM_cons, List.foldlM_nil,
      Bind.bind, Except.bind] at result
    cases preflight : protectPagedEffect ctx state
        (.writeCell name ty value) with
    | error err => simp [preflight] at result
    | ok unit => cases unit; rfl
  have bindingsOk : protectPagedBindings ctx state
      (.writeCell name ty value) name ctx.pagedBindings = .ok () := by
    unfold protectPagedEffect at preflightOk
    rw [show (Effect.writeCell name ty value).writeTarget = some name from rfl]
      at preflightOk
    cases legacy : protectPagedBindings ctx state
        (.writeCell name ty value) name ctx.pagedBindings with
    | error err => simp [legacy, Bind.bind, Except.bind] at preflightOk
    | ok unit => cases unit; rfl
  exact protectPagedBindings_writeCell_success_unbound
    ctx state name ty value ctx.pagedBindings bindingsOk

/-- Successful singleton Cell execution proves its target is unbound by all
active full-width paged bindings. -/
theorem runEffectsWithEnv_singleton_writeCell_success_v2Unbound
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (ty : Ty) (value : Expr ty)
    (successful : ∃ finalEnv finalState,
      runEffectsWithEnv ctx [.writeCell name ty value] env state =
        .ok (finalEnv, finalState)) :
    ∀ binding ∈ ctx.pagedBindingsV2, binding.names.contains name = false := by
  rcases successful with ⟨finalEnv, finalState, result⟩
  have preflightOk : protectPagedEffect ctx state
      (.writeCell name ty value) = .ok () := by
    unfold runEffectsWithEnv at result
    simp only [List.foldlM_cons, List.foldlM_nil,
      Bind.bind, Except.bind] at result
    cases preflight : protectPagedEffect ctx state
        (.writeCell name ty value) with
    | error err => simp [preflight] at result
    | ok unit => cases unit; rfl
  have v2Ok : protectPagedV2Effect ctx state
      (.writeCell name ty value) = .ok () := by
    unfold protectPagedEffect at preflightOk
    rw [show (Effect.writeCell name ty value).writeTarget = some name from rfl]
      at preflightOk
    cases legacy : protectPagedBindings ctx state
        (.writeCell name ty value) name ctx.pagedBindings with
    | error err => simp [legacy, Bind.bind, Except.bind] at preflightOk
    | ok unit => simpa [legacy, Bind.bind, Except.bind] using preflightOk
  have bindingsOk : protectPagedV2Bindings state
      (.writeCell name ty value) name ctx.pagedBindingsV2 = .ok () := by
    simpa [protectPagedV2Effect, Effect.writeTarget] using v2Ok
  exact protectPagedV2Bindings_writeCell_success_unbound state name ty value
    ctx.pagedBindingsV2 bindingsOk

/-- Execute ordered effects while preserving the historical state-only result. -/
def runEffects (ctx : EvalContext) (effects : List Effect) (env : EvalEnv)
    (state : LedgerState) : Except String LedgerState := do
  let (_, next) ← runEffectsWithEnv ctx effects env state
  pure next

/-- A top-level Counter increment succeeds when its stored UInt64 value is
canonical and has room for one more count. This equation keeps the evaluator's
private tree and overflow helpers behind the public ordered-effect interface. -/
theorem runEffectWithEnv_counterAdjust_top_increment
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (current : Nat)
    (lookup : state.trees.lookup name =
      some (.scalar (.uint (2 ^ 64 - 1) current)))
    (canonicalCurrent : current < ctx.modulus)
    (room : current < 2 ^ 64 - 1)
    (canonicalOne : 1 < ctx.modulus) :
    runEffectWithEnv ctx
      (.counterAdjust name [] false (.uint (2 ^ 32 - 1) 1)) env state =
    .ok (env, {state with trees := updateAssoc name (.scalar (.uint (2 ^ 64 - 1) (current + 1))) state.trees}) := by
  have currentBound : current ≤ 2 ^ 64 - 1 := by omega
  have currentNotTooLarge : ¬ (2 ^ 64 - 1) < current := by omega
  have noOverflow : ¬ (2 ^ 64 - 1 - 1) < current := by omega
  have uint64Policy : 2 ^ 64 - 1 ≤ ScalarPolicy.maxUint := by decide
  have uint32Policy : 2 ^ 32 - 1 ≤ ScalarPolicy.maxUint := by decide
  simp [runEffectWithEnv,
    evaluatePath, counterValueAt, canonical_eq,
    Expr.eval, Value.as, adjustCounter, treeSet, treeLookup, lookup,
    uint64Policy, uint32Policy,
    currentNotTooLarge, noOverflow, Nat.not_le_of_gt canonicalCurrent,
    canonicalOne]
  rfl

/-- Execute source effects with optional scalar read/write and require guards.
Inactive reads bind their canonical zero without touching state or keys.
Retain the resulting environment for returns and source-level proofs. -/
private def runGuardedActiveEffect (ctx : EvalContext)
    (initialEnv : EvalEnv) (initialState : LedgerState) (effect : Effect) :
    Except String (EvalEnv × LedgerState) := do
  protectPagedEffect ctx initialState effect
  let mut env := initialEnv
  let mut next := initialState
  match effect with
  | .readCell name destination ty =>
    if next.pagedPublished.contains name &&
        (ctx.pagedBindings.any (fun b => b.root == name) ||
          ctx.pagedBindingsV2.any (fun b => b.root == name)) then
      throw "ordinary read of published OpaqueBytes root"
    let some raw := next.cells.lookup name | throw s!"missing state cell '{name}'"
    let some value := raw.as ty | throw s!"state cell type mismatch '{name}'"
    if !canonical ctx ty value then throw s!"noncanonical state cell '{name}'"
    env := (destination, Value.pack ty value) :: env
  | .readPublishedOpaque root pages destination =>
    env := (destination, ← readPublishedOpaque ctx next root pages) :: env
  | .readContractAddress destination =>
    env := (destination, ← contractAddressValue ctx) :: env
  | .readMap name destination keyTy valueTy key =>
    let key := Value.pack keyTy (← key.eval ctx env)
    let some entries := next.maps.lookup name | throw s!"missing state map '{name}'"
    let some raw := entries.lookup key | throw s!"missing map key in '{name}'"
    let some value := raw.as valueTy | throw s!"state map value type mismatch '{name}'"
    if !canonical ctx valueTy value then throw s!"noncanonical state map value '{name}'"
    env := (destination, Value.pack valueTy value) :: env
  | .blockTimeCompare destination before deadline =>
    env := (destination, ← blockTimeResult ctx env before deadline) :: env
  | .readMember name destination keyTy valueTy key =>
    let key := Value.pack keyTy (← key.eval ctx env)
    let some entries := next.maps.lookup name | throw s!"missing state map '{name}'"
    for (oldKey, oldValue) in entries do
      let some keyValue := oldKey.as keyTy | throw s!"state map key type mismatch '{name}'"
      let some value := oldValue.as valueTy | throw s!"state map value type mismatch '{name}'"
      if !canonical ctx keyTy keyValue || !canonical ctx valueTy value then
        throw s!"noncanonical state map entry '{name}'"
    env := (destination, Value.bool (entries.lookup key).isSome) :: env
  | .require condition =>
    if !(← condition.eval ctx env) then throw "state transition guard failed"
  | .claimContractCall .. =>
    throw "reference evaluator does not execute cross-contract claims"
  | .claimShielded kind digest =>
    next ← claimShielded ctx env next kind digest
  | .shielded action nonce color amount address =>
    next ← claimShielded ctx env next action.kind (Wire.shieldedActionDigest action nonce color amount address)
  | .receiveShieldedToMap .. =>
    throw "reference evaluator cannot determine the native shielded receive index"
  | .insertShieldedCoinMap .. | .insertShieldedCoinRecordMap .. | .insertShieldedCoinSet .. | .insertShieldedCoinSetTo .. =>
    throw "reference evaluator cannot determine the booked shielded coin index"
  | .writeShieldedCoinCell .. =>
    throw "reference evaluator cannot determine the booked shielded coin index"
  | .writeShieldedCoinCellTo .. =>
    throw "reference evaluator cannot determine the booked shielded coin index"
  | .pushFrontCoin .. =>
    throw "reference evaluator cannot determine the booked shielded coin index"
  | .pushFrontCoinTo .. =>
    throw "reference evaluator cannot determine the booked shielded coin index"
  | .spendShieldedFromMap .. =>
    throw "reference evaluator cannot determine the native shielded spend commitment"
  | .mergeShieldedFromMap .. =>
    throw "reference evaluator cannot determine the native shielded merge commitments"
  | .sendShieldedFromMap .. =>
    throw "reference evaluator cannot determine the native shielded change index"
  | .relayShieldedImmediate .. =>
    throw "reference evaluator cannot determine the native shielded relay commitments"
  | .mintShielded domain amount =>
    next ← mintShielded ctx env next domain amount
  | .mintUnshielded domain amount =>
    next ← mintUnshielded ctx env next domain amount
  | .checkpoint => pure ()
  | .incUnshieldedInputs color amount isUnshielded =>
    next ← incUnshieldedInputs ctx env next color amount isUnshielded
  | .incUnshieldedOutputs color amount isUnshielded =>
    next ← incUnshieldedOutputs ctx env next color amount isUnshielded
  | .claimUnshieldedCoinSpend color amount isUnshielded isContract recipient =>
    next ← claimUnshieldedCoinSpend ctx env next color amount isUnshielded isContract recipient
  | .emitEvent kind payload =>
    next := {next with events := next.events ++ [(kind, ← payload.eval ctx env)]}
  | .requireContractCaller address =>
    unless contractCallerAddress ctx == some (← address.eval ctx env) do throw "required contract caller mismatch"
  | .readCaller destinations =>
    env := (← callerValues destinations ctx.caller) ++ env
  | .readTokenBalance destination color isUnshielded query =>
    env := (destination, ← tokenBalanceValue ctx env color isUnshielded query) :: env
  | .writeCell name ty value =>
    if ctx.pagedBindings.any (fun b => b.root == name) then
      throw "ordinary write to paged OpaqueBytes root"
    let some existing := next.cells.lookup name | throw s!"missing state cell '{name}'"
    if (existing.as ty).isNone then throw s!"state cell type mismatch '{name}'"
    next := {next with cells := updateAssoc name (Value.pack ty (← value.eval ctx env)) next.cells}
  | .publishPagedOpaque root pages raw rootField =>
    next ← publishPagedOpaque ctx env next root pages raw rootField
  | .beginPagedOpaqueV2 owner session logicalLength expectedRoot =>
    next ← beginPagedOpaqueV2 ctx env next owner session logicalLength expectedRoot
  | .stagePagedOpaqueV2 root pages chunk0 chunk1 chunk2 chunk3 owner session
      cursor logicalLength lane0 lane1 lane2 pendingPresent pendingField rawCarry
      carryLength expectedRoot =>
    next ← v2StagePagedOpaque ctx env next root pages chunk0 chunk1 chunk2 chunk3
      owner session cursor logicalLength lane0 lane1 lane2 pendingPresent pendingField
      rawCarry carryLength expectedRoot
  | .finalizePagedOpaqueV2 root pages chunk0 chunk1 chunk2 chunk3 computedRoot =>
    next ← finalizePagedOpaqueV2 ctx env next root pages chunk0 chunk1 chunk2 chunk3
      computedRoot
  | .writeMap name keyTy valueTy key value =>
    if ctx.pagedBindings.any (fun b => b.pages == name &&
        next.pagedPublished.contains b.root) then
      throw "paged OpaqueBytes page Map changed after publication"
    let key := Value.pack keyTy (← key.eval ctx env)
    let value := Value.pack valueTy (← value.eval ctx env)
    let some entries := next.maps.lookup name | throw s!"missing state map '{name}'"
    for (oldKey, oldValue) in entries do
      if (oldKey.as keyTy).isNone || (oldValue.as valueTy).isNone then
        throw s!"state map type mismatch '{name}'"
    next := {next with maps := updateAssoc name (updateAssoc key value entries) next.maps}
  | .requireAbsent name keyTy key =>
    let key := Value.pack keyTy (← key.eval ctx env)
    let some entries := next.maps.lookup name | throw s!"missing state map '{name}'"
    if (entries.lookup key).isSome then throw "state map key already present"
  | .readPath name destination keys ty => do
    let evaluated ← evaluatePath ctx env keys
    let some root := next.trees.lookup name | throw s!"missing recursive state map '{name}'"
    let some (.scalar raw) := treeLookup root evaluated
      | throw s!"missing or non-scalar nested map value '{name}'"
    let some value := raw.as ty | throw s!"nested map value type mismatch '{name}'"
    if !canonical ctx ty value then throw s!"noncanonical nested map value '{name}'"
    env := (destination, Value.pack ty value) :: env
  | .readCompositePath name _ keys type destinations => do
    let evaluated ← evaluatePath ctx env keys
    let some root := next.trees.lookup name | throw s!"missing recursive state map '{name}'"
    let some (.composite found leaves) := treeLookup root evaluated
      | throw s!"missing or non-composite nested map value '{name}'"
    unless found == type do
      throw s!"nested composite state type mismatch '{name}'"
    env := env ++ (← checkedRecordBindings ctx destinations leaves
      s!"nested composite state type mismatch '{name}'"
      s!"noncanonical nested composite value '{name}'")
  | .memberPath name destination keys => do
    let evaluated ← evaluatePath ctx env keys
    let some root := next.trees.lookup name | throw s!"missing recursive state map '{name}'"
    env := (destination, .bool (← treeMember root evaluated)) :: env
  | .mapIsEmpty name destination keys => do
    let empty ← mapIsEmptyAt next name (← evaluatePath ctx env keys)
    env := (destination, .bool empty) :: env
  | .mapSize name destination keys => do
    let size ← mapSizeAt next name (← evaluatePath ctx env keys)
    env := (destination, size) :: env
  | .counterRead name destination keys => do
    let evaluated ← evaluatePath ctx env keys
    let some root := next.trees.lookup name | throw s!"missing recursive Counter state '{name}'"
    let value ← counterValueAt ctx root evaluated
    env := (destination, .uint (2 ^ 64 - 1) value) :: env
  | .counterLessThan name destination keys threshold =>
    env := (destination, ← counterLessThanValue ctx env next name keys threshold) :: env
  | .counterAdjust name keys subtract amount => do
    let evaluated ← evaluatePath ctx env keys
    let some root := next.trees.lookup name | throw s!"missing recursive Counter state '{name}'"
    let current ← counterValueAt ctx root evaluated
    let amount ← amount.eval ctx env
    let value ← adjustCounter current amount subtract
    let some updated := treeSet root evaluated (.scalar (.uint (2 ^ 64 - 1) value))
      | throw s!"nested Counter parent is missing or not a map '{name}'"
    next := {next with trees := updateAssoc name updated next.trees}
  | .counterReset name keys => do
    let evaluated ← evaluatePath ctx env keys
    let some root := next.trees.lookup name | throw s!"missing recursive Counter state '{name}'"
    let some updated := treeSet root evaluated (.scalar (.uint (2 ^ 64 - 1) 0))
      | throw s!"nested Counter parent is missing or not a map '{name}'"
    next := {next with trees := updateAssoc name updated next.trees}
  | .listLength name destination keys => do
    let evaluated ← evaluatePath ctx env keys
    let some root := next.trees.lookup name | throw s!"missing recursive List state '{name}'"
    let entries ← listPayloadAt root evaluated
    let maximum := 2 ^ 64 - 1
    if entries.length > maximum then throw "List length exceeds u64"
    env := (destination, .uint maximum entries.length) :: env
  | .listHead name _ keys _type destinations => do
    let evaluated ← evaluatePath ctx env keys
    let some root := next.trees.lookup name | throw s!"missing recursive List state '{name}'"
    let entries ← listPayloadAt root evaluated
    let some leaves := entries.head? | throw "cannot read the head of an empty List"
    env := env ++ (← checkedRecordBindings ctx destinations leaves
      "List head record field count or type mismatch" "noncanonical List record field")
  | .listPushFront name keys _type values => do
    let evaluated ← evaluatePath ctx env keys
    let leaves ← values.mapM (evalLedgerField ctx env)
    if leaves.isEmpty then throw "List record must contain at least one field"
    let some root := next.trees.lookup name | throw s!"missing recursive List state '{name}'"
    let entries ← listPayloadAt root evaluated
    let maximum := 2 ^ 64 - 1
    if entries.length ≥ maximum then throw "List length overflow"
    let some updated := treeSet root evaluated (.list (leaves :: entries))
      | throw s!"nested List parent is missing or not a map '{name}'"
    next := {next with trees := updateAssoc name updated next.trees}
  | .listPopFront name keys => do
    let evaluated ← evaluatePath ctx env keys
    let some root := next.trees.lookup name | throw s!"missing recursive List state '{name}'"
    let entries ← listPayloadAt root evaluated
    let updatedValue := match entries with
      | [] => LedgerValue.null
      | _ :: rest => .list rest
    let some updated := treeSet root evaluated updatedValue
      | throw s!"nested List parent is missing or not a map '{name}'"
    next := {next with trees := updateAssoc name updated next.trees}
  | .listReset name keys => do
    let evaluated ← evaluatePath ctx env keys
    let some root := next.trees.lookup name | throw s!"missing recursive List state '{name}'"
    let some updated := treeSet root evaluated (.list [])
      | throw s!"nested List parent is missing or not a map '{name}'"
    next := {next with trees := updateAssoc name updated next.trees}
  | .merkleTreeIsFull name destination => do
    let some raw := next.trees.lookup name | throw s!"missing or malformed MerkleTree state '{name}'"
    let view ← checkedMerkleTreeState raw
    env := (destination, .bool (view.count == 2 ^ view.depth)) :: env
  | .merkleTreeCheckRoot name expected destination => do
    let some raw := next.trees.lookup name | throw s!"missing or malformed MerkleTree state '{name}'"
    let result ← checkMerkleTreeRoot raw (← expected.eval ctx env) ctx.modulus
    env := (destination, .bool result) :: env
  | .merkleTreeInsertHash name hash => do
    let some raw := next.trees.lookup name | throw s!"missing or malformed MerkleTree state '{name}'"
    let view ← checkedMerkleTreeState raw
    let capacity := 2 ^ view.depth
    if view.count == capacity then throw "MerkleTree is full"
    let some tree := view.tree | throw "MerkleTree root is unavailable for a nonempty count-only state"
    let bytes ← hash.eval ctx env
    let updated ← Noctium.Merkle.Tree.insertHash ctx.transientHash ctx.modulus
      view.depth view.count bytes tree
    let newTree := view.withTree (view.count + 1) updated
    next := {next with trees := updateAssoc name newTree next.trees}
  | .merkleTreeInsertHashIndex name hash index => do
    let bytes ← hash.eval ctx env
    unless bytes.length == 32 && bytes.all (· < 256) do
      throw "MerkleTree inserted hash must be Bytes32"
    let index ← index.eval ctx env
    let some raw := next.trees.lookup name
      | throw s!"missing or malformed MerkleTree state '{name}'"
    let view ← checkedMerkleTreeState raw
    let capacity := 2 ^ view.depth
    if index ≥ capacity then throw "MerkleTree index is outside its capacity"
    let some tree := view.tree
      | throw "MerkleTree root is unavailable for a nonempty count-only state"
    let updated ← Noctium.Merkle.Tree.setHash ctx.transientHash ctx.modulus
      view.depth index bytes tree
    let newTree := view.withTree (max view.count (index + 1)) updated
    next := {next with trees := updateAssoc name newTree next.trees}
  | .merkleTreeReset name => do
    let some raw := next.trees.lookup name | throw s!"missing or malformed MerkleTree state '{name}'"
    let view ← checkedMerkleTreeState raw
    next := {next with trees := updateAssoc name view.reset next.trees}
  | .merkleTreeResetHistory name => do
    let some raw := next.trees.lookup name | throw s!"missing or malformed HistoricMerkleTree state '{name}'"
    let updated ← resetMerkleTreeHistory raw
    next := {next with trees := updateAssoc name updated next.trees}
  | .merkleTreeIsFullAt .. | .merkleTreeCheckRootAt .. |
      .merkleTreeInsertHashAt .. | .merkleTreeInsertHashIndexAt .. |
      .merkleTreeResetAt .. | .merkleTreeResetHistoryAt .. => do
    let (updatedEnv, updatedState) ← runEffectsWithEnv ctx [effect] env next
    env := updatedEnv
    next := updatedState
  | .memberRecordSet .. | .readRecordMap .. | .readRecordMapComposite .. |
      .memberRecordMap .. | .writeRecordMap .. | .writeRecordMapComposite .. |
      .removeRecordMap .. | .setInsertRecord .. | .removeRecordSet .. => do
    let (updatedEnv, updatedState) ← runEffectsWithEnv ctx [effect] env next
    env := updatedEnv
    next := updatedState
  | .insertPath name keys ty value | .writePath name keys ty value => do
    let evaluated ← evaluatePath ctx env keys
    let payload := LedgerValue.scalar (Value.pack ty (← value.eval ctx env))
    let some root := next.trees.lookup name | throw s!"missing recursive state map '{name}'"
    let some updated := treeSet root evaluated payload
      | throw s!"nested map parent is missing or not a map '{name}'"
    next := {next with trees := updateAssoc name updated next.trees}
  | .writeCompositePath name keys type values => do
    let evaluated ← evaluatePath ctx env keys
    let leaves ← values.mapM (evalLedgerField ctx env)
    let some root := next.trees.lookup name | throw s!"missing recursive state map '{name}'"
    let some updated := treeSet root evaluated (.composite type leaves)
      | throw s!"nested map parent is missing or not a map '{name}'"
    next := {next with trees := updateAssoc name updated next.trees}
  | .emptyMapPath name keys => do
    let evaluated ← evaluatePath ctx env keys
    next ← resetMapAt next name evaluated
  | .setInsert name keys =>
    next ← insertSetAt next name (← evaluatePath ctx env keys)
  | .removePath name keys => do
    next ← removeMapAt next name (← evaluatePath ctx env keys)
  pure (env, next)

private def runGuardedEffectStep (ctx : EvalContext)
    (initialEnv : EvalEnv) (initialState : LedgerState) (effect : Effect)
    (guard : Option (Expr .bool)) : Except String (EvalEnv × LedgerState) := do
  let mut env := initialEnv
  let mut next := initialState
  if guard.isSome then
    match effect with
    | .readCell .. | .readPublishedOpaque .. | .readMap .. | .readMember .. |
        .readContractAddress .. | .writeCell .. | .publishPagedOpaque .. | .writeMap .. | .require .. |
        .readTokenBalance .. |
        .readPath .. | .readCompositePath .. | .memberPath .. | .insertPath .. |
        .writePath .. | .writeCompositePath .. | .emptyMapPath .. | .setInsert .. | .counterRead .. |
        .memberRecordSet .. | .readRecordMap .. | .readRecordMapComposite .. |
        .memberRecordMap .. | .writeRecordMap .. | .writeRecordMapComposite .. |
        .removeRecordMap .. | .setInsertRecord .. | .removeRecordSet .. |
        .counterLessThan .. |
        .counterAdjust .. | .counterReset .. | .removePath .. |
        .listLength .. | .listHead .. | .listPushFront .. | .listPopFront .. | .listReset .. |
        .mapIsEmpty .. | .mapSize .. | .merkleTreeIsFull .. |
        .merkleTreeCheckRoot .. | .merkleTreeInsertHash .. |
        .merkleTreeInsertHashIndex .. | .merkleTreeReset .. | .merkleTreeResetHistory .. |
        .merkleTreeIsFullAt .. | .merkleTreeCheckRootAt .. |
        .merkleTreeInsertHashAt .. | .merkleTreeInsertHashIndexAt .. |
        .merkleTreeResetAt .. | .merkleTreeResetHistoryAt .. |
        .claimContractCall .. | .claimShielded .. | .shielded .. | .mintShielded .. | .mintUnshielded .. |
        .incUnshieldedInputs .. | .incUnshieldedOutputs .. | .claimUnshieldedCoinSpend .. |
        .requireContractCaller .. | .checkpoint | .blockTimeCompare .. |
        .emitEvent .. | .readCaller .. => pure ()
    | _ => throw "native guards are supported only on ledger reads, writes, and require effects"
  let active ← match guard with
    | some condition => condition.eval ctx env
    | _ => pure true
  if active then
    let (updatedEnv, updatedState) ← runGuardedActiveEffect ctx env next effect
    env := updatedEnv
    next := updatedState
  else
    match effect with
    | .readCell _ destination ty =>
      env := (destination, ← defaultValue ty) :: env
    | .readMap _ destination _ ty _ =>
      env := (destination, ← defaultValue ty) :: env
    | .readMember _ destination .. =>
      env := (destination, .bool false) :: env
    | .memberRecordSet _ destination .. =>
      env := (destination, .bool false) :: env
    | .memberRecordMap _ destination .. =>
      env := (destination, .bool false) :: env
    | .readRecordMap _ destination ty .. =>
      env := (destination, ← defaultValue ty) :: env
    | .readContractAddress destination =>
      env := (destination, .bytes 32 (List.replicate 32 0)) :: env
    | .readTokenBalance destination _ _ query =>
      let value := match query with
        | .exact => Value.uint balanceMaximum 0
        | .compare .. => Value.bool false
      env := (destination, value) :: env
    | .writeCell .. | .writeMap .. | .writeRecordMap .. | .writeRecordMapComposite .. |
        .require .. | .claimContractCall .. | .claimShielded .. | .shielded .. |
        .requireContractCaller .. | .checkpoint | .mintShielded .. |
        .mintUnshielded .. | .incUnshieldedInputs .. | .incUnshieldedOutputs .. |
        .claimUnshieldedCoinSpend .. | .emitEvent .. |
        .insertPath .. | .writePath .. |
        .writeCompositePath .. | .emptyMapPath .. | .listPushFront .. | .pushFrontCoin .. |
        .insertShieldedCoinMap .. | .insertShieldedCoinRecordMap .. | .insertShieldedCoinSetTo .. | .writeShieldedCoinCellTo .. |
        .pushFrontCoinTo .. |
        .listPopFront .. | .listReset .. | .setInsert .. | .setInsertRecord .. |
        .removeRecordMap .. | .removeRecordSet .. | .removePath .. => pure ()
    | .readPath _ destination _ ty =>
      env := (destination, ← defaultValue ty) :: env
    | .readCompositePath _ _ _ _ destinations =>
      env := env ++ (← defaultBindings destinations)
    | .readRecordMapComposite _ _ _ _ destinations _ =>
      env := env ++ (← defaultBindings destinations)
    | .readCaller destinations =>
      env := (← callerValues destinations none) ++ env
    | .memberPath _ destination _ => env := (destination, .bool false) :: env
    | .blockTimeCompare destination .. => env := (destination, .bool false) :: env
    | .mapIsEmpty _ destination _ => env := (destination, .bool false) :: env
    | .mapSize _ destination _ => env := (destination, .uint (2 ^ 64 - 1) 0) :: env
    | .counterRead _ destination _ => env := (destination, .uint (2 ^ 64 - 1) 0) :: env
    | .counterLessThan _ destination _ _ => env := (destination, .bool false) :: env
    | .merkleTreeIsFull _ destination | .merkleTreeCheckRoot _ _ destination |
        .merkleTreeIsFullAt _ _ destination | .merkleTreeCheckRootAt _ _ _ destination =>
      env := (destination, .bool false) :: env
    | .counterAdjust .. | .counterReset .. => pure ()
    | .merkleTreeInsertHash .. | .merkleTreeInsertHashIndex .. |
        .merkleTreeReset .. | .merkleTreeResetHistory .. |
        .merkleTreeInsertHashAt .. | .merkleTreeInsertHashIndexAt .. |
        .merkleTreeResetAt .. | .merkleTreeResetHistoryAt .. => pure ()
    | .listLength _ destination _ => env := (destination, .uint (2 ^ 64 - 1) 0) :: env
    | .listHead _ _ _ _ destinations =>
      env := env ++ (← defaultBindings destinations)
    | _ => throw "native guards are supported only on ledger reads, writes, and require effects"
  pure (env, next)

private theorem runGuardedEffectStep_unguarded_bind (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (effect : Effect) :
    runGuardedEffectStep ctx env state effect none =
      Except.bind (runGuardedActiveEffect ctx env state effect)
        (fun (updatedEnv, updatedState) => .ok (updatedEnv, updatedState)) := by
  rfl

private theorem runGuardedEffectStep_unguarded (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (effect : Effect) :
    runGuardedEffectStep ctx env state effect none =
      runGuardedActiveEffect ctx env state effect := by
  rw [runGuardedEffectStep_unguarded_bind]
  cases active : runGuardedActiveEffect ctx env state effect with
  | error err => simp [Except.bind]
  | ok result => cases result <;> simp [Except.bind]

/-- Execute source effects with optional scalar read/write and require guards.
Inactive reads bind their canonical zero without touching state or keys.
Retain the resulting environment for returns and source-level proofs. -/
def runEffectsWithGuardsAndEnv (ctx : EvalContext) (effects : List Effect)
    (guards : List (Option (Expr .bool))) (env : EvalEnv)
    (state : LedgerState) : Except String (EvalEnv × LedgerState) := do
  unless guards.isEmpty || guards.length == effects.length do
    throw "effect guard metadata length mismatch"
  for (effect, index) in effects.zipIdx do
    if (guards[index]?.getD none).isSome then
      match effect with
      | .beginPagedOpaqueV2 .. | .stagePagedOpaqueV2 .. | .finalizePagedOpaqueV2 .. =>
        throw "paged OpaqueBytes V2 effects cannot have scalar guards"
      | _ => pure ()
      if let some target := effect.writeTarget then
        if ctx.pagedBindings.any (fun b => b.pages == target) then
          throw "guarded paged OpaqueBytes Map writes unsupported"
  if guards.all Option.isNone then
    runEffectsWithEnv ctx effects env state
  else do
    let mut env := env
    let mut next := state
    for (effect, index) in effects.zipIdx do
      let guard := guards[index]?.getD none
      let (updatedEnv, updatedState) ← runGuardedEffectStep ctx env next effect guard
      env := updatedEnv
      next := updatedState
    pure (env, next)

/-- A failed guard is returned before a guarded require effect runs. -/
theorem runEffectsWithGuardsAndEnv_singleton_guard_error_require
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (condition required : Expr .bool) (message : String)
    (failed : condition.eval ctx env = .error message) :
    runEffectsWithGuardsAndEnv ctx [.require required] [some condition] env state =
      .error message := by
  have stepFailed : runGuardedEffectStep ctx env state (.require required)
      (some condition) = .error message := by
    dsimp only [runGuardedEffectStep, Option.isSome_some]
    simp [failed, Except.bind, Bind.bind]
  simp [runEffectsWithGuardsAndEnv, Effect.writeTarget, stepFailed]

/-- A failed guard is returned before a guarded Cell read runs. -/
theorem runEffectsWithGuardsAndEnv_singleton_guard_error_readCell
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (condition : Expr .bool) (name destination : String) (ty : Ty)
    (message : String)
    (failed : condition.eval ctx env = .error message) :
    runEffectsWithGuardsAndEnv ctx [.readCell name destination ty]
      [some condition] env state = .error message := by
  have stepFailed : runGuardedEffectStep ctx env state
      (.readCell name destination ty) (some condition) = .error message := by
    dsimp only [runGuardedEffectStep, Option.isSome_some]
    simp [failed, Except.bind, Bind.bind]
  simp [runEffectsWithGuardsAndEnv, Effect.writeTarget, stepFailed]

/-- A failed guard is returned before a guarded Map read runs. -/
theorem runEffectsWithGuardsAndEnv_singleton_guard_error_readMap
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (condition : Expr .bool) (name destination : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (message : String)
    (failed : condition.eval ctx env = .error message) :
    runEffectsWithGuardsAndEnv ctx
      [.readMap name destination keyTy valueTy key] [some condition] env state =
        .error message := by
  have stepFailed : runGuardedEffectStep ctx env state
      (.readMap name destination keyTy valueTy key) (some condition) =
        .error message := by
    dsimp only [runGuardedEffectStep, Option.isSome_some]
    simp [failed, Except.bind, Bind.bind]
  simp [runEffectsWithGuardsAndEnv, Effect.writeTarget, stepFailed]

/-- A failed guard is returned before a guarded Cell write runs. The eager
page-target preflight still succeeds when the Cell name is not a bound page. -/
theorem runEffectsWithGuardsAndEnv_singleton_guard_error_writeCell
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (condition : Expr .bool) (name : String) (ty : Ty) (value : Expr ty)
    (message : String)
    (pagesSafe : ctx.pagedBindings.any (fun binding => binding.pages == name) = false)
    (failed : condition.eval ctx env = .error message) :
    runEffectsWithGuardsAndEnv ctx [.writeCell name ty value]
      [some condition] env state = .error message := by
  have noPage : ¬ ∃ binding ∈ ctx.pagedBindings, binding.pages = name := by
    rintro ⟨binding, member, pagesEq⟩
    have noMatch := (List.any_eq_false.mp pagesSafe) binding member
    have targetEq : (binding.pages == name) = true := beq_iff_eq.mpr pagesEq
    exact noMatch targetEq
  have stepFailed : runGuardedEffectStep ctx env state
      (.writeCell name ty value) (some condition) = .error message := by
    dsimp only [runGuardedEffectStep, Option.isSome_some]
    simp [failed, Except.bind, Bind.bind]
  simp [runEffectsWithGuardsAndEnv, Effect.writeTarget, noPage, stepFailed]

/-- A failed guard is returned before a guarded Map write runs. The eager
page-target preflight still succeeds when the Map name is not a bound page. -/
theorem runEffectsWithGuardsAndEnv_singleton_guard_error_writeMap
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (condition : Expr .bool) (name : String) (keyTy valueTy : Ty)
    (key : Expr keyTy) (value : Expr valueTy) (message : String)
    (pagesSafe : ctx.pagedBindings.any (fun binding => binding.pages == name) = false)
    (failed : condition.eval ctx env = .error message) :
    runEffectsWithGuardsAndEnv ctx
      [.writeMap name keyTy valueTy key value] [some condition] env state =
        .error message := by
  have noPage : ¬ ∃ binding ∈ ctx.pagedBindings, binding.pages = name := by
    rintro ⟨binding, member, pagesEq⟩
    have noMatch := (List.any_eq_false.mp pagesSafe) binding member
    have targetEq : (binding.pages == name) = true := beq_iff_eq.mpr pagesEq
    exact noMatch targetEq
  have stepFailed : runGuardedEffectStep ctx env state
      (.writeMap name keyTy valueTy key value) (some condition) =
        .error message := by
    dsimp only [runGuardedEffectStep, Option.isSome_some]
    simp [failed, Except.bind, Bind.bind]
  simp [runEffectsWithGuardsAndEnv, Effect.writeTarget, noPage, stepFailed]

private theorem runGuardedActiveEffect_writeCell (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String) (ty : Ty)
    (value : Expr ty)
    (unbound : ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages)
    (v2Unbound : ∀ binding ∈ ctx.pagedBindingsV2,
      binding.names.contains name = false) :
    runGuardedActiveEffect ctx env state (.writeCell name ty value) =
      runEffectWithEnv ctx (.writeCell name ty value) env state := by
  have preflight := protectPagedEffect_unbound_writeTarget ctx
    (.writeCell name ty value) state name rfl unbound v2Unbound
  simp [runGuardedActiveEffect, runEffectWithEnv, preflight, Except.bind, Bind.bind]

private theorem runGuardedActiveEffect_writeMap (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (unbound : ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages)
    (v2Unbound : ∀ binding ∈ ctx.pagedBindingsV2,
      binding.names.contains name = false) :
    runGuardedActiveEffect ctx env state
      (.writeMap name keyTy valueTy key value) =
      runEffectWithEnv ctx (.writeMap name keyTy valueTy key value) env state := by
  have preflight := protectPagedEffect_unbound_writeTarget ctx
    (.writeMap name keyTy valueTy key value) state name rfl unbound v2Unbound
  simp [runGuardedActiveEffect, runEffectWithEnv, preflight, Except.bind, Bind.bind]

private theorem runGuardedActiveEffect_readCell (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name destination : String) (ty : Ty) :
    runGuardedActiveEffect ctx env state (.readCell name destination ty) =
      runEffectWithEnv ctx (.readCell name destination ty) env state := by
  simp [runGuardedActiveEffect, runEffectWithEnv, protectPagedEffect, Effect.writeTarget,
    Except.bind, Bind.bind]
  rfl

private theorem runGuardedActiveEffect_readMap (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name destination : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) :
    runGuardedActiveEffect ctx env state
      (.readMap name destination keyTy valueTy key) =
      runEffectWithEnv ctx (.readMap name destination keyTy valueTy key) env state := by
  simp [runGuardedActiveEffect, runEffectWithEnv, protectPagedEffect, Effect.writeTarget,
    Except.bind, Bind.bind]
  rfl

private theorem runGuardedActiveEffect_require (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (condition : Expr .bool) :
    runGuardedActiveEffect ctx env state (.require condition) =
      runEffectWithEnv ctx (.require condition) env state := by
  simp [runGuardedActiveEffect, runEffectWithEnv, protectPagedEffect, Effect.writeTarget,
    Except.bind, Bind.bind]
  rfl

private theorem runGuardedActiveEffect_writeCell_protected (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String) (ty : Ty)
    (value : Expr ty) :
    runGuardedActiveEffect ctx env state (.writeCell name ty value) =
      Except.bind (protectPagedEffect ctx state (.writeCell name ty value))
        (fun _ => runEffectWithEnv ctx (.writeCell name ty value) env state) := by
  dsimp only [runGuardedActiveEffect, runEffectWithEnv]
  rfl

private theorem runGuardedActiveEffect_writeMap_protected (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy) :
    runGuardedActiveEffect ctx env state (.writeMap name keyTy valueTy key value) =
      Except.bind (protectPagedEffect ctx state (.writeMap name keyTy valueTy key value))
        (fun _ => runEffectWithEnv ctx (.writeMap name keyTy valueTy key value) env state) := by
  dsimp only [runGuardedActiveEffect, runEffectWithEnv]
  rfl

/-- An unguarded Cell read in a guarded fold has the ordinary source effect. -/
theorem runGuardedEffectStep_unguarded_readCell (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name destination : String) (ty : Ty) :
    runGuardedEffectStep ctx env state (.readCell name destination ty) none =
      runEffectsWithEnv ctx [.readCell name destination ty] env state := by
  rw [runGuardedEffectStep_unguarded, runGuardedActiveEffect_readCell]
  exact (runEffectsWithEnv_singleton_no_writeTarget ctx
    (.readCell name destination ty) env state rfl).symm

/-- An unguarded Map read in a guarded fold has the ordinary source effect. -/
theorem runGuardedEffectStep_unguarded_readMap (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name destination : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) :
    runGuardedEffectStep ctx env state
      (.readMap name destination keyTy valueTy key) none =
        runEffectsWithEnv ctx [.readMap name destination keyTy valueTy key] env state := by
  rw [runGuardedEffectStep_unguarded, runGuardedActiveEffect_readMap]
  exact (runEffectsWithEnv_singleton_no_writeTarget ctx
    (.readMap name destination keyTy valueTy key) env state rfl).symm

/-- An unguarded absent-key requirement in a guarded fold has the ordinary
source effect. -/
theorem runGuardedEffectStep_unguarded_requireAbsent (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String) (keyTy : Ty)
    (key : Expr keyTy) :
    runGuardedEffectStep ctx env state (.requireAbsent name keyTy key) none =
      runEffectsWithEnv ctx [.requireAbsent name keyTy key] env state := by
  rw [runGuardedEffectStep_unguarded]
  have active : runGuardedActiveEffect ctx env state
      (.requireAbsent name keyTy key) =
        runEffectWithEnv ctx (.requireAbsent name keyTy key) env state := by
    simp [runGuardedActiveEffect, runEffectWithEnv, protectPagedEffect,
      Effect.writeTarget, Except.bind, Bind.bind, Pure.pure, Except.pure]
  rw [active]
  exact (runEffectsWithEnv_singleton_no_writeTarget ctx
    (.requireAbsent name keyTy key) env state rfl).symm

/-- An unguarded require in a guarded fold has the ordinary source effect. -/
theorem runGuardedEffectStep_unguarded_require (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (condition : Expr .bool) :
    runGuardedEffectStep ctx env state (.require condition) none =
      runEffectsWithEnv ctx [.require condition] env state := by
  rw [runGuardedEffectStep_unguarded, runGuardedActiveEffect_require]
  exact (runEffectsWithEnv_singleton_no_writeTarget ctx
    (.require condition) env state rfl).symm

/-- An unguarded Cell write in a guarded fold preserves the ordinary paged
state protection and transition. -/
theorem runGuardedEffectStep_unguarded_writeCell (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String) (ty : Ty)
    (value : Expr ty) :
    runGuardedEffectStep ctx env state (.writeCell name ty value) none =
      runEffectsWithEnv ctx [.writeCell name ty value] env state := by
  calc
    runGuardedEffectStep ctx env state (.writeCell name ty value) none =
        runGuardedActiveEffect ctx env state (.writeCell name ty value) :=
      runGuardedEffectStep_unguarded ctx env state (.writeCell name ty value)
    _ = Except.bind (protectPagedEffect ctx state (.writeCell name ty value))
        (fun _ => runEffectWithEnv ctx (.writeCell name ty value) env state) :=
      runGuardedActiveEffect_writeCell_protected ctx env state name ty value
    _ = runEffectsWithEnv ctx [.writeCell name ty value] env state := by
      simp only [runEffectsWithEnv, List.foldlM_cons, List.foldlM_nil, bind_pure]
      rfl

/-- An unguarded Map write in a guarded fold preserves the ordinary paged
state protection and transition. -/
theorem runGuardedEffectStep_unguarded_writeMap (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy) :
    runGuardedEffectStep ctx env state
      (.writeMap name keyTy valueTy key value) none =
        runEffectsWithEnv ctx [.writeMap name keyTy valueTy key value] env state := by
  calc
    runGuardedEffectStep ctx env state (.writeMap name keyTy valueTy key value) none =
        runGuardedActiveEffect ctx env state (.writeMap name keyTy valueTy key value) :=
      runGuardedEffectStep_unguarded ctx env state (.writeMap name keyTy valueTy key value)
    _ = Except.bind (protectPagedEffect ctx state (.writeMap name keyTy valueTy key value))
        (fun _ => runEffectWithEnv ctx (.writeMap name keyTy valueTy key value) env state) :=
      runGuardedActiveEffect_writeMap_protected ctx env state name keyTy valueTy key value
    _ = runEffectsWithEnv ctx [.writeMap name keyTy valueTy key value] env state := by
      simp only [runEffectsWithEnv, List.foldlM_cons, List.foldlM_nil, bind_pure]
      rfl

private theorem runGuardedEffectStep_active_writeCell (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String) (ty : Ty)
    (value : Expr ty) (guard : Expr .bool)
    (active : guard.eval ctx env = .ok true) :
    runGuardedEffectStep ctx env state (.writeCell name ty value) (some guard) =
      runGuardedActiveEffect ctx env state (.writeCell name ty value) := by
  dsimp only [runGuardedEffectStep, Option.isSome_some]
  simp [active, Except.bind, Bind.bind]
  cases step : runGuardedActiveEffect ctx env state (.writeCell name ty value) with
  | error err => rfl
  | ok result => cases result <;> rfl

private theorem runGuardedEffectStep_active_writeMap (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (guard : Expr .bool)
    (active : guard.eval ctx env = .ok true) :
    runGuardedEffectStep ctx env state
      (.writeMap name keyTy valueTy key value) (some guard) =
      runGuardedActiveEffect ctx env state (.writeMap name keyTy valueTy key value) := by
  dsimp only [runGuardedEffectStep, Option.isSome_some]
  simp [active, Except.bind, Bind.bind]
  cases step : runGuardedActiveEffect ctx env state
      (.writeMap name keyTy valueTy key value) with
  | error err => rfl
  | ok result => cases result <;> rfl

private theorem runGuardedEffectStep_active_readCell (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name destination : String) (ty : Ty)
    (guard : Expr .bool)
    (active : guard.eval ctx env = .ok true) :
    runGuardedEffectStep ctx env state (.readCell name destination ty) (some guard) =
      runGuardedActiveEffect ctx env state (.readCell name destination ty) := by
  dsimp only [runGuardedEffectStep, Option.isSome_some]
  simp [active, Except.bind, Bind.bind]
  cases step : runGuardedActiveEffect ctx env state (.readCell name destination ty) with
  | error err => rfl
  | ok result => cases result <;> rfl

private theorem runGuardedEffectStep_active_readMap (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name destination : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (guard : Expr .bool)
    (active : guard.eval ctx env = .ok true) :
    runGuardedEffectStep ctx env state
      (.readMap name destination keyTy valueTy key) (some guard) =
      runGuardedActiveEffect ctx env state (.readMap name destination keyTy valueTy key) := by
  dsimp only [runGuardedEffectStep, Option.isSome_some]
  simp [active, Except.bind, Bind.bind]
  cases step : runGuardedActiveEffect ctx env state
      (.readMap name destination keyTy valueTy key) with
  | error err => rfl
  | ok result => cases result <;> rfl

private theorem runGuardedEffectStep_active_require (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (condition guard : Expr .bool)
    (active : guard.eval ctx env = .ok true) :
    runGuardedEffectStep ctx env state (.require condition) (some guard) =
      runGuardedActiveEffect ctx env state (.require condition) := by
  dsimp only [runGuardedEffectStep, Option.isSome_some]
  simp [active, Except.bind, Bind.bind]
  cases step : runGuardedActiveEffect ctx env state (.require condition) with
  | error err => rfl
  | ok result => cases result <;> rfl

/-- A successful active guarded Cell write proves that its target avoids all
full-width paged-state names. -/
theorem runEffectsWithGuardsAndEnv_singleton_active_writeCell_success_v2Unbound
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (ty : Ty) (value : Expr ty) (guard : Expr .bool)
    (active : guard.eval ctx env = .ok true)
    (successful : ∃ finalEnv finalState,
      runEffectsWithGuardsAndEnv ctx [.writeCell name ty value] [some guard] env state =
        .ok (finalEnv, finalState)) :
    ∀ binding ∈ ctx.pagedBindingsV2, binding.names.contains name = false := by
  rcases successful with ⟨finalEnv, finalState, result⟩
  have pagesSafe : ctx.pagedBindings.any (fun binding => binding.pages == name) = false := by
    cases pages : ctx.pagedBindings.any (fun binding => binding.pages == name) with
    | false => rfl
    | true =>
        have pageExists : ∃ binding ∈ ctx.pagedBindings, binding.pages = name := by
          obtain ⟨binding, member, targetEq⟩ := List.any_eq_true.mp pages
          exact ⟨binding, member, beq_iff_eq.mp targetEq⟩
        have impossible : False := by
          simpa [runEffectsWithGuardsAndEnv, Effect.writeTarget, pageExists, Bind.bind, Except.bind] using result
        exact False.elim impossible
  have noPage : ¬ ∃ binding ∈ ctx.pagedBindings, binding.pages = name := by
    rintro ⟨binding, member, pagesEq⟩
    have noMatch := (List.any_eq_false.mp pagesSafe) binding member
    exact noMatch (beq_iff_eq.mpr pagesEq)
  have stepSuccess : runGuardedEffectStep ctx env state
      (.writeCell name ty value) (some guard) = .ok (finalEnv, finalState) := by
    simpa [runEffectsWithGuardsAndEnv, Effect.writeTarget, noPage] using result
  have activeSuccess : runGuardedActiveEffect ctx env state
      (.writeCell name ty value) = .ok (finalEnv, finalState) := by
    rw [runGuardedEffectStep_active_writeCell ctx env state name ty value guard active] at stepSuccess
    exact stepSuccess
  have preflightOk : protectPagedEffect ctx state
      (.writeCell name ty value) = .ok () := by
    unfold runGuardedActiveEffect at activeSuccess
    simp only [Bind.bind, Except.bind] at activeSuccess
    cases preflight : protectPagedEffect ctx state
        (.writeCell name ty value) with
    | error err => simp [preflight] at activeSuccess
    | ok unit => cases unit; rfl
  have v2Ok : protectPagedV2Effect ctx state
      (.writeCell name ty value) = .ok () := by
    unfold protectPagedEffect at preflightOk
    rw [show (Effect.writeCell name ty value).writeTarget = some name from rfl]
      at preflightOk
    cases legacy : protectPagedBindings ctx state
        (.writeCell name ty value) name ctx.pagedBindings with
    | error err => simp [legacy, Bind.bind, Except.bind] at preflightOk
    | ok unit => simpa [legacy, Bind.bind, Except.bind] using preflightOk
  have bindingsOk : protectPagedV2Bindings state
      (.writeCell name ty value) name ctx.pagedBindingsV2 = .ok () := by
    simpa [protectPagedV2Effect, Effect.writeTarget] using v2Ok
  exact protectPagedV2Bindings_writeCell_success_unbound state name ty value
    ctx.pagedBindingsV2 bindingsOk

/-- A successful active guarded Map write proves that its target avoids all
full-width paged-state names. -/
theorem runEffectsWithGuardsAndEnv_singleton_active_writeMap_success_v2Unbound
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (guard : Expr .bool)
    (active : guard.eval ctx env = .ok true)
    (successful : ∃ finalEnv finalState,
      runEffectsWithGuardsAndEnv ctx
        [.writeMap name keyTy valueTy key value] [some guard] env state =
        .ok (finalEnv, finalState)) :
    ∀ binding ∈ ctx.pagedBindingsV2, binding.names.contains name = false := by
  rcases successful with ⟨finalEnv, finalState, result⟩
  have pagesSafe : ctx.pagedBindings.any (fun binding => binding.pages == name) = false := by
    cases pages : ctx.pagedBindings.any (fun binding => binding.pages == name) with
    | false => rfl
    | true =>
        have pageExists : ∃ binding ∈ ctx.pagedBindings, binding.pages = name := by
          obtain ⟨binding, member, targetEq⟩ := List.any_eq_true.mp pages
          exact ⟨binding, member, beq_iff_eq.mp targetEq⟩
        have impossible : False := by
          simpa [runEffectsWithGuardsAndEnv, Effect.writeTarget, pageExists, Bind.bind, Except.bind] using result
        exact False.elim impossible
  have noPage : ¬ ∃ binding ∈ ctx.pagedBindings, binding.pages = name := by
    rintro ⟨binding, member, pagesEq⟩
    have noMatch := (List.any_eq_false.mp pagesSafe) binding member
    exact noMatch (beq_iff_eq.mpr pagesEq)
  have stepSuccess : runGuardedEffectStep ctx env state
      (.writeMap name keyTy valueTy key value) (some guard) = .ok (finalEnv, finalState) := by
    simpa [runEffectsWithGuardsAndEnv, Effect.writeTarget, noPage] using result
  have activeSuccess : runGuardedActiveEffect ctx env state
      (.writeMap name keyTy valueTy key value) = .ok (finalEnv, finalState) := by
    rw [runGuardedEffectStep_active_writeMap ctx env state name keyTy valueTy key value guard active] at stepSuccess
    exact stepSuccess
  have preflightOk : protectPagedEffect ctx state
      (.writeMap name keyTy valueTy key value) = .ok () := by
    unfold runGuardedActiveEffect at activeSuccess
    simp only [Bind.bind, Except.bind] at activeSuccess
    cases preflight : protectPagedEffect ctx state
        (.writeMap name keyTy valueTy key value) with
    | error err => simp [preflight] at activeSuccess
    | ok unit => cases unit; rfl
  have v2Ok : protectPagedV2Effect ctx state
      (.writeMap name keyTy valueTy key value) = .ok () := by
    unfold protectPagedEffect at preflightOk
    rw [show (Effect.writeMap name keyTy valueTy key value).writeTarget = some name from rfl]
      at preflightOk
    cases legacy : protectPagedBindings ctx state
        (.writeMap name keyTy valueTy key value) name ctx.pagedBindings with
    | error err => simp [legacy, Bind.bind, Except.bind] at preflightOk
    | ok unit => simpa [legacy, Bind.bind, Except.bind] using preflightOk
  have bindingsOk : protectPagedV2Bindings state
      (.writeMap name keyTy valueTy key value) name ctx.pagedBindingsV2 = .ok () := by
    simpa [protectPagedV2Effect, Effect.writeTarget] using v2Ok
  exact protectPagedV2Bindings_writeMap_success_unbound state name keyTy valueTy key value
    ctx.pagedBindingsV2 bindingsOk

/-- An active guarded Cell write outside paged protected names is the same
production transition as its unguarded one-effect evaluator. -/
theorem runEffectsWithGuardsAndEnv_singleton_active_writeCell (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String) (ty : Ty)
    (value : Expr ty) (guard : Expr .bool)
    (unbound : ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages)
    (v2Unbound : ∀ binding ∈ ctx.pagedBindingsV2,
      binding.names.contains name = false)
    (active : guard.eval ctx env = .ok true) :
    runEffectsWithGuardsAndEnv ctx [.writeCell name ty value] [some guard] env state =
      runEffectWithEnv ctx (.writeCell name ty value) env state := by
  have noGuardedPageBinding :
      ¬ ∃ binding ∈ ctx.pagedBindings, binding.pages = name := by
    rintro ⟨binding, member, pages⟩
    exact (unbound binding member).2.2 pages.symm
  simp [runEffectsWithGuardsAndEnv, Effect.writeTarget, active,
    noGuardedPageBinding, runGuardedEffectStep_active_writeCell]
  exact runGuardedActiveEffect_writeCell ctx env state name ty value unbound v2Unbound

/-- An active guarded Map write outside paged protected names is the same
production transition as its unguarded one-effect evaluator. -/
theorem runEffectsWithGuardsAndEnv_singleton_active_writeMap (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (guard : Expr .bool)
    (unbound : ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages)
    (v2Unbound : ∀ binding ∈ ctx.pagedBindingsV2,
      binding.names.contains name = false)
    (active : guard.eval ctx env = .ok true) :
    runEffectsWithGuardsAndEnv ctx [.writeMap name keyTy valueTy key value] [some guard] env state =
      runEffectWithEnv ctx (.writeMap name keyTy valueTy key value) env state := by
  have noGuardedPageBinding :
      ¬ ∃ binding ∈ ctx.pagedBindings, binding.pages = name := by
    rintro ⟨binding, member, pages⟩
    exact (unbound binding member).2.2 pages.symm
  simp [runEffectsWithGuardsAndEnv, Effect.writeTarget, active,
    noGuardedPageBinding, runGuardedEffectStep_active_writeMap]
  exact runGuardedActiveEffect_writeMap ctx env state name keyTy valueTy key value unbound v2Unbound

/-- An active guarded Cell write has the ordinary protected one-effect
transition when its target is not a bound page Map. Root and marker writes
still run through the production paged-state protection. -/
theorem runEffectsWithGuardsAndEnv_singleton_active_writeCell_pagesSafe
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (name : String) (ty : Ty) (value : Expr ty) (guard : Expr .bool)
    (pagesSafe : ctx.pagedBindings.any (fun binding => binding.pages == name) = false)
    (v2Unbound : ∀ binding ∈ ctx.pagedBindingsV2,
      binding.names.contains name = false)
    (active : guard.eval ctx env = .ok true) :
    runEffectsWithGuardsAndEnv ctx [.writeCell name ty value] [some guard] env state =
      runEffectsWithEnv ctx [.writeCell name ty value] env state := by
  have noPage : ¬ ∃ binding ∈ ctx.pagedBindings, binding.pages = name := by
    rintro ⟨binding, member, pagesEq⟩
    have noMatch := (List.any_eq_false.mp pagesSafe) binding member
    exact noMatch (beq_iff_eq.mpr pagesEq)
  simp [runEffectsWithGuardsAndEnv, Effect.writeTarget, noPage,
    runGuardedEffectStep_active_writeCell, active, v2Unbound,
    protectPagedV2Effect, protectPagedV2Bindings, protectPagedV2Binding]
  exact (runGuardedEffectStep_unguarded ctx env state
    (.writeCell name ty value)).symm.trans
      (runGuardedEffectStep_unguarded_writeCell ctx env state name ty value)

/-- An active guarded Map write has the ordinary protected one-effect
transition when its target is not a bound page Map. -/
theorem runEffectsWithGuardsAndEnv_singleton_active_writeMap_pagesSafe
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (name : String) (keyTy valueTy : Ty) (key : Expr keyTy)
    (value : Expr valueTy) (guard : Expr .bool)
    (pagesSafe : ctx.pagedBindings.any (fun binding => binding.pages == name) = false)
    (v2Unbound : ∀ binding ∈ ctx.pagedBindingsV2,
      binding.names.contains name = false)
    (active : guard.eval ctx env = .ok true) :
    runEffectsWithGuardsAndEnv ctx [.writeMap name keyTy valueTy key value]
      [some guard] env state =
        runEffectsWithEnv ctx [.writeMap name keyTy valueTy key value] env state := by
  have noPage : ¬ ∃ binding ∈ ctx.pagedBindings, binding.pages = name := by
    rintro ⟨binding, member, pagesEq⟩
    have noMatch := (List.any_eq_false.mp pagesSafe) binding member
    exact noMatch (beq_iff_eq.mpr pagesEq)
  simp [runEffectsWithGuardsAndEnv, Effect.writeTarget, noPage,
    runGuardedEffectStep_active_writeMap, active, v2Unbound,
    protectPagedV2Effect, protectPagedV2Bindings, protectPagedV2Binding]
  exact (runGuardedEffectStep_unguarded ctx env state
    (.writeMap name keyTy valueTy key value)).symm.trans
      (runGuardedEffectStep_unguarded_writeMap ctx env state name keyTy valueTy key value)

/-- An active guarded Cell read follows the reference evaluator, including its
published OpaqueBytes root rejection. -/
theorem runEffectsWithGuardsAndEnv_singleton_active_readCell (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name destination : String) (ty : Ty)
    (guard : Expr .bool)
    (active : guard.eval ctx env = .ok true) :
    runEffectsWithGuardsAndEnv ctx [.readCell name destination ty] [some guard] env state =
      runEffectWithEnv ctx (.readCell name destination ty) env state := by
  simp [runEffectsWithGuardsAndEnv, Effect.writeTarget, active,
    runGuardedEffectStep_active_readCell]
  exact runGuardedActiveEffect_readCell ctx env state name destination ty

/-- An active guarded Map read follows the reference evaluator. -/
theorem runEffectsWithGuardsAndEnv_singleton_active_readMap (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name destination : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (guard : Expr .bool)
    (active : guard.eval ctx env = .ok true) :
    runEffectsWithGuardsAndEnv ctx [.readMap name destination keyTy valueTy key]
      [some guard] env state =
      runEffectWithEnv ctx (.readMap name destination keyTy valueTy key) env state := by
  simp [runEffectsWithGuardsAndEnv, Effect.writeTarget, active,
    runGuardedEffectStep_active_readMap]
  exact runGuardedActiveEffect_readMap ctx env state name destination keyTy valueTy key

/-- An active guarded require follows the reference evaluator. -/
theorem runEffectsWithGuardsAndEnv_singleton_active_require (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (condition guard : Expr .bool)
    (active : guard.eval ctx env = .ok true) :
    runEffectsWithGuardsAndEnv ctx [.require condition] [some guard] env state =
      runEffectWithEnv ctx (.require condition) env state := by
  simp [runEffectsWithGuardsAndEnv, Effect.writeTarget, active,
    runGuardedEffectStep_active_require]
  exact runGuardedActiveEffect_require ctx env state condition

private theorem runGuardedEffectStep_inactive_writeCell
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (ty : Ty) (value : Expr ty) (guard : Expr .bool)
    (inactive : guard.eval ctx env = .ok false) :
    runGuardedEffectStep ctx env state (.writeCell name ty value) (some guard) =
      .ok (env, state) := by
  dsimp only [runGuardedEffectStep, Option.isSome_some]
  simp [inactive, Except.bind, Bind.bind, Pure.pure, Except.pure]

private theorem runGuardedEffectStep_inactive_writeMap
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (guard : Expr .bool)
    (inactive : guard.eval ctx env = .ok false) :
    runGuardedEffectStep ctx env state
      (.writeMap name keyTy valueTy key value) (some guard) = .ok (env, state) := by
  dsimp only [runGuardedEffectStep, Option.isSome_some]
  simp [inactive, Except.bind, Bind.bind, Pure.pure, Except.pure]

private theorem runGuardedEffectStep_inactive_readCell
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (name destination : String) (ty : Ty) (guard : Expr .bool)
    (inactive : guard.eval ctx env = .ok false)
    (defaultValid : defaultValue ty = .ok (Value.pack ty (defaultDenote ty))) :
    runGuardedEffectStep ctx env state (.readCell name destination ty) (some guard) =
      .ok ((destination, Value.pack ty (defaultDenote ty)) :: env, state) := by
  dsimp only [runGuardedEffectStep, Option.isSome_some]
  simp [inactive, defaultValid, Except.bind, Bind.bind, Pure.pure, Except.pure]

private theorem runGuardedEffectStep_inactive_readMap
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (name destination : String) (keyTy valueTy : Ty) (key : Expr keyTy)
    (guard : Expr .bool)
    (inactive : guard.eval ctx env = .ok false)
    (defaultValid : defaultValue valueTy =
      .ok (Value.pack valueTy (defaultDenote valueTy))) :
    runGuardedEffectStep ctx env state
      (.readMap name destination keyTy valueTy key) (some guard) =
      .ok ((destination, Value.pack valueTy (defaultDenote valueTy)) :: env, state) := by
  dsimp only [runGuardedEffectStep, Option.isSome_some]
  simp [inactive, defaultValid, Except.bind, Bind.bind, Pure.pure, Except.pure]

private theorem runGuardedEffectStep_inactive_require
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (condition guard : Expr .bool)
    (inactive : guard.eval ctx env = .ok false) :
    runGuardedEffectStep ctx env state (.require condition) (some guard) =
      .ok (env, state) := by
  dsimp only [runGuardedEffectStep, Option.isSome_some]
  simp [inactive, Except.bind, Bind.bind, Pure.pure, Except.pure]

/-- An inactive guarded require leaves the source frame unchanged without
evaluating its condition. -/
theorem runEffectsWithGuardsAndEnv_singleton_inactive_require
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (condition guard : Expr .bool)
    (inactive : guard.eval ctx env = .ok false) :
    runEffectsWithGuardsAndEnv ctx [.require condition] [some guard] env state =
      .ok (env, state) := by
  simp [runEffectsWithGuardsAndEnv, Effect.writeTarget,
    runGuardedEffectStep_inactive_require, inactive]

/-- An inactive guarded Cell write preserves the source frame. The static
pages-map preflight still runs before the guard. -/
theorem runEffectsWithGuardsAndEnv_singleton_inactive_writeCell
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (ty : Ty) (value : Expr ty) (guard : Expr .bool)
    (pagesSafe : ctx.pagedBindings.any (fun binding => binding.pages == name) = false)
    (inactive : guard.eval ctx env = .ok false) :
    runEffectsWithGuardsAndEnv ctx [.writeCell name ty value] [some guard] env state =
      .ok (env, state) := by
  have noPage : ¬ ∃ binding ∈ ctx.pagedBindings, binding.pages = name := by
    rintro ⟨binding, member, pagesEq⟩
    have noMatch := (List.any_eq_false.mp pagesSafe) binding member
    have targetEq : (binding.pages == name) = true := beq_iff_eq.mpr pagesEq
    exact noMatch targetEq
  simp [runEffectsWithGuardsAndEnv, Effect.writeTarget, noPage, inactive,
    runGuardedEffectStep_inactive_writeCell]

/-- An inactive guarded Map write preserves the source frame. The static
pages-map preflight still runs before the guard. -/
theorem runEffectsWithGuardsAndEnv_singleton_inactive_writeMap
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (guard : Expr .bool)
    (pagesSafe : ctx.pagedBindings.any (fun binding => binding.pages == name) = false)
    (inactive : guard.eval ctx env = .ok false) :
    runEffectsWithGuardsAndEnv ctx [.writeMap name keyTy valueTy key value]
      [some guard] env state = .ok (env, state) := by
  have noPage : ¬ ∃ binding ∈ ctx.pagedBindings, binding.pages = name := by
    rintro ⟨binding, member, pagesEq⟩
    have noMatch := (List.any_eq_false.mp pagesSafe) binding member
    have targetEq : (binding.pages == name) = true := beq_iff_eq.mpr pagesEq
    exact noMatch targetEq
  simp [runEffectsWithGuardsAndEnv, Effect.writeTarget, noPage, inactive,
    runGuardedEffectStep_inactive_writeMap]

/-- An inactive guarded Cell read binds its typed default without reading
state. `defaultValid` keeps oversized byte types' production error explicit. -/
theorem runEffectsWithGuardsAndEnv_singleton_inactive_readCell
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (name destination : String) (ty : Ty) (guard : Expr .bool)
    (inactive : guard.eval ctx env = .ok false)
    (defaultValid : defaultValue ty = .ok (Value.pack ty (defaultDenote ty))) :
    runEffectsWithGuardsAndEnv ctx [.readCell name destination ty] [some guard] env state =
      .ok ((destination, Value.pack ty (defaultDenote ty)) :: env, state) := by
  simp [runEffectsWithGuardsAndEnv, Effect.writeTarget, inactive, defaultValid,
    runGuardedEffectStep_inactive_readCell]

/-- An inactive guarded Map read binds its typed default without evaluating
the key or reading state. -/
theorem runEffectsWithGuardsAndEnv_singleton_inactive_readMap
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (name destination : String) (keyTy valueTy : Ty) (key : Expr keyTy)
    (guard : Expr .bool)
    (inactive : guard.eval ctx env = .ok false)
    (defaultValid : defaultValue valueTy =
      .ok (Value.pack valueTy (defaultDenote valueTy))) :
    runEffectsWithGuardsAndEnv ctx [.readMap name destination keyTy valueTy key]
      [some guard] env state =
        .ok ((destination, Value.pack valueTy (defaultDenote valueTy)) :: env, state) := by
  simp [runEffectsWithGuardsAndEnv, Effect.writeTarget, inactive, defaultValid,
    runGuardedEffectStep_inactive_readMap]

/-- Guarded state transition with the original state-only result type. -/
def runEffectsWithGuards (ctx : EvalContext) (effects : List Effect)
    (guards : List (Option (Expr .bool))) (env : EvalEnv)
    (state : LedgerState) : Except String LedgerState := do
  let (_, next) ← runEffectsWithGuardsAndEnv ctx effects guards env state
  pure next

/-- Evaluate the source returns in order using the final effect environment. -/
def Entrypoint.evalReturns (ctx : EvalContext) (entry : Entrypoint)
    (finalEnv : EvalEnv) : Except String EvalEnv :=
  entry.returns.mapM fun output => do
    let value ← output.value.eval ctx finalEnv
    if !canonical ctx output.ty value then throw s!"noncanonical entrypoint return '{output.name}'"
    pure (output.name, Value.pack output.ty value)

/-- This is a specification evaluator, not a substitute for ledger proof checks. -/
def Entrypoint.run (ctx : EvalContext) (entry : Entrypoint) (env : EvalEnv)
    (state : LedgerState) : Except String (EvalEnv × LedgerState) := do
  match Disclosure.entrypoint entry with
  | .error diagnostic => throw diagnostic.message
  | .ok _ => pure ()
  let outputs ← entry.circuit.run ctx env
  let ctx := {ctx with pagedBindings := entry.pagedBindings, pagedBindingsV2 := entry.pagedBindingsV2}
  let state := {state with
    unshieldedInputs := [],
    unshieldedOutputs := [],
    unshieldedSpendClaims := []}
  let (finalEnv, next) ←
    runEffectsWithGuardsAndEnv ctx entry.effects entry.effectGuards (outputs ++ env) state
  let returned ← Entrypoint.evalReturns ctx entry finalEnv
  pure (outputs ++ returned, next)

/-- A small optimization whose correctness does not depend on the backend or hash. -/
def pruneTrue : List (Expr .bool) → List (Expr .bool)
  | [] => []
  | .bool true :: rest => pruneTrue rest
  | condition :: rest => condition :: pruneTrue rest

def ConstraintsHold (ctx : EvalContext) (env : EvalEnv) : List (Expr .bool) → Prop
  | [] => True
  | condition :: rest => condition.eval ctx env = .ok true ∧ ConstraintsHold ctx env rest

theorem pruneTrue_preserves (ctx : EvalContext) (env : EvalEnv) (conditions : List (Expr .bool)) :
    ConstraintsHold ctx env (pruneTrue conditions) ↔ ConstraintsHold ctx env conditions := by
  induction conditions with
  | nil => rfl
  | cons condition rest ih =>
    cases condition with
    | bool b => cases b <;> simp [pruneTrue, ConstraintsHold, Expr.eval, ih]
    | boolAnd left right => simp [pruneTrue, ConstraintsHold, ih]
    | boolOr left right => simp [pruneTrue, ConstraintsHold, ih]
    | boolXor left right => simp [pruneTrue, ConstraintsHold, ih]
    | copyValue value => simp [pruneTrue, ConstraintsHold, ih]
    | ref name => simp [pruneTrue, ConstraintsHold, ih]
    | eq a b => simp [pruneTrue, ConstraintsHold, ih]
    | select condition a b => simp [pruneTrue, ConstraintsHold, ih]
    | cast target value => simp [pruneTrue, ConstraintsHold, ih]
    | letE name value body => simp [pruneTrue, ConstraintsHold, ih]
    | assertE condition body => simp [pruneTrue, ConstraintsHold, ih]
    | disclose span value => simp [pruneTrue, ConstraintsHold, ih]
    | inv value => simp [pruneTrue, ConstraintsHold, ih]
    | fromBytes32 value => simp [pruneTrue, ConstraintsHold, Expr.eval, ih]
    | fromBytes value => simp [pruneTrue, ConstraintsHold, Expr.eval, ih]

theorem unsigned_addition_no_wrap (a b m n : Nat) (ha : a ≤ m) (hb : b ≤ n)
    (hbound : m + n ≤ ScalarPolicy.maxUint) : (a + b) % Field.modulus = a + b :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
    (Nat.le_trans (ScalarPolicy.addition_range a b m n ha hb) hbound)
    ScalarPolicy.maxUint_lt_native)

theorem unsigned_multiplication_no_wrap (a b m n : Nat) (ha : a ≤ m) (hb : b ≤ n)
    (hbound : m * n ≤ ScalarPolicy.maxUint) : (a * b) % Field.modulus = a * b :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
    (Nat.le_trans (ScalarPolicy.multiplication_range a b m n ha hb) hbound)
    ScalarPolicy.maxUint_lt_native)

/-- An underflowed field subtraction lies above every supported unsigned bound. -/
theorem unsigned_underflow_outside_range (a b : Nat) (_hab : a < b)
    (hb : b ≤ ScalarPolicy.maxUint) : ScalarPolicy.maxUint < Field.modulus + a - b := by
  have hseparation : 2 * ScalarPolicy.maxUint < Field.modulus := by decide
  omega

theorem unsigned_underflow_modulo_rejected (a b : Nat) (hab : a < b)
    (hb : b ≤ ScalarPolicy.maxUint) :
    ScalarPolicy.maxUint < (Field.modulus + a - b) % Field.modulus := by
  have hfield := ScalarPolicy.maxUint_lt_native
  have hbelow : Field.modulus + a - b < Field.modulus := by omega
  rw [Nat.mod_eq_of_lt hbelow]
  exact unsigned_underflow_outside_range a b hab hb

end Noctium
