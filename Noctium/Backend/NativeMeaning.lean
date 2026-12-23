import Noctium.IR
import Lean

namespace Noctium.Backend.Native

/-- Symbolic field computations used to compare typed source bindings with
produced SSA operands. This is syntax equality, not an algebraic optimizer. -/
inductive Term where
  | constant (value : Nat)
  | input (identifier : String)
  | unary (opcode : String) (value : Term)
  | binary (opcode : String) (left right : Term)
  | select (condition yes no : Term)
  | hash (values : List Term)
  | bytes (values : List Term)
  deriving Repr, Inhabited

/- Constructor keys contain canonical child IDs. Hashes only choose buckets;
the map checks exact constructor, opcode, and child-ID equality. -/
private inductive TermKey where
  | constant (value : Nat)
  | input (identifier : String)
  | unary (opcode : String) (value : Nat)
  | binary (opcode : String) (left right : Nat)
  | select (condition yes no : Nat)
  | hash (values : List Nat)
  | bytes (values : List Nat)
  deriving BEq, Hashable, Inhabited

private structure TermArena where
  canonical : Std.HashMap TermKey Nat := {}
  /-- A traversal cache only. A pointer never supplies equality evidence. -/
  physical : Std.HashMap USize Nat := {}
  edges : Nat := 0

private unsafe def TermArena.intern (term : Term) : StateM TermArena Nat := do
  let address := ptrAddrUnsafe term
  if let some id := (← get).physical.get? address then return id
  let (key, edgeCount) ← match term with
    | .constant value => pure (TermKey.constant value, 0)
    | .input identifier => pure (TermKey.input identifier, 0)
    | .unary opcode value => do
      pure (.unary opcode (← TermArena.intern value), 1)
    | .binary opcode left right => do
      let left ← TermArena.intern left
      let right ← TermArena.intern right
      pure (.binary opcode left right, 2)
    | .select condition yes no => do
      let condition ← TermArena.intern condition
      let yes ← TermArena.intern yes
      let no ← TermArena.intern no
      pure (.select condition yes no, 3)
    | .hash values => do
      pure (.hash (← values.mapM TermArena.intern), values.length)
    | .bytes values => do
      pure (.bytes (← values.mapM TermArena.intern), values.length)
  let arena ← get
  let id ← match arena.canonical.get? key with
    | some id => pure id
    | none => do
      let id := arena.canonical.size + 1
      modify fun arena => {arena with
        canonical := arena.canonical.insert key id,
        edges := arena.edges + edgeCount}
      pure id
  modify fun arena => {arena with physical := arena.physical.insert address id}
  return id

unsafe def Term.equalFast (left right : Term) : Bool := Id.run do
  let ((leftId, rightId), _) := (do
    let leftId ← TermArena.intern left
    let rightId ← TermArena.intern right
    pure (leftId, rightId) : StateM TermArena (Nat × Nat)).run {}
  return leftId == rightId

/- Structural equality is total so acceptance checks have kernel-visible meaning.
The comparison follows the same constructor, string and list order as derived BEq. -/
mutual
def Term.equal : Term → Term → Bool
  | .constant a, .constant b => a == b
  | .input a, .input b => a == b
  | .unary a x, .unary b y => a == b && Term.equal x y
  | .binary a x y, .binary b z w => a == b && Term.equal x z && Term.equal y w
  | .select c x y, .select d z w => Term.equal c d && Term.equal x z && Term.equal y w
  | .hash xs, .hash ys => Term.equalList xs ys
  | .bytes xs, .bytes ys => Term.equalList xs ys
  | _, _ => false
termination_by left right => sizeOf left + sizeOf right

def Term.equalList : List Term → List Term → Bool
  | [], [] => true
  | x :: xs, y :: ys => Term.equal x y && Term.equalList xs ys
  | _, _ => false
termination_by left right => sizeOf left + sizeOf right
end

/- This follows `Term.equal` because Lean names shared pattern-match helpers after
the first definition that needs them. Frozen theorem digests cover those names. -/

/-- Compare at most `fuel` pairs of nodes side by side. This stops at the first
difference and skips subterms that are the same object. `none` means the terms
share too little structure to decide within the budget. -/
private unsafe def Term.equalWithin : Nat → List (Term × Term) → Option Bool
  | _, [] => some true
  | 0, _ :: _ => none
  | fuel + 1, (left, right) :: rest =>
    if ptrAddrUnsafe left == ptrAddrUnsafe right then equalWithin fuel rest
    else match left, right with
      | .constant a, .constant b => if a == b then equalWithin fuel rest else some false
      | .input a, .input b => if a == b then equalWithin fuel rest else some false
      | .unary a x, .unary b y =>
          if a == b then equalWithin fuel ((x, y) :: rest) else some false
      | .binary a x y, .binary b z w =>
          if a == b then equalWithin fuel ((x, z) :: (y, w) :: rest) else some false
      | .select c x y, .select d z w =>
          equalWithin fuel ((c, d) :: (x, z) :: (y, w) :: rest)
      | .hash xs, .hash ys | .bytes xs, .bytes ys =>
          if xs.length == ys.length then equalWithin fuel (xs.zip ys ++ rest) else some false
      | _, _ => some false

/-- Unequal terms usually differ near the root, so interning both graphs for each
comparison is wasteful. Interning bounds the cost when the short walk is undecided. -/
private unsafe def Term.equalEarly (left right : Term) : Bool :=
  match Term.equalWithin 256 [(left, right)] with
  | some decided => decided
  | none => Term.equalFast left right

attribute [implemented_by Term.equalEarly] Term.equal

mutual
theorem Term.equal_iff : (left right : Term) → Term.equal left right = true ↔ left = right
  | .constant a, .constant b => by simp [Term.equal]
  | .input a, .input b => by simp [Term.equal]
  | .unary a x, .unary b y => by simp [Term.equal, Term.equal_iff x y]
  | .binary a x y, .binary b z w => by simp [Term.equal, Term.equal_iff x z, Term.equal_iff y w, and_assoc]
  | .select c x y, .select d z w => by simp [Term.equal, Term.equal_iff c d, Term.equal_iff x z, Term.equal_iff y w, and_assoc]
  | .hash xs, .hash ys => by simp [Term.equal, Term.equalList_iff xs ys]
  | .bytes xs, .bytes ys => by simp [Term.equal, Term.equalList_iff xs ys]
  | .constant _, .input _ | .constant _, .unary .. | .constant _, .binary .. | .constant _, .select .. | .constant _, .hash _ | .constant _, .bytes _
  | .input _, .constant _ | .input _, .unary .. | .input _, .binary .. | .input _, .select .. | .input _, .hash _ | .input _, .bytes _
  | .unary .., .constant _ | .unary .., .input _ | .unary .., .binary .. | .unary .., .select .. | .unary .., .hash _ | .unary .., .bytes _
  | .binary .., .constant _ | .binary .., .input _ | .binary .., .unary .. | .binary .., .select .. | .binary .., .hash _ | .binary .., .bytes _
  | .select .., .constant _ | .select .., .input _ | .select .., .unary .. | .select .., .binary .. | .select .., .hash _ | .select .., .bytes _
  | .hash _, .constant _ | .hash _, .input _ | .hash _, .unary .. | .hash _, .binary .. | .hash _, .select .. | .hash _, .bytes _
  | .bytes _, .constant _ | .bytes _, .input _ | .bytes _, .unary .. | .bytes _, .binary .. | .bytes _, .select .. | .bytes _, .hash _ => by simp [Term.equal]
termination_by left right => sizeOf left + sizeOf right

theorem Term.equalList_iff : (left right : List Term) → Term.equalList left right = true ↔ left = right
  | [], [] => by simp [Term.equalList]
  | x :: xs, y :: ys => by simp [Term.equalList, Term.equal_iff x y, Term.equalList_iff xs ys]
  | [], _ :: _ | _ :: _, [] => by simp [Term.equalList]
termination_by left right => sizeOf left + sizeOf right
end

instance : BEq Term := ⟨Term.equal⟩

instance : LawfulBEq Term where
  eq_of_beq := fun h => (Term.equal_iff _ _).mp h
  rfl := (Term.equal_iff _ _).mpr rfl

/-- Direct symbolic dependencies. Lists are represented as ordered edges. -/
def Term.children : Term → List Term
  | .constant _ | .input _ => []
  | .unary _ value => [value]
  | .binary _ left right => [left, right]
  | .select condition yes no => [condition, yes, no]
  | .hash values | .bytes values => values

def Term.subterms (term : Term) : List Term :=
  match term with
  | .constant _ | .input _ => [term]
  | .unary _ value => term :: value.subterms
  | .binary _ left right => term :: (left.subterms ++ right.subterms)
  | .select condition yes no =>
      term :: (condition.subterms ++ yes.subterms ++ no.subterms)
  | .hash values | .bytes values => term :: values.flatMap Term.subterms
termination_by sizeOf term

/-- A reference definition with exact structural deduplication. -/
def Term.dagStatsReference (roots : List Term) : Nat × Nat :=
  let nodes := (roots.flatMap Term.subterms).eraseDups
  (nodes.length, nodes.foldl (fun edges term => edges + term.children.length) 0)

/-- The compiled implementation traverses and interns the exact graph once.
Pointer addresses cache traversal of live objects, never equality decisions. -/
unsafe def Term.dagStatsFast (roots : List Term) : Nat × Nat := Id.run do
  let (_, arena) := (roots.mapM TermArena.intern).run ({} : TermArena)
  return (arena.canonical.size, arena.edges)

@[implemented_by Term.dagStatsFast]
def Term.dagStats (roots : List Term) : Nat × Nat :=
  Term.dagStatsReference roots

/-- Exact reference test for typed source bounds against checked SSA facts. -/
def Term.boundsCoveredReference (facts requirements : List (Term × Nat)) : Bool :=
  requirements.all fun (term, maximum) =>
    match term with
    | .constant value => value ≤ maximum
    | _ => facts.any fun (known, bound) => known == term && bound ≤ maximum

/-- Intern both sides in one exact arena, then index the strongest bound for
each canonical term ID. Pointer addresses only avoid rewalking live objects. -/
unsafe def Term.boundsCoveredFast (facts requirements : List (Term × Nat)) : Bool := Id.run do
  let mut arena : TermArena := {}
  let mut strongest : Std.HashMap Nat Nat := {}
  for (term, maximum) in facts do
    let (id, next) := (TermArena.intern term).run arena
    arena := next
    let best := min maximum (strongest.getD id maximum)
    strongest := strongest.insert id best
  for (term, maximum) in requirements do
    match term with
    | .constant value =>
      if value > maximum then return false
    | _ =>
      let (id, next) := (TermArena.intern term).run arena
      arena := next
      match strongest.get? id with
      | some best => if best > maximum then return false
      | none => return false
  return true

@[implemented_by Term.boundsCoveredFast]
def Term.boundsCovered (facts requirements : List (Term × Nat)) : Bool :=
  Term.boundsCoveredReference facts requirements

/-- Share the two arms of a checked conditional swap inside a two-field hash.
The marker belongs to the symbolic checker and never appears in ZKIR. -/
def conditionalSwapHash? : List Term → Option Term
  | [.select condition left right, .select otherCondition otherLeft otherRight] =>
    if condition == otherCondition && left == otherRight && right == otherLeft then
      some (.unary "transient_hash_conditional_swap" (.select condition left right))
    else none
  | _ => none

theorem conditionalSwapHash_shape (terms : List Term) (result : Term)
    (recognized : conditionalSwapHash? terms = some result) :
    ∃ condition left right,
      terms = [.select condition left right, .select condition right left] ∧
        result = .unary "transient_hash_conditional_swap" (.select condition left right) := by
  unfold conditionalSwapHash? at recognized
  split at recognized
  next condition left right otherCondition otherLeft otherRight =>
    split at recognized
    next mirrored =>
      have comparisons : ((condition == otherCondition) = true ∧ (left == otherRight) = true) ∧
          (right == otherLeft) = true := by simpa only [Bool.and_eq_true] using mirrored
      have conditionEq : condition = otherCondition := eq_of_beq comparisons.1.1
      have leftEq : left = otherRight := eq_of_beq comparisons.1.2
      have rightEq : right = otherLeft := eq_of_beq comparisons.2
      cases conditionEq
      cases leftEq
      cases rightEq
      cases recognized
      exact ⟨condition, left, right, rfl, rfl⟩
    next => contradiction
  next => contradiction

abbrev AliasEnvironment := List (String × Term)

structure Normalized where
  term : Term
  bounds : List (Term × Nat) := []
  assertions : List Term := []

private structure NormalizedFabPayload where
  alignment : List String
  operands : List Term
  bounds : List (Term × Nat)
  assertions : List Term

private def requireSourceType (ty : Ty) (term : Term) (bounds : List (Term × Nat)) : Normalized :=
  {term, bounds := match ty with
    | .native => bounds
    | .bool => bounds ++ [(term, 1)]
    | .uint maximum => bounds ++ [(term, maximum)]
    | .bytes _ | .opaqueBytes | .opaqueString | .jubjubScalar | .jubjubPoint | .foreign _ => bounds}

def littleEndian : List Nat → Nat
  | [] => 0
  | first :: rest => first + 256 * littleEndian rest

def packByteTermsRaw : List Term → Term
  | [] => .constant 0
  | [byte] => byte
  | byte :: rest => .binary "add" byte (.binary "mul" (.constant 256) (packByteTermsRaw rest))

def allLiteralZeroTerms : List Term → Bool
  | [] => true
  | .constant 0 :: rest => allLiteralZeroTerms rest
  | _ => false

/-- Fold low-order literal zero runs into one field coefficient and omit zero suffixes. -/
def packByteTermsRecAux (zeroCount : Nat) : List Term → Term
  | [] => .constant 0
  | byte :: rest =>
    if byte == .constant 0 then packByteTermsRecAux (zeroCount + 1) rest
    else
      let suffix := packByteTermsRecAux 0 rest
      let packed := if suffix == .constant 0 then byte
        else .binary "add" byte (.binary "mul" (.constant 256) suffix)
      if zeroCount == 0 then packed
      else .binary "mul" (.constant (256 ^ zeroCount % Field.modulus)) packed

def packByteTermsRec : List Term → Term := packByteTermsRecAux 0

/-- Pack a normalized byte chunk, folding low-order zero runs and zero suffixes. -/
def packByteTerms (values : List Term) : Term :=
  if allLiteralZeroTerms values then .constant 0 else packByteTermsRec values

/-- A selection with equal arms has the arm's exact source term. -/
def selectTerm (condition yes no : Term) : Term :=
  if Term.equal yes no then yes else .select condition yes no

/-- Canonical typed source term for persistent_hash(Bytes32). The operands are
the exact FAB-aligned fields: the high byte, then the packed low 31 bytes. -/
def persistentHash32Term (highByte low31 : Term) : Term :=
  .unary "persistent_hash32" (.bytes [highByte, low31])

/-- A one-element Bytes32 vector has the same FAB alignment as one Bytes32.
Larger vectors bind their element count and ordered aligned field pairs. -/
def persistentHashVector32Term (fields : List (Term × Term)) : Term :=
  match fields with
  | [field] => persistentHash32Term field.1 field.2
  | _ => .unary s!"persistent_hash_vector32:{fields.length}"
      (.hash (fields.flatMap fun (highByte, low31) => [highByte, low31]))

/-- Native persistent-hash consumes one canonical aligned field. -/
def persistentHashNativeTerm (value : Term) : Term :=
  .unary "persistent_hash_native" value

/-- Singleton Native vectors share the existing single-field term. Larger
vectors retain their arity and ordered field terms in the source relation. -/
def persistentHashNativeVectorTerm (values : List Term) : Term :=
  match values with
  | [value] => persistentHashNativeTerm value
  | _ => .unary s!"persistent_hash_native_vector:{values.length}" (.hash values)

def fabHashByteWidth (maximum : Nat) : Nat := Id.run do
  for width in List.range 32 do
    let width := width + 1
    if maximum < 2 ^ (8 * width) then return width
  return 0

private def fabBytes32Pairs : List Term → List (Term × Term)
  | highByte :: low31 :: rest => (highByte, low31) :: fabBytes32Pairs rest
  | _ => []

/-- Distinct algorithms bind the fixed preimage length and ordered FAB chunks. -/
def fixedByteHashTerm (algorithm : String) (length : Nat) (alignedChunks : List Term) : Term :=
  .unary s!"{algorithm}_bytes:{length}" (.hash alignedChunks)

/-- Singleton bytes use the same symbolic meaning as a fixed-byte hash. -/
def fabByteHashTerm (algorithm : String) (alignment : List String) (values : List Term) : Term := Id.run do
  if alignment.isEmpty && values.isEmpty then
    return fixedByteHashTerm algorithm 0 []
  if let [descriptor] := alignment then
    if descriptor.startsWith "bytes:" then
      if let some width := (descriptor.drop 6).toNat? then
        if width ≤ maxByteOperationLength && values.length == bytesChunkCount width then
          return fixedByteHashTerm algorithm width values
  return .unary (algorithm ++ "_fab:" ++ String.intercalate "," alignment) (.hash values)

/-- Homogeneous FAB roots share the existing native meaning for their canonical
single/vector encodings. Mixed layouts retain their explicit alignment tag. -/
def persistentHashFabTerm (alignment : List String) (values : List Term) : Term := Id.run do
  if alignment.isEmpty && values.isEmpty then
    return fixedByteHashTerm "persistent_hash" 0 []
  if !alignment.isEmpty && alignment.length == values.length && alignment.all (· == "field") then
    return persistentHashNativeVectorTerm values
  if !alignment.isEmpty && alignment.length * 2 == values.length &&
      alignment.all (· == "bytes:32") then
    return persistentHashVector32Term (fabBytes32Pairs values)
  if let [descriptor] := alignment then
    if descriptor.startsWith "bytes:" then
      if let some width := (descriptor.drop 6).toNat? then
        if width != 32 && width ≤ maxByteOperationLength &&
            values.length == bytesChunkCount width then
          return fixedByteHashTerm "persistent_hash" width values
  return .unary ("persistent_hash_fab:" ++ String.intercalate "," alignment) (.hash values)

/-- Foreign values retain their kind and canonical Encode representation. -/
def foreignConstantTerm (kind : Foreign.Kind) (encoding : List Nat) : Term :=
  .unary ("foreign_constant:" ++ kind.nativeName) (.hash (encoding.map Term.constant))

def foreignEncodedFieldTerm (kind : Foreign.Kind) (value : Term) (index : Nat) : Term :=
  .unary s!"foreign_encode:{kind.nativeName}:{index}" value

/-- Encode uses the kind's low radix; Secp points append an identity flag. -/
def foreignEncodedFieldMaximum (kind : Foreign.Kind) (index : Nat) : Nat :=
  if kind.encodedFieldCount == 5 && index == 4 then 1
  else if index % 2 == 0 then kind.lowRadix - 1 else Foreign.highRadix - 1

private def fabCurveNativeTerms (type : Ty) (value : Term) :
    Except String (List Term × List (Term × Nat)) := do
  match type with
  | .jubjubScalar =>
    let field := Term.unary "jubjub_scalar_to_native" value
    pure ([field], [(field, Jubjub.scalarOrder - 1)])
  | .jubjubPoint =>
    pure ([Term.unary "jubjub_x" value, Term.unary "jubjub_y" value], [])
  | .foreign kind =>
    let fields := (List.range kind.encodedFieldCount).map fun index =>
      foreignEncodedFieldTerm kind value index
    pure (fields, fields.zipIdx.map fun (field, index) =>
      (field, foreignEncodedFieldMaximum kind index))
  | _ => throw "unsupported mixed FAB curve value type"

def coordinateExtractionRequiresNonidentity : Foreign.Curve → Bool
  | .secp256k1 | .secp256r1 => true
  | .curve25519 => false

def foreignUnaryTerm (opcode : String) (kind : Foreign.Kind) (value : Term) : Term :=
  .unary s!"foreign_{opcode}:{kind.nativeName}" value

def foreignBinaryTerm (opcode : String) (kind : Foreign.Kind) (left right : Term) : Term :=
  .binary s!"foreign_{opcode}:{kind.nativeName}" left right

def foreignZeroTerm (kind : Foreign.Kind) : Term :=
  foreignConstantTerm kind (match kind with
    | .point curve => Foreign.identityEncoding curve
    | _ => (Foreign.encodeField kind 0).toOption.getD [])

def foreignNonzeroTerm (kind : Foreign.Kind) (value : Term) : Term :=
  .unary "not" (.binary "test_eq" value (foreignZeroTerm kind))

def foreignFromBytesTerm (kind : Foreign.Kind) (length : Nat) (value : Term) : Term :=
  .unary s!"foreign_from_bytes:{kind.nativeName}:{length}" value

/-- Canonical source term for the native decoder's Native and JubjubScalar
targets. Keep the Bytes32 marker stable for existing source expressions. -/
def typedScalarFromBytesTerm (target : Ty) (length : Nat) (value : Term) : Except String (Term × Nat) := do
  unless length ≤ maxByteOperationLength do throw "byte string length exceeds the source bound"
  match target with
  | .native =>
    if length == 0 then pure (.constant 0, Field.modulus - 1)
    else pure (.unary (if length == 32 then "from_bytes32_native" else s!"from_bytes_native:{length}") value,
      Field.modulus - 1)
  | .jubjubScalar =>
    if length == 0 then
      pure (.unary "jubjub_scalar_from_native" (.constant 0), Jubjub.scalarOrder - 1)
    else pure (.unary (if length == 32 then "from_bytes32_jubjub_scalar"
      else s!"from_bytes_jubjub_scalar:{length}") value, Jubjub.scalarOrder - 1)
  | _ => throw "fromBytes supports only Native and JubjubScalar"

/-- The native overload hashes the complete ordered Native preimage to Jubjub. -/
def hashToCurveTerm (values : List Term) : Term :=
  .unary "hash_to_curve_jubjub" (.hash values)

/-- Each lane keeps the same ordered triple and a distinct symbolic identity.
The hash node is a structural tuple marker here, not transient_hash semantics. -/
def poseidonPermutationV1LaneTerm (lane : Fin 3) (values : List Term) : Term :=
  .unary s!"poseidon_permutation_v1_lane_{lane.val}" (.hash values)

/-- Modern Encode output chunk terms. Index 0 is low31 and index 1 is highByte. -/
def encodedHashChunkTerm (digest : Term) (index : Nat) : Term :=
  .unary (if index == 0 then "encode_bytes32_low31" else "encode_bytes32_highByte") digest

private def bytesFieldTerms (terms : List Term) (index : Nat) : Except String (List Term) := do
  if terms.length != 32 then throw "Bytes32 source term has wrong byte count"
  match index with
  | 0 => pure (terms.drop 31)
  | 1 => pure (terms.take 31)
  | _ => throw "Bytes32 field chunk index is out of range"

private def opaqueBytes32Value : Term → Bool
  | .unary opcode _ => opcode == "persistent_hash32" || opcode == "persistent_hash_native" ||
      opcode.startsWith "keccak256_fab:" ||
      opcode.startsWith "persistent_hash_vector32:" || opcode.startsWith "persistent_hash_native_vector:" ||
      opcode.startsWith "persistent_hash_fab:" || opcode.startsWith "sha512_fab:" ||
      opcode.startsWith "to_bytes32_" || opcode.startsWith "from_bytes32_" ||
      opcode == "bytes32_from_chunks" || opcode == "reverse_bytes32"
      || opcode.startsWith "bytes_from_chunks:" || opcode.startsWith "reverse_bytes:"
      || opcode.startsWith "slice_bytes:"
      || opcode.startsWith "persistent_hash_bytes:" || opcode.startsWith "sha512_bytes:"
      || opcode.startsWith "keccak256_bytes:"
      || opcode.startsWith "foreign_to_bytes:"
  | .binary opcode _ _ => opcode.startsWith "concat_bytes:"
  | _ => false

private def splitBytes32Fields : Term → Except String (Term × Term)
  | .unary "bytes32_from_chunks" (.hash [low31, highByte]) =>
    pure (highByte, low31)
  | .bytes terms => do
    unless terms.length == 32 do throw "Bytes32 source term has wrong byte count"
    let some highByte := terms[31]? | throw "Bytes32 source term has no high byte"
    let low31 ← bytesFieldTerms terms 1
    pure (highByte, packByteTerms low31)
  | .select condition yes no => do
    let (yesHigh, yesLow) ← splitBytes32Fields yes
    let (noHigh, noLow) ← splitBytes32Fields no
    pure (selectTerm condition yesHigh noHigh, selectTerm condition yesLow noLow)
  | term =>
    if opaqueBytes32Value term then
      pure (encodedHashChunkTerm term 1, encodedHashChunkTerm term 0)
    else .error "Bytes32 normalization lost byte identity"

private def alignedBytes32Fields (value : Normalized) : Except String (Term × Term) := do
  splitBytes32Fields value.term

private def alignedBytes32Value (value : Expr (.bytes 32))
    (normalized : Normalized) : Except String (Term × Term) := do
  match value with
  | .bytes32Literal values =>
    if values.length == 32 && values.all (· ≤ 255) then
      pure (.constant values[31]!, .constant (littleEndian (values.take 31)))
    else alignedBytes32Fields normalized
  | _ => alignedBytes32Fields normalized

/-- A fixed byte projection after reconstructing canonical Bytes32 chunks. -/
def bytes32ByteAtTerm (bytes : Term) (index : Nat) : Term :=
  .unary s!"bytes32_byte_at:{index}" bytes

/-- Reversal preserves the typed byte sequence rather than reversing its field chunks. -/
def reverseBytes32Term (bytes : Term) : Term :=
  .unary "reverse_bytes32" bytes

def encodedBytesChunkTerm (length : Nat) (bytes : Term) (index : Nat) : Term :=
  if length == 32 then encodedHashChunkTerm bytes index
  else .unary s!"encode_bytes:{length}:{index}" bytes

/-- Low-to-high canonical chunks, with legacy Bytes32 term identities retained. -/
def bytesChunksTerm (length : Nat) : Term → Except String (List Term)
  | .bytes terms => do
    unless terms.length == length do throw "byte source term has wrong length"
    pure ((List.range (bytesChunkCount length)).map fun index =>
      packByteTerms ((terms.drop (index * 31)).take 31))
  | .select condition yes no => do
    let yes ← bytesChunksTerm length yes
    let no ← bytesChunksTerm length no
    pure ((yes.zip no).map fun (a, b) => selectTerm condition a b)
  | .unary "bytes32_from_chunks" (.hash [low31, highByte]) => do
    unless length == 32 do throw "byte source term has wrong length"
    pure [low31, highByte]
  | .unary opcode (.hash chunks) =>
    if opcode == s!"bytes_from_chunks:{length}" then do
      unless chunks.length == bytesChunkCount length do
        throw "byte source chunk count does not match its length"
      pure chunks
    else
      let term := .unary opcode (.hash chunks)
      if opaqueBytes32Value term then
        pure ((List.range (bytesChunkCount length)).map (encodedBytesChunkTerm length term))
      else .error "byte normalization lost byte identity"
  | term =>
    if opaqueBytes32Value term then
      pure ((List.range (bytesChunkCount length)).map (encodedBytesChunkTerm length term))
    else .error "byte normalization lost byte identity"

def reassembledBytes32? : List Term → Option Term
  | [.unary "encode_bytes32_low31" lowSource, .unary "encode_bytes32_highByte" highSource] =>
    if lowSource == highSource then some lowSource else none
  | _ => none

def bytesFromChunksTerm (length : Nat) (chunks : List Term) : Term :=
  if length == 0 then .bytes []
  else if length == 32 then
    (reassembledBytes32? chunks).getD (.unary "bytes32_from_chunks" (.hash chunks))
  else .unary s!"bytes_from_chunks:{length}" (.hash chunks)

def bytesFromChunksTerm32 (low31 highByte : Term) : Term :=
  bytesFromChunksTerm 32 [low31, highByte]

def reverseBytesTerm (length : Nat) (bytes : Term) : Term :=
  if length == 32 then reverseBytes32Term bytes else .unary s!"reverse_bytes:{length}" bytes

def sliceBytesTerm (length start end_ : Nat) (bytes : Term) : Term :=
  .unary s!"slice_bytes:{length}:{start}:{end_}" bytes

def concatBytesTerm (leftLength rightLength : Nat) (left right : Term) : Term :=
  .binary s!"concat_bytes:{leftLength}:{rightLength}" left right

def bytesByteAtTerm (length : Nat) (bytes : Term) (index : Nat) : Term :=
  if length == 32 then bytes32ByteAtTerm bytes index
  else .unary s!"bytes_byte_at:{length}:{index}" bytes

/-- A Native widened from an unsigned value bounded to one byte has 31 zero high bytes. -/
def isWidenedByte : Expr ty → Bool
  | .cast (source := .uint maximum) .native _ => maximum ≤ 255
  | _ => false

/-- Recognize only a source Native literal equal to zero. -/
def isLiteralNativeZero : Expr .native → Bool
  | .native 0 => true
  | _ => false

theorem isLiteralNativeZero_eq_true_iff (expression : Expr .native) :
    isLiteralNativeZero expression = true ↔ expression = .native 0 := by
  cases expression
  case native value => cases value <;> simp [isLiteralNativeZero]
  all_goals simp [isLiteralNativeZero]

/-- Recognize only a zero literal at its declared UInt width. -/
def isLiteralUIntZero {maximum : Nat} : Expr (.uint maximum) → Bool
  | .uint _ 0 => true
  | _ => false

theorem isLiteralUIntZero_eq_true_iff {maximum : Nat}
    (expression : Expr (.uint maximum)) :
    isLiteralUIntZero expression = true ↔ expression = .uint maximum 0 := by
  cases expression
  case uint value => cases value <;> simp [isLiteralUIntZero]
  all_goals simp [isLiteralUIntZero]

/-- Typed Bool constants and bridges stay distinct from Native field values. -/
def typedBoolConstantTerm (value : Nat) : Term := .unary "bool_constant" (.constant value)

def nativeToBoolTerm (value : Term) : Term := .unary "native_to_bool" value

def boolToNativeTerm (value : Term) : Term := .unary "bool_to_native" value

def typedBoolGateTerm (opcode : String) (values : List Term) : Term :=
  .unary ("typed_bool_" ++ opcode) (.hash values)

private def normalizeBoolGate (opcode : String) (left right : Normalized)
    (notOperand : Option Term := none) : Normalized :=
  let term := match notOperand with
    | some value => .unary "not" value
    | none => boolToNativeTerm (typedBoolGateTerm opcode
      [nativeToBoolTerm left.term, nativeToBoolTerm right.term])
  {term, bounds := left.bounds ++ right.bounds ++ [(term, 1)],
    assertions := left.assertions ++ right.assertions}

private def normalizeForeignUnary (op : Foreign.UnaryOp) (value : Normalized) : Normalized :=
  let code := match op with
    | .neg _ => "neg" | .inv _ => "inv" | .mulGenerator _ => "mulGenerator"
    | .x _ => "x" | .y _ => "y"
  let partialAssertions := match op with
    | .inv _ => [foreignNonzeroTerm op.inputKind value.term]
    | .x curve | .y curve =>
      if coordinateExtractionRequiresNonidentity curve then
        [foreignNonzeroTerm op.inputKind value.term]
      else []
    | _ => []
  {value with
    term := foreignUnaryTerm code op.inputKind value.term
    assertions := value.assertions ++ partialAssertions
  }

private def normalizeForeignBinary (op : Foreign.BinaryOp) (left right : Normalized) : Normalized :=
  let term := match op with
    | .add kind => foreignBinaryTerm "add" kind left.term right.term
    | .sub kind => foreignBinaryTerm "add" kind left.term (foreignUnaryTerm "neg" kind right.term)
    | .mul field => foreignBinaryTerm "mul" field.kind left.term right.term
    | .ecMul curve => foreignBinaryTerm "ecMul" (.point curve) left.term right.term
    | .fromCoordinates curve => foreignBinaryTerm "fromCoordinates" (.base curve) left.term right.term
  let partialAssertions := match op with
    | .fromCoordinates curve => [
        .binary "test_eq" left.term (foreignUnaryTerm "x" (.point curve) term),
        .binary "test_eq" right.term (foreignUnaryTerm "y" (.point curve) term)]
    | _ => []
  {
    term
    bounds := left.bounds ++ right.bounds
    assertions := left.assertions ++ right.assertions ++ partialAssertions
  }

private def normalizeReverseBytes (length : Nat) (normalized : Normalized) : Except String Normalized := do
  let chunks ← bytesChunksTerm length normalized.term
  let term := if length == 0 then Term.bytes [] else
    reverseBytesTerm length (bytesFromChunksTerm length chunks)
  pure {normalized with term}

private def normalizeBytesAt (length index : Nat) (normalized : Normalized) :
    Except String Normalized := do
  unless index < length do throw "byte index is out of range"
  match normalized.term with
  | .bytes terms => do
    unless terms.length == length do throw "byte source term has wrong length"
    let some term := terms[index]? | throw "byte index is out of range"
    pure {
      term := term
      bounds := normalized.bounds ++ [(term, 255)]
      assertions := normalized.assertions
    }
  | term => do
    let chunks ← bytesChunksTerm length term
    let reconstructed := bytesFromChunksTerm length chunks
    let byte := bytesByteAtTerm length reconstructed index
    pure {
      term := byte
      bounds := normalized.bounds ++ [(byte, 255)]
      assertions := normalized.assertions
    }

private def arithmetic (ty : Ty) (opcode : String) (left right : Normalized) : Normalized :=
  {requireSourceType ty (.binary opcode left.term right.term) (left.bounds ++ right.bounds) with assertions := left.assertions ++ right.assertions}

/-- Fold literal Native zero from additions while retaining every child
constraint, including constraints attached to the folded operand. -/
def normalizeNativeAdd (leftSource rightSource : Expr .native)
    (left right : Normalized) : Normalized :=
  {
    term := if isLiteralNativeZero leftSource then right.term
      else if isLiteralNativeZero rightSource then left.term
      else .binary "add" left.term right.term
    bounds := left.bounds ++ right.bounds
    assertions := left.assertions ++ right.assertions
  }

/-- Fold a literal UInt zero while retaining both child requirements and the
result's declared unsigned bound. -/
def normalizeUIntAdd {m n : Nat} (leftSource : Expr (.uint m))
    (rightSource : Expr (.uint n)) (left right : Normalized) : Normalized :=
  let term := if isLiteralUIntZero leftSource then right.term
    else if isLiteralUIntZero rightSource then left.term
    else .binary "add" left.term right.term
  {requireSourceType (.uint (m + n)) term (left.bounds ++ right.bounds) with
    assertions := left.assertions ++ right.assertions}

private def subtraction (ty : Ty) (left right : Normalized) : Normalized :=
  {requireSourceType ty (.binary "add" left.term (.unary "neg" right.term)) (left.bounds ++ right.bounds) with assertions := left.assertions ++ right.assertions}

/-- Public reduction equations for proof modules. The producer uses the same helpers. -/
theorem requireSourceType_eq (ty : Ty) (term : Term) (bounds : List (Term × Nat)) :
    requireSourceType ty term bounds =
      {term, bounds := match ty with
        | .native => bounds
        | .bool => bounds ++ [(term, 1)]
        | .uint maximum => bounds ++ [(term, maximum)]
        | .bytes _ | .opaqueBytes | .opaqueString | .jubjubScalar | .jubjubPoint | .foreign _ => bounds} := rfl

theorem arithmetic_eq (ty : Ty) (opcode : String) (left right : Normalized) :
    arithmetic ty opcode left right =
      {requireSourceType ty (.binary opcode left.term right.term) (left.bounds ++ right.bounds)
        with assertions := left.assertions ++ right.assertions} := rfl

theorem subtraction_eq (ty : Ty) (left right : Normalized) :
    subtraction ty left right =
      {requireSourceType ty (.binary "add" left.term (.unary "neg" right.term))
        (left.bounds ++ right.bounds) with assertions := left.assertions ++ right.assertions} := rfl

private def alignedFabPayload (fields : List (String × Types.Layout))
    (values : List (Sigma Expr × Normalized)) : Except String NormalizedFabPayload := do
  let mut alignment := []
  let mut operands := []
  let mut bounds := []
  let mut assertions := []
  for (field, source, normalized) in fields.zip values do
    alignment := alignment ++ (← Noctium.fabHashLayoutAtoms field.2)
    let (aligned, curveBounds) ← match field.2 with
      | .bytes 32 .byteField => do
        let (highByte, low31) ← match source with
          | ⟨.bytes 32, expression⟩ => alignedBytes32Value expression normalized
          | _ => throw "Bytes32 FAB source type disagrees with its checked layout"
        pure ([highByte, low31], [])
      | .bytes length .byteField =>
        pure ((← bytesChunksTerm length normalized.term).reverse, [])
      | .scalar .nativeField | .scalar .booleanField
      | .scalar (.boundedUnsignedField _) | .enumeration _ (.enumTagField _) _ 0 _ _ =>
        pure ([normalized.term], [])
      | .curve type => fabCurveNativeTerms type normalized.term
      | _ => throw "unsupported mixed FAB field layout"
    operands := operands ++ aligned
    bounds := bounds ++ normalized.bounds ++ curveBounds
    assertions := assertions ++ normalized.assertions
  pure (NormalizedFabPayload.mk alignment operands bounds assertions)

mutual
def normalize (env : AliasEnvironment) : (value : Expr ty) → Except String Normalized
  | .native value => pure {term := .constant value}
  | .opaqueBytesEmpty | .opaqueStringEmpty => pure {term := .constant 0}
  | .opaqueBytesProjection value => normalize env value
  | .opaqueStringProjection value => normalize env value
  | .bool value => pure (requireSourceType .bool (.constant (if value then 1 else 0)) [])
  | .uint maximum value => pure (requireSourceType (.uint maximum) (.constant value) [])
  | .foreignUnary op value => do
    pure (normalizeForeignUnary op (← normalize env value))
  | .foreignBinary op left right => do
    let left ← normalize env left
    let right ← normalize env right
    pure (normalizeForeignBinary op left right)
  | .foreignToBytes (kind := kind) value => do
    let normalized ← normalize env value
    pure {normalized with term := foreignUnaryTerm "to_bytes" kind normalized.term}
  | .foreignFromBytes (length := length) kind value => do
    let normalized ← normalize env value
    unless length ≤ maxByteOperationLength do throw "foreign byte input exceeds source bound"
    if let .point _ := kind then
      unless length == kind.byteLength do throw "foreign point decoding requires the curve's exact byte length"
    let chunks ← bytesChunksTerm length normalized.term
    if length == 0 then return {normalized with term := foreignZeroTerm kind}
    let term := foreignFromBytesTerm kind length (bytesFromChunksTerm length chunks)
    let roundtrip := foreignUnaryTerm "to_bytes" kind term
    let partialAssertions := match kind with
      | .point _ => (chunks.zipIdx).map fun (chunk, index) =>
          Term.binary "test_eq" chunk (encodedBytesChunkTerm kind.byteLength roundtrip index)
      | _ => []
    pure {
      term
      bounds := normalized.bounds
      assertions := normalized.assertions ++ partialAssertions
    }
  | .foreignBase curve value => do
    pure {term := foreignConstantTerm (.base curve) (← Foreign.encodeField (.base curve) value)}
  | .foreignScalar curve value => do
    pure {term := foreignConstantTerm (.scalar curve) (← Foreign.encodeField (.scalar curve) value)}
  | .foreignPoint curve value => do
    pure {term := foreignConstantTerm (.point curve) (← Foreign.encodePoint curve value)}
  | .foreignEncodedField (kind := kind) value index => do
    unless index < kind.encodedFieldCount do throw "foreign encoding projection index is out of range"
    let normalized ← normalize env value
    let term := foreignEncodedFieldTerm kind normalized.term index
    pure {
      term
      bounds := normalized.bounds ++ [(term, foreignEncodedFieldMaximum kind index)]
      assertions := normalized.assertions
    }
  | .bytes32Literal values => pure {term := .bytes (values.map Term.constant)}
  | .bytesLiteral _ values => pure {term := .bytes (values.map Term.constant)}
  | .bytesField (length := length) value index => do
    let normalized ← normalize env value
    unless index < bytesChunkCount length do throw "byte field chunk index is out of range"
    let term ← match normalized.term with
      | .bytes terms => do
        unless terms.length == length do throw "byte source term has wrong length"
        pure (packByteTerms ((terms.drop ((bytesChunkCount length - 1 - index) * 31)).take 31))
      | other => do
        let chunks ← bytesChunksTerm length other
        let some chunk := chunks.reverse[index]? | throw "byte field chunk index is out of range"
        pure chunk
    pure {term, bounds := normalized.bounds, assertions := normalized.assertions}
  | .bytesAt (length := 32) (.reverseBytes32 value) index => do
    let normalized ← normalize env value
    unless index < 32 do throw "byte index is out of range"
    normalizeBytesAt 32 (31 - index) normalized
  | .bytesAt (length := length) value index => do
    let normalized ← normalize env value
    normalizeBytesAt length index normalized
  | .reverseBytes (length := length) value => do
    let normalized ← normalize env value
    normalizeReverseBytes length normalized
  | .sliceBytes (length := length) value start end_ => do
    let normalized ← normalize env value
    unless start ≤ end_ && end_ ≤ length do throw "byte slice is out of range"
    let term ← if start == end_ then pure (Term.bytes []) else
      match normalized.term with
      | .bytes bytes => do
        unless bytes.length == length do throw "byte source term has wrong length"
        pure (.bytes ((bytes.drop start).take (end_ - start)))
      | packed => do
        let chunks ← bytesChunksTerm length packed
        pure (sliceBytesTerm length start end_ (bytesFromChunksTerm length chunks))
    pure {normalized with term}
  | .concatBytes (leftLength := leftLength) (rightLength := rightLength) left right => do
    let left ← normalize env left
    let right ← normalize env right
    let term ← match left.term, right.term with
      | .bytes leftBytes, .bytes rightBytes => do
        unless leftBytes.length == leftLength && rightBytes.length == rightLength do
          throw "byte source term has wrong length"
        pure (.bytes (leftBytes ++ rightBytes))
      | _, _ => do
        let leftChunks ← bytesChunksTerm leftLength left.term
        let rightChunks ← bytesChunksTerm rightLength right.term
        pure (if leftLength == 0 then right.term else if rightLength == 0 then left.term else
          if leftLength % 31 == 0 then
            bytesFromChunksTerm (leftLength + rightLength) (leftChunks ++ rightChunks)
          else
            concatBytesTerm leftLength rightLength
              (bytesFromChunksTerm leftLength leftChunks) (bytesFromChunksTerm rightLength rightChunks))
    pure {term, bounds := left.bounds ++ right.bounds, assertions := left.assertions ++ right.assertions}
  | .sha256 (length := length) value => do
    let normalized ← normalize env value
    let term ← if length == 32 then do
      let (highByte, low31) ← alignedBytes32Fields normalized
      pure (persistentHash32Term highByte low31)
    else do
      let chunks ← bytesChunksTerm length normalized.term
      pure (fixedByteHashTerm "persistent_hash" length chunks.reverse)
    pure {normalized with term}
  | .sha512 (length := length) value => do
    let normalized ← normalize env value
    let chunks ← bytesChunksTerm length normalized.term
    pure {normalized with term := fixedByteHashTerm "sha512" length chunks.reverse}
  | .sha512Fab compositeEnv compositeType values => do
    let compiled ← validateFabHashLayout compositeEnv compositeType values
    let fields ← fabHashLayoutFields compiled
    let normalizedValues ← normalizeFabValues env values
    let payload ← alignedFabPayload fields normalizedValues
    let {alignment, operands, bounds, assertions} := payload
    pure (Normalized.mk (fabByteHashTerm "sha512" alignment operands) bounds assertions)
  | .keccak256Fab compositeEnv compositeType values => do
    let compiled ← validateFabHashLayout compositeEnv compositeType values
    let fields ← fabHashLayoutFields compiled
    let normalizedValues ← normalizeFabValues env values
    let payload ← alignedFabPayload fields normalizedValues
    let {alignment, operands, bounds, assertions} := payload
    pure (Normalized.mk (fabByteHashTerm "keccak256" alignment operands) bounds assertions)
  | .keccak256 (length := length) value => do
    let normalized ← normalize env value
    let chunks ← bytesChunksTerm length normalized.term
    pure {normalized with term := fixedByteHashTerm "keccak256" length chunks.reverse}
  | .keccak256Secp256k1Point value => do
    let normalized ← normalize env value
    let kind := Foreign.Kind.point .secp256k1
    let alignment ← fabHashLayoutAtoms (.curve (.foreign kind))
    let operands := (List.range kind.encodedFieldCount).map (foreignEncodedFieldTerm kind normalized.term)
    pure {normalized with term := fabByteHashTerm "keccak256" alignment operands}
  | .persistentHash32 value => do
    let normalized ← normalize env value
    let (highByte, low31) ← alignedBytes32Value value normalized
    let term := persistentHash32Term highByte low31
    pure {term, bounds := normalized.bounds, assertions := normalized.assertions}
  | .persistentHashVector32 values => do
    let normalized ← values.mapM (normalize env)
    let fields ← values.zip normalized |>.mapM fun (value, item) =>
      alignedBytes32Value value item
    let term := persistentHashVector32Term fields
    let bounds := (normalized.map (fun item => item.bounds)).flatten
    let assertions := (normalized.map (fun item => item.assertions)).flatten
    pure {term, bounds, assertions}
  | .persistentHashNative value => do
    let normalized ← normalize env value
    let term := persistentHashNativeTerm normalized.term
    pure {term := term, bounds := normalized.bounds, assertions := normalized.assertions}
  | .persistentHashNativeVector values => do
    unless values.length ≥ 1 && values.length ≤ 32 do
      throw "Native persistent-hash vector must contain 1 to 32 fields"
    let normalized ← values.mapM (normalize env)
    let term := persistentHashNativeVectorTerm (normalized.map (·.term))
    let bounds := (normalized.map (fun item => item.bounds)).flatten
    let assertions := (normalized.map (fun item => item.assertions)).flatten
    pure {term, bounds, assertions}
  | .persistentHashFab compositeEnv compositeType values => do
    let compiled ← validateFabHashLayout compositeEnv compositeType values
    let fields ← fabHashLayoutFields compiled
    let normalizedValues ← normalizeFabValues env values
    let payload ← alignedFabPayload fields normalizedValues
    let {alignment, operands, bounds, assertions} := payload
    let term := persistentHashFabTerm alignment operands
    pure (Normalized.mk term bounds assertions)
  | .hashToCurveFab compositeEnv compositeType values => do
    let compiled ← validateFabHashLayout compositeEnv compositeType values
    let fields ← fabHashLayoutFields compiled
    let normalizedValues ← normalizeFabValues env values
    let payload ← alignedFabPayload fields normalizedValues
    unless payload.operands.length ≤ Types.maxCryptoOperands do
      throw "hashToCurveFab exceeds the source field-vector bound"
    pure (Normalized.mk (hashToCurveTerm payload.operands) payload.bounds payload.assertions)
  | .persistentCommitFab compositeEnv compositeType opening values => do
    let compiled ← validateFabCommitLayout compositeEnv compositeType values
    let fields ← fabCommitHashLayoutFields compiled
    unless fabHashEncodedFieldCount fields + 2 ≤ fabHashNativeOperandLimit do
      throw "mixed FAB persistent commitment exceeds the native operand-vector budget"
    let normalizedOpening ← normalize env opening
    let (highByte, low31) ← alignedBytes32Value opening normalizedOpening
    let normalizedValues ← normalizeFabValues env values
    let payload ← alignedFabPayload fields normalizedValues
    let {alignment := payloadAlignment, operands := payloadOperands, bounds := payloadBounds, assertions := payloadAssertions} := payload
    let alignment := "bytes:32" :: payloadAlignment
    let operands := [highByte, low31] ++ payloadOperands
    let term := persistentHashFabTerm alignment operands
    pure (Normalized.mk term (normalizedOpening.bounds ++ payloadBounds)
      (normalizedOpening.assertions ++ payloadAssertions))
  | .transientCommitFab compositeEnv compositeType opening values => do
    let compiled ← validateFabCommitLayout compositeEnv compositeType values
    let fields ← fabCommitHashLayoutFields compiled
    unless fabHashEncodedFieldCount fields + 1 ≤ Types.maxCryptoOperands do
      throw "mixed FAB transient commitment exceeds the native field-vector budget"
    let opening ← normalize env opening
    let normalizedValues ← normalizeFabValues env values
    let payload ← alignedFabPayload fields normalizedValues
    let {alignment := _, operands, bounds, assertions} := payload
    let terms := opening.term :: operands
    pure (Normalized.mk ((conditionalSwapHash? terms).getD (.hash terms))
      (opening.bounds ++ bounds) (opening.assertions ++ assertions))
  | .transientHashFab compositeEnv compositeType values => do
    let fields ← validateTransientFabHashFields compositeEnv compositeType values
    let normalizedValues ← normalizeFabValues env values
    let payload ← alignedFabPayload fields normalizedValues
    let terms := payload.operands
    pure (Normalized.mk ((conditionalSwapHash? terms).getD (.hash terms))
      payload.bounds payload.assertions)
  | .reverseBytes32 value => do
    let normalized ← normalize env value
    normalizeReverseBytes 32 normalized
  | .toBytes32 (source := source) value => do
    let normalized ← normalize env value
    if isWidenedByte value then
      return {normalized with term := .bytes (normalized.term :: List.replicate 31 (.constant 0))}
    let opcode := match source with
      | .native => "to_bytes32_native"
      | .jubjubScalar => "to_bytes32_jubjub_scalar"
      | .jubjubPoint => "to_bytes32_jubjub_point"
      | _ => "to_bytes32_unsupported"
    pure (Normalized.mk (.unary opcode normalized.term) normalized.bounds normalized.assertions)
  | .fromBytes32 (target := target) value => do
    let normalized ← normalize env value
    let (highByte, low31) ← alignedBytes32Fields normalized
    let rawBytes := bytesFromChunksTerm32 low31 highByte
    let (term, maximum?, assertions) ← match target with
      | .native => do
        let (term, maximum) ← typedScalarFromBytesTerm .native 32 rawBytes
        pure (term, some maximum, normalized.assertions)
      | .jubjubScalar => do
        let (term, maximum) ← typedScalarFromBytesTerm .jubjubScalar 32 rawBytes
        pure (term, some maximum, normalized.assertions)
      | .jubjubPoint => do
        let point := Term.unary "from_bytes32_jubjub_point" rawBytes
        let encoded := Term.unary "to_bytes32_jubjub_point" point
        let (encodedHigh, encodedLow) ← splitBytes32Fields encoded
        pure (point, none,
          normalized.assertions ++ [
            .binary "test_eq" highByte encodedHigh,
            .binary "test_eq" low31 encodedLow])
      | _ => throw "fromBytes32 supports only Native, JubjubScalar and JubjubPoint"
    let bounds := normalized.bounds ++ (maximum?.toList.map fun maximum => (term, maximum))
    pure {term, bounds, assertions}
  | .fromBytes (target := target) (length := length) value => do
    let normalized ← normalize env value
    let chunks ← bytesChunksTerm length normalized.term
    let bytes := bytesFromChunksTerm length chunks
    let (term, maximum) ← typedScalarFromBytesTerm target length bytes
    pure {term, bounds := normalized.bounds ++ [(term, maximum)], assertions := normalized.assertions}
  | .jubjubScalarFromNative value => do
    let normalized ← normalize env value
    let term : Term := .unary "jubjub_scalar_from_native" normalized.term
    pure {term, bounds := normalized.bounds, assertions := normalized.assertions}
  | .jubjubScalarToNative value => do
    let normalized ← normalize env value
    let term : Term := .unary "jubjub_scalar_to_native" normalized.term
    pure {term, bounds := normalized.bounds, assertions := normalized.assertions}
  | .hashToCurve values => do
    unless values.length ≤ Types.maxCryptoOperands do
      throw "hashToCurve exceeds the source field-vector bound"
    let normalized ← values.mapM (normalize env)
    pure {
      term := hashToCurveTerm (normalized.map (·.term))
      bounds := (normalized.map (·.bounds)).flatten
      assertions := (normalized.map (·.assertions)).flatten
    }
  | .transientHash values => do
    unless values.length ≤ transientHashInputLimit values do
      throw "transientHash exceeds the source field-vector bound"
    let normalized ← values.mapM (normalize env)
    let terms := normalized.map (·.term)
    pure {
      term := (conditionalSwapHash? terms).getD (.hash terms)
      bounds := (normalized.map (·.bounds)).flatten
      assertions := (normalized.map (·.assertions)).flatten
    }
  | .jubjubMulGenerator scalar => do
    let normalized ← normalize env scalar
    let term : Term := .unary "ec_mul_generator_jubjub" normalized.term
    pure {term, bounds := normalized.bounds, assertions := normalized.assertions}
  | .jubjubMul point scalar => do
    let point ← normalize env point
    let scalar ← normalize env scalar
    let term : Term := .binary "ec_mul_jubjub" point.term scalar.term
    pure (Normalized.mk term (point.bounds ++ scalar.bounds)
      (point.assertions ++ scalar.assertions))
  | .jubjubAdd left right => do
    let left ← normalize env left
    let right ← normalize env right
    let term : Term := .binary "add_jubjub_point" left.term right.term
    pure (Normalized.mk term (left.bounds ++ right.bounds)
      (left.assertions ++ right.assertions))
  | .jubjubNeg point => do
    let point ← normalize env point
    let term : Term := .unary "neg_jubjub_point" point.term
    pure {term, bounds := point.bounds, assertions := point.assertions}
  | .jubjubCoordinate point index => do
    let point ← normalize env point
    let term : Term := .unary (if index == 0 then "jubjub_x" else "jubjub_y") point.term
    pure {term, bounds := point.bounds, assertions := point.assertions}
  | .jubjubFromCoordinates x y => do
    let x ← normalize env x
    let y ← normalize env y
    let term : Term := .binary "from_coordinates_jubjub" x.term y.term
    pure (Normalized.mk term (x.bounds ++ y.bounds) (x.assertions ++ y.assertions))
  | .ref name => do
    let some term := env.lookup name | throw s!"unbound native source symbol '{name}'"
    pure (requireSourceType ty term [])
  | .boolAnd left right => do
    pure (normalizeBoolGate "and" (← normalize env left) (← normalize env right))
  | .boolOr left right => do
    pure (normalizeBoolGate "or" (← normalize env left) (← normalize env right))
  | .boolXor left right => do
    let leftNormalized ← normalize env left
    let rightNormalized ← normalize env right
    let notOperand := match left, right with
      | .bool true, _ => some rightNormalized.term
      | _, .bool true => some leftNormalized.term
      | _, _ => none
    pure (normalizeBoolGate "xor" leftNormalized rightNormalized notOperand)
  | .add left right => do
    let leftNormalized ← normalize env left
    let rightNormalized ← normalize env right
    pure (normalizeNativeAdd left right leftNormalized rightNormalized)
  | .mul left right => do pure (arithmetic ty "mul" (← normalize env left) (← normalize env right))
  | .sub left right => do pure (subtraction ty (← normalize env left) (← normalize env right))
  | .uadd (m := m) (n := n) left right => do
    let leftNormalized ← normalize env left
    let rightNormalized ← normalize env right
    pure (normalizeUIntAdd left right leftNormalized rightNormalized)
  | .umul left right => do pure (arithmetic ty "mul" (← normalize env left) (← normalize env right))
  | .usub left right => do pure (subtraction ty (← normalize env left) (← normalize env right))
  | .inv value => do
    let normalized ← normalize env value
    let (opcode, maximum, nonzeroInput) ← match ty with
      | .native => pure ("inverse_native", Field.modulus - 1, normalized.term)
      | .jubjubScalar => pure ("inverse_jubjub_scalar", Jubjub.scalarOrder - 1,
          .unary "jubjub_scalar_to_native" normalized.term)
      | _ => throw "inverse supports only Native and JubjubScalar"
    let nonzero := .unary "not" (.binary "test_eq" nonzeroInput (.constant 0))
    pure {
      term := .unary opcode normalized.term
      bounds := normalized.bounds ++ [(normalized.term, maximum)]
      assertions := normalized.assertions ++ [nonzero] }
  | .eq left right => do pure (arithmetic ty "test_eq" (← normalize env left) (← normalize env right))
  | .cast target value => do
    let value ← normalize env value
    let term := match target with
      | .bool => .unary "not" (.binary "test_eq" value.term (.constant 0))
      | _ => value.term
    pure {requireSourceType target term value.bounds with assertions := value.assertions}
  | .letE name value body => do
    let value ← normalize env value
    let body ← normalize ((name, value.term) :: env) body
    pure {body with bounds := value.bounds ++ body.bounds, assertions := value.assertions ++ body.assertions}
  | .assertE condition body => do
    let condition ← normalize env condition
    let body ← normalize env body
    pure {body with
      bounds := condition.bounds ++ body.bounds
      assertions := condition.assertions ++ [condition.term] ++ body.assertions}
  | .copyValue value | .disclose _ value => normalize env value
  | .select condition yes no => do
    let condition ← normalize env condition
    let yes ← normalize env yes
    let no ← normalize env no
    pure {requireSourceType ty (selectTerm condition.term yes.term no.term)
      (condition.bounds ++ yes.bounds ++ no.bounds) with
      assertions := condition.assertions ++ yes.assertions ++ no.assertions}
  | .poseidon2 domain left right => do
    let left ← normalize env left
    let right ← normalize env right
    pure {term := .hash [.constant domain, left.term, right.term], bounds := left.bounds ++ right.bounds, assertions := left.assertions ++ right.assertions}
  | .poseidonPermutationLane lane a b c => do
    let a ← normalize env a
    let b ← normalize env b
    let c ← normalize env c
    let permutationTerm := poseidonPermutationV1LaneTerm lane [a.term, b.term, c.term]
    let allBounds := a.bounds ++ b.bounds ++ c.bounds
    let allAssertions := a.assertions ++ b.assertions ++ c.assertions
    pure {term := permutationTerm, bounds := allBounds, assertions := allAssertions}
termination_by value => sizeOf value
decreasing_by
  all_goals simp_wf
  all_goals first
    | have h := sizeOfMemberListLt (by assumption); omega
    | omega

private def normalizeFabValues (env : AliasEnvironment) :
    List (Sigma Expr) → Except String (List (Sigma Expr × Normalized))
  | [] => pure []
  | ⟨_, value⟩ :: rest => do
    pure ((⟨_, value⟩, ← normalize env value) :: (← normalizeFabValues env rest))
termination_by values => sizeOf values
decreasing_by
  all_goals simp_wf
  all_goals first
    | have _h := sizeOfSigmaExprHeadLt _ _; omega
    | omega

end

structure InputRequirement where
  identifier : String
  visibility : Visibility
  ty : Ty
  /-- This raw Native input also represents a typed JubjubScalar parameter and
  must pass the source scalar's canonical reduce/encode equality bridge. -/
  canonicalJubjubScalar : Bool := false
  /-- Conditional transcript consumption is allowed only for source-bound public reads. -/
  activityGuard : Option Term := none
  deriving Repr

def InputRequirement.byte (input : Input) (index : Nat) : InputRequirement :=
  {identifier := input.nativeIdentifiers[index]!, visibility := input.visibility, ty := .uint 255}

private def jubjubScalarInputRequirement (input : Input) : InputRequirement :=
  {identifier := "%input_" ++ input.name, visibility := input.visibility,
    ty := .native, canonicalJubjubScalar := true}

private def byteChunkRequirements (input : Input) (length : Nat) (identifiers : List String) :
    List InputRequirement :=
  identifiers.zipIdx |>.map fun (identifier, index) =>
    let width := bytesChunkWidth length (identifiers.length - 1 - index)
    {identifier, visibility := input.visibility, ty := .uint (2 ^ (8 * width) - 1)}

def Input.requirements (input : Input) : List InputRequirement :=
  match input.ty with
  | .bytes length =>
    if input.packedBytes length then byteChunkRequirements input length input.nativeIdentifiers
    else (List.range length).map (InputRequirement.byte input)
  | .jubjubScalar => [jubjubScalarInputRequirement input]
  | .jubjubPoint => input.nativeIdentifiers.map fun identifier =>
      {identifier, visibility := input.visibility, ty := .native}
  | .opaqueBytes => [{identifier := "%input_" ++ input.name, visibility := input.visibility, ty := .native}]
  | .opaqueString => [{identifier := "%input_" ++ input.name, visibility := input.visibility, ty := .native}]
  | _ => [{identifier := "%input_" ++ input.name, visibility := input.visibility, ty := input.ty}]

def Input.callArgumentRequirements (input : Input) : List InputRequirement :=
  match input.ty with
  | .bytes length => byteChunkRequirements input length input.callArgumentIdentifiers
  | _ => Input.requirements input

def Input.sourceTerm (input : Input) : Term :=
  match input.ty with
  | .bytes length =>
    if input.packedBytes length then
      bytesFromChunksTerm length (input.nativeIdentifiers.reverse.map Term.input)
    else .bytes (input.nativeIdentifiers.map Term.input)
  | .jubjubScalar => .unary "jubjub_scalar_from_native" (.input ("%input_" ++ input.name))
  | .jubjubPoint => .binary "from_coordinates_jubjub"
      (.input input.nativeIdentifiers[0]!) (.input input.nativeIdentifiers[1]!)
  | _ => .input ("%input_" ++ input.name)

def Input.callArgumentTerm (input : Input) : Term :=
  match input.ty with
  | .bytes length => bytesFromChunksTerm length (input.callArgumentIdentifiers.reverse.map Term.input)
  | _ => Input.sourceTerm input

inductive ProducerMode where
  | relation | ledgerCall
  deriving Repr, BEq, DecidableEq

/-- Trusted expected statement derived from an already validated/disclosure-
checked typed program. Raw callers do not gain authorization by inventing it. -/
structure Expected where
  mode : ProducerMode
  /-- Pinned IR minor accepted for this source-derived relation. -/
  irMinor : Nat := 2
  inputs : List InputRequirement
  /-- Source-selected private values supplied through the relation's
  raw ZKIR call-input header rather than `private_input` instructions. -/
  rawInputs : List InputRequirement := []
  groups : List (List Term)
  /-- Exact source-derived Impact guard per group. Empty preserves all-active
  relations produced before activity guards were introduced. -/
  groupGuards : List Term := []
  returns : List Term
  assertions : List Term
  bounds : List (Term × Nat)
  deriving Repr

end Noctium.Backend.Native
