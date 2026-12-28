import Noctium.NativeExpression
import Noctium.Types.ValueViews
import Noctium.Wire

namespace Noctium.Helpers

/-- Declaration identity is independent of spelling and overload signatures. -/
structure DeclarationId where
  scope : Nat
  ordinal : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ResultType where
  | unit
  | scalar (ty : Ty)
  | composite (type : Types.CompositeType)
  deriving Repr, BEq, Inhabited

inductive EffectKind where
  | witness | privateState | ledgerRead | ledgerWrite
  | assertion | fallibleCast | event | asset | crossCall
  deriving Repr, BEq, DecidableEq

abbrev Effects := List EffectKind

def EffectKind.impure : EffectKind → Bool
  | .assertion | .fallibleCast => false
  | _ => true

structure Scope where
  id : Nat
  parent : Option Nat := none
  /-- A value binding stops function lookup through this scope. -/
  values : List String := []
  deriving Repr, Inhabited

structure Parameter where
  name : String
  ty : Ty
  deriving Repr, Inhabited

def Parameter.resultType (parameter : Parameter) : ResultType :=
  .scalar parameter.ty

structure WitnessParameter where
  name : String
  type : ResultType
  sourceNominal : Option String := none
  sourceNominalField : Option String := none
  deriving Repr

/-- Explicit host identity. Returning a value grants no circuit truth or release authority. -/
structure WitnessSignature where
  name : String
  operation : String
  capability : String
  privateKey : Option String := none
  parameters : List WitnessParameter := []
  result : ResultType
  resultNominal : Option String := none
  resultNominalField : Option String := none
  span : SourceSpan := {}
  deriving Repr

/-- Closed set of curve operations admitted in readable helper/control bodies.
Argument and result types are fixed here so helper typing and native lowering
share one signature table. -/
inductive CurveOp where
  | scalarFromNative
  | scalarToNative
  | mulGenerator
  | mul
  | add
  | neg
  | x
  | y
  | fromCoordinates
  | hashToCurve (arity : Nat)
  | foreignUnary (operation : Foreign.UnaryOp)
  | foreignBinary (operation : Foreign.BinaryOp)
  | foreignEncodedField (kind : Foreign.Kind) (index : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

def CurveOp.operationName : CurveOp → String
  | .scalarFromNative => "jubjubScalarFromNative"
  | .scalarToNative => "jubjubScalarToNative"
  | .mulGenerator => "jubjubMulGenerator"
  | .mul => "jubjubMul"
  | .add => "jubjubAdd"
  | .neg => "jubjubNeg"
  | .x => "jubjubX"
  | .y => "jubjubY"
  | .fromCoordinates => "jubjubFromCoordinates"
  | .hashToCurve arity => s!"hashToCurve:{arity}"
  | .foreignUnary operation =>
    s!"foreignUnary:{operation.name}:{operation.inputKind.sourceName}"
  | .foreignBinary operation =>
    s!"foreignBinary:{operation.name}:{operation.leftKind.sourceName}:{operation.rightKind.sourceName}"
  | .foreignEncodedField kind index => s!"foreignEncodedField:{kind.sourceName}:{index}"

def CurveOp.signature : CurveOp → List Ty × Ty
  | .scalarFromNative => ([.native], .jubjubScalar)
  | .scalarToNative => ([.jubjubScalar], .native)
  | .mulGenerator => ([.jubjubScalar], .jubjubPoint)
  | .mul => ([.jubjubPoint, .jubjubScalar], .jubjubPoint)
  | .add => ([.jubjubPoint, .jubjubPoint], .jubjubPoint)
  | .neg => ([.jubjubPoint], .jubjubPoint)
  | .x | .y => ([.jubjubPoint], .native)
  | .fromCoordinates => ([.native, .native], .jubjubPoint)
  | .hashToCurve arity => (List.replicate arity .native, .jubjubPoint)
  | .foreignUnary operation =>
    ([.foreign operation.inputKind], .foreign operation.outputKind)
  | .foreignBinary operation =>
    ([.foreign operation.leftKind, .foreign operation.rightKind], .foreign operation.outputKind)
  | .foreignEncodedField kind _ => ([.foreign kind], .native)

inductive FabDigest where
  | persistentHash
  | sha512
  | keccak256
  deriving Repr, BEq, DecidableEq

def FabDigest.name : FabDigest → String
  | .persistentHash => "persistentHash"
  | .sha512 => "sha512"
  | .keccak256 => "keccak256"

def FabDigest.resultType : FabDigest → Ty
  | .persistentHash => .bytes 32
  | .sha512 => .bytes 64
  | .keccak256 => .bytes 32

/-- Closed readable byte/hash operations. Vector and fixed-byte lengths are
bounded at the typed source boundary, and point hashing follows FAB affine
coordinates. -/
inductive BytesOp where
  | bytesLiteral (length : Nat) (values : List Nat)
  | persistentHash32
  | persistentHashVector32
  | persistentHashNative
  | persistentHashNativeVector
  | transientHashNativeVector
  | jubjubSchnorrChallenge
  | persistentHashPoint
  | sha256 (length : Nat)
  | sha512 (length : Nat)
  | keccak256 (length : Nat)
  | keccak256Secp256k1Point
  | fabDigest (algorithm : FabDigest) (type : Types.CompositeType) (parameters : List Ty)
  | fabHashToCurve (type : Types.CompositeType) (parameters : List Ty)
  | reverseBytes32
  | reverseBytes (length : Nat)
  | sliceBytes (length start stop : Nat)
  | concatBytes (leftLength rightLength : Nat)
  | foreignToBytes (kind : Foreign.Kind)
  | degradeToNative
  | toBytes32 (source : Ty)
  | encode (source : Ty) (length : Nat)
  | decode (target : Ty) (length : Nat)
  | serialize (source : Ty) (length : Nat)
  | deserialize (target : Ty) (length : Nat)
  | fromBytes (target : Ty) (length : Nat)
  | reduceBytes (target : Ty) (length : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

def BytesOp.operationName : BytesOp → String
  | .bytesLiteral _ _ => "bytesLiteral"
  | .persistentHash32 => "persistentHash32"
  | .persistentHashVector32 => "persistentHashVector32"
  | .persistentHashNative => "persistentHashNative"
  | .persistentHashNativeVector => "persistentHashNativeVector"
  | .transientHashNativeVector => "transientHashNativeVector"
  | .jubjubSchnorrChallenge => "jubjubSchnorrChallenge"
  | .persistentHashPoint => "persistentHashPoint"
  | .sha256 length => s!"sha256:{length}"
  | .sha512 length => s!"sha512:{length}"
  | .keccak256 length => s!"keccak256:{length}"
  | .keccak256Secp256k1Point => "keccak256:Secp256k1Point"
  | .fabDigest algorithm _ _ => algorithm.name ++ "Fab"
  | .fabHashToCurve .. => "hashToCurveFab"
  | .reverseBytes32 => "reverseBytes32"
  | .reverseBytes length => s!"reverseBytes:{length}"
  | .sliceBytes length start stop => s!"sliceBytes:{length}:{start}:{stop}"
  | .concatBytes leftLength rightLength => s!"concatBytes:{leftLength}:{rightLength}"
  | .foreignToBytes kind => s!"foreignToBytes:{kind.sourceName}"
  | .degradeToNative => "degradeToNative"
  | .toBytes32 .native => "nativeToBytes32"
  | .toBytes32 .jubjubScalar => "jubjubScalarToBytes32"
  | .toBytes32 .jubjubPoint => "jubjubPointToBytes32"
  | .toBytes32 _ => "unsupportedToBytes32"
  | .encode source length => s!"encode:{NativeExpression.typeName source}:{length}"
  | .decode target length => s!"decode:{NativeExpression.typeName target}:{length}"
  | .serialize source length => s!"serialize:{NativeExpression.typeName source}:{length}"
  | .deserialize target length => s!"deserialize:{NativeExpression.typeName target}:{length}"
  | .fromBytes target length => s!"fromBytes:{NativeExpression.typeName target}:{length}"
  | .reduceBytes target length => s!"reduceBytes:{NativeExpression.typeName target}:{length}"

def BytesOp.signature (operation : BytesOp) (argumentCount : Nat) : Except String (List Ty × Ty) := do
  match operation with
  | .bytesLiteral length values =>
    unless argumentCount == 0 do throw "bytes literal does not accept arguments"
    unless length ≤ maxByteLiteralLength do throw "byte literal exceeds the materialization budget"
    unless values.length == length && values.all (· ≤ 255) do
      throw "byte literal must contain exactly its declared number of octets"
    pure ([], .bytes length)
  | .persistentHash32 =>
    unless argumentCount == 1 do throw "persistentHash32 requires one Bytes32 argument"
    pure ([.bytes 32], .bytes 32)
  | .persistentHashVector32 =>
    unless argumentCount ≥ 1 && argumentCount ≤ 32 do
      throw "persistentHashVector32 requires 1 to 32 Bytes32 arguments"
    pure (List.replicate argumentCount (.bytes 32), .bytes 32)
  | .persistentHashNative =>
    unless argumentCount == 1 do throw "persistentHashNative requires one Native argument"
    pure ([.native], .bytes 32)
  | .persistentHashNativeVector =>
    unless argumentCount ≥ 1 && argumentCount ≤ 32 do
      throw "persistentHashNativeVector requires 1 to 32 Native arguments"
    pure (List.replicate argumentCount .native, .bytes 32)
  | .jubjubSchnorrChallenge =>
    unless 2 ≤ argumentCount && argumentCount ≤ maxSchnorrMessageFields + 2 do
      throw "invalid Jubjub Schnorr challenge arity"
    pure (.jubjubPoint :: .jubjubPoint :: List.replicate (argumentCount - 2) .native, .native)
  | .transientHashNativeVector =>
    unless argumentCount ≤ Types.maxCryptoOperands do
      throw "transientHashNativeVector field count is outside the source limit"
    pure (List.replicate argumentCount .native, .native)
  | .persistentHashPoint =>
    unless argumentCount == 1 do throw "persistentHashPoint requires one JubjubPoint argument"
    pure ([.jubjubPoint], .bytes 32)
  | .sha256 length =>
    unless argumentCount == 1 do throw "sha256 requires one byte-string argument"
    unless length ≤ maxByteOperationLength do throw "sha256 input length exceeds the source limit"
    pure ([.bytes length], .bytes 32)
  | .sha512 length =>
    unless argumentCount == 1 do throw "sha512 requires one byte-string argument"
    unless length ≤ maxByteOperationLength do throw "sha512 input length exceeds the source limit"
    pure ([.bytes length], .bytes 64)
  | .keccak256 length =>
    unless argumentCount == 1 do throw "keccak256 requires one byte-string argument"
    unless length ≤ maxByteOperationLength do throw "keccak256 input length exceeds the source limit"
    pure ([.bytes length], .bytes 32)
  | .keccak256Secp256k1Point =>
    unless argumentCount == 1 do throw "keccak256 Secp256k1Point requires one point argument"
    pure ([.foreign (.point .secp256k1)], .bytes 32)
  | .fabDigest algorithm type parameters =>
    let emptyRootVector := match type with
      | .vector 0 _ => true
      | _ => false
    let fieldLimit := Types.defaultLimits.maxExpandedNodes
    unless (argumentCount > 0 || emptyRootVector) &&
        argumentCount ≤ fieldLimit && argumentCount == parameters.length do
      throw "FAB digest operand count differs from the checked layout"
    pure (parameters, algorithm.resultType)
  | .fabHashToCurve type parameters =>
    let emptyRootVector := match type with
      | .vector 0 _ => true
      | _ => false
    let fieldLimit := Types.defaultLimits.maxExpandedNodes
    unless (argumentCount > 0 || emptyRootVector) &&
        argumentCount ≤ fieldLimit && argumentCount == parameters.length do
      throw "FAB hash-to-curve operand count differs from the checked layout"
    pure (parameters, .jubjubPoint)
  | .reverseBytes32 =>
    unless argumentCount == 1 do throw "reverseBytes32 requires one Bytes32 argument"
    pure ([.bytes 32], .bytes 32)
  | .reverseBytes length =>
    unless argumentCount == 1 do throw "reverseBytes requires one byte-string argument"
    unless length ≤ maxByteSequenceOperationLength do throw "reverseBytes length exceeds the source limit"
    pure ([.bytes length], .bytes length)
  | .sliceBytes length start stop =>
    unless argumentCount == 1 do throw "sliceBytes requires one byte-string argument"
    unless length ≤ maxByteSequenceOperationLength do throw "sliceBytes length exceeds the source limit"
    unless start ≤ stop && stop ≤ length do throw "sliceBytes bounds are outside the source byte string"
    pure ([.bytes length], .bytes (stop - start))
  | .concatBytes leftLength rightLength =>
    unless argumentCount == 2 do throw "concatBytes requires two byte-string arguments"
    unless leftLength ≤ maxByteSequenceOperationLength &&
        rightLength ≤ maxByteSequenceOperationLength &&
        leftLength + rightLength ≤ maxByteSequenceOperationLength do
      throw "concatBytes result exceeds the source byte limit"
    pure ([.bytes leftLength, .bytes rightLength], .bytes (leftLength + rightLength))
  | .foreignToBytes kind => do
    unless argumentCount == 1 do throw "foreignToBytes requires one foreign value"
    pure ([.foreign kind], .bytes kind.byteLength)
  | .degradeToNative =>
    unless argumentCount == 1 do throw "degradeToNative requires one Bytes32 argument"
    pure ([.bytes 32], .native)
  | .toBytes32 source =>
    unless argumentCount == 1 do throw "toBytes32 requires one argument"
    unless source == .native || source == .jubjubScalar || source == .jubjubPoint do
      throw "toBytes32 requires Native, JubjubScalar or JubjubPoint"
    pure ([source], .bytes 32)
  | .encode type length | .decode type length | .serialize type length | .deserialize type length =>
    unless argumentCount == 1 do throw "wire codec requires one argument"
    let some rawWidth := Wire.scalarWidth type | throw "wire codec requires a scalar or fixed bytes"
    let width := match operation with
      | .serialize .. | .deserialize .. => Wire.versionWidth + rawWidth
      | _ => rawWidth
    unless width ≤ length && length ≤ maxByteOperationLength do
      throw s!"wire codec requires a byte length from {width} through {maxByteOperationLength}"
    match operation with
    | .encode .. | .serialize .. => pure ([type], .bytes length)
    | _ => pure ([.bytes length], type)
  | .fromBytes target length => do
    unless argumentCount == 1 do throw "fromBytes requires one argument"
    let _ ← Wire.canonicalDecoder target length
    pure ([.bytes length], target)
  | .reduceBytes target length => do
    unless argumentCount == 1 do throw "reduceBytes requires one argument"
    let _ ← Wire.reducingDecoder target length
    pure ([.bytes length], target)

inductive Term where
  | unit
  | native (number : Nat)
  | bool (value : Bool)
  | uint (maximum number : Nat)
  | opaqueBytesEmpty
  | opaqueStringEmpty
  | ref (name : String)
  | binary (op : ScalarPolicy.Binary) (left right : Term)
  | boolAnd (left right : Term)
  | boolOr (left right : Term)
  | boolXor (left right : Term)
  | ult (left right : Term)
  | eq (left right : Term)
  | cast (target : Ty) (value : Term)
  | castNominalUInt (target : NominalUIntType) (value : Term)
  | castNominalField (target : String) (value : Term)
  | disclose (span : SourceSpan) (value : Term)
  | select (condition yes no : Term)
  | ite (condition yes no : Term)
  | andThen (left right : Term)
  | orElse (left right : Term)
  | witness (name : String) (ty : Ty)
  | witnessCall (site name : String) (arguments : List Term)
  | poseidon2 (domain : Nat) (left right : Term)
  | curve (operation : CurveOp) (arguments : List Term)
  | bytes (operation : BytesOp) (arguments : List Term)
  | bytes32Literal (values : List Nat)
  /-- A canonical typed foreign value, stored in its native wire encoding. -/
  | foreignConstant (kind : Foreign.Kind) (encoding : List Nat)
  /-- Project one checked byte from a fixed-length source byte string. -/
  | bytesAt (value : Term) (index : Nat)
  | call (name : String) (arguments : List Term)
  /-- A checked aggregate assembled from scalar source terms in canonical leaf order. -/
  | composite (type : Types.CompositeType) (leaves : List Term)
  /-- A static tuple, struct, enum-payload, vector or byte projection. -/
  | project (value : Term) (projection : Types.Projection)
  /-- A checked dynamic selection from a fixed-length vector. -/
  | index (value index : Term)
  /-- An external-effect fixture has a typed result, but no native implementation.
  Its label is recorded by the reference trace evaluator. -/
  | effect (kind : EffectKind) (label : String) (result : Term)
  | at (span : SourceSpan) (value : Term)
  deriving Repr

inductive Statement where
  | bind (name : String) (ty : ResultType) (value : Term)
  | evaluate (value : Term)
  | assert (condition : Term) (message : Option String := none)
  | «return» (value : Option Term := none)
  | branch (condition : Term) (yes no : List Statement)
  /-- A half-open source range. Preparation expands general loops to
  constant-true branches with fresh Native index bindings. A flat pure
  assertion sequence can stay compact until ordered constraint lowering. -/
  | forRange (index : String) (start stop : Nat) (body : List Statement)
  | stage (capability key : String) (type : ResultType) (value : Term)
  | readCell (state destination : String) (ty : Ty)
  | writeCell (state : String) (ty : Ty) (value : Term)
  | readMap (state destination : String) (keyTy valueTy : Ty) (key : Term)
  | readMember (state destination : String) (keyTy valueTy : Ty) (key : Term)
  | writeMap (state : String) (keyTy valueTy : Ty) (key value : Term)
  | emitEvent (kind : EventKind) (payload : Term)
  /-- Claim a native contract call using its raw address, entry point hash and
  transient commitment. -/
  | claimContractCall (address entryPointHash commitment : Term)
  /-- Claim a raw shielded receive, spend, or nullifier digest in a native helper. -/
  | claimShielded (kind : ShieldedClaimKind) (digest : Term)
  deriving Repr

structure Declaration where
  id : DeclarationId
  name : String
  parameters : List Parameter := []
  /-- Nominal aggregate types keyed by parameter name; scalar Parameter stays source-compatible. -/
  compositeParameters : List (String × Types.CompositeType) := []
  nominalUIntParameters : List (String × NominalUIntType) := []
  nominalFieldParameters : List (String × String) := []
  result : ResultType := .unit
  nominalUIntResult : Option NominalUIntType := none
  nominalFieldResult : Option String := none
  body : List Statement := []
  declaredPure : Bool := false
  span : SourceSpan := {}
  deriving Repr

def Declaration.parameterType (declaration : Declaration) (parameter : Parameter) : ResultType :=
  match declaration.compositeParameters.lookup parameter.name with
  | some .unit => .unit
  | some type => .composite type
  | none => .scalar parameter.ty

structure AggregateInput where
  name : String
  type : Types.CompositeType
  visibility : Visibility
  span : SourceSpan := {}
  deriving Repr

structure Export where
  name : String
  target : DeclarationId
  inputs : List Input := []
  compositeInputs : List AggregateInput := []
  /-- Opt-in named fixed-byte fields emitted in canonical packed Native chunks
  instead of one Native return per logical byte. Paths traverse struct fields. -/
  packedByteReturnPaths : List (List String) := []
  scalarReturnBindings : List String := []
  span : SourceSpan := {}
  deriving Repr

structure Program where
  scopes : List Scope := [{id := 0}]
  declarations : List Declaration := []
  exports : List Export := []
  composites : Types.CompositeEnv := {}
  witnesses : List WitnessSignature := []
  ledger : List StateDecl := []
  /-- Source labels from the owning contract. Native ledger atoms remain scalar UInts. -/
  nominalUIntCells : List (String × NominalUIntType) := []
  /-- Source labels for scalar Native cells in the owning contract. -/
  nominalFieldCells : List (String × String) := []
  /-- Source labels for scalar keys and values in direct ledger Maps. -/
  nominalUIntMaps : List (String × NominalUIntMap) := []
  /-- Source nominal Field labels for direct Native-keyed Maps. -/
  nominalFieldMapKeys : List (String × String) := []
  /-- Source nominal Field labels for direct Maps with Native values. -/
  nominalFieldMapValues : List (String × String) := []
  deriving Repr

/-- Reapply source-only state aliases when a structured helper is attached to
its owning contract. -/
def Program.withNominalUIntState (program : Program)
    (cells : List (String × NominalUIntType))
    (maps : List (String × NominalUIntMap)) : Program :=
  {program with nominalUIntCells := cells, nominalUIntMaps := maps}

/-- Reapply nominal Field identities for scalar Cells in the owning contract. -/
def Program.withNominalFieldState (program : Program)
    (cells : List (String × String)) : Program :=
  {program with nominalFieldCells := cells}

/-- Reapply source-only nominal Field key labels when a structured helper is
attached to its owning contract. Map values remain unlabelled here. -/
def Program.withNominalFieldMapKeys (program : Program)
    (maps : List (String × String)) : Program :=
  {program with nominalFieldMapKeys := maps}

/-- Reapply source-only nominal Field value labels for direct Maps. -/
def Program.withNominalFieldMapValues (program : Program)
    (maps : List (String × String)) : Program :=
  {program with nominalFieldMapValues := maps}

/-- Link independently declared helper libraries into one deterministic lexical
program. Each library's root declarations become members of the shared root
scope. Its nested scopes receive fresh IDs, and root declaration ordinals are
rebased in library order. Names remain unchanged so normal overload resolution
reports ambiguous helper names instead of depending on import order. -/
def linkPrograms (libraries : List Program) : Except String Program := do
  if libraries.length > 256 then throw "too many helper program libraries"
  let mut scopes : List Scope := [{id := 0}]
  let mut declarations : List Declaration := []
  let mut witnesses : List WitnessSignature := []
  let mut composites : Types.CompositeEnv := {}
  let mut ledger : List StateDecl := []
  let mut nominalUIntCells : List (String × NominalUIntType) := []
  let mut nominalFieldCells : List (String × String) := []
  let mut nominalUIntMaps : List (String × NominalUIntMap) := []
  let mut nominalFieldMapKeys : List (String × String) := []
  let mut nominalFieldMapValues : List (String × String) := []
  let mut rootValues : List String := []
  let mut nextScope := 1
  let mut nextRootOrdinal := 0
  for library in libraries do
    let roots := library.scopes.filter (·.id == 0)
    let [root] := roots | throw "helper library must define exactly one root scope"
    if root.parent.isSome then throw "helper library root scope cannot have a parent"
    rootValues := rootValues ++ root.values
    let nested := library.scopes.filter (·.id != 0)
    let mut scopeMap : List (Nat × Nat) := [(0, 0)]
    for scope in nested do
      scopeMap := scopeMap ++ [(scope.id, nextScope)]
      nextScope := nextScope + 1
    for scope in nested do
      let some (_, newId) := scopeMap.find? (·.1 == scope.id)
        | throw "helper library scope remapping failed"
      let parent ← match scope.parent with
        | none => pure none
        | some parent => do
          let some (_, mapped) := scopeMap.find? (·.1 == parent)
            | throw "helper library scope has an unknown parent"
          pure (some mapped)
      scopes := scopes ++ [{scope with id := newId, parent}]
    let mut seenIds : List DeclarationId := []
    for declaration in library.declarations do
      if seenIds.contains declaration.id then
        throw s!"helper library has duplicate declaration ID {declaration.id.scope}:{declaration.id.ordinal}"
      seenIds := seenIds ++ [declaration.id]
      let some scope := scopeMap.find? (·.1 == declaration.id.scope)
        | throw "helper library declaration uses an unknown scope"
      let ordinal := if declaration.id.scope == 0 then nextRootOrdinal else declaration.id.ordinal
      if declaration.id.scope == 0 then nextRootOrdinal := nextRootOrdinal + 1
      declarations := declarations ++ [{declaration with id := {scope := scope.2, ordinal}}]
    witnesses := witnesses ++ library.witnesses
    composites := {
      structures := (composites.structures ++ library.composites.structures).eraseDups
      enumerations := (composites.enumerations ++ library.composites.enumerations).eraseDups}
    ledger := ledger ++ library.ledger
    nominalUIntCells := nominalUIntCells ++ library.nominalUIntCells
    nominalFieldCells := nominalFieldCells ++ library.nominalFieldCells
    nominalUIntMaps := nominalUIntMaps ++ library.nominalUIntMaps
    nominalFieldMapKeys := nominalFieldMapKeys ++ library.nominalFieldMapKeys
    nominalFieldMapValues := nominalFieldMapValues ++ library.nominalFieldMapValues
  scopes := [{id := 0, values := rootValues.eraseDups}] ++ scopes.drop 1
  return {
    scopes, declarations, witnesses, composites, ledger, nominalUIntCells,
    nominalFieldCells, nominalUIntMaps, nominalFieldMapKeys, nominalFieldMapValues
  }

end Noctium.Helpers
