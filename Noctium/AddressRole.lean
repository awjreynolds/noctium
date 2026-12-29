import Noctium.Helpers
import Noctium.Helpers.Wire

/-! Which address type a Bytes32 value carries. The type exists only in the source, so the frontend
must follow it from the value's origin to each native operation that needs it. -/

namespace Noctium

/-- Source-only labels for Midnight address and key values represented by
Bytes32 expressions at circuit and native boundaries. -/
inductive NominalBytes32 where
  | contractAddress
  | userAddress
  | zswapCoinPublicKey
  deriving Repr, BEq, DecidableEq, Inhabited

def NominalBytes32.displayName : NominalBytes32 → String
  | .contractAddress => "ContractAddress"
  | .userAddress => "UserAddress"
  | .zswapCoinPublicKey => "ZswapCoinPublicKey"

def NominalBytes32.declarationId : NominalBytes32 → String
  | .contractAddress => "Noctium.Midnight.ContractAddress"
  | .userAddress => "Noctium.Midnight.UserAddress"
  | .zswapCoinPublicKey => "Noctium.Midnight.ZswapCoinPublicKey"

/-- What the source says about the address type of a Bytes32 value. An undetermined value has no
single address type, and an operation that needs one refuses it. -/
inductive Bytes32Role where
  | nominal (type : NominalBytes32)
  | raw
  | undetermined
  deriving Repr, BEq

/-- Where one leaf of a value comes from: a byte of an address, or no address. -/
inductive LeafOrigin where
  | octet (type : NominalBytes32) (index : Nat)
  | raw
  | undetermined
  deriving Repr, BEq, Inhabited

/-- The leaves of a value. An aggregate stores a byte string as one leaf for each byte. -/
inductive LeafTrace where
  /-- No leaf comes from an address. -/
  | raw
  | leaves (type : Types.CompositeType) (origins : List LeafOrigin)
  | undetermined
  deriving Repr

instance : Inhabited LeafTrace := ⟨.undetermined⟩

namespace LeafTrace

private def ofOrigins (type : Types.CompositeType) (origins : List LeafOrigin) : LeafTrace :=
  if origins.all (· == .raw) then .raw else .leaves type origins

private def ofBytes (origins : List LeafOrigin) : LeafTrace :=
  ofOrigins (.bytes origins.length) origins

/-- The trace of a Bytes32 value with this role. -/
def ofRole : Bytes32Role → LeafTrace
  | .nominal type => ofBytes ((List.range 32).map (.octet type))
  | .raw => .raw
  | .undetermined => .undetermined

/-- A complete address in its own byte order has its type. Part of one, or a mixture, is raw. -/
def role : LeafTrace → Bytes32Role
  | .raw => .raw
  | .undetermined => .undetermined
  | .leaves _ origins =>
    if origins.contains .undetermined then .undetermined
    else match origins with
      | .octet type 0 :: _ =>
        if origins == (List.range 32).map (.octet type) then .nominal type else .raw
      | _ => .raw

/-- One origin for each of `count` leaves. -/
private def origins (count : Nat) : LeafTrace → List LeafOrigin
  | .raw => List.replicate count .raw
  | .leaves _ origins =>
    if origins.length == count then origins else List.replicate count .undetermined
  | .undetermined => List.replicate count .undetermined

/-- The trace of a value that is one of these. -/
def join (left right : LeafTrace) : LeafTrace :=
  match left, right with
  | .raw, .raw => .raw
  | .leaves type known, other | other, .leaves type known =>
    ofOrigins type ((known.zip (other.origins known.length)).map fun (left, right) =>
      if left == right then left else .undetermined)
  | _, _ => .undetermined

private def joinAll (traces : List LeafTrace) : LeafTrace :=
  traces.tail.foldl join (traces.headD .raw)

def reverse : LeafTrace → LeafTrace
  | .leaves type origins => .leaves type origins.reverse
  | trace => trace

def slice (start stop : Nat) : LeafTrace → LeafTrace
  | .leaves _ origins => ofBytes ((origins.drop start).take (stop - start))
  | trace => trace

def append (left : LeafTrace) (leftLength rightLength : Nat) (right : LeafTrace) : LeafTrace :=
  ofBytes (left.origins leftLength ++ right.origins rightLength)

/-- The single leaf of a scalar. -/
private def leaf (trace : LeafTrace) : LeafOrigin := (trace.origins 1).headD .undetermined

private def retype (type : Helpers.ResultType) : LeafTrace → LeafTrace
  | .leaves _ origins => match type with
    | .unit => .raw
    | .scalar (.bytes length) => .leaves (.bytes length) origins
    | .scalar type => .leaves (.scalar type) origins
    | .composite type => .leaves type origins
  | trace => trace

private def project (composites : Types.CompositeEnv) (projection : Types.Projection) :
    LeafTrace → LeafTrace
  | .leaves type origins =>
    let selected := do
      let compiled ← (Types.compileType composites type).toOption
      let (start, count) ← (Helpers.projectionSlice compiled.checked.value projection).toOption
      let selected ← (Helpers.projectedType composites {} type projection).toOption
      some (retype (Helpers.resultTypeOfComposite selected)
        (ofOrigins selected ((origins.drop start).take count)))
    selected.getD .undetermined
  | trace => trace

/-- A dynamic index selects any of the elements. -/
private def index : LeafTrace → LeafTrace
  | .leaves (.vector length element) origins =>
    let size := origins.length / max length 1
    joinAll ((List.range length).map fun position =>
      retype (Helpers.resultTypeOfComposite element)
        (ofOrigins element ((origins.drop (position * size)).take size)))
  | .raw => .raw
  | _ => .undetermined

/-- The raw encoding of a value and its zero padding. -/
private def encoded (value : LeafTrace) : Ty → Nat → LeafTrace
  | .bytes size, length => value.append size (length - size) .raw
  | _, length =>
    if value matches .raw then .raw
    else match value.leaf with
      | .undetermined => ofBytes (List.replicate length .undetermined)
      | origin => ofBytes (origin :: List.replicate (length - 1) .raw)

private def numberFromBytes (value : LeafTrace) (type : Ty) (length : Nat) : LeafTrace :=
  let belowEveryFieldOrder := length < 32
  let onlyOneByteFits := Wire.scalarWidth type == some 1
  match value.origins length with
  | first :: rest =>
    if rest.all (· == .raw) && (first == .raw || belowEveryFieldOrder || onlyOneByteFits) then
      ofOrigins (.scalar type) [first]
    else .leaves (.scalar type) [.undetermined]
  | [] => .raw

def ofBytesOp : Helpers.BytesOp → List LeafTrace → LeafTrace
  | .concatBytes left right, [first, second] => first.append left right second
  | .sliceBytes _ start stop, [value] => value.slice start stop
  | .reverseBytes _, [value] | .reverseBytes32, [value] => value.reverse
  | .encode type length, [value] => value.encoded type length
  | .decode (.bytes size) _, [value] => value.slice 0 size
  | .serialize type length, [value] =>
    append .raw Wire.versionWidth (length - Wire.versionWidth)
      (value.encoded type (length - Wire.versionWidth))
  | .deserialize (.bytes size) _, [value] =>
    value.slice Wire.versionWidth (Wire.versionWidth + size)
  | .deserialize type _, [value] =>
    let width := (Wire.scalarWidth type).getD 0
    (value.slice Wire.versionWidth (Wire.versionWidth + width)).numberFromBytes type width
  | .decode type _, [value] =>
    let width := (Wire.scalarWidth type).getD 0
    (value.slice 0 width).numberFromBytes type width
  | .fromBytes type length, [value] | .reduceBytes type length, [value] =>
    value.numberFromBytes type length
  | .degradeToNative, [value] => value.numberFromBytes .native 32
  | .toBytes32 type, [value] => value.encoded type 32
  | .foreignToBytes kind, [value] => value.encoded (.foreign kind) kind.byteLength
  | _, _ => .raw

private abbrev Traces := List (String × LeafTrace)

/-- The address type that a generated wire encoder writes. -/
private def encodedAddress? (declaration : Helpers.Declaration) : Option NominalBytes32 := do
  unless Helpers.Wire.isEncoder declaration && declaration.result == .scalar (.bytes 32) do none
  let [(_, .structure id)] := declaration.compositeParameters | none
  [NominalBytes32.contractAddress, .userAddress, .zswapCoinPublicKey].find?
    (·.declarationId == id)

mutual
/-- Follow a value through every source term. The match has no default, so a new term cannot lose
an address type unseen. -/
private partial def ofTerm (fuel : Nat) (program : Helpers.Program) (traces : Traces) :
    Helpers.Term → LeafTrace
  | .ref name => (traces.lookup name).getD .undetermined
  | .disclose _ value | .at _ value | .effect _ _ value => ofTerm fuel program traces value
  | .cast .bool _ => .raw
  | .cast _ value | .castNominalUInt _ value | .castNominalField _ value =>
    ofTerm fuel program traces value
  | .select _ yes no | .ite _ yes no =>
    join (ofTerm fuel program traces yes) (ofTerm fuel program traces no)
  | .call name arguments =>
    ofCall fuel program name (arguments.map (ofTerm fuel program traces))
  | .composite type items =>
    ofOrigins type (items.map fun item => (ofTerm fuel program traces item).leaf)
  | .project value projection =>
    (ofTerm fuel program traces value).project program.composites projection
  | .index value _ => (ofTerm fuel program traces value).index
  | .bytes operation arguments =>
    ofBytesOp operation (arguments.map (ofTerm fuel program traces))
  | .bytesAt value position =>
    (ofTerm fuel program traces value).slice position (position + 1)
  -- These compute a new value, or read one whose declared type is raw Bytes32.
  | .unit | .native _ | .bool _ | .uint .. | .opaqueBytesEmpty | .opaqueStringEmpty
  | .binary .. | .boolAnd .. | .boolOr .. | .boolXor .. | .ult .. | .eq .. | .andThen .. | .orElse ..
  | .witness .. | .witnessCall .. | .poseidon2 .. | .curve ..
  | .bytes32Literal _ | .foreignConstant .. => .raw

private partial def ofCall (fuel : Nat) (program : Helpers.Program) (name : String)
    (arguments : List LeafTrace) : LeafTrace :=
  match fuel, program.declarations.filter (·.name == name) with
  | fuel + 1, [declaration] =>
    match encodedAddress? declaration with
    | some type => ofRole (.nominal type)
    | none =>
      -- An encoder of another payload serializes it. Its bytes are not matched to the leaves.
      if Helpers.Wire.isEncoder declaration then
        if arguments.all (· matches .raw) then .raw else .undetermined
      else
        let parameters := (declaration.parameters.map (·.name)).zip arguments
        (joinAll (ofBody fuel program parameters declaration.body).2).retype declaration.result
  | _, _ => .undetermined

/-- The traces in scope after the statements, and the trace of each returned value. -/
private partial def ofBody (fuel : Nat) (program : Helpers.Program) (traces : Traces)
    (body : List Helpers.Statement) : Traces × List LeafTrace :=
  body.foldl (init := (traces, [])) fun (traces, returned) statement =>
    match statement with
    | .bind name type value =>
      ((name, (ofTerm fuel program traces value).retype type) :: traces, returned)
    | .readCell _ name _ | .readMap _ name .. | .readMember _ name .. =>
      ((name, .raw) :: traces, returned)
    | .return (some value) => (traces, returned ++ [ofTerm fuel program traces value])
    | .branch _ yes no =>
      (traces, returned ++ (ofBody fuel program traces yes).2 ++
        (ofBody fuel program traces no).2)
    | .forRange name _ _ body =>
      (traces, returned ++ (ofBody fuel program ((name, .raw) :: traces) body).2)
    | .return none | .evaluate _ | .assert _ _ | .stage .. | .writeCell .. | .writeMap ..
    | .emitEvent .. | .claimContractCall .. | .claimShielded .. => (traces, returned)
end

/-- The trace of each name bound by an exported declaration, and of the value that it returns. -/
private def ofExport (program : Helpers.Program) (exportName : String) :
    Traces × LeafTrace := Id.run do
  let some exported := program.exports.find? (·.name == exportName) | ([], .undetermined)
  let some declaration := program.declarations.find? (·.id == exported.target)
    | ([], .undetermined)
  let parameters :=
    declaration.parameters.map (·.name) ++ declaration.compositeParameters.map (·.1)
  let (traces, returned) := ofBody (program.declarations.length + 1) program
    (parameters.map (·, .raw)) declaration.body
  (traces, joinAll returned)

structure OutputName where
  name : String
  binding? : Option String := none
  leaf? : Option (Nat × Nat) := none

def ofOutputs (program : Helpers.Program) (exportName : String) (outputs : List String)
    (described : List OutputName := []) : List (String × LeafTrace) :=
  let (traces, returned) := ofExport program exportName
  let leafOf := fun (position : Nat) =>
    if outputs.length == 1 then none else some (position, outputs.length)
  let others : List OutputName := (outputs.zipIdx.filter fun (name, _) => described.all (·.name != name)).map
    fun (name, position) => {name, leaf? := leafOf position}
  (described ++ others).filterMap fun output =>
    let value := match output.binding? with
      | none => returned
      | some binding => (traces.lookup binding).getD .undetermined
    let trace := match output.leaf? with
      | none => value
      | some (position, count) => ofBytes [(value.origins count).getD position .undetermined]
    if trace matches .raw then none else some (output.name, trace)

end LeafTrace

end Noctium
