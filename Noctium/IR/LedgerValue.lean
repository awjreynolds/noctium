import Noctium.IR.Expression

namespace Noctium

/-- Recursive ledger value descriptions. Scalar leaves use the existing typed
scalar surface. Maps retain their key type and recursively describe values. -/
inductive LedgerValueType where
  | numberedSet (keyTy : Ty)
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
  | .mk keyTy key :: rest => do
    match schema with
    | .numberedSet memberTy =>
      match keyTy, key with
      | .uint 255, .uint 255 0 => LedgerValueType.counter.resolvePath rest
      | .uint 255, .uint 255 1 => (LedgerValueType.map memberTy (.scalar (.uint (2 ^ 64 - 1)))).resolvePath rest
      | _, _ => throw "invalid NumberedSet component"
    | .scalar _ => throw "nested map path continues through a scalar value"
    | .counter => throw "nested map path continues through a Counter value"
    | .map expected value =>
      unless keyTy == expected do throw "nested map key type mismatch"
      value.resolvePath rest
    | .set _ => throw "set members have no readable value"
    | .recordSet .. => throw "record Set members have no readable value"
    | .recordMapKey .. => throw "record Map values are scalar and have no nested path"
    | .recordMapComposite .. => throw "record Map values are composite and have no nested path"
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
  if keys.length > 14 then throw "counter path exceeds the native insertion depth (limit 14 keys)"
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
  if keys.length > 14 then throw "map or set path exceeds the native insertion depth (limit 14 keys)"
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
    (type : Types.CompositeType) (allowFixedBytes : Bool)
    (key : Bool := false) : Except String (List (String × Ty)) := do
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
    | .scalar ty =>
      if key && (ty.isOpaqueBytes || ty.isOpaqueString || ty == .jubjubScalar) then
        pure (field.name, ty)
      else throw "typed ledger records must be flat Native, Bool, UInt, fixed Bytes, or JubjubPoint fields"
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

/-- Describe a root composite Cell as flattened typed ledger fields. -/
def LedgerValueType.cellRecordFields (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except String (List (String × Ty)) := do
  match LedgerValueType.recordFields environment type with
  | .ok fields => pure fields
  | .error _ =>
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

/-- The narrower ledger record layout used by Lists. -/
def LedgerValueType.ledgerRecordFields (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except String (List (String × Ty)) :=
  match LedgerValueType.recordFields environment type with
  | .ok fields => pure fields
  | .error _ => flatTypedRecordFields environment type false

/-- Ordinary Map record values accept fixed Bytes fields. -/
def LedgerValueType.mapRecordFields (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except String (List (String × Ty)) := do
  match LedgerValueType.ledgerRecordFields environment type with
  | .ok fields => pure fields
  | .error _ => flatTypedRecordFields environment type true

/-- Record Set keys retain checked Native vector layouts. Flat typed keys also
accept fixed Bytes widths. Root record Maps reuse this key policy, while nested
record Map keys keep their narrower policy. -/
def LedgerValueType.recordSetKeyFields (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except String (List (String × Ty)) := do
  match type with
  | .vector _ (.scalar .native) => LedgerValueType.recordFields environment type
  | _ => flatTypedRecordFields environment type true (key := true)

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
  if keys.length > 13 then throw "list path exceeds the native insertion depth (limit 13 keys)"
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

inductive LedgerFieldExpr where
  | mk (ty : Ty) (value : Expr ty)
  deriving Repr

def LedgerFieldExpr.ty : LedgerFieldExpr → Ty
  | .mk ty _ => ty

end Noctium
