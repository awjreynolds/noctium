import Noctium.Backend.Impact.Plan
import Noctium.NativeExpression

namespace Noctium.Backend.Impact

private def nativeFieldExpressions (values : List Scalar) : List LedgerFieldExpr :=
  values.map fun value => .mk .native value

def refLedgerFieldExpr (name : String) (ty : Ty) : LedgerFieldExpr :=
  match ty with
  | .native => .mk .native (.ref name)
  | .bool => .mk .bool (.ref name)
  | .uint maximum => .mk (.uint maximum) (.ref name)
  | .bytes length => .mk (.bytes length) (.ref name)
  | .opaqueBytes => .mk .opaqueBytes (.ref name)
  | .opaqueString => .mk .opaqueString (.ref name)
  | .jubjubScalar => .mk .jubjubScalar (.ref name)
  | .jubjubPoint => .mk .jubjubPoint (.ref name)
  | .foreign kind => .mk (.foreign kind) (.ref name)

private def nativeValue : (ty : Ty) → Expr ty → Except String Scalar
  | .native, value => pure value
  | .bool, value => pure (.select value (.native 1) (.native 0))
  | .uint _, value => pure (.cast .native value)
  | .bytes _, _ => throw "Bytes32 requires byte alignment, not scalar conversion"
  | .opaqueBytes, _ => throw "OpaqueBytes require Compress alignment, not scalar conversion"
  | .opaqueString, _ => throw "OpaqueString requires Compress alignment, not scalar conversion"
  | .jubjubScalar, _ | .jubjubPoint, _ | .foreign _, _ => throw "opaque values require explicit encoding projections"

def nativeAligned : (ty : Ty) → Expr ty → Except String Aligned
  | .native, value => pure (.field value)
  | .bool, value => pure (storedAligned .bool (.select value (.native 1) (.native 0)))
  | .uint maximum, value => pure (storedAligned (.uint maximum) (.cast .native value))
  | .bytes 32, value => pure (.bytes32 value)
  | .bytes length, value => pure (.bytes length value)
  | .opaqueBytes, value => pure (.compress value)
  | .opaqueString, value => pure (.compressString value)
  | .foreign kind, value => pure (.foreignKey kind value)
  | .jubjubScalar, value => pure (.field (.jubjubScalarToNative value))
  | .jubjubPoint, value => pure (.nativeFields [.jubjubCoordinate value 0, .jubjubCoordinate value 1])

def pushKey : Aligned → Op
  | .foreignKey kind value =>
    .pushFields (Lean.Json.str kind.sourceName) [.mk (.foreign kind) value] false
  | value => .push value false

def storageWriteValue : (ty : Ty) → Expr ty → Except String Op
  | .foreign kind, value =>
    pure (.pushFields (Lean.Json.str kind.sourceName) [.mk (.foreign kind) value] true)
  | .jubjubScalar, value =>
    pure (.pushFields (Lean.Json.str "JubjubScalar")
      (nativeFieldExpressions [.jubjubScalarToNative value]) true)
  | .jubjubPoint, value =>
    pure (.pushFields (Lean.Json.str "JubjubPoint")
      (nativeFieldExpressions [.jubjubCoordinate value 0, .jubjubCoordinate value 1]) true)
  | .bytes 32, value => pure (.push (.bytes32 value) true)
  | .bytes length, value => pure (.push (.bytes length value) true)
  | .opaqueBytes, value => pure (.push (.compress value) true)
  | .opaqueString, value => pure (.push (.compressString value) true)
  | ty, value => do pure (.push (storedAligned ty (← nativeValue ty value)) true)

def storageReadValue : (ty : Ty) → String → Except String Op
  | .bytes 32, name => do
    let value : Expr (.bytes 32) := .ref name
    pure (.popeq (.bytes32 value))
  | .bytes length, name => do
    let value : Expr (.bytes length) := .ref name
    pure (.popeq (.bytes length value))
  | .opaqueBytes, name => do
    let value : Expr .opaqueBytes := .ref name
    pure (.popeq (.compress value))
  | .opaqueString, name => do
    let value : Expr .opaqueString := .ref name
    pure (.popeq (.compressString value))
  | .foreign kind, name => do
    let value : Expr (.foreign kind) := .ref name
    pure (.popeqFields (Lean.Json.str kind.sourceName) [.mk (.foreign kind) value])
  | .jubjubScalar, name => do
    let value : Expr .jubjubScalar := .ref name
    pure (.popeqFields (Lean.Json.str "JubjubScalar")
      (nativeFieldExpressions [.jubjubScalarToNative value]))
  | .jubjubPoint, name => do
    let value : Expr .jubjubPoint := .ref name
    pure (.popeqFields (Lean.Json.str "JubjubPoint")
      (nativeFieldExpressions [.jubjubCoordinate value 0, .jubjubCoordinate value 1]))
  | ty, name => do pure (.popeq (storedAligned ty (← nativeRead ty name)))

def nativePathKeys (keys : List PathKey) : Except String (List Aligned) :=
  keys.mapM fun key => match key with
    | .mk ty value => nativeAligned ty value

private def checkedRecordFields (environment : Types.CompositeEnv) (type : Types.CompositeType) :
    Except String (List (String × Ty)) :=
  LedgerValueType.ledgerRecordFields environment type

def recordSchemaForFields (environment : Types.CompositeEnv)
    (type : Types.CompositeType) (fields : List (String × Ty)) : Except String Lean.Json := do
  if fields.all (fun (_, ty) => ty == .native) then
    let compiled ← (Types.compileType environment type).mapError (·.message)
    Types.schemaJson compiled
  else
    let .structure id := type | throw "mixed ledger records must be named structures"
    pure <| Lean.Json.mkObj [
      ("id", Lean.toJson id),
      ("fields", Lean.toJson (fields.map fun (name, ty) => Lean.Json.mkObj [
        ("name", Lean.toJson name),
        ("type", Lean.toJson (Noctium.NativeExpression.typeName ty))]))]

def recordSchema (environment : Types.CompositeEnv) (type : Types.CompositeType) :
    Except String Lean.Json := do
  let fields ← checkedRecordFields environment type
  recordSchemaForFields environment type fields

def cellRecordSchema (environment : Types.CompositeEnv) (type : Types.CompositeType) :
    Except String Lean.Json := do
  let fields ← LedgerValueType.cellRecordFields environment type
  let hasNested : Bool := match type with
    | .structure id =>
      (environment.structures.find? (fun item : Types.StructDecl => item.id == id)).any
        fun declaration : Types.StructDecl =>
        declaration.fields.any fun field : Types.Field => match field.type with
          | .structure _ => true
          | _ => false
    | _ => false
  if hasNested then do
    let schemaEnvironment := LedgerValueType.cellRecordSchemaEnvironment environment
    let compiled ← (Types.compileType schemaEnvironment type).mapError Types.LayoutDiagnostic.message
    Types.schemaJson compiled
  else recordSchemaForFields environment type fields

/-- Produce the checked key schema used by a root record-key Map. -/
def ledgerRecordSchema (environment : Types.CompositeEnv) (type : Types.CompositeType) :
    Except String Lean.Json := do
  let fields ← LedgerValueType.recordMapKeyFields environment type
  recordSchemaForFields environment type fields

/-- Produce the checked record schema used by a typed record Set key. -/
def recordSetSchema (environment : Types.CompositeEnv) (type : Types.CompositeType) :
    Except String Lean.Json := do
  let fields ← LedgerValueType.recordSetKeyFields environment type
  recordSchemaForFields environment type fields

/-- Produce the record schema shared by List operations and state metadata. -/
def listElementOperationSchema (environment : Types.CompositeEnv)
    (type : Types.CompositeType) : Except String Lean.Json :=
  match type with
  | .scalar ty => pure (Lean.Json.str (Noctium.NativeExpression.typeName ty))
  | _ => do
    let nested : Bool := match type with
      | .structure id =>
        let declaration := environment.structures.find? (fun item : Types.StructDecl => item.id == id)
        declaration.any fun item : Types.StructDecl =>
          item.fields.any fun field : Types.Field => match field.type with
            | .structure _ => true
            | _ => false
      | _ => false
    if nested then do
      let compiled ← (Types.compileType environment type).mapError Types.LayoutDiagnostic.message
      Types.schemaJson compiled
    else do
      match LedgerValueType.recordFields environment type with
      | .ok _ => recordSchema environment type
      | .error _ => do
        let fields ← LedgerValueType.listElementFields environment type
        let .structure id := type | throw "List records must be named structures"
        pure <| Lean.Json.mkObj [
          ("id", Lean.toJson id),
          ("fields", Lean.toJson (fields.map fun (name, ty) => Lean.Json.mkObj [
            ("name", Lean.toJson name),
            ("type", Lean.toJson (Noctium.NativeExpression.typeName ty))]))]

def listHeadParts (environment : Types.CompositeEnv)
    (type : Types.CompositeType) (destination : String)
    (fields destinations : List (String × Ty)) : Except String (Lean.Json × List LedgerFieldExpr × Read) := do
  unless fields.map Prod.snd == destinations.map Prod.snd do
    throw "List head destination type mismatch"
  let schema ← listElementOperationSchema environment type
  match type with
  | .scalar ty => do
    unless fields.map Prod.snd == [ty] && destinations == [(destination, ty)] do
      throw "scalar List head requires one destination matching its read name"
    pure (schema, [refLedgerFieldExpr destination ty], {name := destination, ty})
  | _ => do
    let components := destinations
    let values := destinations.map fun (field, ty) => refLedgerFieldExpr field ty
    let read : Read := {name := destination, ty := Ty.native, components := components, schema := some schema}
    pure (schema, values, read)

end Noctium.Backend.Impact
