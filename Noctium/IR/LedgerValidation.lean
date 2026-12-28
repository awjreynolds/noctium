import Noctium.IR.ExpressionValidation
import Noctium.IR.LedgerValue

namespace Noctium

def PathKey.validate (caps : Capabilities) (env : TypeEnv) : PathKey → Except String Unit
  | .mk _ value => value.validate caps env

def IR.validateStateScalar (caps : Capabilities) (ty : Ty) : Except String Unit := do
  if ty.isOpaqueString then
    throw "OpaqueString is only supported as a root Bytes32 tree Map value"
  if let .bytes length := ty then
    unless length ≤ maxByteOperationLength do
      throw s!"byte string length exceeds the maximum of {maxByteOperationLength}"
  ty.validate caps

def IR.validateCellOrKeyScalar (caps : Capabilities) (ty : Ty) : Except String Unit := do
  if ty.isOpaqueString then
    ty.validate caps
  else
    validateStateScalar caps ty

open IR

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
    | 0, .numberedSet ty => validateStateScalar caps ty
    | _, .numberedSet _ => throw "NumberedSet requires a root declaration"
    | _, .counter => pure ()
    | _, .merkleTree depth _ => do
      unless 2 ≤ depth && depth ≤ 32 do
        throw "MerkleTree depth must be between 2 and 32"
    | _, .scalar ty => validateStateScalar caps ty
    | mapDepth, .map keyTy value => do
      validateCellOrKeyScalar caps keyTy
      nested (mapDepth + 1) value
    | _, .set keyTy => do
      validateCellOrKeyScalar caps keyTy
    | _, .recordSet environment type => do
      let fields ← LedgerValueType.recordSetKeyFields environment type
      for (_, ty) in fields do
        validateCellOrKeyScalar caps ty
    | mapDepth, .recordMapKey environment type valueTy => do
      let fields ← LedgerValueType.recordMapKeyFieldsAtDepth environment type mapDepth
      for (_, ty) in fields do validateCellOrKeyScalar caps ty
      validateStateScalar caps valueTy
    | mapDepth, .recordMapComposite keyEnvironment keyType valueEnvironment valueType => do
      let keyFields ← LedgerValueType.recordMapKeyFieldsAtDepth keyEnvironment keyType mapDepth
      let valueFields ← LedgerValueType.mapRecordFields valueEnvironment valueType
      for (_, ty) in keyFields do validateCellOrKeyScalar caps ty
      for (_, ty) in valueFields do validateStateScalar caps ty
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

end Noctium
