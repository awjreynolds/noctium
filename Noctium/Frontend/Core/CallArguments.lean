import Noctium.Frontend.Core.Expression.Shared

open Lean Elab Command

namespace Noctium.Frontend.Core.Internal

private inductive CallAbiPart where
  | scalar (type : Ty)
  | view (fields : List (Nat × Ty))
  | viewField
  deriving BEq

private def callAbiShape (fields : List (String × Ty))
    (views : List (String × List (String × Ty))) : List CallAbiPart :=
  let fieldNames := fields.map Prod.fst
  fields.map fun (name, type) =>
    match views.find? (fun (_, members) => members.any (·.1 == name)) with
    | none => .scalar type
    | some (_, members) =>
      if members.head?.map Prod.fst == some name then
        .view (members.map fun (member, type) => (fieldNames.idxOf member, type))
      else .viewField

def CallInterface.singleGroup? (method : CallInterface) : Option String := do
  let [(name, members)] := method.resultViews | none
  guard (members == method.resultFields)
  guard (members.all fun (_, ty) => match ty with
    | .native | .bool | .uint _ | .opaqueBytes | .opaqueString => _root_.Bool.true
    | _ => _root_.Bool.false)
  pure name

def CallInterface.argumentGroup? (method : CallInterface) :
    Option String := do
  let [(name, members)] := method.argumentViews | none
  guard (members == method.argumentFields && method.argumentNominalUInts.isEmpty)
  guard (members.all fun (field, _) => !field.contains '.')
  guard (members.all fun (_, ty) => match ty with
    | .native | .bool | .uint _ => _root_.Bool.true
    | _ => _root_.Bool.false)
  pure name

def CallInterface.supportsCall (method : CallInterface) :
    _root_.Bool :=
  (method.argumentViews.isEmpty || method.argumentGroup?.isSome) &&
  (method.singleGroup?.isSome || (method.resultViews.isEmpty && method.resultFields.length ≤ 1))

def fieldNames (fields : List (String × Ty)) : String :=
  String.intercalate ", " (fields.map Prod.fst)

def CallInterface.recordCall (method : CallInterface) : String :=
  let fields := method.argumentFields.map fun (name, _) => s!"{name} := value"
  "call target." ++ method.operation ++ "({" ++ String.intercalate ", " fields ++ "})"

def scalarRecordFields : Types.Layout → List String
  | .structure _ fields =>
    if fields.all fun (_, layout) => match layout with
      | .scalar _ => _root_.Bool.true
      | _ => _root_.Bool.false
    then fields.map Prod.fst else []
  | _ => []

def sameCallInterfaceShape (expected actual : CallInterface) : _root_.Bool :=
  expected.argumentViews.length == actual.argumentViews.length &&
  expected.resultViews.length == actual.resultViews.length &&
  callAbiShape expected.argumentFields expected.argumentViews ==
    callAbiShape actual.argumentFields actual.argumentViews &&
  callAbiShape expected.resultFields expected.resultViews ==
    callAbiShape actual.resultFields actual.resultViews &&
  expected.argumentFields.map (fun (name, _) => expected.argumentContractRefs.lookup name) ==
    actual.argumentFields.map (fun (name, _) => actual.argumentContractRefs.lookup name) &&
  expected.resultFields.map (fun (name, _) => expected.resultContractRefs.lookup name) ==
    actual.resultFields.map (fun (name, _) => actual.resultContractRefs.lookup name) &&
  expected.argumentFields.map (fun (name, _) => expected.argumentNominalUInts.lookup name) ==
    actual.argumentFields.map (fun (name, _) => actual.argumentNominalUInts.lookup name) &&
  expected.resultFields.map (fun (name, _) => expected.resultNominalUInts.lookup name) ==
    actual.resultFields.map (fun (name, _) => actual.resultNominalUInts.lookup name) &&
  expected.argumentFields.map (fun (name, _) => expected.argumentNominalFields.lookup name) ==
    actual.argumentFields.map (fun (name, _) => actual.argumentNominalFields.lookup name) &&
  expected.resultFields.map (fun (name, _) => expected.resultNominalFields.lookup name) ==
    actual.resultFields.map (fun (name, _) => actual.resultNominalFields.lookup name)

structure CallInterfaceSourceRefs where
  contract : Name
  operation : String
  sourceExport? : Option (Name × String) := none
  argumentContractRefs : List (String × Name) := []
  resultContractRefs : List (String × Name) := []
  argumentNominalUInts : List (String × NominalUIntType) := []
  resultNominalUInts : List (String × NominalUIntType) := []
  argumentNominalFields : List (String × NominalFieldType) := []
  resultNominalFields : List (String × NominalFieldType) := []
  argumentRecords : List (String × List String) := []
  deriving Inhabited

inductive CallArguments where
  | ordered (values : Array (TSyntax `nlexpr))
  | record (fields : Array (TSyntax `noctium_record_field))

private def recordArgument (method : CallInterface) (group : String)
    (fields : Array (TSyntax `noctium_record_field)) (statement : Syntax) :
    CommandElabM (List (TSyntax `nlexpr)) := do
  let expected := s!"Expected fields: {fieldNames method.argumentFields}"
  let mut supplied : List (String × TSyntax `nlexpr) := []
  for field in fields do
    let `(noctium_record_field| $id:ident := $value:nlexpr) := field
      | throwErrorAt field s!"argument '{group}' takes each field by name. {expected}"
    let name := id.getId.toString
    unless method.argumentFields.any (·.1 == name) do
      throwErrorAt id s!"argument '{group}' has unknown field '{name}'. {expected}"
    if supplied.any (·.1 == name) then
      throwErrorAt id s!"argument '{group}' repeats field '{name}'. {expected}"
    supplied := (name, value) :: supplied
  method.argumentFields.mapM fun (name, _) => do
    let some value := supplied.lookup name
      | throwErrorAt statement s!"argument '{group}' misses field '{name}'. {expected}"
    pure value

def callArgumentSources (method : CallInterface) (arguments : CallArguments)
    (statement : Syntax) : CommandElabM (List (TSyntax `nlexpr)) := do
  match arguments, method.argumentGroup? with
  | .record fields, some group => recordArgument method group fields statement
  | .ordered _, some group =>
    throwErrorAt statement s!"argument '{group}' is one record. Write '{method.recordCall}'"
  | .record _, none =>
    throwErrorAt statement s!"'{method.operation}' does not take one flat record of scalar fields. Use callCommitment for other layouts"
  | .ordered values, none =>
    unless method.argumentViews.isEmpty do
      throwErrorAt statement "call requires scalar arguments or one flat record of scalar fields. Use callCommitment for other layouts"
    unless values.size == method.argumentFields.length do
      throwErrorAt statement "call argument count does not match the interface"
    pure values.toList

def namingArgument (method : CallInterface) (name : String)
    (check : CommandElabM α) : CommandElabM α := do
  let some group := method.argumentGroup? | check
  try check catch
    | .error ref message =>
      throwErrorAt ref m!"argument '{group}', field '{name}': {message}\nExpected fields: {fieldNames method.argumentFields}"
    | error => throw error

end Noctium.Frontend.Core.Internal
