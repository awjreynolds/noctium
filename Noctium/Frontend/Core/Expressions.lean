import Noctium.Frontend.Core.Grammar

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

def sourceTypeDeclared (env : Environment) (name : String) : _root_.Bool :=
  (noctiumNominalEnumTypeRegistry.getState env).any (·.1 == name) ||
  (noctiumNominalUIntTypeRegistry.getState env).any (·.1 == name) ||
  (noctiumNominalFieldTypeRegistry.getState env).any (·.1 == name) ||
  (noctiumImportedModuleTypeRegistry.getState env).any (·.1 == name)

@[command_elab noctiumEnumTypeCommand] unsafe def elabNoctiumEnumType : CommandElab := fun stx => do
  match stx with
  | `(noctium_enum $name:ident where $members:ident* end) => do
    let fullName := ((← getCurrNamespace) ++ name.getId).toString
    unless Types.validDeclId fullName do
      throwErrorAt name s!"invalid fieldless enum identity '{fullName}'"
    if sourceTypeDeclared (← getEnv) fullName then
      throwErrorAt name s!"duplicate Noctium source type '{name.getId}'"
    let variants := members.toList.map fun variant =>
      ({name := variant.getId.toString} : Types.VariantDecl)
    unless !variants.isEmpty do
      throwErrorAt name "a fieldless enum must declare at least one variant"
    let declaration : Types.EnumDecl := {id := fullName, variants}
    let environment : Types.CompositeEnv := {enumerations := [declaration]}
    match environment.validate Types.defaultLimits with
    | .error diagnostic => throwErrorAt stx diagnostic.message
    | .ok _ => pure ()
    modifyEnv fun env => noctiumNominalEnumTypeRegistry.addEntry env
      (fullName, {declaration})
  | _ => throwUnsupportedSyntax

@[command_elab noctiumUIntTypeCommand] unsafe def elabNoctiumUIntType : CommandElab := fun stx => do
  match stx with
  | `(noctium_uint_type $name:ident := UInt $bits:num) => do
    let fullName := ((← getCurrNamespace) ++ name.getId).toString
    unless Helpers.validWitnessIdentifier fullName do
      throwErrorAt name s!"nominal UInt identity is invalid or too long: {fullName}"
    let registry := noctiumNominalUIntTypeRegistry.getState (← getEnv)
    if registry.any (·.1 == fullName) then
      throwErrorAt name s!"duplicate nominal UInt type '{name.getId}'"
    if sourceTypeDeclared (← getEnv) fullName then
      throwErrorAt name s!"duplicate Noctium source type '{name.getId}'"
    let maximum ← match ScalarPolicy.sized bits.getNat with
      | .ok (.uint maximum) => pure maximum
      | .error message => throwErrorAt bits message
      | _ => throwErrorAt bits "invalid nominal UInt width"
    let declaration : NominalUIntType := {name := fullName, maximum}
    let typeIdent := mkIdent (name.getId ++ `nominalType)
    let bound : TSyntax `term := ⟨Syntax.mkNumLit (toString maximum)⟩
    elabCommand (← `(def $typeIdent : Noctium.NominalUIntType :=
      {name := $(⟨Syntax.mkStrLit fullName⟩), maximum := $bound}))
    modifyEnv fun env => noctiumNominalUIntTypeRegistry.addEntry env (fullName, declaration)
  | _ => throwUnsupportedSyntax

namespace Frontend.Core.Internal

structure CircuitTupleInput where
  name : String
  aliases : List String

def circuitTupleInputFields? (stx : TSyntax `nltype) :
    Option (List (TSyntax `nltype)) := do
  let `(nltype| [$fields:nltype,*]) := stx | none
  pure fields.getElems.toList

private def tupleHashInput? (visible : List CircuitTupleInput) (form : Surface.Form Tree) :
    Option (CircuitTupleInput × Option Tree) := do
  let (value, opening) ← match form with
    | .hash (.persistentValue value) => some (value, none)
    | .hash (.persistentValueCommit value opening) => some (value, some opening)
    | _ => none
  let .control (.name name) := value.form | none
  return (← visible.find? (·.name == name.getId.toString), opening)

partial def resolveCircuitTupleProjections
    (tupleInputs : List CircuitTupleInput) (stx : TSyntax `nlexpr) :
    CommandElabM (TSyntax `nlexpr) := do
  let rec go (visible : List CircuitTupleInput) (raw : Syntax) : CommandElabM Syntax := do
    let expression : TSyntax `nlexpr := ⟨raw⟩
    let form := (readTree expression).form
    if let some (input, opening) := tupleHashInput? visible form then
      let fields ← input.aliases.toArray.mapM fun alias => do
        let id := mkIdent (Name.mkSimple alias)
        let itemExpr ← `(nlexpr| $id:ident)
        `(noctium_tuple_item| $itemExpr:nlexpr)
      let tuple ← `(nlexpr| tuple($fields,*))
      if let some opening := opening then
        let opening : TSyntax `nlexpr := ⟨← go visible opening.source.raw⟩
        return (← `(nlexpr| persistentCommit($tuple, $opening))).raw
      return (← `(nlexpr| persistentHash($tuple))).raw
    match form with
    | .control (.tupleAt name index) => do
      let some input := visible.find? (·.name == name.getId.toString)
        | throwErrorAt name s!"unknown Noctium tuple input '{name.getId}'"
      let some alias := input.aliases[index.getNat]?
        | throwErrorAt index s!"tuple index {index.getNat} is out of bounds for '{name.getId}' with {input.aliases.length} fields.\nhelp: Positions start at 0. The last one is {input.aliases.length - 1}."
      let identifier : TSyntax `ident := ⟨mkIdent (Name.mkSimple alias)⟩
      return (← `(nlexpr| $identifier:ident)).raw
    | .control (.binding name value body) => do
      let value : TSyntax `nlexpr := ⟨← go visible value.source.raw⟩
      let body : TSyntax `nlexpr := ⟨← go (visible.filter (·.name != name.getId.toString)) body.source.raw⟩
      return (← `(nlexpr| let $name:ident := $value in $body)).raw
    | .control (.name name) => do
      if visible.any (·.name == name.getId.toString) then
        throwErrorAt name s!"tuple input '{name.getId}' requires an index.\nhelp: Write 'tupleAt({name.getId}, 0)' for one member. {wholeValueHelp}"
      else
        pure raw
    | _ =>
      match raw with
      | .node info kind args =>
        return .node info kind (← args.mapM (go visible))
      | _ => pure raw
  if tupleInputs.isEmpty then pure stx else return ⟨← go tupleInputs stx.raw⟩

def elaborateInterfaceValues (values : Array (TSyntax `nlinterfacevalue)) :
    CommandElabM (List (String × Ty) × List (String × Name) ×
      List (String × NominalUIntType) ×
      List (String × List (String × Ty))) := do
  let mut fields : List (String × Ty) := []
  let mut contractRefs : List (String × Name) := []
  let mut nominalUInts : List (String × NominalUIntType) := []
  let mut views : List (String × List (String × Ty)) := []
  let mut labels : List String := []
  for value in values do
    let (label, members, refs, memberNominals, isView) ← match value with
      | `(nlinterfacevalue| $field:nlinterfacefield) =>
        match field with
        | `(nlinterfacefield| $name:ident : $type:nltype) => do
          let sourceType ← readCircuitSourceType type
          let refs := (sourceType.contractRef.map fun interface =>
            (name.getId.toString, interface)).toList
          let memberNominals := (sourceType.nominalUInt.map fun nominalUInt =>
            (name.getId.toString, nominalUInt)).toList
          pure (name.getId.toString, [(name.getId.toString, sourceType.type)], refs,
            memberNominals, Bool.false)
        | _ => throwErrorAt field "invalid contract interface field"
      | `(nlinterfacevalue| $label:ident := fields($items:nlinterfacefield,*)) => do
        unless items.getElems.size > 0 do
          throwErrorAt value "contract interface views must contain at least one field"
        let memberValues ← items.getElems.toList.mapM fun
            (item : TSyntax `nlinterfacefield) => do
          let `(nlinterfacefield| $name:ident : $type:nltype) := item
            | throwErrorAt item "invalid contract interface view field"
          let sourceType ← readCircuitSourceType type
          let ref := sourceType.contractRef.map fun interface =>
            (name.getId.toString, interface)
          pure ((name.getId.toString, sourceType.type), ref,
            sourceType.nominalUInt.map fun nominalUInt => (name.getId.toString, nominalUInt))
        pure (label.getId.toString, memberValues.map fun (field, _, _) => field,
          memberValues.flatMap fun (_, ref, _) => ref.toList,
          memberValues.flatMap fun (_, _, nominalUInt) => nominalUInt.toList, Bool.true)
      | _ => throwErrorAt value "invalid contract interface value"
    if labels.contains label then
      throwErrorAt value s!"duplicate contract interface value '{label}'"
    let memberNames := members.map Prod.fst
    unless uniqueNames memberNames do
      throwErrorAt value "duplicate contract interface field"
    if memberNames.any (fun name => fields.any (·.1 == name)) then
      throwErrorAt value "contract interface fields must have unique names"
    labels := label :: labels
    fields := fields ++ members
    contractRefs := contractRefs ++ refs
    nominalUInts := nominalUInts ++ memberNominals
    if isView then views := views ++ [(label, members)]
  pure (fields, contractRefs, nominalUInts, views)

partial def syntaxIdentifiers : Syntax → List String
  | .ident _ _ name _ => [name.toString]
  | .node _ _ children => children.toList.flatMap syntaxIdentifiers
  | _ => []

partial def walk (scope : NameScope) (source : Tree) : CommandElabM (Reading Checked) := do
  let scope := match source.form with
    | .number (.cast ..) => scope
    | _ => scope.within source
  match source.form with
  | .number form => lowerNumber walk scope source form
  | .bytes form => lowerBytes walk scope source form
  | .curve form => lowerCurve walk scope source form
  | .hash form => lowerHash walk scope source form
  | .aggregate form => lowerAggregate scope source form
  | .control form => lowerControl walk scope source form
  | .unknown => throwErrorAt source "unsupported Noctium expression"

def checkedPlainly (scope : NameScope) (source : TSyntax `nlexpr) (type : Ty) :
    CommandElabM Checked :=
  let visit := fun source => return (← walk {scope with mode := .ignored} source).top
  visitAs visit (readTree source) type

def checkedIn (scope : NameScope) (source : TSyntax `nlexpr) (target : CircuitSourceType) :
    CommandElabM Checked := do
  let scope := scope.towards source target
  let expected := match scope.mode with
    | .field => target.nominalField.map NominalType.field
    | .uint => target.nominalUInt.map .uint
    | .ignored => none
  let value ← if let some numeral ← numeralAs? (readTree source) target.type then
      pure (raw (target.type, numeral))
    else pure (← walk scope (readTree source)).top
  unless value.nominal == expected do refuseNominal source value.nominal expected
  pure {value with
    type := target.type, term := ← coerceExpression source value.type target.type value.term}
def checkedExpression (env : Bindings) (stx : TSyntax `nlexpr) (ty : Ty) :
    CommandElabM (TSyntax `term) :=
  return (← checkedPlainly {bindings := env} stx ty).term

abbrev CircuitNominalEnv := List (String × Option NominalUIntType)

def circuitNominalEnvironment (info : CircuitInfo) : CircuitNominalEnv :=
  (info.nominalUIntInputs.map fun (name, nominalUInt) => (name, some nominalUInt)) ++
    (info.nominalUIntOutputs.map fun (name, nominalUInt) => (name, some nominalUInt))

def bindCircuitNominal (env : CircuitNominalEnv) (name : String)
    (nominalUInt : Option NominalUIntType) : CircuitNominalEnv :=
  (name, nominalUInt) :: env.filter (·.1 != name)

def bindNominalEnum (env : List (String × Option NominalEnumType)) (name : String)
    (nominalEnum : Option NominalEnumType) : List (String × Option NominalEnumType) :=
  (name, nominalEnum) :: env.filter (·.1 != name)

partial def nominalEnumForSourceExpression
    (env : List (String × Option NominalEnumType)) (stx : Tree) :
    Option NominalEnumType :=
  match stx.form with
  | .control (.disclose value)
  | .control (.copyValue value) => nominalEnumForSourceExpression env value
  | .control (.name name) => (env.lookup name.getId.toString).join
  | _ => none

def bindContractRef (bindings : List (String × Name)) (name : String)
    (interface : Option Name) : List (String × Name) :=
  let rest := bindings.filter (·.1 != name)
  match interface with
  | none => rest
  | some interface => (name, interface) :: rest

partial def checkedContractRef (bindings : List (String × Name))
    (expression : Tree) : CommandElabM (Option Name) := do
  if bindings.isEmpty then return none
  match expression.form with
  | .control (.name name) => pure (bindings.lookup name.getId.toString)
  | .control (.disclose value) | .control (.copyValue value) =>
    checkedContractRef bindings value
  | .number (.select condition yes no) => do
    if (← checkedContractRef bindings condition).isSome then
      throwErrorAt condition "a contract reference cannot be a selection condition"
    let yesInterface ← checkedContractRef bindings yes
    let noInterface ← checkedContractRef bindings no
    unless yesInterface == noInterface do
      throwErrorAt expression "selected contract references must use the same interface"
    pure yesInterface
  | .control (.binding name value body) => do
    let interface ← checkedContractRef bindings value
    checkedContractRef (bindContractRef bindings name.getId.toString interface) body
  | _ =>
    if (syntaxIdentifiers expression.source.raw).any (fun name => (bindings.lookup name).isSome) then
      throwErrorAt expression "unsupported operation on a typed contract reference"
    pure none

def checkedValue (scope : NameScope) (contractRefs : List (String × Name))
    (value : TSyntax `nlexpr) (target : CircuitSourceType) : CommandElabM Checked := do
  unless (← checkedContractRef contractRefs (readTree value)) == target.contractRef do
    throwErrorAt value "contract reference must match the declared interface"
  checkedIn scope value target

def checkedSourceValue (env : Bindings) (nominalEnv : CircuitNominalEnv)
    (contractRefs : List (String × Name)) (value : TSyntax `nlexpr)
    (target : CircuitSourceType)
    (nominalFields : List (String × Option NominalFieldType) := []) : CommandElabM (TSyntax `term) :=
  return (← checkedValue {bindings := env, nominalUInts := nominalEnv, nominalFields} contractRefs
    value target).term

end Frontend.Core.Internal

end Noctium
