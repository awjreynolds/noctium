import Noctium.Frontend.Core.Fields

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

namespace Frontend.Core.Internal

structure ConstructorPatternProjection where
  binding : TSyntax `ident
  index : Nat
  type : Ty

end Frontend.Core.Internal

private def constructorPatternLeaf (site : Syntax) (binding : TSyntax `ident)
    (layout : Types.Layout) (index : Nat) (leafTypes : List Ty) :
    CommandElabM ConstructorPatternProjection := do
  let .scalar _ := layout
    | throwErrorAt site "constructor pattern bindings must select scalar leaves"
  let some type := leafTypes[index]?
    | throwErrorAt site "constructor pattern leaf index is outside the checked payload"
  unless (match type with
      | .native | .bool | .uint _ => _root_.Bool.true
      | _ => _root_.Bool.false) do
    throwErrorAt site "constructor pattern bindings require Native, Bool, or UInt leaves"
  pure {binding, index, type}

namespace Frontend.Core.Internal

partial def constructorPatternProjections
    (pattern : TSyntax `noctium_bind_pattern) (layout : Types.Layout)
    (offset : Nat) (leafTypes : List Ty) :
    CommandElabM (List ConstructorPatternProjection) := do
  match pattern with
  | `(noctium_bind_pattern| $id:ident) =>
    return [← constructorPatternLeaf pattern id layout offset leafTypes]
  | `(noctium_bind_pattern| _) => pure []
  | `(noctium_bind_pattern| [$items,*]) => do
    let .tuple layouts := layout
      | throwErrorAt pattern "tuple constructor pattern requires a tuple payload value"
    unless items.getElems.size == layouts.length do
      throwErrorAt pattern s!"tuple constructor pattern requires exactly {layouts.length} positions"
    let mut projections := []
    let mut index := offset
    for (item, child) in items.getElems.toList.zip layouts do
      projections := projections ++ (← constructorPatternProjections item child index leafTypes)
      index := index + child.leafCount
    pure projections
  | `(noctium_bind_pattern| {$fields,*}) => do
    let .structure _ layouts := layout
      | throwErrorAt pattern "record constructor pattern requires a named record payload value"
    let mut seen : List String := []
    let mut projections := []
    for field in fields.getElems do
      let `(noctium_bind_field| $name:ident $[:= $nested:noctium_bind_pattern]?) := field
        | throwErrorAt field "invalid constructor record pattern field"
      let key := name.getId.toString
      if seen.contains key then
        throwErrorAt name s!"duplicate constructor record pattern field '{key}'"
      let some fieldIndex := layouts.findIdx? (·.1 == key)
        | throwErrorAt name s!"unknown constructor record pattern field '{key}'"
      let some (_, child) := layouts[fieldIndex]?
        | throwErrorAt name "checked constructor record field index is missing"
      let childOffset := offset + (layouts.take fieldIndex).foldl
        (fun total item => total + item.2.leafCount) 0
      let selected ← match nested with
        | none => pure [← constructorPatternLeaf name.raw name child childOffset leafTypes]
        | some nestedPattern =>
          constructorPatternProjections nestedPattern child childOffset leafTypes
      seen := seen ++ [key]
      projections := projections ++ selected
    pure projections
  | _ => throwErrorAt pattern "constructor pattern must use a name, wildcard, record, or tuple pattern"

def elaborateScalarListDecl (keys : List (TSyntax `nltype)) (elementTy : Ty) :
    CommandElabM (StateKind × TSyntax `term) := do
  let mut valueSchema := LedgerValueType.«list» {} (.scalar elementTy)
  let mut valueTerm ← `(Noctium.LedgerValueType.«list» {}
    (Noctium.Types.CompositeType.scalar $(← tyTerm elementTy)))
  for key in keys.reverse do
    let keyTy ← readTy key
    valueSchema := .map keyTy valueSchema
    valueTerm ← `(Noctium.LedgerValueType.map $(← tyTerm keyTy) $valueTerm)
  pure (.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))

/-- Reuse registered typed witness control. The constructor supplies public
parameters by name. Only the circuit's disclosed scalar output becomes a local. -/
unsafe def constructorWitnessTerm (source : TSyntax `ident)
    (parameters : List (String × CircuitSourceType)) (name : String) (resultType : CircuitSourceType) :
    CommandElabM (TSyntax `term) := do
  let ty := resultType.type
  let circuitName ← liftCoreM <| resolveGlobalConstNoOverload source
  let some info := (witnessRegistry.getState (← getEnv)).find? (·.declaration == circuitName)
    | throwErrorAt source "constructor witness requires a registered witness circuit"
  let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program info.sourceName
  let some exported := program.exports.find? (·.name == info.exportName)
    | throwErrorAt source "missing constructor witness export"
  let some declaration := program.declarations.find? (·.id == exported.target)
    | throwErrorAt source "missing constructor witness declaration"
  let some registered := (circuitRegistry.getState (← getEnv)).find? (·.declName == circuitName)
    | throwErrorAt source "missing typed constructor witness signature"
  -- Authored UInt identity lives on the circuit, explicit programs attach
  -- identity to their declaration. Neither label survives as a native Ty.
  let resultUInt := registered.nominalUIntOutputs.head?.map Prod.snd <|> declaration.nominalUIntResult
  unless declaration.result == .scalar ty && resultUInt == resultType.nominalUInt &&
      (registered.outputTraces.isEmpty || !ty.isBytes) && registered.contractRefBindings.isEmpty &&
      registered.nominalEnumOutputs.isEmpty &&
      declaration.nominalFieldResult == resultType.nominalField.map (·.name) &&
      resultType.contractRef.isNone && resultType.nominalEnum.isNone do
    throwErrorAt source "constructor witness result type mismatch"
  unless exported.compositeInputs.isEmpty && exported.inputs.length == declaration.parameters.length do
    throwErrorAt source "constructor witness requires matching public scalar parameters"
  for (input, formal) in exported.inputs.zip declaration.parameters do
    let some actual := parameters.lookup input.name
      | throwErrorAt source "constructor witness requires matching public scalar parameters"
    let inputUInt := registered.nominalUIntInputs.lookup input.name <|>
      declaration.nominalUIntParameters.lookup formal.name
    unless input.visibility == .«public» && actual.type == input.ty &&
        inputUInt == actual.nominalUInt && (registered.nominalEnumInputs.lookup input.name).isNone &&
        declaration.nominalFieldParameters.lookup formal.name == actual.nominalField.map (·.name) &&
        actual.nominalEnum.isNone && actual.contractRef.isNone do
      throwErrorAt source "constructor witness requires matching public scalar parameters"
  let prepared ← match Witness.prepare program info.exportName circuitName.toString info.outputName with
    | .ok prepared => pure prepared
    | .error diagnostic => throwErrorAt source diagnostic.message
  let [result] := prepared.circuit.outputs
    | throwErrorAt source "constructor witness must return one disclosed scalar"
  unless result.ty == ty do throwErrorAt source "constructor witness result type mismatch"
  `(some (Noctium.ConstructorWitness.mk $(stringTerm name) $(← tyTerm ty)
    $(stringTerm circuitName.toString) $(stringTerm prepared.plan.compress)))

-- The caller is always absent at deployment. Resolve the four components
-- locally so the deployer cannot supply them as constructor arguments.
def constructorCallerBindings? (initializer : TSyntax `nlconstructorinit)
    (parameters : List String) (bindings : Bindings) : CommandElabM (Option Bindings) := do
  let `(nlconstructorinit| readCaller as ($present:ident, $isContract:ident,
      $contractId:ident, $userId:ident)) := initializer | return none
  let missingCaller ← `(Noctium.Expr.bool Bool.false)
  let zero ← `(Noctium.Expr.bytes32Literal (List.replicate 32 0))
  let mut extended := bindings
  for (id, ty, value) in [(present, Ty.bool, missingCaller), (isContract, .bool, missingCaller),
      (contractId, .bytes 32, zero), (userId, .bytes 32, zero)] do
    let name := id.getId.toString
    if parameters.contains name || extended.any (·.1 == name) then
      throwErrorAt id s!"duplicate constructor binding '{name}'"
    extended := (name, ty, value) :: extended
  return some extended

def constructorStatement? (step : TSyntax `nlconstructorinit) :
    CommandElabM (Option (TSyntax `nlstatement)) := do
  match step with
  | `(nlconstructorinit| pushFront $id:ident := $v:nlexpr) =>
    return some (← `(nlstatement| pushFront $id:ident := $v:nlexpr))
  | `(nlconstructorinit| when $c:nlexpr pushFront $id:ident := $v:nlexpr) =>
    return some (← `(nlstatement| when $c:nlexpr pushFront $id:ident := $v:nlexpr))
  | `(nlconstructorinit| read $p:nlpath as $id:ident) =>
    return some (← `(nlstatement| read $p:nlpath as $id:ident))
  | `(nlconstructorinit| member $p:nlpath as $id:ident) =>
    return some (← `(nlstatement| member $p:nlpath as $id:ident))
  | `(nlconstructorinit| assert $v:nlexpr, $msg:str) =>
    return some (← `(nlstatement| assert $v:nlexpr, $msg:str))
  | `(nlconstructorinit| remove $p:nlpath) =>
    return some (← `(nlstatement| remove $p:nlpath))
  | `(nlconstructorinit| reset $p:nlpath) =>
    return some (← `(nlstatement| reset $p:nlpath))
  | `(nlconstructorinit| decrement $p:nlpath by $v:nlexpr) =>
    return some (← `(nlstatement| decrement $p:nlpath by $v:nlexpr))
  | `(nlconstructorinit| for $id:ident in $lo:num ..< $hi:num do $body:nlstatement* end) =>
    return some (← `(nlstatement| for $id:ident in $lo:num ..< $hi:num do $body* end))
  | `(nlconstructorinit| let $id:ident := $value:nlexpr) =>
    return some (← `(nlstatement| let $id:ident := $value:nlexpr))
  | `(nlconstructorinit| $id:ident($args:ident,*)) =>
    return some (← `(nlstatement| $id:ident($args,*)))
  | `(nlconstructorinit| if $test:nlexpr then { $yes:nlstatement* } else { $no:nlstatement* }) =>
    return some (← `(nlstatement| if $test:nlexpr then { $yes* } else { $no* }))
  | _ => pure none

def constructorMerkleAction? (state : EntryEffects) (step : TSyntax `nlconstructorinit) :
    CommandElabM (Option (TSyntax `term)) := do
  let finish := fun (id : TSyntax `ident) (hash : TSyntax `term) (index : Option (TSyntax `nlexpr)) => do
    unless (state.merkleLeafTypes.lookup id.getId.toString).isSome do
      throwErrorAt id "constructor insert requires a declared MerkleTree"
    let position ← match index with
      | none => `(none)
      | some expr => `(some $(← checkedExpression state.env expr (.uint (2 ^ 64 - 1))))
    return some (← `(Noctium.ConstructorAction.merkleInsert $(stringTerm id.getId.toString) $hash $position))
  let typed := fun (id : TSyntax `ident) (value : Option (TSyntax `nlledgervalue))
      (index : Option (TSyntax `nlexpr)) (fieldOnly : _root_.Bool) => do
    let some ty := state.merkleLeafTypes.lookup id.getId.toString
      | throwErrorAt id "constructor insert requires a declared MerkleTree"
    if fieldOnly && ty != .scalar .native then
      throwErrorAt id "insertField requires a Native MerkleTree leaf"
    finish id (← merkleLeafHash (← merkleLeafValues state ty value)) index
  match step with
  | `(nlconstructorinit| insertHash $id:ident := $value:nlexpr) =>
    finish id (← checkedExpression state.env value (.bytes 32)) none
  | `(nlconstructorinit| insertHashIndex $id:ident at $index:nlexpr := $value:nlexpr) =>
    finish id (← checkedExpression state.env value (.bytes 32)) (some index)
  | `(nlconstructorinit| insertField $id:ident := $value:nlexpr) =>
    typed id (some (← `(nlledgervalue| $value:nlexpr))) none Bool.true
  | `(nlconstructorinit| insertFieldIndex $id:ident at $index:nlexpr := $value:nlexpr) =>
    typed id (some (← `(nlledgervalue| $value:nlexpr))) (some index) Bool.true
  | `(nlconstructorinit| insertLeaf $id:ident := $value:nlledgervalue) =>
    typed id (some value) none Bool.false
  | `(nlconstructorinit| insertLeafIndex $id:ident at $index:nlexpr := $value:nlledgervalue) =>
    typed id (some value) (some index) Bool.false
  | `(nlconstructorinit| insertLeafDefault $id:ident at $index:nlexpr) =>
    typed id none (some index) Bool.false
  | _ => pure none

def cellReads (source : Syntax) : List String := Id.run do
  let mut names := []
  for node in source.topDown do
    if let `(Noctium.Effect.readCell $name:str $_ $_) := node then
      names := name.getString :: names
  return names

def duplicateInitializer (destination : String) (isRecord : _root_.Bool := _root_.Bool.false) : String :=
  let help := if isRecord then
    s!"Combine both initial values in one 'initialize {destination}' statement."
    else s!"Keep only one 'initialize {destination}' statement."
  s!"The constructor sets '{destination}' twice.\nhelp: {help}"

end Frontend.Core.Internal

end Noctium
