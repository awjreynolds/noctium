import Noctium.Backend.StateJson
import Noctium.CallContinuations
import Noctium.EntryPointHash
import Noctium.Migration
import Noctium.StateLayout
import Noctium.Target
import Std.Data.TreeMap.Raw.Lemmas
import Std.Data.TreeMap.Raw.WF

namespace Noctium.Compiler

open Lean

def artifactName (name : Name) : String := name.toString

def nativeCircuitFile (contract : Name) (ep : Entrypoint) : String :=
  artifactName contract ++ "." ++ ep.name ++ ".zkir"

def nativePlanFile (contract : Name) (ep : Entrypoint) : String :=
  artifactName contract ++ "." ++ ep.name ++ ".impact.json"

def returnViewsJsonChecked (views : List ReturnView) : Except String Json := do
  let encoded ← views.toArray.mapM fun view => do
    let schema : Except String Json := do
      let compiled ← (Types.compileType view.environment view.type Types.defaultLimits).mapError
        fun diagnostic => diagnostic.message
      Types.schemaJson compiled
    let schema ← schema.mapError (s!"return '{view.name}' has no valid schema: " ++ ·)
    let nominalUIntFields := view.nominalUIntFields.map fun field => Json.mkObj [
      ("path", toJson field.path),
      ("name", toJson field.nominalUInt.name),
      ("maximum", toJson (toString field.nominalUInt.maximum))]
    let nominalFields := if nominalUIntFields.isEmpty then [] else [
      ("nominalUIntFields", toJson nominalUIntFields)]
    let packedBytesFields := view.packedBytesFields.map fun field => Json.mkObj [
      ("leafOffset", toJson field.leafOffset),
      ("byteLength", toJson field.byteLength),
      ("fields", toJson field.fields),
      ("chunkWidths", toJson field.chunkWidths)]
    let packedFields := if packedBytesFields.isEmpty then [] else [
      ("packedBytesFields", toJson packedBytesFields)]
    pure (Json.mkObj ([
      ("name", toJson view.name),
      ("schema", schema),
      ("fields", toJson view.fields)] ++ nominalFields ++ packedFields))
  pure (Json.arr encoded)

private def returnViewsJson (views : List ReturnView) : Json :=
  schemaJsonOrInvalid (returnViewsJsonChecked views)


private partial def typeSchemaUsesOpaqueBytes : Json → _root_.Bool
  | .str name => name == "OpaqueBytes"
  | .arr items => items.toList.any typeSchemaUsesOpaqueBytes
  | .obj fields => fields.toList.any (typeSchemaUsesOpaqueBytes ∘ Prod.snd)
  | _ => _root_.Bool.false

private def binaryKeySchema (schema : Json) : _root_.Bool := Id.run do
  let mut current := (schema.getObjVal? "tree").toOption.getD schema
  for _ in [:16] do
    if let .ok key := current.getObjVal? "set" then return typeSchemaUsesOpaqueBytes key
    let .ok (.arr parts) := current.getObjVal? "map" | return _root_.Bool.false
    let [key, value] := parts.toList | return _root_.Bool.false
    if typeSchemaUsesOpaqueBytes key then return _root_.Bool.true
    current := value
  return _root_.Bool.false

private def returnViewUsesOpaqueBytes (view : ReturnView) : _root_.Bool :=
  match Types.compileType view.environment view.type Types.defaultLimits with
  | .ok compiled => (Types.schemaJson compiled).toOption.any typeSchemaUsesOpaqueBytes
  | .error _ => _root_.Bool.false

private def continuationJson (site : CallContinuation) : Json :=
  let field := fun (name : String) (ty : Ty) =>
    Json.mkObj [("name", toJson name), ("type", toJson (NativeExpression.typeName ty))]
  let result := fun (name : String) (ty : Ty) =>
    match site.resultGroup, site.resultNominals.lookup name with
    | some _, some nominal => Json.mkObj [("name", toJson name), ("nominal", toJson nominal),
        ("type", toJson (NativeExpression.typeName ty))]
    | _, _ => field name ty
  let layout := Json.mkObj (
    site.argumentGroup.toList.map (fun name => ("argumentGroup", toJson name)) ++
    site.resultGroup.toList.map (fun name => ("resultGroup", toJson name)) ++ [
    ("interface", toJson site.interfaceName), ("method", toJson site.method),
    ("parameters", toJson (site.arguments.map fun arg => field arg.name arg.ty)),
    ("returns", toJson (site.results.map fun (name, ty) => result name ty))])
  let values := site.arguments.map fun arg => (arg.name, NativeExpression.toJson arg.value)
  Json.mkObj [
    ("id", toJson site.index),
    ("span", Json.mkObj [("file", toJson site.span.file), ("line", toJson site.span.line),
      ("column", toJson site.span.column)]),
    ("guard", NativeExpression.toJson (site.guard.getD (.bool Bool.true))),
    ("target", NativeExpression.toJson site.target),
    ("layout", layout),
    ("interfaceDigest", toJson (EntryPointHash.sha256Hex layout.compress.toUTF8)),
    ("arguments", if site.argumentGroup.isSome then Json.mkObj values
      else toJson (values.map Prod.snd)),
    ("opening", toJson site.opening), ("wires", toJson site.wires)]

def nativePlanJson (profile : TargetProfile) (contractName : Name)
    (state : List StateDecl) (ctor : Option Constructor)
    (ep : Entrypoint) (plan : Backend.Impact.Plan)
    (standaloneFile : _root_.Bool := Bool.true) (inputViews : List CallInputView := [])
    (declaration : Name := ep.circuit.name.toName) :
    Json := Id.run do
  let publicReadCount := Backend.Impact.publicInputReadCount ep.circuit.inputs
  let reads := plan.reads.zipIdx.map fun (indexedRead : Backend.Impact.Read × Nat) =>
    let item := indexedRead.1
    let index := indexedRead.2
    let projections : List (String × Json) := if index < publicReadCount then [] else match item.ty with
      | .bytes _ | .jubjubPoint => [("projections", toJson ((Backend.Impact.Read.bindings item).map fun (binding : String × Ty) => Json.mkObj [
          ("name", toJson binding.1), ("type", toJson (NativeExpression.typeName binding.2))]))]
      | _ => []
    Json.mkObj ([
      ("name", toJson item.name),
      ("type", toJson (if item.schema.isSome then "Composite" else NativeExpression.typeName item.ty))] ++
      (match item.schema with
        | none => []
        | some schema => [
            ("components", toJson (item.components.map fun (name, ty) => Json.mkObj [
              ("name", toJson name), ("type", toJson (NativeExpression.typeName ty))])),
            ("schema", schema)]) ++ projections ++
      (match item.guard with
        | none => []
        | some guard => [("guard", NativeExpression.toJson guard)]))
  let targetPlanFields := [("target", toJson profile.name), ("targetProfile", toJson profile)]
  let returnFields := if ep.returns.isEmpty then [] else [
    ("returns", toJson (ep.returns.map fun returned => Json.mkObj [
      ("name", toJson returned.name), ("type", toJson (NativeExpression.typeName returned.ty)),
      ("visibility", toJson ("public" : String)),
      ("expression", NativeExpression.toJson returned.value)]))]
  let returnViewFields := if ep.returnViews.isEmpty then [] else [
    ("returnViews", returnViewsJson ep.returnViews)]
  let callInputFields := if ep.callInputs.isEmpty then [] else [
    ("callInputs", toJson ep.callInputs)]
  let callInputViewFields := if ep.callInputViews.isEmpty then [] else [
    ("callInputViews", inputViewsJson ep.callInputViews)]
  let constructorFields := match ctor with
    | none => []
    | some value => [("constructor", constructorJson value)]
  let circuit := circuitSchemaJson ep.circuit.name.toName ep.circuit standaloneFile inputViews
    declaration
  let schemaVersion : Nat := 2
  let opaqueBytesUsed :=
    (state.map stateJson).any (fun declaration =>
      (declaration.getObjVal? "kind").toOption.any typeSchemaUsesOpaqueBytes) ||
    ep.circuit.inputs.any (fun input => input.ty == .opaqueBytes) ||
    ep.circuit.outputs.any (fun result => result.ty == .opaqueBytes) ||
    plan.reads.any (fun item => item.ty == .opaqueBytes ||
      item.schema.any typeSchemaUsesOpaqueBytes) ||
    ep.returns.any (fun result => result.ty == .opaqueBytes) ||
    ep.returnViews.any returnViewUsesOpaqueBytes
  let binaryKeys := state.any fun decl =>
    ((stateJson decl).getObjVal? "kind").toOption.any binaryKeySchema
  let codecFields := if opaqueBytesUsed then
    [("opaqueBytesCodec", toJson (if binaryKeys then "compact-key-v1" else "suffix-01-v1"))] else []
  return Json.mkObj ([
    ("schemaVersion", toJson schemaVersion)] ++ (if ep.continuations.isEmpty then [] else [("continuations", toJson (ep.continuations.map continuationJson))]) ++ targetPlanFields ++ codecFields ++ [
    ("contractName", toJson contractName.toString),
    ("entrypoint", toJson ep.name), ("nativeCircuitFile", toJson (nativeCircuitFile contractName ep)),
    ("stateLayout", StateLayout.json), ("state", toJson (state.map stateJson)),
    ("circuit", circuit),
    ("operations", nativeOperationsJson plan),
    ] ++ constructorFields ++ callInputFields ++ callInputViewFields ++ returnFields ++ returnViewFields ++ [
    ("reads", toJson reads),
    ("guards", toJson (plan.guards.map NativeExpression.toJson))])

def withPriorState (migration : Migration) : Json → Json
  | .obj fields => .obj (fields.insert "priorState" (toJson (migration.priorState.map stateJson)))
  | plan => plan

private def checkContinuations (ep : Entrypoint) : Except String Unit := do
  if ep.continuations.isEmpty then return
  let claims := ep.effects.zipIdx.filter fun (effect, _) =>
    match effect with
    | .claimContractCall .. => Bool.true
    | _ => Bool.false
  unless claims.length == ep.continuations.length do
    throw "each typed call requires one claim"
  for site in ep.continuations, (effect, index) in claims do
    unless site.index == index && effectJson site.claim == effectJson effect &&
        site.guard.map NativeExpression.toJson == (ep.effectGuardAt index).map NativeExpression.toJson do
      throw "typed call does not match its ordered guarded claim"
    unless site.argumentGroup.all fun name => !name.isEmpty && !site.arguments.isEmpty &&
        uniqueNames (site.arguments.map (·.name)) do
      throw "typed call argument record requires a name and distinct fields"
    let validResult := match site.resultGroup with
      | none => site.wires.length ≤ 1
      | some name => !name.isEmpty && !site.results.isEmpty &&
        uniqueNames (site.results.map Prod.fst) &&
        (site.results.map (Ty.nativeCallFieldCount ∘ Prod.snd)).sum ≤ maxEntrypointReturnFields
    unless site.results.length == site.wires.length && validResult &&
        uniqueNames (site.opening :: site.wires) do
      throw "typed call result layout does not match its wires"
  let hidden := CallContinuation.privateInputs ep.continuations
  let suffix := ep.circuit.inputs.drop (ep.circuit.inputs.length - hidden.length)
  let layout := fun (input : Input) => (input.name, input.ty, input.visibility)
  unless suffix.map layout == hidden.map layout &&
      hidden.all (fun input => !ep.callInputs.contains input.name) do
    throw "typed call inputs must form a private ordered suffix"

/-- Return the plan JSON only after checking constructor, state and return schemas. -/
def nativePlanJsonChecked (profile : TargetProfile) (contractName : Name)
    (state : List StateDecl) (ctor : Option Constructor)
    (ep : Entrypoint) (plan : Backend.Impact.Plan)
    (standaloneFile : _root_.Bool := Bool.true)
    (inputViews : List CallInputView := [])
    (declaration : Name := ep.circuit.name.toName) : Except String Json := do
  checkContinuations ep
  match ctor with
  | none => pure ()
  | some value => discard (constructorJsonChecked value)
  let limit := Backend.Impact.rootSegmentLength - 1
  let needsMarkerCheck := state.length > limit
  for declaration in state do
    let encoded ← stateJsonChecked declaration
    if needsMarkerCheck && (encoded.getObjVal? "kind").toOption.any typeSchemaUsesOpaqueBytes then
      throw s!"a contract storing OpaqueBytes has at most {limit} ledger fields"
  discard (returnViewsJsonChecked ep.returnViews)
  plan.validateActivitySchedule
  plan.checkOperands
  pure (nativePlanJson profile contractName state ctor ep plan standaloneFile inputViews declaration)

theorem nativePlanJson_operations (profile : TargetProfile) (contractName : Name)
    (state : List StateDecl) (ctor : Option Constructor)
    (ep : Entrypoint) (plan : Backend.Impact.Plan) (standaloneFile : _root_.Bool)
    (inputViews : List CallInputView := []) {declaration : Name} :
    (nativePlanJson profile contractName state ctor ep plan standaloneFile inputViews
      declaration).getObjVal?
      "operations" = .ok (nativeOperationsJson plan) := by
  unfold nativePlanJson
  change (Json.mkObj _).getObjVal? _ = _
  simp only [Json.mkObj, Json.getObjVal?, Std.TreeMap.Raw.get?_eq_getElem?,
    Std.TreeMap.Raw.ofList_eq_insertMany_empty,
    Std.TreeMap.Raw.getElem?_insertMany_list
      (t := (∅ : Std.TreeMap.Raw String Json compare)) Std.TreeMap.Raw.WF.empty,
    List.findSomeRev?_eq_findSome?_reverse, List.reverse_append, List.findSome?_append]
  cases ctor <;>
    by_cases sites : ep.continuations.isEmpty <;>
    by_cases inputs : ep.callInputs.isEmpty <;>
    by_cases inputViews : ep.callInputViews.isEmpty <;>
    by_cases returns : ep.returns.isEmpty <;>
    by_cases views : ep.returnViews.isEmpty <;>
    simp [sites, inputs, inputViews, returns, views, List.reverse_cons] <;> rfl

end Noctium.Compiler
