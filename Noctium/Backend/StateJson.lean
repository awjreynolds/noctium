import Noctium.Backend.OperationJson

namespace Noctium.Compiler

open Lean

private def treeJson (rootCell mapValue : _root_.Bool) : LedgerValueType → Except String Json
  | .scalar ty => pure (Json.mkObj [("scalar", toJson (NativeExpression.typeName ty))])
  | .map keyTy value => do
    pure (Json.mkObj [("map", toJson [toJson (NativeExpression.typeName keyTy),
      ← treeJson Bool.false Bool.true value])])
  | .set keyTy => pure (Json.mkObj [("set", toJson (NativeExpression.typeName keyTy))])
  | .recordSet environment type => do
    pure (Json.mkObj [("set", composite (← Backend.Impact.recordSetSchema environment type))])
  | .recordMapKey environment type valueTy => do
    pure (Json.mkObj [("map", toJson [
      composite (← Backend.Impact.ledgerRecordSchema environment type),
      Json.mkObj [("scalar", toJson (NativeExpression.typeName valueTy))]])])
  | .recordMapComposite keyEnvironment keyType valueEnvironment valueType => do
    pure (Json.mkObj [("map", toJson [
      composite (← Backend.Impact.ledgerRecordSchema keyEnvironment keyType),
      composite (← Backend.Impact.cellRecordSchema valueEnvironment valueType)])])
  | .composite environment type =>
    composite <$> if rootCell || mapValue then Backend.Impact.cellRecordSchema environment type
      else Backend.Impact.recordSchema environment type
  | .list _ (.scalar ty) =>
    pure (Json.mkObj [("list", Json.mkObj [("scalar", toJson (NativeExpression.typeName ty))])])
  | .list environment type => do
    pure (Json.mkObj [("list",
      composite (← Backend.Impact.listElementOperationSchema environment type))])
  | .numberedSet ty => pure (Json.mkObj [("numberedSet", toJson (NativeExpression.typeName ty))])
  | .counter => pure (Json.mkObj [("counter", toJson Bool.true)])
  | .merkleTree depth historic => pure (Json.mkObj (
      [("merkleTree", toJson depth)] ++
      (if historic then [("historic", toJson Bool.true)] else [])))
where
  composite (schema : Json) : Json := Json.mkObj [("composite", schema)]

def stateJsonChecked (state : StateDecl) : Except String Json := do
  let kind ← match state.kind with
    | .cell ty => pure (Json.mkObj [("cell", toJson (NativeExpression.typeName ty))])
    | .map kt vt => pure (Json.mkObj [("map", toJson [NativeExpression.typeName kt, NativeExpression.typeName vt])])
    | .tree value => do
      let encoded ← (treeJson Bool.true Bool.false value).mapError
        (s!"state '{state.name}' has no valid record schema: " ++ ·)
      pure (Json.mkObj [("tree", encoded)])
    | .merkleTree depth => pure (Json.mkObj [("merkleTree", toJson depth)])
    | .historicMerkleTree depth => pure (Json.mkObj [
        ("merkleTree", toJson depth), ("historic", toJson Bool.true)])
    | .opaqueString => pure (Json.mkObj [("opaqueString", toJson Bool.true)])
  pure (Json.mkObj ([("name", toJson state.name), ("kind", kind)] ++
    (if state.sealed then [("sealed", toJson Bool.true)] else [])))

def schemaJsonOrInvalid : Except String Json → Json
  | .ok json => json
  | .error message => Json.mkObj [("invalidSchema", toJson message)]

def stateJson (state : StateDecl) : Json :=
  schemaJsonOrInvalid (stateJsonChecked state)

private def constructorTypeName : ConstructorType → String
  | .scalar ty => NativeExpression.typeName ty
  | .opaqueString => "OpaqueString"

private def constructorParameterJson (parameter : ConstructorParameter) : Except String Json := do
  let baseFields := [("name", toJson parameter.name)]
  match parameter.type with
  | .scalar ty =>
    pure (Json.mkObj (baseFields ++ [("type", toJson (NativeExpression.typeName ty))]))
  | .opaqueString =>
    pure (Json.mkObj (baseFields ++ [("type", toJson ("OpaqueString" : String))]))
  | .aggregate environment type projections => do
    let (_, leafTypes) ← ConstructorParameterType.checkedAggregateLeafTypes environment type
    let compiled ← (Types.compileType environment type).mapError (·.message)
    let schema ← Types.schemaJson compiled
    for projection in projections do
      let some expectedType := leafTypes[projection.index]? |
        throw s!"constructor projection '{projection.name}' has an out-of-range leaf index"
      unless expectedType == projection.type do
        throw s!"constructor projection '{projection.name}' type does not match its aggregate leaf"
    pure (Json.mkObj (baseFields ++ [
      ("type", toJson ("Composite" : String)),
      ("schema", schema),
      ("projections", toJson (projections.map fun projection => Json.mkObj [
        ("name", toJson projection.name),
        ("index", toJson projection.index),
        ("type", toJson (NativeExpression.typeName projection.type))]))]))

private def constructorValueJson : ConstructorValue → Json
  | .scalar value => Json.mkObj [
      ("kind", toJson ("scalarExpression" : String)),
      ("expression", NativeExpression.toJson value)]
  | .opaqueStringParameter name => Json.mkObj [
      ("kind", toJson ("opaqueStringParameter" : String)),
      ("name", toJson name)]
  | .opaqueStringLiteral value => Json.mkObj [
      ("kind", toJson ("opaqueStringLiteral" : String)),
      ("value", toJson value)]

private def constructorMapInsertJson (insertion : ConstructorMapInsert) : Json := Json.mkObj [
  ("state", toJson insertion.state),
  ("key", match insertion.key with | .mk _ expression => NativeExpression.toJson expression),
  ("value", NativeExpression.toJson insertion.value)]

private def constructorCounterIncrementJson (action : ConstructorCounterIncrement) : Json :=
  Json.mkObj ([
    ("state", toJson action.state),
    ("amount", NativeExpression.toJson action.amount)] ++
    action.guard.toList.map fun guard => ("guard", NativeExpression.toJson guard))

private def constructorSetInsertJson (insertion : ConstructorSetInsert) : Json :=
  Json.mkObj ([
    ("name", toJson insertion.name),
    ("key", match insertion.key with | .mk _ expression => NativeExpression.toJson expression)] ++
    insertion.guard.toList.map fun guard => ("guard", NativeExpression.toJson guard))

private def constructorStepJson (effect : Effect) : Json :=
  let named := fun (op state : String) (fields : List (String × Json)) =>
    Json.mkObj ([("op", toJson op), ("state", toJson state)] ++ fields)
  let keyed := fun (op state : String) (key : PathKey) (fields : List (String × Json)) =>
    match key with
    | .mk _ value => named op state (("key", NativeExpression.toJson value) :: fields)
  let dest := fun (name : String) => [("destination", toJson name)]
  match effect with
  | .require condition => Json.mkObj [("op", toJson "require"), ("condition", NativeExpression.toJson condition)]
  | .readCell state name _ | .counterRead state name [] => named "read" state (dest name)
  | .readMap state name ty _ value => keyed "lookup" state (.mk ty value) (dest name)
  | .readMember state name ty _ value => keyed "member" state (.mk ty value) (dest name)
  | .memberPath state name [key] => keyed "member" state key (dest name)
  | .listPushFront state [] (.scalar _) [.mk _ value] =>
    named "pushFront" state [("value", NativeExpression.toJson value)]
  | .setInsert state [key] => keyed "insert" state key []
  | .removePath state [key] => keyed "remove" state key []
  | .emptyMapPath state [] | .counterReset state [] => named "reset" state []
  | .counterAdjust state [] Bool.true amount => named "decrement" state [("amount", NativeExpression.toJson amount)]
  | .counterRead _ _ (_ :: _) | .memberPath _ _ [] | .memberPath _ _ (_ :: _ :: _) |
    .setInsert _ [] | .setInsert _ (_ :: _ :: _) | .removePath _ [] |
    .removePath _ (_ :: _ :: _) | .emptyMapPath _ (_ :: _) | .counterReset _ (_ :: _) |
    .counterAdjust _ [] Bool.false _ | .counterAdjust _ (_ :: _) _ _ => Json.null
  | .readContractAddress .. | .writeCell .. | .writeMap .. | .requireAbsent .. |
    .claimContractCall .. | .claimShielded .. | .mintShielded .. | .mintUnshielded .. |
    .incUnshieldedInputs .. | .incUnshieldedOutputs .. | .claimUnshieldedCoinSpend .. |
    .requireContractCaller .. | .checkpoint | .readCaller .. | .readTokenBalance .. |
    .blockTimeCompare .. | .emitEvent .. | .readPath .. | .memberRecordSet .. |
    .readRecordMap .. | .readRecordMapComposite .. | .memberRecordMap .. |
    .writeRecordMap .. | .writeRecordMapComposite .. | .removeRecordMap .. |
    .mapIsEmpty .. | .mapSize .. | .counterLessThan .. | .numberedInsert .. |
    .counterBound .. | .insertPath .. | .writePath .. | .readCompositePath .. |
    .writeCompositePath .. | .listLength .. | .listHead .. | .listPushFront .. |
    .listPopFront .. | .listReset .. | .merkleTreeIsFull .. | .merkleTreeCheckRoot .. |
    .merkleTreeInsertHash .. | .merkleTreeInsertHashIndex .. | .merkleTreeReset .. |
    .merkleTreeResetHistory .. | .merkleTreeIsFullAt .. | .merkleTreeCheckRootAt .. |
    .merkleTreeInsertHashAt .. | .merkleTreeInsertHashIndexAt .. | .merkleTreeResetAt .. |
    .merkleTreeResetHistoryAt .. | .setInsertRecord .. | .removeRecordSet .. |
    .shielded .. => Json.null

private def constructorActionJson (action : ConstructorAction) : Json :=
  match action with
  | .step effect guard => Json.mkObj ([
      ("kind", toJson "step"), ("effect", constructorStepJson effect)] ++
      guard.toList.map fun condition => ("guard", NativeExpression.toJson condition))
  | .mapInsert insertion => Json.mkObj ([
      ("kind", toJson ("mapInsert" : String)),
      ("state", toJson insertion.state),
      ("key", match insertion.key with | .mk _ expression => NativeExpression.toJson expression),
      ("value", NativeExpression.toJson insertion.value)] ++
      insertion.guard.toList.map fun guard => ("guard", NativeExpression.toJson guard))
  | .initializeNestedMap state owner => Json.mkObj [
      ("kind", toJson ("initializeNestedMap" : String)),
      ("state", toJson state),
      ("owner", match owner with | .mk _ expression => NativeExpression.toJson expression)]
  | .insertNestedScalarMap state owner key valueType value => Json.mkObj [
      ("kind", toJson ("insertNestedScalarMap" : String)),
      ("state", toJson state),
      ("owner", match owner with | .mk _ expression => NativeExpression.toJson expression),
      ("key", match key with | .mk _ expression => NativeExpression.toJson expression),
      ("valueType", toJson (NativeExpression.typeName valueType)),
      ("value", NativeExpression.toJson value)]
  | .merkleInsert state hash index => Json.mkObj ([
      ("kind", toJson ("merkleInsert" : String)),
      ("state", toJson state), ("hash", NativeExpression.toJson hash)] ++
      index.toList.map fun position => ("index", NativeExpression.toJson position))
  | .counterIncrement counterAction => Json.mkObj ([
      ("kind", toJson ("counterIncrement" : String)),
      ("state", toJson counterAction.state),
      ("amount", NativeExpression.toJson counterAction.amount)] ++
      counterAction.guard.toList.map fun guard => ("guard", NativeExpression.toJson guard))
  | .initializeCellFromCounter state counterName => Json.mkObj [
      ("kind", toJson ("initializeCellFromCounter" : String)),
      ("state", toJson state),
      ("counter", toJson counterName)]
  | .initializeCellFromMapMember initializer => Json.mkObj [
      ("kind", toJson ("initializeCellFromMapMember" : String)),
      ("state", toJson initializer.state),
      ("map", toJson initializer.map),
      ("key", match initializer.key with | .mk _ expression => NativeExpression.toJson expression)]
  | .initializeRecordCell state fields => Json.mkObj [
      ("kind", toJson ("initializeRecordCell" : String)),
      ("state", toJson state),
      ("fields", toJson (fields.map ledgerFieldExprJson))]
  | .insertRecordKeyMap insertion => Json.mkObj ([
      ("kind", toJson ("insertRecordKeyMap" : String)),
      ("state", toJson insertion.state),
      ("fields", toJson (insertion.fields.map ledgerFieldExprJson)),
      ("value", match insertion.value with
        | .scalar valueType value => Json.mkObj [
            ("kind", toJson ("scalar" : String)),
            ("valueType", toJson (NativeExpression.typeName valueType)),
            ("expression", NativeExpression.toJson value)]
        | .record _ fields => Json.mkObj [
            ("kind", toJson ("record" : String)),
            ("fields", toJson (fields.map ledgerFieldExprJson))])] ++
      insertion.guard.toList.map fun guard => ("guard", NativeExpression.toJson guard))
  | .insertRecordMap state key fields guard => Json.mkObj ([
      ("kind", toJson ("insertRecordMap" : String)),
      ("state", toJson state),
      ("key", match key with | .mk _ expression => NativeExpression.toJson expression),
      ("fields", toJson (fields.map ledgerFieldExprJson))] ++
      guard.toList.map fun expression => ("guard", NativeExpression.toJson expression))
  | .insertRecordSet state fields guard => Json.mkObj ([
      ("kind", toJson ("insertRecordSet" : String)),
      ("state", toJson state),
      ("fields", toJson (fields.map ledgerFieldExprJson))] ++
      guard.toList.map fun expression => ("guard", NativeExpression.toJson expression))
  | .pushRecordList state fields guard => Json.mkObj ([
      ("kind", toJson ("pushRecordList" : String)),
      ("state", toJson state),
      ("fields", toJson (fields.map ledgerFieldExprJson))] ++
      guard.toList.map fun expression => ("guard", NativeExpression.toJson expression))

def constructorJsonChecked (ctor : Constructor) : Except String Json := do
  let parameters ← ctor.parameters.mapM constructorParameterJson
  let witnessFields ← match ctor.witness with
    | none => pure []
    | some callback => do
      let control ← Json.parse callback.control
      unless (control.getObjVal? "mode").toOption == some (.str "native") do
        throw "constructor witness requires a native control plan"
      pure [("witness", Json.mkObj [("name", toJson callback.name),
        ("type", toJson (NativeExpression.typeName callback.type)), ("control", control)])]
  pure (Json.mkObj ([
  ("parameters", toJson parameters),
  ("initializers", toJson (ctor.initializers.map fun initializer => Json.mkObj [
    ("state", toJson initializer.state),
    ("type", toJson (constructorTypeName initializer.type)),
    ("value", constructorValueJson initializer.value)]))] ++ witnessFields ++
  (if ctor.mapInserts.isEmpty then [] else [
    ("mapInserts", toJson (ctor.mapInserts.map constructorMapInsertJson))]) ++
  (if ctor.counterIncrements.isEmpty then [] else [
    ("counterIncrements", toJson (ctor.counterIncrements.map constructorCounterIncrementJson))]) ++
  (if ctor.setInserts.isEmpty then [] else [
    ("setInserts", toJson (ctor.setInserts.map constructorSetInsertJson))]) ++
  (if ctor.actions.isEmpty then [] else [
    ("actions", toJson (ctor.actions.map constructorActionJson))])))

def constructorJson (ctor : Constructor) : Json :=
  schemaJsonOrInvalid (constructorJsonChecked ctor)

private def jsonLetParts (expression : Json) : Except String (Array Json × Json) := do
  let tag ← (← expression.getObjVal? "tag").getStr?
  let body ← expression.getObjVal? "body"
  match tag with
  | "lets" => return (← (← expression.getObjVal? "bindings").getArr?, body)
  | "let" =>
    let name ← expression.getObjVal? "name"
    let value ← expression.getObjVal? "value"
    return (#[Json.arr #[name, value]], body)
  | _ => throw "not a binding"

private def jsonBindingParts : Json → Option (String × Json)
  | .arr items =>
    if items.size != 2 then none else
      match items[0]?, items[1]? with
      | some (Json.str name), some value => some (name, value)
      | _, _ => none
  | _ => none

private def jsonStringField (expression : Json) (field : String) : Option String :=
  ((expression.getObjVal? field).toOption.bind fun value => value.getStr?.toOption)

private def jsonValueField (expression : Json) (field : String) : Option Json :=
  (expression.getObjVal? field).toOption

private def jsonArrayField (expression : Json) (field : String) : Option (Array Json) :=
  (jsonValueField expression field).bind fun value => value.getArr?.toOption

private partial def jsonFreeReferences (bound : List String) : Json → List String
  | .obj fields =>
    let expression := .obj fields
    match jsonStringField expression "tag" with
    | some "reference" =>
      match jsonStringField expression "name" with
      | some name => if bound.contains name then [] else [name]
      | none => [""]
    | some "let" =>
      match jsonStringField expression "name", jsonValueField expression "value",
          jsonValueField expression "body" with
      | some name, some value, some body =>
        jsonFreeReferences bound value ++ jsonFreeReferences (name :: bound) body
      | _, _, _ => fields.toList.flatMap (fun (_, value) => jsonFreeReferences bound value)
    | some "lets" =>
      match jsonArrayField expression "bindings", jsonValueField expression "body" with
      | some bindings, some body => Id.run do
        let mut scope := bound
        let mut references := []
        for binding in bindings do
          match jsonBindingParts binding with
          | some (name, value) =>
            references := references ++ jsonFreeReferences scope value
            scope := name :: scope
          | none => references := references ++ [""]
        return references ++ jsonFreeReferences scope body
      | _, _ => fields.toList.flatMap (fun (_, value) => jsonFreeReferences bound value)
    | _ => fields.toList.flatMap (fun (_, value) => jsonFreeReferences bound value)
  | .arr values => values.toList.flatMap (jsonFreeReferences bound)
  | _ => []

private def shareableBinding (inputNames outputNames earlierNames : List String)
    (binding : Json) : _root_.Bool :=
  match jsonBindingParts binding with
  | some (name, value) =>
    let allowedNames := inputNames ++ earlierNames
    name.startsWith "$" && !inputNames.contains name &&
      !outputNames.contains name && !earlierNames.contains name &&
      (jsonFreeReferences [] value).all fun reference =>
        !outputNames.contains reference && allowedNames.contains reference
  | none => _root_.Bool.false

private def commonSharedPrefix (outputs : List Json) (inputNames outputNames : List String) : Array Json := Id.run do
  if outputs.length < 2 then return #[]
  let some firstExpression := outputs.head? | return #[]
  let some (firstBindings, _) := (jsonLetParts firstExpression).toOption | return #[]
  let otherBindings := outputs.drop 1 |>.map fun expression =>
    ((jsonLetParts expression).toOption.map Prod.fst).getD #[]
  let mut common := #[]
  let mut earlierNames := []
  for index in List.range firstBindings.size do
    let some binding := firstBindings[index]? | break
    if otherBindings.all (fun bindings => bindings[index]? == some binding) &&
        shareableBinding inputNames outputNames earlierNames binding then
      common := common.push binding
      if let some (name, _) := jsonBindingParts binding then
        earlierNames := earlierNames ++ [name]
    else
      break
  return common

private def beginsWithBindings (bindings shared : Array Json) : _root_.Bool :=
  shared.size ≤ bindings.size && shared.toList.zipIdx.all fun (binding, index) =>
    bindings[index]? == some binding

private def wrapJsonLets (bindings : Array Json) (body : Json) : Json :=
  if bindings.isEmpty then body else if bindings.size == 1 then
    match jsonBindingParts bindings[0]! with
    | some (name, value) => Json.mkObj [
        ("tag", toJson ("let" : String)), ("name", toJson name), ("value", value), ("body", body)]
    | none => body
  else Json.mkObj [
    ("tag", toJson ("lets" : String)), ("bindings", Json.arr bindings), ("body", body)]

private def stripSharedPrefix (shared : Array Json) (expression : Json) : Json :=
  match jsonLetParts expression with
  | .ok (bindings, body) =>
    if beginsWithBindings bindings shared then
      wrapJsonLets (bindings.extract shared.size bindings.size) body
    else expression
  | .error _ => expression

private partial def markSharedConstraintLets (shared : Array Json) : Json → Json
  | .arr values => Json.arr (values.map (markSharedConstraintLets shared))
  | .obj fields =>
    let expression := Json.mkObj (fields.toList.map fun (key, value) =>
      (key, markSharedConstraintLets shared value))
    match jsonLetParts expression with
    | .ok (bindings, body) =>
      if beginsWithBindings bindings shared then
        Json.mkObj [("tag", toJson ("sharedLets" : String)),
          ("body", wrapJsonLets (bindings.extract shared.size bindings.size) body)]
      else expression
    | .error _ => expression
  | expression => expression

def inputViewsJson (views : List CallInputView) : Json :=
  toJson (views.map fun view => Json.mkObj [
    ("name", toJson view.name),
    ("fields", toJson (view.fields.map fun (name, ty) => Json.mkObj [
      ("name", toJson name), ("type", toJson (NativeExpression.typeName ty))]))])

def circuitSchemaJson (name : Name) (circuit : Circuit)
    (standaloneFile : _root_.Bool := Bool.true) (inputViews : List CallInputView := [])
    (declaration : Name := name) : Json :=
  let files := if standaloneFile then [("file", toJson (declaration.toString ++ ".zkir"))] else []
  let views := if inputViews.isEmpty then [] else [("inputViews", inputViewsJson inputViews)]
  let outputExpressions := circuit.outputs.map fun out => NativeExpression.toJson out.value
  let sharedBindings := commonSharedPrefix outputExpressions (circuit.inputs.map (·.name))
    (circuit.outputs.map (·.name))
  let outputs := (circuit.outputs.zip outputExpressions).map fun (out, expression) => Json.mkObj [
    ("name", toJson out.name), ("type", toJson (NativeExpression.typeName out.ty)),
    ("visibility", toJson ("public" : String)),
    ("expression", if sharedBindings.isEmpty then expression
      else stripSharedPrefix sharedBindings expression)]
  Json.mkObj ([("name", toJson name.toString)] ++ files ++ [
    ("inputs", toJson (circuit.inputs.map fun input => Json.mkObj [
      ("name", toJson input.name), ("type", toJson (NativeExpression.typeName input.ty)),
      ("visibility", toJson (if input.visibility == .«public» then "public" else "private"))])),
    ("outputs", toJson outputs)] ++ views ++
    [("sharedBindings", Json.arr sharedBindings),
    ("constraints", toJson (circuit.constraints.map fun constraint =>
      if sharedBindings.isEmpty then NativeExpression.toJson constraint
      else markSharedConstraintLets sharedBindings (NativeExpression.toJson constraint)))])

end Noctium.Compiler
