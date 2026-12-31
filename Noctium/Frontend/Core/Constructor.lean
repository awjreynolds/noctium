import Noctium.Frontend.Core.Statements
import Noctium.Frontend.Core.ConstructorInputs

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

namespace Frontend.Core.Internal

set_option maxHeartbeats 1000000 in
unsafe def elaborateConstructor (contract : Ident) (source : TSyntax `nlstate)
    (schema : List (String × StateKind))
    (nominalUIntCells : List (String × NominalUIntType))
    (nominalFieldCells : List (String × NominalFieldType))
    (nominalUIntLists : List (String × NominalUIntType))
    (nominalCollections : List (String × CollectionNominals))
    (contractRefState : List (String × Name))
    (recordFieldTypes recordKeyFieldTypes : List (String × List (String × CircuitSourceType)))
    (merkleLeafTypes : List (String × MerkleLeafType)) (functions : List LedgerFunction) :
    CommandElabM (TSyntax `term) := do
  let `(nlstate| constructor($parameters:nlconstructorparam,*) where $initializers:nlconstructorinit* end) := source
    | throwErrorAt source "invalid Noctium constructor declaration"
  let mut iterations := 0
  let mut nextLocal := 0
  let needsOrderedCounters := initializers.any fun initializer =>
    match initializer with
    | `(nlconstructorinit| for $_:ident in $_:num ..< $_:num do $_:nlstatement* end)
    | `(nlconstructorinit| if $_:nlexpr then { $_:nlstatement* } else { $_:nlstatement* })
    | `(nlconstructorinit| $_:ident($_:ident,*))
    | `(nlconstructorinit| read $_:nlpath as $_:ident)
    | `(nlconstructorinit| member $_:nlpath as $_:ident)
    | `(nlconstructorinit| assert $_:nlexpr, $_:str)
    | `(nlconstructorinit| remove $_:nlpath)
    | `(nlconstructorinit| reset $_:nlpath)
    | `(nlconstructorinit| decrement $_:nlpath by $_:nlexpr)
    | `(nlconstructorinit| pushFront $_:ident := $_:nlexpr)
    | `(nlconstructorinit| when $_:nlexpr pushFront $_:ident := $_:nlexpr)
    | `(nlconstructorinit| initializeCounter $_:ident from $_:ident) => _root_.Bool.true
    | _ => _root_.Bool.false
  let mut publicScalars : List (String × CircuitSourceType) := []
  let mut parameterTerms : Array (TSyntax `term) := #[]
  let mut scalarBindings : Bindings := []
  let mut nominalUIntBindings : CircuitNominalEnv := []
  let mut nominalFieldBindings : List (String × Option NominalFieldType) := []
  let mut contractRefs : List (String × Name) := []
  let mut opaqueParameters : List String := []
  let mut parameterNames : List String := []
  for parameter in parameters.getElems.toList do
    let (name, parameterType, typeTerm, bytePattern, aggregateProjections) ← match parameter with
      | `(nlconstructorparam| $id:ident : $sourceTy:nltype as [$patterns,*]) => do
        let name := id.getId.toString
        let sourceType ← readCircuitSourceType sourceTy
        let ty := sourceType.type
        if ty != .opaqueString then publicScalars := (name, sourceType) :: publicScalars
        nominalUIntBindings := bindCircuitNominal nominalUIntBindings name sourceType.nominalUInt
        contractRefs := bindContractRef contractRefs name sourceType.contractRef
        if ty == .opaqueString then
          throwErrorAt parameter "byte constructor patterns require a fixed Bytes parameter"
        let .bytes length := ty
          | throwErrorAt parameter "byte constructor patterns require a fixed Bytes parameter"
        let pattern := patterns.getElems.toList.map fun item =>
          if item.raw.isIdent then some item.raw.getId.toString else none
        unless pattern.length == length do
          throwErrorAt parameter s!"byte constructor pattern requires exactly {length} items"
        pure (name, ConstructorParameterType.scalar ty,
          ← `(Noctium.ConstructorParameterType.scalar $(← tyTerm ty)), some (length, pattern), [])
      | `(nlconstructorparam| $id:ident : Payload $codecName:ident as $pattern:noctium_bind_pattern) => do
        let name := id.getId.toString
        let codecSource ← liftCoreM <| resolveGlobalConstNoOverload codecName
        let codec ← Evaluation.evalComplete Helpers.Wire.Codec ``Helpers.Wire.Codec codecSource
        let (checked, leafTypes) ← match ConstructorParameterType.checkedAggregateLeafTypes
            codec.composites codec.payload with
          | .ok value => pure value
          | .error message => throwErrorAt codecName message
        let aggregateProjections ← constructorPatternProjections pattern checked.value 0 leafTypes
        let projectionTerms ← aggregateProjections.mapM fun projection => do
          `(Noctium.ConstructorProjection.mk
            $(stringTerm projection.binding.getId.toString)
            $(natTerm projection.index) $(← tyTerm projection.type))
        let projectionTerms := projectionTerms.toArray
        let projectionsTerm ←
          `(([$projectionTerms,*] : List Noctium.ConstructorProjection))
        let codecTerm : TSyntax `term := ⟨mkCIdent codecSource⟩
        let environmentTerm ← `(Noctium.Helpers.Wire.Codec.composites $codecTerm)
        let payloadTerm ← `(Noctium.Helpers.Wire.Codec.payload $codecTerm)
        let typeTerm ← `(Noctium.ConstructorParameterType.aggregate
          $environmentTerm $payloadTerm $projectionsTerm)
        pure (name, ConstructorParameterType.aggregate codec.composites codec.payload
          (aggregateProjections.map fun projection => {
            name := projection.binding.getId.toString,
            index := projection.index,
            type := projection.type
          }), typeTerm, none, aggregateProjections)
      | `(nlconstructorparam| $id:ident : $sourceTy:nltype) => do
        let name := id.getId.toString
        let sourceType ← readCircuitSourceType sourceTy _root_.Bool.true _root_.Bool.true
        let ty := sourceType.type
        if ty != .opaqueString then publicScalars := (name, sourceType) :: publicScalars
        nominalUIntBindings := bindCircuitNominal nominalUIntBindings name sourceType.nominalUInt
        if sourceType.nominalField.isSome then
          nominalFieldBindings := (name, sourceType.nominalField) :: nominalFieldBindings
        contractRefs := bindContractRef contractRefs name sourceType.contractRef
        if ty == .opaqueString then
          pure (name, ConstructorParameterType.opaqueString,
            ← `(Noctium.ConstructorParameterType.opaqueString), none, [])
        else
          pure (name, ConstructorParameterType.scalar ty,
            ← `(Noctium.ConstructorParameterType.scalar $(← tyTerm ty)), none, [])
      | _ => throwErrorAt parameter "unsupported constructor parameter"
    if parameterNames.contains name then throwErrorAt parameter s!"duplicate constructor parameter '{name}'"
    parameterNames := name :: parameterNames
    match parameterType with
    | .opaqueString =>
      opaqueParameters := name :: opaqueParameters
    | .scalar ty => do
      let reference ← `(@Noctium.Expr.ref $(← tyTerm ty) $(stringTerm name))
      scalarBindings := (name, ty, reference) :: scalarBindings
      if let some (_, pattern) := bytePattern then
        for (binding?, index) in pattern.zipIdx do
          match binding? with
          | none => pure ()
          | some binding =>
            if parameterNames.contains binding then
              throwErrorAt parameter s!"duplicate constructor parameter or byte binding '{binding}'"
            parameterNames := binding :: parameterNames
            let byteReference ← `(Noctium.Expr.bytesAt $(reference) $(natTerm index))
            scalarBindings := (binding, .uint 255, byteReference) :: scalarBindings
    | .aggregate _ _ _ =>
      for projection in aggregateProjections do
        let binding := projection.binding.getId.toString
        if parameterNames.contains binding then
          throwErrorAt projection.binding
            s!"duplicate constructor parameter or aggregate binding '{binding}'"
        parameterNames := binding :: parameterNames
        let reference ← `(@Noctium.Expr.ref $(← tyTerm projection.type) $(stringTerm binding))
        scalarBindings := (binding, projection.type, reference) :: scalarBindings
    parameterTerms := parameterTerms.push (← `(Noctium.ConstructorParameter.mk $(stringTerm name) $typeTerm))
  let mut witnessTerm ← `(none)
  let mut remaining := initializers.toList
  if let first :: rest := remaining then
    if let `(nlconstructorinit| let $id:ident : $sourceTy:nltype := witness $circuit:ident) := first then
      let name := id.getId.toString
      if parameterNames.contains name then throwErrorAt id "duplicate constructor witness binding"
      let resultType ← readCircuitSourceType sourceTy _root_.Bool.true
      let ty := resultType.type
      witnessTerm ← constructorWitnessTerm circuit publicScalars name resultType
      nominalUIntBindings := bindCircuitNominal nominalUIntBindings name resultType.nominalUInt
      nominalFieldBindings := (name, resultType.nominalField) :: nominalFieldBindings
      let reference ← `(@Noctium.Expr.ref $(← tyTerm ty) $(stringTerm name))
      scalarBindings := (name, ty, reference) :: scalarBindings
      remaining := rest
  let mut initializerTerms : Array (TSyntax `term) := #[]
  let mut mapInsertTerms : Array (TSyntax `term) := #[]
  let mut sites : Array RuleLocation := #[]
  let mut orderedActionTerms : Array (TSyntax `term) := #[]
  let mut hasOrderedActions : _root_.Bool := _root_.Bool.false
  let mut counterIncrementTerms : Array (TSyntax `term) := #[]
  let mut setInsertTerms : Array (TSyntax `term) := #[]
  let mut initializedNames : List String := []
  let isNominalFieldScalarSet (storage : TSyntax `ident) : _root_.Bool :=
    match schema.lookup storage.getId.toString with
    | some (.tree (.set .native)) =>
      ((nominalCollections.lookup storage.getId.toString).getD {}).pathFieldKeys.head?.join.isSome
    | _ => _root_.Bool.false
  let mut traces : List (String × LeafTrace) := []
  for initializer in remaining do
    if let some extended ← constructorCallerBindings? initializer parameterNames scalarBindings then
      scalarBindings := extended
      continue
    let bindings : EntryEffects := {
      env := scalarBindings, nominalUIntBindings, nominalFieldBindings,
      contractRefBindings := contractRefs, recordFieldTypes, recordKeyFieldTypes, traces
    }
    if let some statement ← constructorStatement? initializer then
      let result ← elaborateStatements schema none 0 #[statement] {bindings with
        constructing := Bool.true, iterations, nextLocal, nominalUIntCells, nominalFieldCells,
        nominalUIntLists, nominalCollections, contractRefState, merkleLeafTypes} functions
      nextLocal := result.nextLocal
      iterations := result.iterations
      scalarBindings := result.env
      nominalUIntBindings := result.nominalUIntBindings
      nominalFieldBindings := result.nominalFieldBindings
      contractRefs := result.contractRefBindings
      traces := result.traces
      for (i, site) in result.constructorRules do
        let index := orderedActionTerms.size + i
        sites := sites.push (← match initializer with
          | `(nlconstructorinit| assert $_:nlexpr, $message:str) => ruleSite index initializer.raw message
          | _ => pure (index, site))
      if !result.terms.isEmpty then
        orderedActionTerms := orderedActionTerms ++ result.terms
        hasOrderedActions := Bool.true
      continue
    let hasUncheckedNominalField := match initializer with
      | `(nlconstructorinit| initialize $_:ident := $_:nlexpr)
      | `(nlconstructorinit| insert $_:ident[$_:nlleaves]) => _root_.Bool.false
      | `(nlconstructorinit| when $condition:nlexpr insert $_:ident[$_:nlleaves]) =>
        mentionsNominal nominalFieldBindings none condition.raw
      | `(nlconstructorinit| insert $storage:ident [ $key:nlexpr ]) =>
        mentionsNominal nominalFieldBindings none key.raw &&
          !isNominalFieldScalarSet storage
      | `(nlconstructorinit| when $condition:nlexpr insert $storage:ident [ $key:nlexpr ]) =>
        mentionsNominal nominalFieldBindings none condition.raw ||
          (mentionsNominal nominalFieldBindings none key.raw &&
            !isNominalFieldScalarSet storage)
      | `(nlconstructorinit| insert $storage:ident [ $_:nlexpr ] := $_:nlexpr) =>
        !isRootScalarMap schema storage &&
          mentionsNominal nominalFieldBindings none initializer.raw
      | `(nlconstructorinit| when $condition:nlexpr insert $storage:ident [ $_:nlexpr ] := $_:nlexpr) =>
        mentionsNominal nominalFieldBindings none condition.raw ||
          (!isRootScalarMap schema storage &&
            mentionsNominal nominalFieldBindings none initializer.raw)
      | `(nlconstructorinit| initializeMember $_:ident from $storage:ident [ $key:nlexpr ]) =>
        !isRootScalarMap schema storage &&
          mentionsNominal nominalFieldBindings none key.raw
      | _ => mentionsNominal nominalFieldBindings none initializer.raw
    if hasUncheckedNominalField then
      throwErrorAt initializer
        "nominal Field constructor values require a direct scalar Cell initializer or checked collection value"
    if let some action ← constructorMerkleAction? {bindings with merkleLeafTypes} initializer then
      hasOrderedActions := Bool.true
      orderedActionTerms := orderedActionTerms.push action
      continue
    match initializer with
    | `(nlconstructorinit| initialize $stateName:ident := $payload:nlleaves) => do
      if orderedActionTerms.size + counterIncrementTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let some (.tree (.composite environment type)) := schema.lookup destination
        | throwErrorAt stateName "constructor fields initialization requires a root record Cell"
      if initializedNames.contains destination then
        throwErrorAt initializer (duplicateInitializer destination _root_.Bool.true)
      let fields ← match LedgerValueType.cellRecordFields environment type with
        | .ok fields => pure fields
        | .error message => throwErrorAt payload message
      let values ← elaborateLedgerFieldValues bindings payload fields
        ((recordFieldTypes.lookup destination).getD [])
      initializedNames := destination :: initializedNames
      orderedActionTerms := orderedActionTerms.push
        (← `(Noctium.ConstructorAction.initializeRecordCell $(stringTerm destination) $values))
      hasOrderedActions := _root_.Bool.true
    | `(nlconstructorinit| insert $stateName:ident[$key:nlexpr] := $payload:nlleaves)
    | `(nlconstructorinit|
        when $_:nlexpr insert $stateName:ident[$key:nlexpr] := $payload:nlleaves) => do
      if orderedActionTerms.size + counterIncrementTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let some (.tree (.map (.bytes 32) (.composite environment type))) := schema.lookup destination
        | throwErrorAt stateName "constructor fields insert requires a Bytes32-keyed record Map"
      let keyExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs key
        {type := .bytes 32}
      let key ← `(Noctium.PathKey.mk (Noctium.Ty.bytes 32) $keyExpression)
      let fields ← match LedgerValueType.mapRecordFields environment type with
        | .ok fields => pure fields
        | .error message => throwErrorAt payload message
      let values ← elaborateLedgerFieldValues bindings payload fields
        ((recordFieldTypes.lookup destination).getD [])
      let guard ← constructorGuardTerm scalarBindings nominalUIntBindings initializer
      orderedActionTerms := orderedActionTerms.push
        (← `(Noctium.ConstructorAction.insertRecordMap $(stringTerm destination) $key $values $guard))
      hasOrderedActions := _root_.Bool.true
    | `(nlconstructorinit| insert $stateName:ident[$keyPayload:nlleaves] := $payload:nlleaves)
    | `(nlconstructorinit|
        when $_:nlexpr insert $stateName:ident[$keyPayload:nlleaves] := $payload:nlleaves) => do
      if orderedActionTerms.size + counterIncrementTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let some (.tree (.recordMapComposite keyEnvironment keyType valueEnvironment valueType)) :=
          schema.lookup destination
        | throwErrorAt stateName
            "constructor fields insert requires a root record-valued record-key Map"
      let .structure valueTypeId := valueType
        | throwErrorAt stateName "constructor record Map values require a named structure"
      let checkedKeyFields ← match LedgerValueType.recordMapKeyFields keyEnvironment keyType with
        | .ok fields => pure fields
        | .error message => throwErrorAt stateName message
      let keyValues ← elaborateRecordMapKeyFields bindings stateName keyPayload checkedKeyFields
      let valueFields ← match LedgerValueType.ledgerRecordFields valueEnvironment valueType with
        | .ok fields => pure fields
        | .error message => throwErrorAt stateName message
      let valueValues ← elaborateLedgerFieldValues bindings payload valueFields
        ((recordFieldTypes.lookup destination).getD [])
      let guard ← constructorGuardTerm bindings.env bindings.nominalUIntBindings initializer
      let valueType ← `(Noctium.Types.CompositeType.structure $(stringTerm valueTypeId))
      let value ← `(Noctium.ConstructorRecordKeyMapValue.record $valueType $valueValues)
      let insertion ← `(Noctium.ConstructorRecordKeyMapInsert.mk
        $(stringTerm destination) $keyValues $value $guard)
      orderedActionTerms := orderedActionTerms.push
        (← `(Noctium.ConstructorAction.insertRecordKeyMap $insertion))
      hasOrderedActions := _root_.Bool.true
    | `(nlconstructorinit| insert $stateName:ident[$keyFields:nlleaves] := $value:nlexpr)
    | `(nlconstructorinit|
        when $_:nlexpr insert $stateName:ident[$keyFields:nlleaves] := $value:nlexpr) => do
      if orderedActionTerms.size + counterIncrementTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let some (.tree (.recordMapKey environment recordType valueTy)) := schema.lookup destination
        | throwErrorAt stateName
            "constructor fields insert requires a root scalar-valued record-key Map"
      let fields ← match LedgerValueType.recordMapKeyFields environment recordType with
        | .ok fields => pure fields
        | .error message => throwErrorAt stateName message
      let values ← elaborateRecordMapKeyFields bindings stateName keyFields fields
      let nominal := (bindings.nominalCollections.lookup destination).getD {}
      let value ← checkedSourceValue bindings.env bindings.nominalUIntBindings
        bindings.contractRefBindings value {type := valueTy, nominalUInt := nominal.scalarValue}
      let valueType ← tyTerm valueTy
      let guard ← constructorGuardTerm bindings.env bindings.nominalUIntBindings initializer
      let recordKeyMapValue ← `(Noctium.ConstructorRecordKeyMapValue.scalar
        $valueType $value)
      let insertion ← `(Noctium.ConstructorRecordKeyMapInsert.mk
        $(stringTerm destination) $values $recordKeyMapValue $guard)
      orderedActionTerms := orderedActionTerms.push
        (← `(Noctium.ConstructorAction.insertRecordKeyMap $insertion))
      hasOrderedActions := _root_.Bool.true
    | `(nlconstructorinit| when $condition:nlexpr insert $stateName:ident[$key:nlexpr] := $value:nlexpr) => do
      if orderedActionTerms.size + counterIncrementTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      match schema.find? (·.1 == destination) with
      | some (_, .map keyTy valueTy) => do
        let scope := {bindings := scalarBindings, nominalUInts := nominalUIntBindings}
        let conditionExpression := (← checkedIn scope condition {type := .bool}).term
        let nominal := (nominalCollections.lookup destination).getD {}
        let keyExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs key
          {type := keyTy, nominalUInt := nominal.pathKeys.head?.join,
            nominalField := nominal.pathFieldKeys.head?.join} nominalFieldBindings
        let valueExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs value
          {type := valueTy, nominalUInt := nominal.scalarValue, nominalField := nominal.scalarFieldValue}
          nominalFieldBindings
        let key ← `(Noctium.PathKey.mk $(← tyTerm keyTy) $keyExpression)
        let valueType ← tyTerm valueTy
        let orderedInsert ← `(Noctium.ConstructorOrderedMapInsert.mk $(stringTerm destination)
          $key $valueType $valueExpression (some $conditionExpression))
        orderedActionTerms := orderedActionTerms.push
          (← `(Noctium.ConstructorAction.mapInsert $orderedInsert))
        hasOrderedActions := _root_.Bool.true
      | some _ => throwErrorAt stateName "constructor insert requires a Map"
      | none => throwErrorAt stateName s!"constructor inserts into unknown Map '{destination}'"
    | `(nlconstructorinit| initializeMember $stateName from $mapNameStx[$key:nlexpr]) => do
      if orderedActionTerms.size + counterIncrementTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let mapName := mapNameStx.getId.toString
      match schema.find? (·.1 == destination), schema.find? (·.1 == mapName) with
      | some (_, .cell .bool), some (_, .map keyTy _) => do
        let nominal := (nominalCollections.lookup mapName).getD {}
        let keyExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs key
          {type := keyTy, nominalUInt := nominal.pathKeys.head?.join,
            nominalField := nominal.pathFieldKeys.head?.join} nominalFieldBindings
        let key ← `(Noctium.PathKey.mk $(← tyTerm keyTy) $keyExpression)
        let mapMemberInitializer ← `(Noctium.ConstructorMapMemberInitializer.mk
          $(stringTerm destination) $(stringTerm mapName) $key)
        orderedActionTerms := orderedActionTerms.push
          (← `(Noctium.ConstructorAction.initializeCellFromMapMember $mapMemberInitializer))
        hasOrderedActions := _root_.Bool.true
      | some (_, .cell _), some (_, .map ..) =>
        throwErrorAt stateName "Map membership constructor initialization requires a Bool cell"
      | some _, some _ => throwErrorAt mapNameStx "constructor membership read requires a Map"
      | none, _ => throwErrorAt stateName s!"constructor initializes unknown state '{destination}'"
      | _, none => throwErrorAt mapNameStx s!"constructor reads unknown Map '{mapName}'"
    | `(nlconstructorinit| initializeCounter $stateName:ident from $counterName:ident) => do
      if orderedActionTerms.size + counterIncrementTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let counterState := counterName.getId.toString
      unless (nominalUIntCells.lookup destination).isNone do
        throwErrorAt stateName "counter snapshot requires a plain UInt64 Cell"
      match schema.find? (·.1 == destination), schema.find? (·.1 == counterState) with
      | some (_, .cell (.uint maximum)), some (_, .tree .counter) => do
        unless maximum == 2 ^ 64 - 1 do
          throwErrorAt stateName "counter snapshot requires a UInt64 Cell"
        if initializedNames.contains destination then
          throwErrorAt initializer (duplicateInitializer destination)
        initializedNames := destination :: initializedNames
        orderedActionTerms := orderedActionTerms.push
          (← `(Noctium.ConstructorAction.initializeCellFromCounter
            $(stringTerm destination) $(stringTerm counterState)))
        hasOrderedActions := _root_.Bool.true
      | some _, some _ => throwErrorAt stateName "counter snapshot requires a root Counter and a UInt64 Cell"
      | none, _ => throwErrorAt stateName s!"constructor initializes unknown state '{destination}'"
      | _, none => throwErrorAt counterName s!"constructor reads unknown Counter '{counterState}'"
    | `(nlconstructorinit| when $_:nlexpr pushFront $stateName:ident := $payload:nlleaves)
    | `(nlconstructorinit| pushFront $stateName:ident := $payload:nlleaves) => do
      if orderedActionTerms.size + counterIncrementTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let action ← elaborateConstructorRecordListPush schema bindings initializer stateName payload
      orderedActionTerms := orderedActionTerms.push
        action
      hasOrderedActions := _root_.Bool.true
    | `(nlconstructorinit| when $_:nlexpr insert $stateName:ident[$payload:nlleaves])
    | `(nlconstructorinit| insert $stateName:ident[$payload:nlleaves]) => do
      if orderedActionTerms.size + counterIncrementTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let some (.tree (.recordSet environment type)) := schema.lookup destination
        | throwErrorAt stateName "constructor fields insert requires a root record Set"
      let fields ← match LedgerValueType.recordSetKeyFields environment type with
        | .ok fields => pure fields
        | .error message => throwErrorAt stateName message
      let values ← elaborateLedgerFieldValues bindings payload fields
        ((bindings.recordKeyFieldTypes.lookup destination).getD [])
      let guard ← constructorGuardTerm scalarBindings nominalUIntBindings initializer
      orderedActionTerms := orderedActionTerms.push
        (← `(Noctium.ConstructorAction.insertRecordSet $(stringTerm destination) $values $guard))
      hasOrderedActions := _root_.Bool.true
    | `(nlconstructorinit| when $_:nlexpr insert $stateName:ident [ $key:nlexpr ])
    | `(nlconstructorinit| insert $stateName:ident [ $key:nlexpr ]) => do
      if orderedActionTerms.size + counterIncrementTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      match schema.find? (·.1 == destination) with
      | some (_, .tree (.set keyTy)) => do
        let guard ← constructorGuardTerm scalarBindings nominalUIntBindings initializer
        let nominal := (nominalCollections.lookup destination).getD {}
        let keyExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs key
          {type := keyTy, nominalUInt := nominal.pathKeys.head?.join,
            nominalField := nominal.pathFieldKeys.head?.join} nominalFieldBindings
        let key ← `(Noctium.PathKey.mk $(← tyTerm keyTy) $keyExpression)
        if needsOrderedCounters then
          hasOrderedActions := Bool.true
          orderedActionTerms := orderedActionTerms.push
            (← `(Noctium.ConstructorAction.step (Noctium.Effect.setInsert $(stringTerm destination) [$key]) $guard))
        else
          setInsertTerms := setInsertTerms.push
            (← `(Noctium.ConstructorSetInsert.mk $(stringTerm destination) $key $guard))
      | some _ => throwErrorAt stateName "constructor insert requires a root Set"
      | none => throwErrorAt stateName s!"constructor inserts into unknown Set '{destination}'"
    | `(nlconstructorinit| insert $stateName:ident[$owner:nlexpr] := emptyMap) => do
      if orderedActionTerms.size + counterIncrementTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let some (.tree (.map (.bytes 32) (.map .native (.scalar .native)))) := schema.lookup destination
        | throwErrorAt stateName "constructor emptyMap requires a Bytes32 owner and Field scalar Map"
      let ownerExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs owner
        {type := .bytes 32}
      let ownerKey ← `(Noctium.PathKey.mk (Noctium.Ty.bytes 32) $ownerExpression)
      orderedActionTerms := orderedActionTerms.push
        (← `(Noctium.ConstructorAction.initializeNestedMap $(stringTerm destination) $ownerKey))
      hasOrderedActions := _root_.Bool.true
    | `(nlconstructorinit| insert $stateName:ident[$owner:nlexpr][$key:nlexpr] := $value:nlexpr) => do
      if orderedActionTerms.size + counterIncrementTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let some (.tree (.map (.bytes 32) (.map .native (.scalar .native)))) := schema.lookup destination
        | throwErrorAt stateName "constructor nested insert requires a Bytes32 owner and Field scalar Map"
      let ownerExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs owner
        {type := .bytes 32}
      let keyExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs key
        {type := .native}
      let valueExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs value
        {type := .native}
      let ownerKey ← `(Noctium.PathKey.mk (Noctium.Ty.bytes 32) $ownerExpression)
      let childKey ← `(Noctium.PathKey.mk Noctium.Ty.native $keyExpression)
      orderedActionTerms := orderedActionTerms.push
        (← `(Noctium.ConstructorAction.insertNestedScalarMap $(stringTerm destination)
          $ownerKey $childKey Noctium.Ty.native $valueExpression))
      hasOrderedActions := _root_.Bool.true
    | `(nlconstructorinit| insert $stateName:ident[$key:nlexpr] := $value:nlexpr) => do
      if orderedActionTerms.size + counterIncrementTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      match schema.find? (·.1 == destination) with
      | some (_, .map keyTy valueTy) => do
        let nominal := (nominalCollections.lookup destination).getD {}
        let keyExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs key
          {type := keyTy, nominalUInt := nominal.pathKeys.head?.join,
            nominalField := nominal.pathFieldKeys.head?.join} nominalFieldBindings
        let valueExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs value
          {type := valueTy, nominalUInt := nominal.scalarValue, nominalField := nominal.scalarFieldValue}
          nominalFieldBindings
        let key ← `(Noctium.PathKey.mk $(← tyTerm keyTy) $keyExpression)
        let valueType ← tyTerm valueTy
        mapInsertTerms := mapInsertTerms.push
          (← `(Noctium.ConstructorMapInsert.mk $(stringTerm destination) $key $valueType $valueExpression))
        let orderedInsert ← `(Noctium.ConstructorOrderedMapInsert.mk $(stringTerm destination)
          $key $valueType $valueExpression none)
        orderedActionTerms := orderedActionTerms.push
          (← `(Noctium.ConstructorAction.mapInsert $orderedInsert))
      | some _ => throwErrorAt stateName "constructor insert requires a Map"
      | none => throwErrorAt stateName s!"constructor inserts into unknown Map '{destination}'"
    | `(nlconstructorinit| when $_:nlexpr increment $stateName:ident by $amount:nlexpr)
    | `(nlconstructorinit| increment $stateName:ident by $amount:nlexpr) => do
      if orderedActionTerms.size + counterIncrementTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let amountExpression ← match (readTree amount).form with
        | .number (.literal literal) => do
          let maximum := 2 ^ 32 - 1
          unless literal.getNat ≤ maximum do
            throwErrorAt amount "Counter adjustment exceeds the native u32 immediate"
          `(Noctium.Expr.uint $(natTerm maximum) $(natTerm literal.getNat))
        | _ => do
          let value ← checkedExpression scalarBindings amount (.uint (2 ^ 16 - 1))
          `(Noctium.Expr.cast $(← tyTerm (.uint (2 ^ 32 - 1))) $value)
      let guard ← constructorGuardTerm scalarBindings nominalUIntBindings initializer
      match schema.find? (·.1 == destination) with
      | some (_, .tree .counter) => do
        let incrementTerm ← `(Noctium.ConstructorCounterIncrement.mk $(stringTerm destination)
          $amountExpression $guard)
        if needsOrderedCounters then
          orderedActionTerms := orderedActionTerms.push
            (← `(Noctium.ConstructorAction.counterIncrement $incrementTerm))
          hasOrderedActions := _root_.Bool.true
        else
          counterIncrementTerms := counterIncrementTerms.push incrementTerm
      | some _ => throwErrorAt stateName "constructor increment requires a root Counter"
      | none => throwErrorAt stateName s!"constructor increments unknown Counter '{destination}'"
    | _ => do
      let (destination, typeTerm, valueTerm) ← match initializer with
        | `(nlconstructorinit| initialize $stateName:ident := $value:nlexpr) => do
          let destination := stateName.getId.toString
          match schema.find? (·.1 == destination) with
          | some (_, .opaqueString) | some (_, .cell .opaqueString) =>
            match (readTree value).form with
            | .control (.name parameter) =>
              let parameterName := parameter.getId.toString
              unless opaqueParameters.contains parameterName do
                throwErrorAt value "OpaqueString initializer must reference an OpaqueString parameter or literal"
              let typeTerm ← `(Noctium.ConstructorType.opaqueString)
              let valueTerm ← `(Noctium.ConstructorValue.opaqueStringParameter $(stringTerm parameterName))
              pure (destination, typeTerm, valueTerm)
            | _ => throwErrorAt value "OpaqueString initializer must reference an OpaqueString parameter or literal"
          | some (_, .cell ty) => do
            let nominalUInt := nominalUIntCells.lookup destination
            let nominalField := nominalFieldCells.lookup destination
            let contractRef := contractRefState.lookup destination
            let expression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs value
              {type := ty, nominalUInt, nominalField, contractRef} nominalFieldBindings
            let typeTerm ← `(Noctium.ConstructorType.scalar $(← tyTerm ty))
            let valueTerm ← `(Noctium.ConstructorValue.scalar $expression)
            pure (destination, typeTerm, valueTerm)
          | some (_, .map ..) =>
            throwErrorAt stateName s!"'initialize' needs a cell. '{destination}' is a map.\nhelp: Set one map entry with 'insert {destination}[key] := value'."
          | some _ => throwErrorAt stateName "constructor initializers must target cells"
          | none =>
            let cells := schema.filterMap fun
              | (name, .cell _) | (name, .opaqueString) => some name
              | _ => none
            let hint := spellingHint destination cells
            let help := if hint.isEmpty then "\nhelp: Match the name after 'initialize' to a cell declaration." else hint
            throwErrorAt stateName s!"Unknown constructor cell '{destination}'.{help}"
        | `(nlconstructorinit| initialize $stateName:ident := $literal:str) => do
          let destination := stateName.getId.toString
          match schema.find? (·.1 == destination) with
          | some (_, .opaqueString) | some (_, .cell .opaqueString) => do
            let typeTerm ← `(Noctium.ConstructorType.opaqueString)
            let valueTerm ← `(Noctium.ConstructorValue.opaqueStringLiteral $(stringTerm literal.getString))
            pure (destination, typeTerm, valueTerm)
          | some _ => throwErrorAt literal "string literals initialize only OpaqueString cells"
          | none => throwErrorAt stateName s!"constructor initializes unknown state '{destination}'"
        | _ => throwErrorAt initializer "unsupported constructor initializer"
      if initializedNames.contains destination then
        throwErrorAt initializer (duplicateInitializer destination)
      if orderedActionTerms.any fun term => (cellReads term.raw).contains destination then
        throwErrorAt initializer s!"a step above reads '{destination}', but `initialize {destination}` runs before every step, so that step sees the new value. Put `initialize {destination}` above the step that reads it"
      initializedNames := destination :: initializedNames
      initializerTerms := initializerTerms.push
        (← `(Noctium.ConstructorInitializer.mk $(stringTerm destination) $typeTerm $valueTerm))
  let list := longListTerm contract
  let mapInserts := if hasOrderedActions then #[] else mapInsertTerms
  let actions := if hasOrderedActions then orderedActionTerms else #[]
  registerRuleSites ((← getCurrNamespace) ++ contract.getId) sites
  `(some (Noctium.Constructor.mk [$parameterTerms,*]
    $(← list ``ConstructorInitializer initializerTerms) $(← list ``ConstructorMapInsert mapInserts)
    $(← list ``ConstructorCounterIncrement counterIncrementTerms)
    $(← list ``ConstructorSetInsert setInsertTerms) $(← list ``ConstructorAction actions) $witnessTerm))

end Frontend.Core.Internal

end Noctium
