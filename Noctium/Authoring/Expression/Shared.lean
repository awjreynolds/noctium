import Noctium.Frontend.Core
import Noctium.Helpers.Iteration

namespace Noctium.Authoring.Internal
open Lean Elab Command
open Noctium.Helpers

def typeName : Ty → String
  | .native => "Native"
  | .bool => "Bool"
  | .uint maximum => s!"UIntRange {maximum + 1}"
  | .bytes 32 => "Bytes32"
  | .bytes length => s!"Bytes {length}"
  | .opaqueBytes => "OpaqueBytes"
  | .opaqueString => "OpaqueString"
  | .jubjubScalar => "JubjubScalar"
  | .jubjubPoint => "JubjubPoint"
  | .foreign kind => kind.sourceName

abbrev SurfaceEnv := List
  (String × ResultType × Noctium.Helpers.Term ×
    (Option NominalUIntType × Option String) ×
    List (List String × NominalUIntType))

structure Lowered where
  type : ResultType
  term : Noctium.Helpers.Term
  nominalUInt : Option NominalUIntType := none
  nominalField : Option String := none
  nominalUIntFields : List (List String × NominalUIntType) := []
  shapeOnly : _root_.Bool := _root_.Bool.false
  before : List Statement := []
  signatures : List WitnessSignature := []
  witnessNames : List String := []
  generatedValidity : List String := []

def Lowered.layoutType (value : Lowered) : Types.CompositeType :=
  match value.type with
  | .unit => .unit
  | .scalar (.bytes length) => .bytes length
  | .scalar ty => .scalar ty
  | .composite type => type

structure IterationParameter where
  reference : String
  surfaceName : String
  views : List (String × ResultType) := []
  deriving Inhabited

structure AuthoringExprState where
  codecs : List (Name × Helpers.Wire.Codec) := []
  composites : Types.CompositeEnv := {}
  iterationProgram : Option Helpers.Program := none
  iterationWitnesses : List Helpers.WitnessSignature := []
  requiresOutputViews : _root_.Bool := _root_.Bool.false
  nextCall : Nat := 0
  nextLet : Nat := 0
  iterationParameters : List IterationParameter := []
  shapeOnlyRefs : List String := []
  allowAssertThen : _root_.Bool := _root_.Bool.false
  deriving Inhabited

abbrev ExprM := StateT AuthoringExprState CommandElabM

def freshIterationRef (kind : String) : ExprM String := do
  let state ← get
  let name := s!"__noctium:{kind}:{state.nextLet}"
  modify fun state => {state with nextLet := state.nextLet + 1}
  pure name

def spanValue (stx : Syntax) : CommandElabM SourceSpan := do
  let fileMap ← getFileMap
  let pos := fileMap.toPosition (stx.getPos?.getD 0)
  pure {file := (← getFileName), line := pos.line, column := pos.column + 1}

def readSourceScalarType (stx : TSyntax `nltype) : CommandElabM CircuitSourceType := do
  if let `(nltype| ContractRef $_:ident) := stx then
    throwErrorAt stx "unsupported readable witness scalar type"
  readCircuitSourceType stx (allowNominalField := _root_.Bool.true)

private partial def resultReferenceNamesIn (aliases : List (String × List String))
    (stx : TSyntax `nlexpr) : List String :=
  match stx with
  | `(nlexpr| $id:ident) =>
    (aliases.find? (·.1 == id.getId.toString)).map Prod.snd |>.getD [id.getId.toString]
  | `(nlexpr| ite($_condition, $yes, $no))
  | `(nlexpr| if $_condition then $yes else $no) =>
    (resultReferenceNamesIn aliases yes ++ resultReferenceNamesIn aliases no).eraseDups
  | `(nlexpr| let $id:ident := $value:nlexpr in $body:nlexpr) =>
    let name := id.getId.toString
    let valueNames := resultReferenceNamesIn aliases value
    let bodyAliases := (name, valueNames) :: aliases.filter (·.1 != name)
    resultReferenceNamesIn bodyAliases body
  | `(nlexpr| do $steps:noctium_callback_step* return $result:nlexpr end) => Id.run do
    let mut localAliases := aliases
    for step in steps do
      let some (binder, value) := (callbackStep step).map (·.parts) | continue
      if let some binder := binder then
        let name := binder.getId.toString
        let valueNames := resultReferenceNamesIn localAliases value
        localAliases := (name, valueNames) :: localAliases.filter (·.1 != name)
    return resultReferenceNamesIn localAliases result
  | _ => []

def resultReferenceNames (stx : TSyntax `nlexpr) : List String :=
  (resultReferenceNamesIn [] stx).eraseDups

def unresolvedIterationDiagnostic (surfaceName : String) : String :=
  s!"cannot infer the type of empty tuple item '{surfaceName}'. Use a typed binding or loop annotation"

def hasUnresolvedIterationReferenceNames (env : SurfaceEnv)
    (state : AuthoringExprState) (names : List String) : _root_.Bool :=
  names.any fun name =>
    match env.find? (·.1 == name) with
    | some (_, _, .ref reference, _, _) =>
      (state.iterationParameters.find? (·.reference == reference)).any (·.views.isEmpty)
    | _ => _root_.Bool.false

private def hasUnresolvedIterationResultReference (env : SurfaceEnv)
    (state : AuthoringExprState) (stx : TSyntax `nlexpr) : _root_.Bool :=
  hasUnresolvedIterationReferenceNames env state (resultReferenceNames stx)

def isUnresolvedIterationDiagnostic (state : AuthoringExprState)
    (error : Exception) : CommandElabM _root_.Bool := do
  let message ← liftIO error.toMessageData.toString
  pure <| state.iterationParameters.any fun parameter =>
    message == unresolvedIterationDiagnostic parameter.surfaceName

def lowerExpectedIterationRef (env : SurfaceEnv) (expected : ResultType)
    (stx : TSyntax `nlexpr) : ExprM (Option Lowered) := do
  let `(nlexpr| $id:ident) := stx | return none
  let some (_, _, .ref refName, _, _) := env.find? (fun value => value.1 == id.getId.toString)
    | return none
  let state ← get
  let some parameter := state.iterationParameters.find? (·.reference == refName)
    | return none
  if let some (viewName, viewType) := parameter.views.find? fun (_, viewType) =>
      Helpers.subtype viewType expected then
    return some {type := viewType, term := .ref viewName}
  let viewName ← freshIterationRef "iteration-view"
  modify fun state => {state with
    iterationParameters := state.iterationParameters.map fun parameter =>
      if parameter.reference == refName then
        {parameter with views := parameter.views ++ [(viewName, expected)]}
      else parameter}
  pure (some {type := expected, term := .ref viewName})

def probeIterationResultType (action : ExprM Lowered)
    (authoringState : AuthoringExprState) : ExprM (Option ResultType) := do
  let probe : Except Exception (Lowered × AuthoringExprState) ← liftM do
    let commandState : Command.State ← get
    let result : Except Exception (Lowered × AuthoringExprState) ←
      try
        pure (.ok (← action.run authoringState))
      catch error =>
        pure (.error error)
    modifyThe Command.State fun _ => commandState
    pure result
  match probe with
  | .ok (value, _) => pure (some value.type)
  | .error error =>
    if ← liftM (isUnresolvedIterationDiagnostic authoringState error) then
      pure none
    else throw error

def numeralValue (site : TSyntax `num) (type : Ty) : CommandElabM Lowered := do
  let value ← checkedNumeral site type
  pure {type := .scalar type, term := match type with
    | .uint maximum => .uint maximum value
    | _ => .native value}

def besideType (source : TSyntax `nlexpr) (operand : Lowered) (other : ResultType) :
    CommandElabM Lowered := do
  let `(nlexpr| $number:num) := source | return operand
  let .scalar other := other | return operand
  numeralValue number (numeralTypeBeside number.getNat other)

def coerce (stx : Syntax) (value : Lowered) (target : Ty) : CommandElabM Lowered := do
  if value.nominalField.isSome then
    throwErrorAt stx "nominal Field values require an explicit cast before raw scalar conversion"
  if value.nominalUInt.isSome then
    throwErrorAt stx "nominal UInt values require an explicit cast before raw scalar conversion"
  let .scalar found := value.type | throwErrorAt stx "Unit cannot be used as a scalar expression"
  if found == target then return value
  match found, target with
  | .uint m, .uint n =>
    unless m ≤ n do throwErrorAt stx "readable witness type narrowing needs an explicit cast"
    pure {value with type := .scalar target, term := .cast target value.term}
  | .uint _, .native => pure {value with type := .scalar .native, term := .cast .native value.term}
  | _, _ => throwErrorAt stx "readable witness expression type mismatch"

def joinScalars (site leftSource rightSource : TSyntax `nlexpr) (left right : Lowered) :
    CommandElabM (Ty × Lowered × Lowered) := do
  let leftBeside ← besideType leftSource left right.type
  let rightBeside ← besideType rightSource right left.type
  let (.scalar leftType, .scalar rightType) := (leftBeside.type, rightBeside.type)
    | throwErrorAt site "a scalar join does not accept an aggregate"
  let type ← sourceScalarJoin "readable witness expression type mismatch" site leftType rightType
  pure (type, ← coerce site leftBeside type, ← coerce site rightBeside type)

def uniqueWitnesses (signatures : List WitnessSignature) : List WitnessSignature :=
  signatures.foldl (fun acc item => if acc.any (·.name == item.name) then acc else acc ++ [item]) []

def mergeLowered (type : ResultType) (term : Noctium.Helpers.Term) (values : List Lowered) : Lowered := {
  type, term, before := values.flatMap (·.before),
  signatures := uniqueWitnesses (values.flatMap (·.signatures)),
  witnessNames := values.flatMap (·.witnessNames) |>.eraseDups,
  generatedValidity := values.flatMap (·.generatedValidity) |>.eraseDups
}

def iterationProgram (stx : Syntax) (programName : String)
    (signatures : List WitnessSignature) : ExprM Helpers.Program := do
  let state ← get
  let program ← match state.iterationProgram with
    | some program => pure program
    | none =>
      match Helpers.Wire.attach {
        declarations := [{
          id := ⟨0, 0⟩, name := programName, result := .unit, body := [.return none]
        }]
        witnesses := state.iterationWitnesses
      } (state.codecs.map (·.2)) with
      | .ok program => pure program
      | .error message => throwErrorAt stx message
  let state ← get
  pure {program with
    composites := {
      program.composites with
      structures := (program.composites.structures ++ state.composites.structures).eraseDups
      enumerations := (program.composites.enumerations ++ state.composites.enumerations).eraseDups},
    witnesses := uniqueWitnesses (program.witnesses ++ signatures)}

def iterationEnvironment (env : SurfaceEnv)
    (staged : List (String × ResultType))
    (parameters : List IterationParameter) : Helpers.Environment :=
  let unresolved := parameters.map (·.reference)
  let locals := env.filterMap fun (_, type, term, _, _) =>
    match term with
    | .ref name => if unresolved.contains name then none else some (name, type)
    | _ => none
  locals ++ parameters.flatMap (·.views) ++ staged

def stageIterationValues (callPrefix : String) (env : SurfaceEnv)
    (span : SourceSpan) (values : List Lowered) :
    ExprM (List Statement × List Helpers.Term × List (String × ResultType)) := do
  let mut statements := []
  let mut terms := []
  let mut staged := []
  for value in values do
    let state ← get
    let mut suffix := state.nextLet
    let pathPrefix := String.intercalate "_" (callPrefix.splitOn ".")
    let mut name := s!"__noctium_iteration_value_{pathPrefix}_{suffix}"
    while env.any (fun item => item.1 == name) ||
        staged.any (fun item => item.1 == name) ||
        ((state.iterationProgram.map fun program =>
          program.declarations.any (fun declaration => declaration.name == name))
          |>.getD _root_.Bool.false) do
      suffix := suffix + 1
      name := s!"__noctium_iteration_value_{pathPrefix}_{suffix}"
    modify fun state => {state with nextLet := suffix + 1}
    statements := statements ++ value.before ++ [.bind name value.type (.at span value.term)]
    terms := terms ++ [.ref name]
    staged := staged ++ [(name, value.type)]
  pure (statements, terms, staged)

def lowerConditionalArm (stx : Syntax) (programName : String) (env : SurfaceEnv)
    (arm : Lowered) : ExprM Helpers.Term := do
  if arm.before.isEmpty then return arm.term
  let program ← iterationProgram stx programName arm.signatures
  let helperEnv := iterationEnvironment env [] (← get).iterationParameters
  let span ← liftM (spanValue stx)
  let operator := Iteration.Operator.anonymous [] (some arm.type)
    (arm.before ++ [.return (some arm.term)])
  match Iteration.applyWithLimits {} program 0 helperEnv span operator [] with
  | .ok (program, term) =>
    modify fun state => {state with iterationProgram := some program}
    pure term
  | .error diagnostic => throwErrorAt stx diagnostic.message

def checkedPayloadLayout (site : Syntax) (payload : Types.CompositeType) :
    ExprM Types.CompiledType := do
  let composites := (← get).composites
  match Types.compileType composites payload with
  | .ok compiled => pure compiled
  | .error diagnostic => throwErrorAt site diagnostic.message

def coerceAggregateReference (site : Syntax) (reference : Helpers.Term)
    (source target : Types.CompositeType) : ExprM Helpers.Term := do
  if source == target then return reference
  let sourceLayout ← checkedPayloadLayout site source
  let targetLayout ← checkedPayloadLayout site target
  let span ← liftM (spanValue site)
  let sourceLeaves ← match Helpers.Iteration.flattenResult span (.composite source)
      sourceLayout.checked.value reference with
    | .ok leaves => pure leaves
    | .error diagnostic => throwErrorAt site diagnostic.message
  let sourceTypes := Helpers.sourceLeafTypes sourceLayout.checked.value
  let targetTypes := Helpers.sourceLeafTypes targetLayout.checked.value
  unless sourceLeaves.length == sourceTypes.length &&
      sourceLeaves.length == targetTypes.length do
    throwErrorAt site "sequence conversion leaf count mismatch"
  let leaves ← ((sourceLeaves.zip sourceTypes).zip targetTypes).mapM
      fun ((term, sourceTy), targetTy) => do
    if sourceTy == targetTy then pure term
    else
      let some joined := Types.scalarLeastUpperBound? sourceTy targetTy
        | throwErrorAt site "sequence elements have incompatible types"
      unless joined == targetTy do
        throwErrorAt site "sequence conversion would narrow an element"
      pure (.cast targetTy term)
  pure (.composite target leaves)

def stageAs (callPrefix : String) (env : SurfaceEnv) (site : Syntax) (values : List Lowered)
    (target : Types.CompositeType) : ExprM (List Statement × List Helpers.Term) := do
  let span ← liftM (spanValue site)
  let (before, references, _) ← stageIterationValues callPrefix env span values
  let terms ← (values.zip references).mapM fun (value, reference) => do
    let .composite source := value.type
      | throwErrorAt site "sequence conversion requires an aggregate"
    coerceAggregateReference site reference source target
  pure (before, terms)

def coerceAggregate (callPrefix : String) (env : SurfaceEnv)
    (site : Syntax) (value : Lowered) (target : Types.CompositeType) : ExprM Lowered := do
  if value.type == .composite target then return value
  let (before, terms) ← stageAs callPrefix env site [value] target
  let [term] := terms | throwErrorAt site "aggregate staging failed"
  pure {mergeLowered (.composite target) term [value] with
    before, nominalUIntFields := value.nominalUIntFields}

private def fieldlessEnumMembers? (site : Syntax) (payload : Types.CompositeType) :
    ExprM (Option (List String)) := do
  let compiled ← checkedPayloadLayout site payload
  match compiled.checked.value with
  | .enumeration _ _ _ 0 _ variants =>
    pure (if variants.all (·.2.1.isEmpty) then some (variants.map Prod.fst) else none)
  | _ => pure none

def checkedFieldlessEnumMembers (site : Syntax) (payload : Types.CompositeType) :
    ExprM (List String) := do
  let some members ← fieldlessEnumMembers? site payload
    | throwErrorAt site "expected a checked fieldless enum"
  pure members

def compactFieldlessEnumCompatible (site : Syntax)
    (left right : Types.CompositeType) : ExprM _root_.Bool := do
  match left, right with
  | .enumeration leftId, .enumeration rightId =>
    if leftId == rightId || (leftId.splitOn ".").getLast? != (rightId.splitOn ".").getLast? then
      pure _root_.Bool.false
    else do
      match (← fieldlessEnumMembers? site left) with
      | none => pure _root_.Bool.false
      | some leftMembers => pure ((← fieldlessEnumMembers? site right) == some leftMembers)
  | _, _ => pure _root_.Bool.false

private def recordFieldTypes (type : Types.CompositeType) : ExprM (List Types.CompositeType) := do
  let .structure id := type | pure []
  pure (((← get).composites.structures.find? (·.id == id)).elim [] (·.fields.map (·.type)))

private partial def aggregateTypeName (type : Types.CompositeType) : ExprM String := do
  match type with
  | .unit => pure "Unit"
  | .scalar type => pure (typeName type)
  | .bytes length => pure (typeName (.bytes length))
  | .tuple items => pure s!"tuple({", ".intercalate (← items.mapM aggregateTypeName)})"
  | .vector length element => pure s!"vector of {length} {← aggregateTypeName element}"
  | .enumeration id => pure id
  | .structure id =>
    let some declaration := (← get).composites.structures.find? (·.id == id) | pure id
    match declaration.fields.map fun field => (field.name, field.type) with
    | [("is_some", _), ("value", payload)] => pure s!"Maybe({← aggregateTypeName payload})"
    | _ => pure id

private partial def mismatchedLiterals (source : TSyntax `nlexpr)
    (own other : Types.CompositeType) : ExprM (List (TSyntax `num × String)) := do
  let elements : Types.CompositeType → List Types.CompositeType
    | .tuple items => items
    | .vector length element => List.replicate length element
    | _ => []
  match source with
  | `(nlexpr| $number:num) =>
    match own, other with
    | .scalar (.uint _), .scalar .native => pure [(number, "Native")]
    | .scalar (.uint left), .scalar (.uint right) =>
      if left == right then pure [] else
        pure [(number, s!"UInt {max 1 (max left right).log2.succ}")]
    | _, _ => pure []
  | `(nlexpr| disclose($value)) => mismatchedLiterals value own other
  | `(nlexpr| some($value)) =>
    match ← recordFieldTypes own, ← recordFieldTypes other with
    | [_, own], [_, other] => mismatchedLiterals value own other
    | _, _ => pure []
  | `(nlexpr| tuple($items,*)) | `(nlexpr| vector($items,*)) => do
    let sources := items.getElems.toList.filterMap tupleItem
    if sources.any (·.1) then return []
    ((sources.zip (elements own)).zip (elements other)).flatMapM
      fun (((_, source), own), other) => mismatchedLiterals source own other
  | _ => pure []

def refuseTypes (site : Syntax) (message : String)
    (left right : TSyntax `nlexpr × Types.CompositeType) : ExprM α := do
  let literals := (← mismatchedLiterals left.1 left.2 right.2) ++
    (← mismatchedLiterals right.1 right.2 left.2)
  let some (number, type) := literals.find? (·.2 == "Native") <|> literals.head?
    | throwErrorAt site message
  let found := s!"{← aggregateTypeName left.2} and {← aggregateTypeName right.2}"
  let fix := s!"a literal has the smallest type for its value; use cast({type}, {number.getNat})"
  throwErrorAt number s!"{message}, found {found}; {fix}"

structure LowerContext where
  programName : String
  callPrefix : String
  env : SurfaceEnv
  lower : TSyntax `nlexpr → Option ResultType → (allowShapeOnly : _root_.Bool) → ExprM Lowered

instance : Nonempty LowerContext := ⟨{
  programName := "", callPrefix := "", env := []
  lower := fun _ _ _ => throwUnsupportedSyntax}⟩

abbrev LowerScope := (callPrefix : String) → SurfaceEnv → LowerContext

def lowerArms (context : LowerContext) (expected : Option ResultType)
    (yes no : TSyntax `nlexpr) : ExprM (Lowered × Lowered) := do
  let before ← get
  let unresolved := fun source => expected.isNone && !before.iterationParameters.isEmpty &&
    hasUnresolvedIterationResultReference context.env before source
  let namesInScope := (resultReferenceNames no).all fun name => context.env.any (·.1 == name)
  let hint ← if unresolved yes && !unresolved no && namesInScope then
      probeIterationResultType (context.lower no none Bool.false) before
    else pure none
  let yesValue ← context.lower yes (expected.or hint) Bool.false
  let noExpected := expected.or (if unresolved no then some yesValue.type else none)
  let noValue ← context.lower no noExpected Bool.false
  pure (← besideType yes yesValue noValue.type, ← besideType no noValue yesValue.type)

def lowerAs (context : LowerContext) (source : TSyntax `nlexpr) (type : Ty) : ExprM Lowered := do
  if let `(nlexpr| $number:num) := source then
    if takesNumeral type then return ← numeralValue number type
  context.lower source none Bool.false

def rejectNominalFieldErasure (stx : Syntax) (boundary : String) (value : Lowered) :
    CommandElabM Unit := do
  if value.nominalField.isSome then
    throwErrorAt stx s!"nominal Field values require an explicit cast to Native before {boundary}"

def applyBytes (site : Syntax) (operation : BytesOp) (values : List Lowered) : ExprM Lowered := do
  let (_, result) ← match operation.signature values.length with
    | .ok signature => pure signature
    | .error message => throwErrorAt site message
  pure (mergeLowered (.scalar result) (.bytes operation (values.map (·.term))) values)

def sliceBytes (site : Syntax) (value : Lowered) (width start stop : Nat) : ExprM Lowered := do
  let {type, term, ..} ← applyBytes site (.sliceBytes width start stop) [value]
  pure {value with type, term}

def lowerBytesOperation (context : LowerContext) (site : Syntax) (operation : BytesOp)
    (arguments : List (TSyntax `nlexpr)) : ExprM Lowered := do
  let (expected, _) ← match operation.signature arguments.length with
    | .ok signature => pure signature
    | .error message => throwErrorAt site message
  unless arguments.length == expected.length do
    throwErrorAt site s!"{operation.operationName} argument count mismatch"
  let values ← (arguments.zip expected).mapM fun (argument, type) => lowerAs context argument type
  for (value, type) in values.zip expected do
    if type == .native then rejectNominalFieldErasure site operation.operationName value
    let .scalar found := value.type
      | throwErrorAt site "byte operation argument cannot be Unit"
    unless found == type do throwErrorAt site s!"{operation.operationName} argument type mismatch"
  applyBytes site operation values

end Noctium.Authoring.Internal
