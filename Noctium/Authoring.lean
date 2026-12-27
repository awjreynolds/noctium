import Noctium.Frontend.Core
import Noctium.Helpers.Wire
import Noctium.Helpers.Iteration
import Noctium.Types.Maybe

namespace Noctium.Authoring

open Lean Elab Command
open Noctium
open Noctium.Helpers

structure PrivateStateField where
  name : String
  key : String
  capability : String
  signature : WitnessSignature
  codec : Option Name := none
  deriving Repr

structure PrivateStateSchema where
  name : String
  fields : List PrivateStateField
  deriving Repr

/-- The wire codec that fixes a typed witness callback's aggregate result ABI. -/
structure WitnessResultCodec where
  signatureName : String
  codec : Name
  deriving Repr, BEq

/-- The checked wire codec that fixes one typed witness callback's aggregate
parameter ABI. Parameter types alone carry nominal layout identity, while this
registry also pins the declared frame and field environment. -/
structure WitnessParameterCodec where
  signatureName : String
  parameterName : String
  codec : Name
  deriving Repr, BEq

private structure SourceScalarType where
  type : Ty
  nominalUInt : Option NominalUIntType := none
  nominalField : Option String := none
  deriving Repr, BEq, DecidableEq

structure ObservationInput where
  name : String
  type : String
  visibility : Noctium.Visibility
  deriving Repr, Inhabited

structure AuthoredAssertionDiagnostic where
  span : SourceSpan
  message : String
  deriving Repr, Inhabited

/-- Source policy observations emitted with a readable witness program.
This describes declared flows and claims, not every possible failure channel. -/
structure ObservationMetadata where
  entryName : String
  inputs : List ObservationInput := []
  privateReads : List String := []
  privateStages : List String := []
  witnessNames : List String := []
  authoredProves : List String := []
  explicitReleases : List String := []
  generatedValidity : List String := []
  assertionDiagnostics : List AuthoredAssertionDiagnostic := []
  deriving Repr, Inhabited

private def typeName : Ty → String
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

private def inputJson (input : ObservationInput) : Json := Json.mkObj [
  ("name", Lean.toJson input.name), ("type", Lean.toJson input.type),
  ("visibility", Lean.toJson (if input.visibility == .public then "public" else "private"))]

private def assertionDiagnosticJson (diagnostic : AuthoredAssertionDiagnostic) : Json := Json.mkObj [
  ("span", Json.mkObj [("file", Lean.toJson diagnostic.span.file),
    ("line", Lean.toJson diagnostic.span.line), ("column", Lean.toJson diagnostic.span.column)]),
  ("message", Lean.toJson diagnostic.message)]

def ObservationMetadata.toJson (metadata : ObservationMetadata) : Json := Json.mkObj [
  ("schemaVersion", Lean.toJson (1 : Nat)), ("kind", Lean.toJson ("noctium-authoring-observations" : String)),
  ("entryName", Lean.toJson metadata.entryName), ("inputs", Lean.toJson (metadata.inputs.map inputJson)),
  ("privateReads", Lean.toJson metadata.privateReads), ("privateStages", Lean.toJson metadata.privateStages),
  ("witnessNames", Lean.toJson metadata.witnessNames), ("authoredProves", Lean.toJson metadata.authoredProves),
  ("explicitReleases", Lean.toJson metadata.explicitReleases),
  ("generatedValidity", Lean.toJson metadata.generatedValidity),
  ("assertionDiagnostics", Lean.toJson (metadata.assertionDiagnostics.map assertionDiagnosticJson))]

initialize noctiumPrivateStateRegistry : SimplePersistentEnvExtension
    Noctium.Authoring.PrivateStateSchema (Array Noctium.Authoring.PrivateStateSchema) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

initialize noctiumWitnessSignatureRegistry : SimplePersistentEnvExtension
    Noctium.Helpers.WitnessSignature (Array Noctium.Helpers.WitnessSignature) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

initialize noctiumWitnessResultCodecRegistry : SimplePersistentEnvExtension
    Noctium.Authoring.WitnessResultCodec (Array Noctium.Authoring.WitnessResultCodec) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

initialize noctiumWitnessParameterCodecRegistry : SimplePersistentEnvExtension
    Noctium.Authoring.WitnessParameterCodec (Array Noctium.Authoring.WitnessParameterCodec) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

end Noctium.Authoring

namespace Noctium

open Lean Elab Command
open Noctium
open Noctium.Helpers
open Noctium.Authoring
open scoped Noctium

declare_syntax_cat noctium_witness_input_type
scoped syntax nltype : noctium_witness_input_type
scoped syntax "Payload" ident : noctium_witness_input_type
scoped syntax (name := noctiumFieldTypeCommand) "noctium_field_type" ident ":=" "Field" : command

declare_syntax_cat noctium_private_field
scoped syntax "cell" ident ":" noctium_witness_input_type : noctium_private_field
scoped syntax (name := noctiumPrivateStateCommand) "noctium_private_state" ident
  "where" noctium_private_field* "end" : command

declare_syntax_cat noctium_witness_parameter
scoped syntax ident ":" nltype : noctium_witness_parameter
scoped syntax ident ":" "Payload" ident : noctium_witness_parameter
declare_syntax_cat noctium_witness_result
scoped syntax "Payload" ident : noctium_witness_result
scoped syntax nltype : noctium_witness_result
scoped syntax (name := noctiumWitnessDeclarationCommand) "noctium_witness" ident
  "(" noctium_witness_parameter,* ")" ":" noctium_witness_result : command

scoped syntax "witness" ident "(" nlexpr,* ")" : nlexpr
scoped syntax "hashToCurveValue(" nlexpr ")" : nlexpr
scoped syntax "if" nlexpr "then" nlexpr "else" nlexpr : nlexpr
scoped syntax "cast(" "Payload" ident "," nlexpr ")" : nlexpr
declare_syntax_cat noctium_callback_step
scoped syntax "let" ident ":=" nlexpr : noctium_callback_step
scoped syntax "prove" nlexpr : noctium_callback_step
scoped syntax "do" noctium_callback_step* "return" nlexpr "end" : nlexpr
scoped syntax "map(" "[" nlexpr,* "]" "," "fun" ident* "=>" nlexpr ")" : nlexpr
scoped syntax "fold(" nlexpr "," "[" nlexpr,* "]" "," "fun" ident* "=>" nlexpr ")" : nlexpr
scoped syntax "encode(" ident "," nlexpr ")" : nlexpr
scoped syntax "decode(" ident "," nlexpr ")" : nlexpr
scoped syntax "deserialize(" "Payload" ident "," nlexpr ")" : nlexpr
scoped syntax "default(" "Payload" ident ")" : nlexpr
declare_syntax_cat noctium_record_field
scoped syntax ident ":=" nlexpr : noctium_record_field
scoped syntax ".." nlexpr : noctium_record_field
scoped syntax "record(" "Payload" ident "," "{" noctium_record_field,* "}" ")" : nlexpr
declare_syntax_cat noctium_tuple_item
scoped syntax nlexpr : noctium_tuple_item
scoped syntax ".." nlexpr : noctium_tuple_item
scoped syntax "tuple(" noctium_tuple_item,* ")" : nlexpr
scoped syntax (name := readablePackBytes) "packBytes(" noctium_tuple_item,* ")" : nlexpr
scoped syntax (name := readableVector) "vector(" noctium_tuple_item,* ")" : nlexpr
scoped syntax "vector(" "Payload" ident "," "[" noctium_tuple_item,* "]" ")" : nlexpr
scoped syntax "some(" nlexpr ")" : nlexpr
scoped syntax "none(" "Payload" ident ")" : nlexpr
scoped syntax "none(" nltype ")" : nlexpr
scoped syntax "none(" ident ")" : nlexpr
scoped syntax "either(" nlexpr "," nlexpr "," nlexpr ")" : nlexpr
scoped syntax (name := readableEitherLeft) "left(" "Payload" ident "," nlexpr ")" : nlexpr
scoped syntax "right(" "Payload" ident "," nlexpr ")" : nlexpr
scoped syntax "field(" nlexpr "," ident ")" : nlexpr
scoped syntax "elementAt(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax (name := readableSequenceSlice) "slice(" nlexpr "," num "," num ")" : nlexpr
scoped syntax "enumTag(" nlexpr ")" : nlexpr
scoped syntax "enumMember(" ident "," ident ")" : nlexpr
scoped syntax "invoke(" ident "," "[" nlexpr,* "]" ")" : nlexpr

declare_syntax_cat noctium_witness_statement
scoped syntax "public" ident ":" noctium_witness_input_type ("as" noctium_bind_pattern)? :
  noctium_witness_statement
scoped syntax "private" ident ":" noctium_witness_input_type ("as" noctium_bind_pattern)? :
  noctium_witness_statement
scoped syntax "let" ident (":" nltype)? ":=" nlexpr : noctium_witness_statement
scoped syntax "let" ident ":" "Payload" ident ":=" nlexpr : noctium_witness_statement
scoped syntax "let" "[" noctium_bind_pattern,* "]" ":=" nlexpr : noctium_witness_statement
scoped syntax "let" "{" noctium_bind_field,* "}" ":=" nlexpr : noctium_witness_statement
scoped syntax "read" "private" ident "as" ident : noctium_witness_statement
scoped syntax "witness" ident "(" nlexpr,* ")" : noctium_witness_statement
scoped syntax "prove" nlexpr ("as" ident)? : noctium_witness_statement
scoped syntax "stage" ident ":=" nlexpr : noctium_witness_statement
scoped syntax "output" ident (":" nltype)? ":=" nlexpr : noctium_witness_statement
scoped syntax "if" nlexpr "then" noctium_witness_statement*
  ("else" noctium_witness_statement*)? "end" : noctium_witness_statement
declare_syntax_cat noctium_range_bound
scoped syntax num : noctium_range_bound
scoped syntax "(" term ")" : noctium_range_bound
scoped syntax "for" ident "in" noctium_range_bound "..<" noctium_range_bound "do"
  noctium_witness_statement* "end" : noctium_witness_statement
scoped syntax "for" ident (":" nltype)? "in" nlexpr "do" noctium_witness_statement* "end" :
  noctium_witness_statement
scoped syntax (name := noctiumAuthoredWitnessCircuitCommand) "noctium_witness_circuit" ident
  ("using" ident,+)? ("with" ident,*)? ("expose" ident)? "where"
  noctium_witness_statement* "end" : command

private abbrev SurfaceEnv := List
  (String × ResultType × Noctium.Helpers.Term ×
    (Option NominalUIntType × Option String) ×
    List (List String × NominalUIntType))

private structure Lowered where
  type : ResultType
  term : Noctium.Helpers.Term
  nominalUInt : Option NominalUIntType := none
  nominalField : Option String := none
  /-- Source-only nominal UInt labels attached to aggregate leaf paths. -/
  nominalUIntFields : List (List String × NominalUIntType) := []
  shapeOnly : _root_.Bool := _root_.Bool.false
  before : List Statement := []
  signatures : List WitnessSignature := []
  witnessNames : List String := []
  generatedValidity : List String := []

private def Lowered.layoutType (value : Lowered) : Types.CompositeType :=
  match value.type with
  | .unit => .unit
  | .scalar (.bytes length) => .bytes length
  | .scalar ty => .scalar ty
  | .composite type => type

private def prefixNominalUIntFields (segment : String)
    (fields : List (List String × NominalUIntType)) : List (List String × NominalUIntType) :=
  fields.map fun (path, nominalUInt) => (segment :: path, nominalUInt)

private def loweredNominalUIntFields (value : Lowered) : List (List String × NominalUIntType) :=
  match value.type, value.nominalUInt with
  | .scalar (.uint _), some nominalUInt => [([], nominalUInt)]
  | _, _ => value.nominalUIntFields

private def indexedNominalUIntFields (fields : List Lowered) :=
  fields.zipIdx.flatMap fun (field, index) =>
    prefixNominalUIntFields (toString index) (loweredNominalUIntFields field)

private def selectNominalUIntFields (fields : List (List String × NominalUIntType))
    (segment : String) (child : ResultType) :
    Option NominalUIntType × List (List String × NominalUIntType) := Id.run do
  let selectedFields : List (List String × NominalUIntType) := fields.filterMap fun (path, nominalUInt) =>
    match path with
    | head :: rest => if head == segment then some (rest, nominalUInt) else none
    | [] => none
  let nominalUInt := match child with
    | .scalar (.uint _) => (selectedFields.find? fun (path, _) => path.isEmpty).map Prod.snd
    | _ => none
  let nestedFields := match child with
    | .scalar _ => []
    | _ => selectedFields.filterMap fun (path, nominalUInt) =>
        if path.isEmpty then none else some (path, nominalUInt)
  return (nominalUInt, nestedFields)

private structure IterationParameter where
  reference : String
  surfaceName : String
  views : List (String × ResultType) := []
  deriving Inhabited

private structure AuthoringExprState where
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

private inductive LogicalAliasSource where
  | expression (value : TSyntax `nlexpr)
  | call (site : String)

private structure LogicalAliasBinding where
  name : String
  ty : Ty
  source : LogicalAliasSource

private structure AuthoredOutput where
  name : String
  value : Lowered
  span : SourceSpan
  ordinal : Nat
  source : LogicalAliasSource

/-- The program name of one output in a group. -/
private def AuthoredOutput.bindingName (item : AuthoredOutput) : String :=
  s!"__noctium_output_{item.ordinal}_{item.name}"

private def AuthoredOutput.layoutType (item : AuthoredOutput) : Types.CompositeType :=
  item.value.layoutType

private abbrev ExprM := StateT AuthoringExprState CommandElabM

private def freshIterationRef (kind : String) : ExprM String := do
  let state ← get
  let name := s!"__noctium:{kind}:{state.nextLet}"
  modify fun state => {state with nextLet := state.nextLet + 1}
  pure name

private def unresolvedIterationParameter (surfaceName : String) : ExprM String := do
  let reference ← freshIterationRef "iteration-parameter"
  modify fun state => {state with
    iterationParameters := state.iterationParameters ++
      [{reference, surfaceName, views := []}]}
  pure reference

private def lowerExpectedIterationRef (env : SurfaceEnv) (expected : ResultType)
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

-- The partial checker sees each typed binding. Zero-length callbacks are never materialized.
private def iterationViewBindings (parameters : List IterationParameter)
    (refs : List String) : List Statement :=
  (parameters.filter fun parameter => refs.contains parameter.reference).flatMap fun parameter =>
    parameter.views.map fun (viewName, viewType) =>
      .bind viewName viewType (.ref parameter.reference)

private def retainIterationScope (parameters : List IterationParameter) (refs : List String) :
    List IterationParameter :=
  parameters.filter fun parameter => !refs.contains parameter.reference

private structure CallbackParameter where
  surfaceName : String
  reference : String
  type : Option ResultType

private def prepareCallbackParameters (parameters : List (TSyntax `ident))
    (types : List (Option ResultType)) : ExprM (List CallbackParameter) := do
  let mut bindings : List CallbackParameter := []
  for (parameter, type) in parameters.zip types do
    let surfaceName := parameter.getId.toString
    match type with
    | some type =>
      bindings := bindings ++ [⟨surfaceName, surfaceName, some type⟩]
    | none =>
      let reference ← unresolvedIterationParameter surfaceName
      bindings := bindings ++ [⟨surfaceName, reference, none⟩]
  pure bindings

private def callbackSurfaceEnv (bindings : List CallbackParameter) : SurfaceEnv :=
  bindings.map fun binding =>
    (binding.surfaceName, binding.type.getD .unit, .ref binding.reference, (none, none), [])

private def stringTerm (value : String) : TSyntax `term := ⟨Syntax.mkStrLit value⟩
private def natTerm (value : Nat) : TSyntax `term := ⟨Syntax.mkNumLit (toString value)⟩

private partial def quoteByteLeaves : List String → CommandElabM (TSyntax `term)
  | [] => `(Noctium.Expr.bytesLiteral 0 [])
  | [name] => `(Noctium.Expr.sliceBytes
      (Noctium.Expr.toBytes32 (Noctium.Expr.cast Noctium.Ty.native
        (Noctium.Expr.cast (Noctium.Ty.uint 255) (@Noctium.Expr.ref Noctium.Ty.native $(stringTerm name))))) 0 1)
  | names => do
    let (left, right) := names.splitAt (names.length / 2)
    `(Noctium.Expr.concatBytes $(← quoteByteLeaves left) $(← quoteByteLeaves right))

private def spanTerm (stx : Syntax) : CommandElabM (TSyntax `term) := do
  let fileMap ← getFileMap
  let pos := fileMap.toPosition (stx.getPos?.getD 0)
  let file ← getFileName
  `({ file := $(stringTerm file), line := $(natTerm pos.line),
      column := $(natTerm (pos.column + 1)) : Noctium.SourceSpan })

private def spanValue (stx : Syntax) : CommandElabM SourceSpan := do
  let fileMap ← getFileMap
  let pos := fileMap.toPosition (stx.getPos?.getD 0)
  pure {file := (← getFileName), line := pos.line, column := pos.column + 1}

private partial def authoredAssertionDiagnostics (stx : Syntax) : CommandElabM (List AuthoredAssertionDiagnostic) := do
  if let `(nlexpr| assertUnit($_:nlexpr, $message:str)) := stx then
    let span ← spanValue stx
    let nested ← stx.getArgs.toList.filterMapM fun child =>
      if child.isAtom then pure none else some <$> authoredAssertionDiagnostics child
    pure ({span, message := message.getString} :: nested.flatten)
  else
    match stx with
    | .node _ _ children => children.toList.flatMapM authoredAssertionDiagnostics
    | _ => pure []

private def quoteSpan (span : SourceSpan) : CommandElabM (TSyntax `term) := do
  `( ({
    file := $(stringTerm span.file),
    line := $(natTerm span.line),
    column := $(natTerm span.column) : Noctium.SourceSpan }))

private def nominalUIntTypeIdentifier (stx : TSyntax `nltype) : Option Syntax := do
  if stx.raw.getNumArgs != 1 then none
  let name := stx.raw[0]
  if name.getKind != `ident then none
  pure name

private def nominalFieldTypeIdentifier (stx : TSyntax `nltype) : Option Syntax := do
  if stx.raw.getNumArgs != 1 then none
  let name := stx.raw[0]
  if name.getKind != `ident then none
  pure name

private def readScalarTy (stx : TSyntax `nltype) : CommandElabM Ty := do
  match stx with
  | `(nltype| Native) => pure .native
  | `(nltype| Bool) => pure .bool
  | `(nltype| UInt $bits:num) =>
    match ScalarPolicy.sized bits.getNat with
    | .ok (.uint maximum) => pure (.uint maximum)
    | .error message => throwErrorAt stx message
    | _ => throwErrorAt stx "invalid unsigned width"
  | `(nltype| UIntRange $exclusive:num) =>
    match ScalarPolicy.bounded exclusive.getNat with
    | .ok (.uint maximum) => pure (.uint maximum)
    | .error message => throwErrorAt stx message
    | _ => throwErrorAt stx "invalid unsigned range"
  | `(nltype| Bytes32) => pure (.bytes 32)
  | `(nltype| Bytes $length:num) => do
    if length.getNat > Types.maxPublicBytesLength then
      throwErrorAt stx s!"byte string length exceeds the maximum of {Types.maxPublicBytesLength}"
    pure (.bytes length.getNat)
  | `(nltype| OpaqueBytes) => pure .opaqueBytes
  | `(nltype| OpaqueString) => pure .opaqueString
  | `(nltype| JubjubScalar) => pure .jubjubScalar
  | `(nltype| JubjubPoint) => pure .jubjubPoint
  | `(nltype| Secp256k1Base) => pure (.foreign (.base .secp256k1))
  | `(nltype| Secp256k1Scalar) => pure (.foreign (.scalar .secp256k1))
  | `(nltype| Secp256k1Point) => pure (.foreign (.point .secp256k1))
  | `(nltype| Secp256r1Base) => pure (.foreign (.base .secp256r1))
  | `(nltype| Secp256r1Scalar) => pure (.foreign (.scalar .secp256r1))
  | `(nltype| Secp256r1Point) => pure (.foreign (.point .secp256r1))
  | `(nltype| Curve25519Base) => pure (.foreign (.base .curve25519))
  | `(nltype| Curve25519Scalar) => pure (.foreign (.scalar .curve25519))
  | `(nltype| Curve25519Point) => pure (.foreign (.point .curve25519))
  | _ => throwErrorAt stx "unsupported readable witness scalar type"

private def readSourceScalarType (stx : TSyntax `nltype) : CommandElabM SourceScalarType := do
  if let some name := nominalFieldTypeIdentifier stx then
    let registry := noctiumNominalFieldTypeRegistry.getState (← getEnv)
    let current := ((← getCurrNamespace) ++ name.getId).toString
    if let some (_, declaration) := registry.find? (·.1 == current) <|>
        registry.find? (·.1 == name.getId.toString) then
      return {type := .native, nominalField := some declaration.name}
    if let some uintName := nominalUIntTypeIdentifier stx then
      let declaration ← resolveNominalUIntType uintName.getId uintName
      return {type := .uint declaration.maximum, nominalUInt := some declaration}
    pure {type := ← readScalarTy stx}
  else if let some name := nominalUIntTypeIdentifier stx then
    let declaration ← resolveNominalUIntType name.getId name
    pure {type := .uint declaration.maximum, nominalUInt := some declaration}
  else pure {type := ← readScalarTy stx}

private def nominalUIntByName (name : String) : CommandElabM NominalUIntType := do
  let registry := noctiumNominalUIntTypeRegistry.getState (← getEnv)
  match registry.find? (·.2.name == name) with
  | some (_, declaration) => pure declaration
  | none => throwError m!"unknown nominal UInt identity '{name}'"

private def sourceScalarTypeName (source : SourceScalarType) : String :=
  match source.nominalUInt with
  | some declaration => declaration.name
  | none => source.nominalField.getD (typeName source.type)

private def tyTerm : Ty → CommandElabM (TSyntax `term)
  | .native => `(Noctium.Ty.native)
  | .bool => `(Noctium.Ty.bool)
  | .uint maximum => `(Noctium.Ty.uint $(natTerm maximum))
  | .bytes length => `(Noctium.Ty.bytes $(natTerm length))
  | .opaqueBytes => `(Noctium.Ty.opaqueBytes)
  | .opaqueString => `(Noctium.Ty.opaqueString)
  | .jubjubScalar => `(Noctium.Ty.jubjubScalar)
  | .jubjubPoint => `(Noctium.Ty.jubjubPoint)
  | .foreign (.base .secp256k1) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.base Noctium.Foreign.Curve.secp256k1))
  | .foreign (.scalar .secp256k1) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.scalar Noctium.Foreign.Curve.secp256k1))
  | .foreign (.point .secp256k1) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.point Noctium.Foreign.Curve.secp256k1))
  | .foreign (.base .secp256r1) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.base Noctium.Foreign.Curve.secp256r1))
  | .foreign (.scalar .secp256r1) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.scalar Noctium.Foreign.Curve.secp256r1))
  | .foreign (.point .secp256r1) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.point Noctium.Foreign.Curve.secp256r1))
  | .foreign (.base .curve25519) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.base Noctium.Foreign.Curve.curve25519))
  | .foreign (.scalar .curve25519) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.scalar Noctium.Foreign.Curve.curve25519))
  | .foreign (.point .curve25519) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.point Noctium.Foreign.Curve.curve25519))

private partial def compositeTypeTerm : Types.CompositeType → CommandElabM (TSyntax `term)
  | .unit => `(Noctium.Types.CompositeType.unit)
  | .scalar ty => do `(Noctium.Types.CompositeType.scalar $(← tyTerm ty))
  | .tuple items => do
    let items := (← items.mapM compositeTypeTerm).toArray
    `(Noctium.Types.CompositeType.tuple [$items,*])
  | .structure id => `(Noctium.Types.CompositeType.structure $(stringTerm id))
  | .enumeration id => `(Noctium.Types.CompositeType.enumeration $(stringTerm id))
  | .vector length element => do
    `(Noctium.Types.CompositeType.vector $(natTerm length) $(← compositeTypeTerm element))
  | .bytes length => `(Noctium.Types.CompositeType.bytes $(natTerm length))

private def resultTypeTerm : ResultType → CommandElabM (TSyntax `term)
  | .unit => `(Noctium.Helpers.ResultType.unit)
  | .scalar ty => do `(Noctium.Helpers.ResultType.scalar $(← tyTerm ty))
  | .composite type => do `(Noctium.Helpers.ResultType.composite $(← compositeTypeTerm type))

private def validIdentity (stx : Syntax) (value : String) : CommandElabM _root_.Unit :=
  unless Helpers.validWitnessIdentifier value do
    throwErrorAt stx s!"generated witness identity is invalid or too long: {value}"

private def generatedName (base : Name) (suffix : String) : Name :=
  base ++ Name.str .anonymous suffix

private def resolvedSurfaceName (id : TSyntax `ident) : CommandElabM String := do
  let current := ((← getCurrNamespace) ++ id.getId).toString
  let registry := noctiumWitnessSignatureRegistry.getState (← getEnv)
  if registry.any (·.name == current) then return current
  let direct := id.getId.toString
  if registry.any (·.name == direct) then return direct
  throwErrorAt id s!"unknown Noctium witness '{id.getId}'"

private def privateStateSchema (schema : Name) (stx : Syntax) : CommandElabM PrivateStateSchema := do
  let registry := noctiumPrivateStateRegistry.getState (← getEnv)
  let current := ((← getCurrNamespace) ++ schema).toString
  if let some value := registry.find? (·.name == current) then return value
  match registry.find? (·.name == schema.toString) with
  | some value => pure value
  | none => throwErrorAt stx s!"unknown private-state schema '{schema}'"

private def witnessSignature (function : TSyntax `ident) : CommandElabM WitnessSignature := do
  let registry := noctiumWitnessSignatureRegistry.getState (← getEnv)
  let name ← resolvedSurfaceName function
  match registry.find? (·.name == name) with
  | some signature => pure signature
  | none => throwErrorAt function s!"unknown Noctium witness '{function.getId}'"

private def splitSchemaField (fieldPath : TSyntax `ident) : CommandElabM (Name × String) := do
  match fieldPath.getId with
  | .str schema field => pure (schema, field)
  | _ => throwErrorAt fieldPath "private-state member must use Schema.field"

private def uniqueStrings (values : List String) : _root_.Bool :=
  values.length == values.eraseDups.length

private def lowerSchemaName (id : TSyntax `ident) : CommandElabM String := do
  let name := ((← getCurrNamespace) ++ id.getId).toString
  validIdentity id name
  pure name

@[command_elab noctiumFieldTypeCommand] def elabNoctiumFieldType : CommandElab := fun stx => do
  match stx with
  | `(noctium_field_type $name:ident := Field) => do
    let fullName := ((← getCurrNamespace) ++ name.getId).toString
    unless Helpers.validWitnessIdentifier fullName do
      throwErrorAt name s!"nominal Field identity is invalid or too long: {fullName}"
    let registry := noctiumNominalFieldTypeRegistry.getState (← getEnv)
    if registry.any (·.1 == fullName) then
      throwErrorAt name s!"duplicate nominal Field type '{name.getId}'"
    let declaration : NominalFieldType := {name := fullName}
    elabCommand (← `(def $(mkIdent (name.getId ++ `nominalType)) : Noctium.NominalFieldType :=
      {name := $(stringTerm fullName)}))
    modifyEnv fun env => noctiumNominalFieldTypeRegistry.addEntry env (fullName, declaration)
  | _ => throwUnsupportedSyntax

private def quoteSignature (signature : WitnessSignature) : CommandElabM (TSyntax `term) := do
  let params ← signature.parameters.mapM fun parameter => do
    let result ← resultTypeTerm parameter.type
    let sourceNominal ← match parameter.sourceNominal with
      | none => `(none)
      | some name => `(some $(stringTerm name))
    let sourceNominalField ← match parameter.sourceNominalField with
      | none => `(none)
      | some name => `(some $(stringTerm name))
    `({ name := $(stringTerm parameter.name), type := $result,
        sourceNominal := $sourceNominal,
        sourceNominalField := $sourceNominalField : Noctium.Helpers.WitnessParameter })
  let params := params.toArray
  let parameters ← `([$params,*])
  let result ← resultTypeTerm signature.result
  let resultNominal ← match signature.resultNominal with
    | none => `(none)
    | some name => `(some $(stringTerm name))
  let resultNominalField ← match signature.resultNominalField with
    | none => `(none)
    | some name => `(some $(stringTerm name))
  let privateKey ← match signature.privateKey with
    | none => `(none)
    | some key => `(some $(stringTerm key))
  let span ← quoteSpan signature.span
  `( ({
    name := $(stringTerm signature.name),
    operation := $(stringTerm signature.operation),
    capability := $(stringTerm signature.capability),
    privateKey := $privateKey,
    parameters := $parameters,
    result := $result,
    resultNominal := $resultNominal,
    resultNominalField := $resultNominalField,
    span := $span : Noctium.Helpers.WitnessSignature }))

private def quoteField (field : PrivateStateField) : CommandElabM (TSyntax `term) := do
  let signature ← quoteSignature field.signature
  let codec ← match field.codec with
    | none => `(none)
    | some name => `(some $(quote name))
  `(Noctium.Authoring.PrivateStateField.mk $(stringTerm field.name)
    $(stringTerm field.key) $(stringTerm field.capability) $signature $codec)

private def unnamedForm : String := "<unsupported-expression>"

private partial def renderType : TSyntax `nltype → String
  | `(nltype| Native) => "Native"
  | `(nltype| Bool) => "Bool"
  | `(nltype| UInt $bits:num) => s!"UInt {bits.getNat}"
  | `(nltype| UIntRange $exclusive:num) => s!"UIntRange {exclusive.getNat}"
  | `(nltype| Bytes32) => "Bytes32"
  | `(nltype| Bytes $length:num) => s!"Bytes {length.getNat}"
  | `(nltype| OpaqueBytes) => "OpaqueBytes"
  | `(nltype| OpaqueString) => "OpaqueString"
  | `(nltype| JubjubScalar) => "JubjubScalar"
  | `(nltype| JubjubPoint) => "JubjubPoint"
  | `(nltype| Secp256k1Base) => "Secp256k1Base"
  | `(nltype| Secp256k1Scalar) => "Secp256k1Scalar"
  | `(nltype| Secp256k1Point) => "Secp256k1Point"
  | `(nltype| Secp256r1Base) => "Secp256r1Base"
  | `(nltype| Secp256r1Scalar) => "Secp256r1Scalar"
  | `(nltype| Secp256r1Point) => "Secp256r1Point"
  | `(nltype| Curve25519Base) => "Curve25519Base"
  | `(nltype| Curve25519Scalar) => "Curve25519Scalar"
  | `(nltype| Curve25519Point) => "Curve25519Point"
  | `(nltype| $name:ident) => name.getId.toString
  | _ => unnamedForm

private def recordField (field : TSyntax `noctium_record_field) :
    Option (Option (TSyntax `ident) × TSyntax `nlexpr) :=
  match field with
  | `(noctium_record_field| $name:ident := $source:nlexpr) => some (some name, source)
  | `(noctium_record_field| ..$source:nlexpr) => some (none, source)
  | _ => none

private def tupleItem (item : TSyntax `noctium_tuple_item) :
    Option (_root_.Bool × TSyntax `nlexpr) :=
  match item with
  | `(noctium_tuple_item| ..$source:nlexpr) => some (_root_.Bool.true, source)
  | `(noctium_tuple_item| $source:nlexpr) => some (_root_.Bool.false, source)
  | _ => none

private def callbackStep (step : TSyntax `noctium_callback_step) :
    Option (Option Ident × TSyntax `nlexpr) :=
  match step with
  | `(noctium_callback_step| let $id:ident := $value:nlexpr) => some (some id, value)
  | `(noctium_callback_step| prove $value:nlexpr) => some (none, value)
  | _ => none

private def expressionIdentifierName (stx : TSyntax `nlexpr) : Option String :=
  match stx with
  | `(nlexpr| $id:ident) => some id.getId.toString
  | _ => none

private def isMapExpression (stx : TSyntax `nlexpr) : _root_.Bool :=
  match stx with
  | `(nlexpr| map([$_,*], fun $_:ident* => $_)) => _root_.Bool.true
  | _ => _root_.Bool.false

private def isConditionalExpression (stx : TSyntax `nlexpr) : _root_.Bool :=
  match stx with
  | `(nlexpr| ite($_condition, $_yes, $_no))
  | `(nlexpr| if $_condition then $_yes else $_no) => _root_.Bool.true
  | _ => _root_.Bool.false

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
      let some (binder, value) := callbackStep step | continue
      if let some binder := binder then
        let name := binder.getId.toString
        let valueNames := resultReferenceNamesIn localAliases value
        localAliases := (name, valueNames) :: localAliases.filter (·.1 != name)
    return resultReferenceNamesIn localAliases result
  | _ => []

private def resultReferenceNames (stx : TSyntax `nlexpr) : List String :=
  (resultReferenceNamesIn [] stx).eraseDups

private def unresolvedIterationDiagnostic (surfaceName : String) : String :=
  s!"cannot infer the type of empty tuple item '{surfaceName}'. Use a typed binding or loop annotation"

private def hasUnresolvedIterationReferenceNames (env : SurfaceEnv)
    (state : AuthoringExprState) (names : List String) : _root_.Bool :=
  names.any fun name =>
    match env.find? (·.1 == name) with
    | some (_, _, .ref reference, _, _) =>
      (state.iterationParameters.find? (·.reference == reference)).any (·.views.isEmpty)
    | _ => _root_.Bool.false

private def hasUnresolvedIterationResultReference (env : SurfaceEnv)
    (state : AuthoringExprState) (stx : TSyntax `nlexpr) : _root_.Bool :=
  hasUnresolvedIterationReferenceNames env state (resultReferenceNames stx)

private def isUnresolvedIterationDiagnostic (state : AuthoringExprState)
    (error : Exception) : CommandElabM _root_.Bool := do
  let message ← liftIO error.toMessageData.toString
  pure <| state.iterationParameters.any fun parameter =>
    message == unresolvedIterationDiagnostic parameter.surfaceName

private def probeIterationResultType (action : ExprM Lowered)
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

private def aliasAfterBinding (aliases : List String) (binder : String)
    (source : TSyntax `nlexpr) : List String :=
  let sourceAliases := (resultReferenceNames source).any aliases.contains
  let aliases := aliases.filter (· != binder)
  if sourceAliases then binder :: aliases else aliases

private def callbackExpectedSourceIndices
    (steps : Array (TSyntax `noctium_callback_step)) (result : TSyntax `nlexpr) : List Nat := Id.run do
  let mut pending := resultReferenceNames result
  let mut selected : List Nat := []
  for (step, index) in steps.toList.zipIdx.reverse do
    let some (some binder, source) := callbackStep step | continue
    let name := binder.getId.toString
    if pending.contains name then
      selected := index :: selected
      pending := ((pending.filter (· != name)) ++ resultReferenceNames source).eraseDups
  return selected.eraseDups

private def callbackResultReferenceNames
    (steps : Array (TSyntax `noctium_callback_step)) (source : TSyntax `nlexpr) : List String := Id.run do
  let mut pending := resultReferenceNames source
  for step in steps.toList.reverse do
    let some (some binder, value) := callbackStep step | continue
    let name := binder.getId.toString
    if pending.contains name then
      pending := ((pending.filter (· != name)) ++ resultReferenceNames value).eraseDups
  return pending

private partial def containsIdentifierName (names : List String) (stx : Syntax) : _root_.Bool :=
  (stx.isIdent && names.contains stx.getId.toString) ||
    stx.getArgs.any (containsIdentifierName names)

private def expressionReturnsAlias (aliases : List String)
    (stx : TSyntax `nlexpr) : _root_.Bool :=
  (resultReferenceNames stx).any aliases.contains

private partial def needsExpectedResult (stx : TSyntax `nlexpr) : _root_.Bool :=
  if isMapExpression stx || isConditionalExpression stx then _root_.Bool.true
  else
    match stx with
    | `(nlexpr| let $id:ident := $value:nlexpr in $body:nlexpr) =>
      if expressionReturnsAlias [id.getId.toString] body then needsExpectedResult value
      else needsExpectedResult body
    | `(nlexpr| do $steps:noctium_callback_step* return $result:nlexpr end) =>
      needsExpectedResult result || (callbackExpectedSourceIndices steps result).any fun index =>
        match steps[index]? with
        | some step => (callbackStep step).any fun
          | (some _, value) => needsExpectedResult value
          | _ => _root_.Bool.false
        | none => _root_.Bool.false
    | _ => _root_.Bool.false

/-- Collect typed vector witness arguments that consume a lexical name or one of
its direct aliases. The walk respects lexical scopes and masks shadowed names. -/
private partial def expectedVectorWitnessArgumentsIn (aliases : List String)
    (stx : TSyntax `nlexpr) : CommandElabM (List ResultType) := do
  if aliases.isEmpty then return []
  match stx with
  | `(nlexpr| witness $function:ident($arguments:nlexpr,*)) => do
    let directArguments := (arguments.getElems.toList.zipIdx).filterMap fun (argument, index) =>
      if expressionReturnsAlias aliases argument then some index else none
    let mut found := []
    if !directArguments.isEmpty then
      let signature ← witnessSignature function
      for index in directArguments do
        if let some parameter := signature.parameters[index]? then
          match parameter.type with
          | .composite (.vector ..) => found := found ++ [parameter.type]
          | _ => pure ()
    for argument in arguments.getElems do
      found := found ++ (← expectedVectorWitnessArgumentsIn aliases argument)
    pure found
  | `(nlexpr| let $id:ident := $value:nlexpr in $body:nlexpr) => do
    let inValue ← expectedVectorWitnessArgumentsIn aliases value
    let bodyAliases := aliasAfterBinding aliases (id.getId.toString) value
    pure (inValue ++ (← expectedVectorWitnessArgumentsIn bodyAliases body))
  | `(nlexpr| do $steps:noctium_callback_step* return $result:nlexpr end) => do
    let mut found := []
    let mut localAliases := aliases
    for step in steps do
      let some (binder, value) := callbackStep step | continue
      found := found ++ (← expectedVectorWitnessArgumentsIn localAliases value)
      if let some binder := binder then
        localAliases := aliasAfterBinding localAliases (binder.getId.toString) value
    found := found ++ (← expectedVectorWitnessArgumentsIn localAliases result)
    pure found
  | `(nlexpr| map([$sequences,*], fun $parameters:ident* => $body)) => do
    let mut found := []
    for sequence in sequences.getElems do
      found := found ++ (← expectedVectorWitnessArgumentsIn aliases sequence)
    let bodyAliases := aliases.filter fun name =>
      !parameters.toList.any (·.getId.toString == name)
    found := found ++ (← expectedVectorWitnessArgumentsIn bodyAliases body)
    pure found
  | `(nlexpr| fold($initial, [$sequences,*], fun $parameters:ident* => $body)) => do
    let mut found ← expectedVectorWitnessArgumentsIn aliases initial
    for sequence in sequences.getElems do
      found := found ++ (← expectedVectorWitnessArgumentsIn aliases sequence)
    let bodyAliases := aliases.filter fun name =>
      !parameters.toList.any (·.getId.toString == name)
    found := found ++ (← expectedVectorWitnessArgumentsIn bodyAliases body)
    pure found
  | _ => do
    let mut found := []
    for child in stx.raw.getArgs do
      let childExpr : TSyntax `nlexpr := ⟨child⟩
      found := found ++ (← expectedVectorWitnessArgumentsIn aliases childExpr)
    pure found

private def expectedVectorWitnessArguments (name : String)
    (stx : TSyntax `nlexpr) : CommandElabM (List ResultType) :=
  expectedVectorWitnessArgumentsIn [name] stx

private def expectedVectorFromFollowingStatements (name : String)
    (following : List (TSyntax `noctium_witness_statement)) : CommandElabM (Option ResultType) := do
  let mut contexts : List ResultType := []
  let mut aliases := [name]
  for statement in following do
    if aliases.isEmpty then break
    match statement with
    | `(noctium_witness_statement| let $id:ident $[: $type:nltype]? := $source:nlexpr) => do
      contexts := contexts ++ (← expectedVectorWitnessArgumentsIn aliases source)
      aliases := aliasAfterBinding aliases (id.getId.toString) source
    | `(noctium_witness_statement| output $_:ident $[: $type:nltype]? := $source:nlexpr) =>
      contexts := contexts ++ (← expectedVectorWitnessArgumentsIn aliases source)
    | _ => pure ()
  match contexts.eraseDups with
  | [type] => pure (some type)
  | _ => pure none

-- An unknown map result remains local to a shape comparison. In particular,
-- a typed use of a shadowing binding supplies no evidence for the outer map.
private partial def hasShapeEqualityUse (aliases : List String) (stx : TSyntax `nlexpr) :
    _root_.Bool :=
  if aliases.isEmpty then _root_.Bool.false
  else match stx with
  | `(nlexpr| eq($left, $right)) =>
    expressionReturnsAlias aliases left || expressionReturnsAlias aliases right ||
      hasShapeEqualityUse aliases left || hasShapeEqualityUse aliases right
  | `(nlexpr| let $id:ident := $value:nlexpr in $body:nlexpr) =>
    hasShapeEqualityUse aliases value ||
      hasShapeEqualityUse (aliasAfterBinding aliases id.getId.toString value) body
  | `(nlexpr| do $steps:noctium_callback_step* return $result:nlexpr end) => Id.run do
    let mut localAliases := aliases
    for step in steps do
      let some (binder, value) := callbackStep step | continue
      if hasShapeEqualityUse localAliases value then return _root_.Bool.true
      if let some id := binder then
        localAliases := aliasAfterBinding localAliases id.getId.toString value
    return hasShapeEqualityUse localAliases result
  | `(nlexpr| map([$sequences,*], fun $parameters:ident* => $body)) =>
    sequences.getElems.any (hasShapeEqualityUse aliases) ||
      hasShapeEqualityUse
        (aliases.filter fun name => !parameters.toList.any (·.getId.toString == name)) body
  | `(nlexpr| fold($initial, [$sequences,*], fun $parameters:ident* => $body)) =>
    hasShapeEqualityUse aliases initial || sequences.getElems.any (hasShapeEqualityUse aliases) ||
      hasShapeEqualityUse
        (aliases.filter fun name => !parameters.toList.any (·.getId.toString == name)) body
  | _ => stx.raw.getArgs.any fun child => hasShapeEqualityUse aliases ⟨child⟩

private def hasFollowingShapeEqualityUse (name : String)
    (following : List (TSyntax `noctium_witness_statement)) : _root_.Bool := Id.run do
  let mut aliases := [name]
  for statement in following do
    if aliases.isEmpty then break
    if hasShapeEqualityUse aliases ⟨statement.raw⟩ then return _root_.Bool.true
    if let `(noctium_witness_statement| let $id:ident $[: $_:nltype]? := $value:nlexpr) := statement then
      aliases := aliasAfterBinding aliases id.getId.toString value
  return _root_.Bool.false

private partial def renderExpr (stx : TSyntax `nlexpr) : String :=
  match stx with
  | `(nlexpr| $id:ident) => id.getId.toString
  | `(nlexpr| $n:num) => toString n.getNat
  | `(nlexpr| true) => "true"
  | `(nlexpr| false) => "false"
  | `(nlexpr| let $id:ident := $value:nlexpr in $body:nlexpr) =>
    s!"let {id.getId} := {renderExpr value} in {renderExpr body}"
  | `(nlexpr| assertThen($condition, $body)) =>
    s!"assertThen({renderExpr condition}, {renderExpr body})"
  | `(nlexpr| assertUnit($condition)) => s!"assertUnit({renderExpr condition})"
  | `(nlexpr| assertUnit($condition, $message:str)) =>
    s!"assertUnit({renderExpr condition}, {message.getString})"
  | `(nlexpr| do $steps:noctium_callback_step* return $result:nlexpr end) =>
    let lines := (steps.toList.filterMap callbackStep).map fun
      | (some id, value) => s!"let {id.getId} := {renderExpr value}"
      | (none, condition) => s!"prove {renderExpr condition}"
    "do " ++ String.intercalate " " (lines ++ [s!"return {renderExpr result} end"])
  | `(nlexpr| add($left, $right)) => s!"add({renderExpr left}, {renderExpr right})"
  | `(nlexpr| sub($left, $right)) => s!"sub({renderExpr left}, {renderExpr right})"
  | `(nlexpr| mul($left, $right)) => s!"mul({renderExpr left}, {renderExpr right})"
  | `(nlexpr| uint($n:num)) => s!"uint({n.getNat})"
  | `(nlexpr| cast($ty:nltype, $value:nlexpr)) =>
    s!"cast({renderType ty}, {renderExpr value})"
  | `(nlexpr| cast(Payload $codec:ident, $value:nlexpr)) =>
    s!"cast(Payload {codec.getId}, {renderExpr value})"
  | `(nlexpr| disclose($value)) => s!"disclose({renderExpr value})"
  | `(nlexpr| encode($codec:ident, $value)) => s!"encode({codec.getId}, {renderExpr value})"
  | `(nlexpr| decode($codec:ident, $value)) => s!"decode({codec.getId}, {renderExpr value})"
  | `(nlexpr| deserialize(Payload $codec:ident, $value)) =>
    s!"deserialize(Payload {codec.getId}, {renderExpr value})"
  | `(nlexpr| left(Payload $codec:ident, $value)) =>
    s!"left(Payload {codec.getId}, {renderExpr value})"
  | `(nlexpr| right(Payload $codec:ident, $value)) =>
    s!"right(Payload {codec.getId}, {renderExpr value})"
  | `(nlexpr| default(Payload $codec:ident)) => s!"default(Payload {codec.getId})"
  | `(nlexpr| default($type:nltype)) => s!"default({renderType type})"
  | `(nlexpr| record(Payload $codec:ident, { $fields,* })) =>
    let rendered := (fields.getElems.toList.filterMap recordField).map fun
      | (some name, value) => s!"{name.getId} := {renderExpr value}"
      | (none, value) => ".." ++ renderExpr value
    "record(Payload " ++ codec.getId.toString ++ ", {" ++ String.intercalate ", " rendered ++ "})"
  | `(nlexpr| tuple($items,*)) | `(nlexpr| packBytes($items,*))
  | `(nlexpr| vector($items,*)) | `(nlexpr| vector(Payload $_:ident, [$items,*])) =>
    let rendered := (items.getElems.toList.filterMap tupleItem).map fun (spread, value) =>
      (if spread then ".." else "") ++ renderExpr value
    let arguments := String.intercalate ", " rendered
    match stx with
    | `(nlexpr| vector(Payload $codec:ident, [$_items,*])) =>
      s!"vector(Payload {codec.getId}, [{arguments}])"
    | _ =>
      let name := if stx.raw.getKind == ``readablePackBytes then "packBytes"
        else if stx.raw.getKind == ``readableVector then "vector" else "tuple"
      name ++ "(" ++ arguments ++ ")"
  | `(nlexpr| some($value)) => s!"some({renderExpr value})"
  | `(nlexpr| none(Payload $codec:ident)) => s!"none(Payload {codec.getId})"
  | `(nlexpr| none($type:nltype)) => s!"none({renderType type})"
  | `(nlexpr| none($type:ident)) => s!"none({type.getId})"
  | `(nlexpr| either($tag, $left, $right)) =>
    s!"either({renderExpr tag}, {renderExpr left}, {renderExpr right})"
  | `(nlexpr| field($value, $name:ident)) => s!"field({renderExpr value}, {name.getId})"
  | `(nlexpr| elementAt($value, $index)) => s!"elementAt({renderExpr value}, {renderExpr index})"
  | `(nlexpr| slice($value, $start:num, $stop:num)) =>
    s!"slice({renderExpr value}, {start.getNat}, {stop.getNat})"
  | `(nlexpr| enumTag($value)) => s!"enumTag({renderExpr value})"
  | `(nlexpr| enumMember($codec:ident, $variantName:ident)) =>
    s!"enumMember({codec.getId}, {variantName.getId})"
  | `(nlexpr| eq($left, $right)) => s!"eq({renderExpr left}, {renderExpr right})"
  | `(nlexpr| boolAnd($left, $right)) => s!"boolAnd({renderExpr left}, {renderExpr right})"
  | `(nlexpr| boolOr($left, $right)) => s!"boolOr({renderExpr left}, {renderExpr right})"
  | `(nlexpr| andThen($left, $right)) => s!"andThen({renderExpr left}, {renderExpr right})"
  | `(nlexpr| orElse($left, $right)) => s!"orElse({renderExpr left}, {renderExpr right})"
  | `(nlexpr| boolNot($value)) => s!"boolNot({renderExpr value})"
  | `(nlexpr| boolXor($left, $right)) => s!"boolXor({renderExpr left}, {renderExpr right})"
  | `(nlexpr| select($condition, $yes, $no)) =>
    s!"select({renderExpr condition}, {renderExpr yes}, {renderExpr no})"
  | `(nlexpr| ite($condition, $yes, $no))
  | `(nlexpr| if $condition then $yes else $no) =>
    s!"if {renderExpr condition} then {renderExpr yes} else {renderExpr no}"
  | `(nlexpr| poseidon2($domain:num, $left, $right)) =>
    s!"poseidon2({domain.getNat}, {renderExpr left}, {renderExpr right})"
  | `(nlexpr| persistentHash32($value)) => s!"persistentHash32({renderExpr value})"
  | `(nlexpr| sha256($value)) => s!"sha256({renderExpr value})"
  | `(nlexpr| sha512($value)) => s!"sha512({renderExpr value})"
  | `(nlexpr| keccak256($value)) => s!"keccak256({renderExpr value})"
  | `(nlexpr| bytes32($literal:str)) => s!"bytes32({(toJson literal.getString).compress})"
  | `(nlexpr| nativeToken()) => "nativeToken()"
  | `(nlexpr| tokenType($domain, $contractAddress)) =>
    s!"tokenType({renderExpr domain}, {renderExpr contractAddress})"
  | `(nlexpr| bytes($length:num, $literal:str)) =>
    s!"bytes({length.getNat}, {(toJson literal.getString).compress})"
  | `(nlexpr| byteAt($value, $index:num)) =>
    s!"byteAt({renderExpr value}, {index.getNat})"
  | `(nlexpr| persistentHashVector32([$values,*])) =>
    s!"persistentHashVector32([{String.intercalate ", " (values.getElems.toList.map renderExpr)}])"
  | `(nlexpr| persistentHashFab($environment:ident, $type:ident, [$values,*])) =>
    s!"persistentHashFab({environment.getId}, {type.getId}, [{String.intercalate ", " (values.getElems.toList.map renderExpr)}])"
  | `(nlexpr| hashToCurveValue($value)) => s!"hashToCurveValue({renderExpr value})"
  | `(nlexpr| hashToCurveFab($environment:ident, $type:ident, [$values,*])) =>
    s!"hashToCurveFab({environment.getId}, {type.getId}, [{String.intercalate ", " (values.getElems.toList.map renderExpr)}])"
  | `(nlexpr| sha512Fab($environment:ident, $type:ident, [$values,*])) =>
    s!"sha512Fab({environment.getId}, {type.getId}, [{String.intercalate ", " (values.getElems.toList.map renderExpr)}])"
  | `(nlexpr| keccak256Fab($environment:ident, $type:ident, [$values,*])) =>
    s!"keccak256Fab({environment.getId}, {type.getId}, [{String.intercalate ", " (values.getElems.toList.map renderExpr)}])"
  | `(nlexpr| persistentCommitFab($environment:ident, $type:ident, $opening, [$values,*])) =>
    s!"persistentCommitFab({environment.getId}, {type.getId}, {renderExpr opening}, [{String.intercalate ", " (values.getElems.toList.map renderExpr)}])"
  | `(nlexpr| transientCommitFab($environment:ident, $type:ident, $opening, [$values,*])) =>
    s!"transientCommitFab({environment.getId}, {type.getId}, {renderExpr opening}, [{String.intercalate ", " (values.getElems.toList.map renderExpr)}])"
  | `(nlexpr| persistentHashNative($value)) => s!"persistentHashNative({renderExpr value})"
  | `(nlexpr| persistentHashNativeVector([$values,*])) =>
    s!"persistentHashNativeVector([{String.intercalate ", " (values.getElems.toList.map renderExpr)}])"
  | `(nlexpr| transientHashNativeVector([$values,*])) =>
    s!"transientHashNativeVector([{String.intercalate ", " (values.getElems.toList.map renderExpr)}])"
  | `(nlexpr| transientHashValue($value)) => s!"transientHashValue({renderExpr value})"
  | `(nlexpr| persistentHashPoint($point)) => s!"persistentHashPoint({renderExpr point})"
  | `(nlexpr| reverseBytes32($value)) => s!"reverseBytes32({renderExpr value})"
  | `(nlexpr| reverseBytes($value)) => s!"reverseBytes({renderExpr value})"
  | `(nlexpr| sliceBytes($value, $start:num, $stop:num)) =>
    s!"sliceBytes({renderExpr value}, {start.getNat}, {stop.getNat})"
  | `(nlexpr| concatBytes($left, $right)) =>
    s!"concatBytes({renderExpr left}, {renderExpr right})"
  | `(nlexpr| toBytes($value, $width:num)) =>
    s!"toBytes({renderExpr value}, {width.getNat})"
  | `(nlexpr| degradeToNative($value)) => s!"degradeToNative({renderExpr value})"
  | `(nlexpr| upgradeFromNative($value)) => s!"upgradeFromNative({renderExpr value})"
  | `(nlexpr| toBytes32($value)) => s!"toBytes32({renderExpr value})"
  | `(nlexpr| serialize($value, $length:num)) =>
    s!"serialize({renderExpr value}, {length.getNat})"
  | `(nlexpr| deserialize($type:nltype, $value)) =>
    s!"deserialize({renderType type}, {renderExpr value})"
  | `(nlexpr| reduceToJubjubScalar($value)) => s!"reduceToJubjubScalar({renderExpr value})"
  | `(nlexpr| jubjubScalarToNative($value)) => s!"jubjubScalarToNative({renderExpr value})"
  | `(nlexpr| jubjubMulGenerator($value)) => s!"jubjubMulGenerator({renderExpr value})"
  | `(nlexpr| jubjubMul($point, $scalar)) => s!"jubjubMul({renderExpr point}, {renderExpr scalar})"
  | `(nlexpr| jubjubAdd($left, $right)) => s!"jubjubAdd({renderExpr left}, {renderExpr right})"
  | `(nlexpr| jubjubNeg($point)) => s!"jubjubNeg({renderExpr point})"
  | `(nlexpr| jubjubX($point)) => s!"jubjubX({renderExpr point})"
  | `(nlexpr| jubjubY($point)) => s!"jubjubY({renderExpr point})"
  | `(nlexpr| jubjubFromCoordinates($x, $y)) =>
    s!"jubjubFromCoordinates({renderExpr x}, {renderExpr y})"
  | `(nlexpr| secp256k1Base($value:num)) => s!"secp256k1Base({value.getNat})"
  | `(nlexpr| secp256k1Scalar($value:num)) => s!"secp256k1Scalar({value.getNat})"
  | `(nlexpr| secp256k1Point($x:num, $y:num)) =>
    s!"secp256k1Point({x.getNat}, {y.getNat})"
  | `(nlexpr| secp256k1Identity()) => "secp256k1Identity()"
  | `(nlexpr| secp256r1Base($value:num)) => s!"secp256r1Base({value.getNat})"
  | `(nlexpr| secp256r1Scalar($value:num)) => s!"secp256r1Scalar({value.getNat})"
  | `(nlexpr| secp256r1Point($x:num, $y:num)) =>
    s!"secp256r1Point({x.getNat}, {y.getNat})"
  | `(nlexpr| secp256r1Identity()) => "secp256r1Identity()"
  | `(nlexpr| curve25519Base($value:num)) => s!"curve25519Base({value.getNat})"
  | `(nlexpr| curve25519Scalar($value:num)) => s!"curve25519Scalar({value.getNat})"
  | `(nlexpr| curve25519Point($x:num, $y:num)) =>
    s!"curve25519Point({x.getNat}, {y.getNat})"
  | `(nlexpr| curve25519Identity()) => "curve25519Identity()"
  | `(nlexpr| hashToCurve([$values,*])) =>
    s!"hashToCurve([{String.intercalate ", " (values.getElems.toList.map renderExpr)}])"
  | `(nlexpr| foreignAdd($left, $right)) => s!"foreignAdd({renderExpr left}, {renderExpr right})"
  | `(nlexpr| foreignSub($left, $right)) => s!"foreignSub({renderExpr left}, {renderExpr right})"
  | `(nlexpr| foreignMul($left, $right)) => s!"foreignMul({renderExpr left}, {renderExpr right})"
  | `(nlexpr| foreignNeg($value)) => s!"foreignNeg({renderExpr value})"
  | `(nlexpr| foreignInv($value)) => s!"foreignInv({renderExpr value})"
  | `(nlexpr| curveMul($point, $scalar)) =>
    s!"curveMul({renderExpr point}, {renderExpr scalar})"
  | `(nlexpr| curveMulGenerator($scalar)) => s!"curveMulGenerator({renderExpr scalar})"
  | `(nlexpr| curveX($point)) => s!"curveX({renderExpr point})"
  | `(nlexpr| curveY($point)) => s!"curveY({renderExpr point})"
  | `(nlexpr| secp256k1EthereumAddress($key)) => s!"secp256k1EthereumAddress({renderExpr key})"
  | `(nlexpr| secp256k1EcdsaVerify($digest, $r, $s, $key)) =>
    s!"secp256k1EcdsaVerify({renderExpr digest}, {renderExpr r}, {renderExpr s}, {renderExpr key})"
  | `(nlexpr| secp256r1EcdsaVerify($digest, $r, $s, $key)) =>
    s!"secp256r1EcdsaVerify({renderExpr digest}, {renderExpr r}, {renderExpr s}, {renderExpr key})"
  | `(nlexpr| jubjubSchnorrVerify([$messages,*], $announcement, $response, $key)) =>
    s!"jubjubSchnorrVerify([{String.intercalate ", " (messages.getElems.toList.map renderExpr)}], {renderExpr announcement}, {renderExpr response}, {renderExpr key})"
  | `(nlexpr| ed25519Verify($message, $r, $s, $key)) =>
    s!"ed25519Verify({renderExpr message}, {renderExpr r}, {renderExpr s}, {renderExpr key})"
  | `(nlexpr| curveFromCoordinates($x, $y)) =>
    s!"curveFromCoordinates({renderExpr x}, {renderExpr y})"
  | `(nlexpr| foreignToBytes($value)) => s!"foreignToBytes({renderExpr value})"
  | `(nlexpr| fromBytes($type:nltype, $value)) =>
    s!"fromBytes({renderType type}, {renderExpr value})"
  | `(nlexpr| reduceBytes($type:nltype, $value)) =>
    s!"reduceBytes({renderType type}, {renderExpr value})"
  | `(nlexpr| invoke($function:ident, [$args:nlexpr,*])) =>
    s!"invoke({function.getId}, [{String.intercalate ", " (args.getElems.toList.map renderExpr)}])"
  | `(nlexpr| witness $function:ident($args:nlexpr,*)) =>
    s!"witness {function.getId}({String.intercalate ", " (args.getElems.toList.map renderExpr)})"
  | `(nlexpr| map([$sequences,*], fun $parameters:ident* => $body)) =>
    s!"map([{String.intercalate ", " (sequences.getElems.toList.map renderExpr)}], fun {String.intercalate " " (parameters.toList.map (·.getId.toString))} => {renderExpr body})"
  | `(nlexpr| fold($initial, [$sequences,*], fun $parameters:ident* => $body)) =>
    s!"fold({renderExpr initial}, [{String.intercalate ", " (sequences.getElems.toList.map renderExpr)}], fun {String.intercalate " " (parameters.toList.map (·.getId.toString))} => {renderExpr body})"
  | _ => unnamedForm

private partial def disclosedValues (stx : TSyntax `nlexpr) : List String :=
  match stx with
  | `(nlexpr| disclose($value)) => renderExpr value :: disclosedValues value
  | `(nlexpr| record(Payload $_:ident, { $fields,* })) =>
    (fields.getElems.toList.filterMap recordField).flatMap (disclosedValues ∘ Prod.snd)
  | `(nlexpr| tuple($items,*)) | `(nlexpr| packBytes($items,*))
  | `(nlexpr| vector($items,*)) | `(nlexpr| vector(Payload $_:ident, [$items,*])) =>
    (items.getElems.toList.filterMap tupleItem).flatMap (disclosedValues ∘ Prod.snd)
  | `(nlexpr| let $_:ident := $value:nlexpr in $body:nlexpr) => disclosedValues value ++ disclosedValues body
  | `(nlexpr| assertThen($condition, $body)) => disclosedValues condition ++ disclosedValues body
  | `(nlexpr| assertUnit($condition)) => disclosedValues condition
  | `(nlexpr| assertUnit($condition, $_:str)) => disclosedValues condition
  | `(nlexpr| do $steps:noctium_callback_step* return $result:nlexpr end) =>
    (steps.toList.filterMap callbackStep).flatMap (disclosedValues ∘ Prod.snd) ++
      disclosedValues result
  | `(nlexpr| add($left, $right)) | `(nlexpr| sub($left, $right))
  | `(nlexpr| mul($left, $right)) | `(nlexpr| eq($left, $right))
  | `(nlexpr| boolAnd($left, $right)) | `(nlexpr| boolOr($left, $right))
  | `(nlexpr| andThen($left, $right)) | `(nlexpr| orElse($left, $right))
  | `(nlexpr| boolXor($left, $right)) =>
    disclosedValues left ++ disclosedValues right
  | `(nlexpr| boolNot($value)) => disclosedValues value
  | `(nlexpr| cast($_:nltype, $value:nlexpr))
  | `(nlexpr| cast(Payload $_:ident, $value:nlexpr)) => disclosedValues value
  | `(nlexpr| select($condition, $yes, $no))
  | `(nlexpr| ite($condition, $yes, $no))
  | `(nlexpr| if $condition then $yes else $no) =>
    disclosedValues condition ++ disclosedValues yes ++ disclosedValues no
  | `(nlexpr| poseidon2($_:num, $left, $right)) => disclosedValues left ++ disclosedValues right
  | `(nlexpr| elementAt($value, $index)) => disclosedValues value ++ disclosedValues index
  | `(nlexpr| slice($value, $_:num, $_:num)) => disclosedValues value
  | `(nlexpr| persistentHash32($value)) | `(nlexpr| persistentHashNative($value))
  | `(nlexpr| persistentHashPoint($value)) | `(nlexpr| sha256($value))
  | `(nlexpr| sha512($value))
  | `(nlexpr| keccak256($value)) | `(nlexpr| degradeToNative($value))
  | `(nlexpr| upgradeFromNative($value))
  | `(nlexpr| serialize($value, $_:num)) | `(nlexpr| toBytes($value, $_:num))
  | `(nlexpr| fromBytes($_:nltype, $value)) | `(nlexpr| reduceBytes($_:nltype, $value))
  | `(nlexpr| deserialize($_:nltype, $value))
  | `(nlexpr| deserialize(Payload $_:ident, $value))
  | `(nlexpr| encode($_:ident, $value)) | `(nlexpr| decode($_:ident, $value))
  | `(nlexpr| some($value))
  | `(nlexpr| field($value, $_:ident))
  | `(nlexpr| enumTag($value))
  | `(nlexpr| toBytes32($value)) | `(nlexpr| reverseBytes32($value))
  | `(nlexpr| reverseBytes($value)) => disclosedValues value
  | `(nlexpr| either($tag, $left, $right)) =>
    disclosedValues tag ++ disclosedValues left ++ disclosedValues right
  | `(nlexpr| left(Payload $_:ident, $value))
  | `(nlexpr| right(Payload $_:ident, $value)) => disclosedValues value
  | `(nlexpr| sliceBytes($value, $_:num, $_:num)) => disclosedValues value
  | `(nlexpr| concatBytes($left, $right)) => disclosedValues left ++ disclosedValues right
  | `(nlexpr| byteAt($value, $_:num)) => disclosedValues value
  | `(nlexpr| persistentHashVector32([$values,*]))
  | `(nlexpr| persistentHashFab($_:ident, $_:ident, [$values,*]))
  | `(nlexpr| hashToCurveFab($_:ident, $_:ident, [$values,*]))
  | `(nlexpr| keccak256Fab($_:ident, $_:ident, [$values,*]))
  | `(nlexpr| sha512Fab($_:ident, $_:ident, [$values,*]))
  | `(nlexpr| persistentHashNativeVector([$values,*]))
  | `(nlexpr| transientHashNativeVector([$values,*])) =>
    values.getElems.toList.flatMap disclosedValues
  | `(nlexpr| hashToCurveValue($value)) => disclosedValues value
  | `(nlexpr| transientHashValue($value)) => disclosedValues value
  | `(nlexpr| tokenType($domain, $contractAddress)) =>
    disclosedValues domain ++ disclosedValues contractAddress
  | `(nlexpr| persistentCommitFab($_:ident, $_:ident, $opening, [$values,*]))
  | `(nlexpr| transientCommitFab($_:ident, $_:ident, $opening, [$values,*])) =>
    disclosedValues opening ++ values.getElems.toList.flatMap disclosedValues
  | `(nlexpr| reduceToJubjubScalar($value))
  | `(nlexpr| jubjubScalarToNative($value))
  | `(nlexpr| jubjubMulGenerator($value))
  | `(nlexpr| jubjubNeg($value))
  | `(nlexpr| jubjubX($value))
  | `(nlexpr| jubjubY($value)) => disclosedValues value
  | `(nlexpr| jubjubMul($point, $scalar)) | `(nlexpr| jubjubAdd($point, $scalar)) =>
    disclosedValues point ++ disclosedValues scalar
  | `(nlexpr| jubjubFromCoordinates($x, $y)) => disclosedValues x ++ disclosedValues y
  | `(nlexpr| hashToCurve([$values,*])) => values.getElems.toList.flatMap disclosedValues
  | `(nlexpr| foreignNeg($value)) | `(nlexpr| foreignInv($value))
  | `(nlexpr| curveMulGenerator($value)) | `(nlexpr| curveX($value))
  | `(nlexpr| curveY($value)) | `(nlexpr| foreignToBytes($value))
  | `(nlexpr| secp256k1EthereumAddress($value)) => disclosedValues value
  | `(nlexpr| secp256k1EcdsaVerify($digest, $r, $s, $key))
  | `(nlexpr| secp256r1EcdsaVerify($digest, $r, $s, $key)) =>
    [digest, r, s, key].flatMap disclosedValues
  | `(nlexpr| jubjubSchnorrVerify([$messages,*], $announcement, $response, $key)) =>
    messages.getElems.toList.flatMap disclosedValues ++
      [announcement, response, key].flatMap disclosedValues
  | `(nlexpr| ed25519Verify($message, $r, $s, $key)) =>
    [message, r, s, key].flatMap disclosedValues
  | `(nlexpr| foreignAdd($left, $right)) | `(nlexpr| foreignSub($left, $right))
  | `(nlexpr| foreignMul($left, $right)) | `(nlexpr| curveMul($left, $right))
  | `(nlexpr| curveFromCoordinates($left, $right)) =>
    disclosedValues left ++ disclosedValues right
  | `(nlexpr| invoke($_:ident, [$args:nlexpr,*]))
  | `(nlexpr| witness $_:ident($args:nlexpr,*)) => args.getElems.toList.flatMap disclosedValues
  | `(nlexpr| map([$sequences,*], fun $_:ident* => $body)) =>
    sequences.getElems.toList.flatMap disclosedValues ++ disclosedValues body
  | `(nlexpr| fold($initial, [$sequences,*], fun $_:ident* => $body)) =>
    disclosedValues initial ++ sequences.getElems.toList.flatMap disclosedValues ++ disclosedValues body
  | _ => []

private partial def inlineAssertions (stx : TSyntax `nlexpr) : List String :=
  match stx with
  | `(nlexpr| record(Payload $_:ident, { $fields,* })) =>
    (fields.getElems.toList.filterMap recordField).flatMap (inlineAssertions ∘ Prod.snd)
  | `(nlexpr| tuple($items,*)) | `(nlexpr| packBytes($items,*))
  | `(nlexpr| vector($items,*)) | `(nlexpr| vector(Payload $_:ident, [$items,*])) =>
    (items.getElems.toList.filterMap tupleItem).flatMap (inlineAssertions ∘ Prod.snd)
  | `(nlexpr| assertThen($condition, $body)) =>
    renderExpr condition :: (inlineAssertions condition ++ inlineAssertions body)
  | `(nlexpr| assertUnit($condition)) => renderExpr condition :: inlineAssertions condition
  | `(nlexpr| assertUnit($condition, $_:str)) => renderExpr condition :: inlineAssertions condition
  | `(nlexpr| do $steps:noctium_callback_step* return $result:nlexpr end) =>
    ((steps.toList.filterMap callbackStep).flatMap fun
      | (some _, value) => inlineAssertions value
      | (none, condition) => renderExpr condition :: inlineAssertions condition) ++
      inlineAssertions result
  | `(nlexpr| let $_:ident := $value:nlexpr in $body:nlexpr) =>
    inlineAssertions value ++ inlineAssertions body
  | `(nlexpr| add($left, $right)) | `(nlexpr| sub($left, $right))
  | `(nlexpr| mul($left, $right)) | `(nlexpr| eq($left, $right))
  | `(nlexpr| boolAnd($left, $right)) | `(nlexpr| boolOr($left, $right))
  | `(nlexpr| andThen($left, $right)) | `(nlexpr| orElse($left, $right))
  | `(nlexpr| boolXor($left, $right)) =>
    inlineAssertions left ++ inlineAssertions right
  | `(nlexpr| boolNot($value)) => inlineAssertions value
  | `(nlexpr| cast($_:nltype, $value:nlexpr))
  | `(nlexpr| cast(Payload $_:ident, $value:nlexpr))
  | `(nlexpr| disclose($value)) => inlineAssertions value
  | `(nlexpr| select($condition, $yes, $no))
  | `(nlexpr| ite($condition, $yes, $no))
  | `(nlexpr| if $condition then $yes else $no) =>
    inlineAssertions condition ++ inlineAssertions yes ++ inlineAssertions no
  | `(nlexpr| poseidon2($_:num, $left, $right)) => inlineAssertions left ++ inlineAssertions right
  | `(nlexpr| elementAt($value, $index)) => inlineAssertions value ++ inlineAssertions index
  | `(nlexpr| slice($value, $_:num, $_:num)) => inlineAssertions value
  | `(nlexpr| persistentHash32($value)) | `(nlexpr| persistentHashNative($value))
  | `(nlexpr| persistentHashPoint($value)) | `(nlexpr| sha256($value))
  | `(nlexpr| sha512($value))
  | `(nlexpr| keccak256($value)) | `(nlexpr| degradeToNative($value))
  | `(nlexpr| upgradeFromNative($value))
  | `(nlexpr| serialize($value, $_:num)) | `(nlexpr| toBytes($value, $_:num))
  | `(nlexpr| fromBytes($_:nltype, $value)) | `(nlexpr| reduceBytes($_:nltype, $value))
  | `(nlexpr| deserialize($_:nltype, $value))
  | `(nlexpr| deserialize(Payload $_:ident, $value))
  | `(nlexpr| encode($_:ident, $value)) | `(nlexpr| decode($_:ident, $value))
  | `(nlexpr| some($value))
  | `(nlexpr| field($value, $_:ident))
  | `(nlexpr| enumTag($value))
  | `(nlexpr| toBytes32($value)) | `(nlexpr| reverseBytes32($value))
  | `(nlexpr| reverseBytes($value)) => inlineAssertions value
  | `(nlexpr| either($tag, $left, $right)) =>
    inlineAssertions tag ++ inlineAssertions left ++ inlineAssertions right
  | `(nlexpr| left(Payload $_:ident, $value))
  | `(nlexpr| right(Payload $_:ident, $value)) => inlineAssertions value
  | `(nlexpr| sliceBytes($value, $_:num, $_:num)) => inlineAssertions value
  | `(nlexpr| concatBytes($left, $right)) => inlineAssertions left ++ inlineAssertions right
  | `(nlexpr| byteAt($value, $_:num)) => inlineAssertions value
  | `(nlexpr| persistentHashVector32([$values,*]))
  | `(nlexpr| persistentHashFab($_:ident, $_:ident, [$values,*]))
  | `(nlexpr| hashToCurveFab($_:ident, $_:ident, [$values,*]))
  | `(nlexpr| keccak256Fab($_:ident, $_:ident, [$values,*]))
  | `(nlexpr| sha512Fab($_:ident, $_:ident, [$values,*]))
  | `(nlexpr| persistentHashNativeVector([$values,*]))
  | `(nlexpr| transientHashNativeVector([$values,*])) =>
    values.getElems.toList.flatMap inlineAssertions
  | `(nlexpr| hashToCurveValue($value)) => inlineAssertions value
  | `(nlexpr| transientHashValue($value)) => inlineAssertions value
  | `(nlexpr| tokenType($domain, $contractAddress)) =>
    inlineAssertions domain ++ inlineAssertions contractAddress
  | `(nlexpr| persistentCommitFab($_:ident, $_:ident, $opening, [$values,*]))
  | `(nlexpr| transientCommitFab($_:ident, $_:ident, $opening, [$values,*])) =>
    inlineAssertions opening ++ values.getElems.toList.flatMap inlineAssertions
  | `(nlexpr| reduceToJubjubScalar($value))
  | `(nlexpr| jubjubScalarToNative($value))
  | `(nlexpr| jubjubMulGenerator($value))
  | `(nlexpr| jubjubNeg($value))
  | `(nlexpr| jubjubX($value))
  | `(nlexpr| jubjubY($value)) => inlineAssertions value
  | `(nlexpr| jubjubMul($point, $scalar)) | `(nlexpr| jubjubAdd($point, $scalar)) =>
    inlineAssertions point ++ inlineAssertions scalar
  | `(nlexpr| jubjubFromCoordinates($x, $y)) => inlineAssertions x ++ inlineAssertions y
  | `(nlexpr| hashToCurve([$values,*])) => values.getElems.toList.flatMap inlineAssertions
  | `(nlexpr| foreignNeg($value)) | `(nlexpr| foreignInv($value))
  | `(nlexpr| curveMulGenerator($value)) | `(nlexpr| curveX($value))
  | `(nlexpr| curveY($value)) | `(nlexpr| foreignToBytes($value))
  | `(nlexpr| secp256k1EthereumAddress($value)) => inlineAssertions value
  | `(nlexpr| secp256k1EcdsaVerify($digest, $r, $s, $key))
  | `(nlexpr| secp256r1EcdsaVerify($digest, $r, $s, $key)) =>
    [digest, r, s, key].flatMap inlineAssertions
  | `(nlexpr| jubjubSchnorrVerify([$messages,*], $announcement, $response, $key)) =>
    messages.getElems.toList.flatMap inlineAssertions ++
      [announcement, response, key].flatMap inlineAssertions
  | `(nlexpr| ed25519Verify($message, $r, $s, $key)) =>
    [message, r, s, key].flatMap inlineAssertions
  | `(nlexpr| foreignAdd($left, $right)) | `(nlexpr| foreignSub($left, $right))
  | `(nlexpr| foreignMul($left, $right)) | `(nlexpr| curveMul($left, $right))
  | `(nlexpr| curveFromCoordinates($left, $right)) =>
    inlineAssertions left ++ inlineAssertions right
  | `(nlexpr| invoke($_:ident, [$args:nlexpr,*]))
  | `(nlexpr| witness $_:ident($args:nlexpr,*)) => args.getElems.toList.flatMap inlineAssertions
  | `(nlexpr| map([$sequences,*], fun $_:ident* => $body)) =>
    sequences.getElems.toList.flatMap inlineAssertions ++ inlineAssertions body
  | `(nlexpr| fold($initial, [$sequences,*], fun $_:ident* => $body)) =>
    inlineAssertions initial ++ sequences.getElems.toList.flatMap inlineAssertions ++ inlineAssertions body
  | _ => []

private def commonType := sourceScalarJoin "readable witness expression type mismatch"

private def numeralValue (site : TSyntax `num) (type : Ty) : CommandElabM Lowered := do
  let value ← checkedNumeral site type
  pure {type := .scalar type, term := match type with
    | .uint maximum => .uint maximum value
    | _ => .native value}

/-- Give a literal operand the type it takes beside the type of the other operand. -/
private def besideType (source : TSyntax `nlexpr) (operand : Lowered) (other : ResultType) :
    CommandElabM Lowered := do
  let `(nlexpr| $number:num) := source | return operand
  let .scalar other := other | return operand
  numeralValue number (numeralTypeBeside number.getNat other)

private def conditionalCommonType (left right : ResultType) : Option (ResultType × _root_.Bool) := do
  match left, right with
  | .composite source, .composite target =>
    let common ←
      if Helpers.sequenceSubtype source target then some target
      else if Helpers.sequenceSubtype target source then some source
      else none
    -- Only mixed tuple/vector layouts need rebuilding before lowering.
    pure (.composite common, (source.leastUpperBound? target).isNone)
  | _, _ => pure (← Helpers.commonType left right, _root_.Bool.false)

private def coerce (stx : Syntax) (value : Lowered) (target : Ty) : CommandElabM Lowered := do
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

private def coerceSourceType (stx : Syntax) (value : Lowered)
    (target : SourceScalarType) : CommandElabM Lowered := do
  unless value.nominalField == target.nominalField do
    throwErrorAt stx "nominal Field values require an explicit cast and must match the target type"
  unless value.nominalUInt == target.nominalUInt do
    throwErrorAt stx "nominal UInt values require an explicit cast and must match the target type"
  let coerced ← coerce stx {value with nominalUInt := none, nominalField := none} target.type
  pure {coerced with nominalUInt := target.nominalUInt, nominalField := target.nominalField}

private def rejectNominalFieldErasure (stx : Syntax) (boundary : String) (value : Lowered) :
    CommandElabM Unit := do
  if value.nominalField.isSome then
    throwErrorAt stx s!"nominal Field values require an explicit cast to Native before {boundary}"

private def uniqueWitnesses (signatures : List WitnessSignature) : List WitnessSignature :=
  signatures.foldl (fun acc item => if acc.any (·.name == item.name) then acc else acc ++ [item]) []

private def mergeLowered (type : ResultType) (term : Noctium.Helpers.Term) (values : List Lowered) : Lowered := {
  type, term, before := values.flatMap (·.before),
  signatures := uniqueWitnesses (values.flatMap (·.signatures)),
  witnessNames := values.flatMap (·.witnessNames) |>.eraseDups,
  generatedValidity := values.flatMap (·.generatedValidity) |>.eraseDups
}

private def iterationProgram (stx : Syntax) (programName : String)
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

private def iterationEnvironment (env : SurfaceEnv)
    (staged : List (String × ResultType))
    (parameters : List IterationParameter) : Helpers.Environment :=
  let unresolved := parameters.map (·.reference)
  let locals := env.filterMap fun (_, type, term, _, _) =>
    match term with
    | .ref name => if unresolved.contains name then none else some (name, type)
    | _ => none
  locals ++ parameters.flatMap (·.views) ++ staged

private def stageIterationValues (callPrefix : String) (env : SurfaceEnv)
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

private def lowerConditionalArm (stx : Syntax) (programName : String) (env : SurfaceEnv)
    (arm : Lowered) : ExprM Helpers.Term := do
  if arm.before.isEmpty then return arm.term
  let program ← iterationProgram stx programName arm.signatures
  let helperEnv := iterationEnvironment env [] (← get).iterationParameters
  let span ← liftM (spanValue stx)
  -- Keep the arm's statements inside the call guarded by the conditional.
  let operator := Iteration.Operator.anonymous [] (some arm.type)
    (arm.before ++ [.return (some arm.term)])
  match Iteration.applyWithLimits {} program 0 helperEnv span operator [] with
  | .ok (program, term) =>
    modify fun state => {state with iterationProgram := some program}
    pure term
  | .error diagnostic => throwErrorAt stx diagnostic.message

private def selectedCodec (name : TSyntax `ident) : ExprM (Helpers.Wire.Codec × String) := do
  let some ((_, codec), index) := (← get).codecs.zipIdx.find? (fun (candidate, _) => candidate.1 == name.getId)
    | throwErrorAt name s!"add codec '{name.getId}' to the circuit's using clause"
  pure (codec, Helpers.Wire.codecName index)

private def checkedPayloadLayout (site : Syntax) (payload : Types.CompositeType) :
    ExprM Types.CompiledType := do
  let composites := (← get).composites
  match Types.compileType composites payload with
  | .ok compiled => pure compiled
  | .error diagnostic => throwErrorAt site diagnostic.message

-- Payload parameters have structural codecs with no nominal UInt leaf labels.
private def checkPayloadArgument (site : Syntax) (value : Lowered) : ExprM Unit := do
  unless value.nominalUIntFields.isEmpty do
    throwErrorAt site "Payload arguments cannot erase nominal UInt fields"

private def coerceAggregateReference (site : Syntax) (reference : Helpers.Term)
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

-- Convert only references after staging all arguments in source order. Staging
-- one argument in isolation would move its effects ahead of earlier siblings.
private def lowerCallArguments (site : Syntax) (callPrefix : String) (env : SurfaceEnv)
    (values : List Lowered) (targets : List ResultType) (allowDirect : _root_.Bool := _root_.Bool.false) :
    ExprM (List Statement × List Helpers.Term × List (String × ResultType)) := do
  for value in values do
    if let .composite _ := value.type then checkPayloadArgument site value
  if allowDirect && (values.zip targets).all (fun (value, target) =>
      value.before.isEmpty && value.type == target) then
    return ([], values.map (·.term), [])
  let span ← liftM (spanValue site)
  let (before, references, staged) ← stageIterationValues callPrefix env span values
  let arguments ← ((values.zip references).zip targets).mapM fun ((value, reference), target) => do
    match value.type, target with
    | .composite source, .composite target => coerceAggregateReference site reference source target
    | _, _ => pure reference
  pure (before, arguments, staged)

private def coerceAggregate (callPrefix : String) (env : SurfaceEnv)
    (site : Syntax) (value : Lowered) (target : Types.CompositeType) : ExprM Lowered := do
  let .composite source := value.type
    | throwErrorAt site "sequence conversion requires an aggregate"
  if source == target then return value
  let span ← liftM (spanValue site)
  -- Stage an effectful source once before projecting its elements.
  let (before, references, _) ← stageIterationValues callPrefix env span [value]
  let [reference] := references
    | throwErrorAt site "aggregate staging failed"
  let term ← coerceAggregateReference site reference source target
  let result := mergeLowered (.composite target) term [value]
  pure {result with before, nominalUIntFields := value.nominalUIntFields}

private def fieldlessEnumMembers? (site : Syntax) (payload : Types.CompositeType) :
    ExprM (Option (List String)) := do
  let compiled ← checkedPayloadLayout site payload
  match compiled.checked.value with
  | .enumeration _ _ _ 0 _ variants =>
    pure (if variants.all (·.2.1.isEmpty) then some (variants.map Prod.fst) else none)
  | _ => pure none

private def checkedFieldlessEnumMembers (site : Syntax) (payload : Types.CompositeType) :
    ExprM (List String) := do
  let some members ← fieldlessEnumMembers? site payload
    | throwErrorAt site "expected a checked fieldless enum"
  pure members

/-- Compare Compact-style enum names at the source level while preserving the
checked nominal IDs in lowered values and host-facing schemas. -/
private def compactFieldlessEnumCompatible (site : Syntax)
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

private def zeroSourceLeaf (site : Syntax) : Ty → ExprM Helpers.Term
  | .native => pure (.native 0)
  | .bool => pure (.bool _root_.Bool.false)
  | .uint maximum => pure (.uint maximum 0)
  | type => throwErrorAt site s!"typed composite zero does not support source leaf type '{typeName type}'"

private def zeroScalarTerm (site : Syntax) (type : Ty) : ExprM Helpers.Term := do
  match type with
  | .native | .bool | .uint _ => zeroSourceLeaf site type
  | .bytes 32 => pure (.bytes32Literal (List.replicate 32 0))
  | .bytes length => do
    if length > maxByteLiteralLength then
      throwErrorAt site "byte default exceeds the materialization budget"
    pure (.bytes (.bytesLiteral length (List.replicate length 0)) [])
  | .opaqueBytes => pure .opaqueBytesEmpty
  | .opaqueString => pure .opaqueStringEmpty
  | .jubjubScalar => pure (.curve .scalarFromNative [.native 0])
  | .jubjubPoint => pure (.curve .fromCoordinates [.native 0, .native 1])
  | .foreign kind =>
    match kind with
    | .base _ | .scalar _ =>
      let encoding ← match Foreign.encodeField kind 0 with
        | .ok encoding => pure encoding
        | .error message => throwErrorAt site message
      pure (.foreignConstant kind encoding)
    | .point curve => pure (.foreignConstant kind (Foreign.identityEncoding curve))

private def zeroPayloadLeaves (site : Syntax) (compiled : Types.CompiledType) :
    ExprM (List Helpers.Term) :=
  (Helpers.sourceLeafTypes compiled.checked.value).mapM (zeroScalarTerm site)

private def compositeMaybeType (programName : String) (site : Syntax)
    (payload : Types.CompositeType) (fingerprint : String) : ExprM Types.CompositeType := do
  let typeId := s!"{programName}.MaybeComposite{hash fingerprint}"
  unless Types.validDeclId typeId do
    throwErrorAt site "generated composite Maybe type id is invalid"
  let expectedFields : List (String × Types.CompositeType) := [
    ("is_some", .scalar .bool),
    ("value", payload)
  ]
  let state ← get
  if state.composites.enumerations.any (·.id == typeId) then
    throwErrorAt site s!"composite Maybe type id '{typeId}' collides with an enum"
  match state.composites.structures.find? (·.id == typeId) with
  | some existing =>
    unless existing.fields.map (fun field => (field.name, field.type)) == expectedFields do
      throwErrorAt site s!"composite Maybe type id '{typeId}' collides with another structure"
  | none =>
    modify fun state => {state with composites := {
      state.composites with
      structures := state.composites.structures ++ [{
        id := typeId
        fields := expectedFields.map fun (name, type) => {name, type}
      }]}}
  pure (.structure typeId)

private def scalarMaybeType (programName : String) (stx : Syntax) (payloadType : Ty)
    (nominalUInt? : Option NominalUIntType := none) :
    ExprM Types.CompositeType := do
  let typeId ← match Types.Maybe.scalarTypeId programName payloadType nominalUInt? with
    | .ok value => pure value
    | .error message => throwErrorAt stx message
  let environment ← match Types.Maybe.scalarEnvironment typeId payloadType with
    | .ok value => pure value
    | .error message => throwErrorAt stx message
  let some declaration := environment.structures.head?
    | throwErrorAt stx "scalar Maybe schema has no structure declaration"
  let state ← get
  if state.composites.enumerations.any (·.id == typeId) then
    throwErrorAt stx s!"scalar Maybe type id '{typeId}' collides with an enum"
  match state.composites.structures.find? (·.id == typeId) with
  | some existing =>
    unless existing.fields.map (fun field => (field.name, field.type)) ==
        declaration.fields.map (fun field => (field.name, field.type)) do
      throwErrorAt stx s!"scalar Maybe type id '{typeId}' collides with another structure"
  | none =>
    modify fun state => {state with composites := {
      state.composites with
      structures := state.composites.structures ++ [declaration]}}
  pure (Types.Maybe.scalarType typeId)

private def scalarMaybePayload : Ty → Types.CompositeType
  | .bytes length => .bytes length
  | ty => .scalar ty

private def checkedMaybeType (programName : String) (site : Syntax)
    (payload : Types.CompositeType) (compiled : Types.CompiledType)
    (nominalUInt? : Option NominalUIntType := none) : ExprM Types.CompositeType := do
  if let .scalar ty := payload then
    match ty with
    | .native | .bool | .uint _ => return ← scalarMaybeType programName site ty nominalUInt?
    | _ => pure ()
  compositeMaybeType programName site payload compiled.fingerprint

private def lowerAbsentMaybe (programName : String) (site : Syntax)
    (payload : Types.CompositeType)
    (nominalUIntFields : List (List String × NominalUIntType) := []) : ExprM Lowered := do
  let compiled ← checkedPayloadLayout site payload
  let maybeType ← checkedMaybeType programName site payload compiled
  let zeros ← zeroPayloadLeaves site compiled
  pure {mergeLowered (.composite maybeType)
    (.composite maybeType (.bool _root_.Bool.false :: zeros)) [] with nominalUIntFields}

private def lowerAbsentScalarMaybe (programName : String) (type : TSyntax `nltype) : ExprM Lowered := do
  let sourceType ← liftM (readSourceScalarType type)
  if sourceType.nominalField.isSome then
    throwErrorAt type "Maybe scalar payloads do not retain nominal Field identity"
  let payload := scalarMaybePayload sourceType.type
  let nominalUIntFields ← match Types.Maybe.scalarNominalUIntFields sourceType.type sourceType.nominalUInt with
    | .ok fields => pure fields
    | .error message => throwErrorAt type message
  let compiled ← checkedPayloadLayout type payload
  let maybeType ← checkedMaybeType programName type payload compiled sourceType.nominalUInt
  let zeros ← zeroPayloadLeaves type compiled
  pure {mergeLowered (.composite maybeType)
    (.composite maybeType (.bool _root_.Bool.false :: zeros)) [] with nominalUIntFields}

private def compositeEitherType (programName : String) (site : Syntax)
    (left right : Types.CompositeType) (fingerprint : String) : ExprM Types.CompositeType := do
  let typeId := s!"{programName}.EitherComposite{hash fingerprint}"
  unless Types.validDeclId typeId do
    throwErrorAt site "generated composite Either type id is invalid"
  let expectedFields : List (String × Types.CompositeType) := [
    ("is_left", .scalar .bool),
    ("left", left),
    ("right", right)
  ]
  let state ← get
  if state.composites.enumerations.any (·.id == typeId) then
    throwErrorAt site s!"composite Either type id '{typeId}' collides with an enum"
  match state.composites.structures.find? (·.id == typeId) with
  | some existing =>
    unless existing.fields.map (fun field => (field.name, field.type)) == expectedFields do
      throwErrorAt site s!"composite Either type id '{typeId}' collides with another structure"
  | none =>
    modify fun state => {state with composites := {
      state.composites with
      structures := state.composites.structures ++ [{
        id := typeId
        fields := expectedFields.map fun (name, type) => {name, type}
      }]}}
  pure (.structure typeId)

private def lowerProjection (stx : Syntax) (value : Lowered)
    (projection : Types.Projection) : ExprM Lowered := do
  let .composite parent := value.type | throwErrorAt stx "projection requires an aggregate value"
  let composites := (← get).composites
  let span ← spanValue stx
  let child ← match Helpers.projectedType composites span parent projection with
    | .ok child => pure child
    | .error diagnostic => throwErrorAt stx diagnostic.message
  -- Grouped outputs with projected curve points need checked views instead of
  -- re-quoting an aggregate field projection as a scalar source alias.
  match projection, child with
  | .field _, .scalar .jubjubPoint
  | .field _, .scalar (.foreign (.point _)) =>
    modify fun state => {state with requiresOutputViews := _root_.Bool.true}
  | _, _ => pure ()
  let segment? : Option String := match projection with
    | .field name => some name
    | .tupleIndex index | .vectorIndex index => some (toString index)
    | .enumField _ name => some name
    | .byteIndex index => some (toString index)
    | .enumTag => none
  let (nominalUInt, nominalUIntFields) := match segment? with
    | some segment => selectNominalUIntFields value.nominalUIntFields segment
        (Helpers.resultTypeOfComposite child)
    | none => (none, [])
  pure {value with
    type := Helpers.resultTypeOfComposite child
    term := .project value.term projection
    nominalUInt
    nominalUIntFields}

private def sequenceItems (site : Syntax) (type : ResultType) (source : Helpers.Term)
    (start : Nat := 0) (stop? : Option Nat := none)
    (nominalUIntFields : List (List String × NominalUIntType) := []) : ExprM (List Lowered) :=
  let count (length : Nat) : ExprM Nat := do
    let stop := stop?.getD length
    unless start ≤ stop && stop ≤ length do
      throwErrorAt site "slice requires start ≤ stop ≤ sequence length"
    if stop - start > Types.defaultLimits.maxExpandedNodes then
      throwErrorAt site "sequence projection exceeds the materialization budget"
    pure (stop - start)
  match type with
  | .unit => do
    let _ ← count 0
    pure []
  | .composite (.tuple types) => do
    let length ← count types.length
    ((types.drop start).take length).zipIdx.mapM fun (type, index) => do
      let childType := Helpers.resultTypeOfComposite type
      let (nominalUInt, fields) := selectNominalUIntFields nominalUIntFields
        (toString (start + index)) childType
      let term := .project source (.tupleIndex (start + index))
      pure {type := childType, term, nominalUInt := nominalUInt, nominalUIntFields := fields}
  | .composite (.vector length type) => do
    (List.range (← count length)).mapM fun index => do
      let childType := Helpers.resultTypeOfComposite type
      let (nominalUInt, fields) := selectNominalUIntFields nominalUIntFields
        (toString (start + index)) childType
      let term := .project source (.vectorIndex (start + index))
      pure {type := childType, term, nominalUInt := nominalUInt, nominalUIntFields := fields}
  | .composite (.bytes length) => do
    pure ((List.range (← count length)).map fun index =>
      {type := .scalar (.uint 255), term := .project source (.byteIndex (start + index))})
  | .scalar (.bytes length) => do
    pure ((List.range (← count length)).map fun index =>
      {type := .scalar (.uint 255), term := .bytesAt source (start + index)})
  | _ => throwErrorAt site "expected a tuple, vector, fixed Bytes or Unit"

private def checkedSequenceTerm (site : Syntax) (payload : Types.CompositeType)
    (fields : List Lowered) : ExprM Helpers.Term := do
  let compiled ← checkedPayloadLayout site payload
  let layouts ← match compiled.checked.value with
    | .tuple layouts => pure layouts
    | .vector length element => pure (List.replicate length element)
    | _ => throwErrorAt site "checked sequence layout mismatch"
  unless fields.length == layouts.length do
    throwErrorAt site "checked sequence length mismatch"
  let span ← liftM (spanValue site)
  let leaves ← (fields.zip layouts).flatMapM fun (value, layout) => do
    match Helpers.Iteration.flattenResult span value.type layout value.term with
    | .ok leaves => pure leaves
    | .error diagnostic => throwErrorAt site diagnostic.message
  pure (.composite payload leaves)

/-- The declared field types of a record, or none for another type. -/
private def recordFieldTypes (type : Types.CompositeType) : ExprM (List Types.CompositeType) := do
  let .structure id := type | pure []
  pure (((← get).composites.structures.find? (·.id == id)).elim [] (·.fields.map (·.type)))

/-- An aggregate type for a message, with the payload of a generated Maybe type. -/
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

/-- The number literals of an aggregate whose types keep it from another type, with a type that
each could take there. -/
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

/-- Refuse two values without a common type. If a number literal is the cause, name both types and
show the cast. -/
private def refuseTypes (site : Syntax) (message : String)
    (left right : TSyntax `nlexpr × Types.CompositeType) : ExprM α := do
  let literals := (← mismatchedLiterals left.1 left.2 right.2) ++
    (← mismatchedLiterals right.1 right.2 left.2)
  let some (number, type) := literals.find? (·.2 == "Native") <|> literals.head?
    | throwErrorAt site message
  let found := s!"{← aggregateTypeName left.2} and {← aggregateTypeName right.2}"
  let fix := s!"a literal has the smallest type for its value; use cast({type}, {number.getNat})"
  throwErrorAt number s!"{message}, found {found}; {fix}"

private def vectorPayload (site : Syntax) (codecName : Option (TSyntax `ident))
    (items : List (TSyntax `nlexpr × Types.CompositeType)) : ExprM Types.CompositeType := do
  match codecName with
  | some name =>
    let (codec, _) ← selectedCodec name
    let .vector length element := codec.payload
      | throwErrorAt name "vector requires a fixed vector Payload codec"
    unless items.length == length do
      throwErrorAt site "vector element count does not match its declared length"
    unless items.all (·.2.isSubtype element) do
      throwErrorAt site "vector element has an incompatible declared type"
    pure codec.payload
  | none =>
    let first :: rest := items
      | throwErrorAt site "empty vector construction requires a fixed vector Payload codec"
    let (_, element) ← rest.foldlM (fun (source, common) next => do
      let some joined := common.leastUpperBound? next.2
        | refuseTypes site "vector elements have no common type" (source, common) next
      pure (next.1, joined)) first
    pure (.vector items.length element)

private def byteSegments (site : Syntax) (spread : _root_.Bool) (value : Lowered) :
    ExprM (List (Nat × Helpers.Term)) := do
  if spread then
    if let .scalar (.bytes length) := value.type then
      return if length == 0 then [] else [(length, value.term)]
  let items ← if spread then sequenceItems site value.type value.term else pure [value]
  items.mapM fun item => do
    let .scalar (.uint maximum) := item.type
      | throwErrorAt site "packBytes element requires an unsigned type within UInt8"
    unless maximum ≤ 255 do
      throwErrorAt site "packBytes element requires an unsigned type within UInt8"
    pure (1, .bytes (.encode (.uint maximum) 1) [item.term])

private partial def joinByteSegments : List (Nat × Helpers.Term) → Nat × Helpers.Term
  | [] => (0, .bytes (.bytesLiteral 0 []) [])
  | [part] => part
  | parts =>
    let (left, right) := parts.splitAt (parts.length / 2)
    let (leftLength, left) := joinByteSegments left
    let (rightLength, right) := joinByteSegments right
    (leftLength + rightLength, .bytes (.concatBytes leftLength rightLength) [left, right])

private def lowerForeignFieldConstant (stx : Syntax) (kind : Foreign.Kind) (value : Nat) : ExprM Lowered := do
  let encoding ← match Foreign.encodeField kind value with
    | .ok encoding => pure encoding
    | .error message => throwErrorAt stx message
  pure {type := .scalar (.foreign kind), term := .foreignConstant kind encoding}

private def lowerForeignPointConstant (stx : Syntax) (curve : Foreign.Curve)
    (x y : Nat) : ExprM Lowered := do
  let encoding ← match Foreign.encodePoint curve (.affine x y) with
    | .ok encoding => pure encoding
    | .error message => throwErrorAt stx message
  pure {
    type := .scalar (.foreign (.point curve))
    term := .foreignConstant (.point curve) encoding
  }

private def freshReadableLet (id : Ident) : ExprM String := do
  let ordinal := (← get).nextLet
  modify fun state => {state with nextLet := ordinal + 1}
  pure s!"__noctium_let_{ordinal}_{id.getId}"

private def lowerFabDigest (site : Syntax) (algorithm : Helpers.FabDigest)
    (type : Types.CompositeType) (value : Lowered) : ExprM Lowered := do
  modify fun state => {state with requiresOutputViews := _root_.Bool.true}
  let compiled ← match Types.compileType (← get).composites type with
    | .ok compiled => pure compiled
    | .error diagnostic => throwErrorAt site diagnostic.message
  let (before, reference) ← match value.term with
    | .ref _ => pure (value.before, value.term)
    | _ => do
      let binding ← freshIterationRef "digest-payload"
      pure (value.before ++ [.bind binding value.type value.term], Helpers.Term.ref binding)
  let operands ← match Helpers.Wire.fabDigestOperands compiled reference with
    | .ok operands => pure operands
    | .error message => throwErrorAt site message
  pure {value with
    before
    type := .scalar algorithm.resultType
    term := .bytes (.fabDigest algorithm type (operands.map Prod.fst)) (operands.map Prod.snd)}

private def lowerFabHashToCurve (site : Syntax) (type : Types.CompositeType)
    (value : Lowered) : ExprM Lowered := do
  modify fun state => {state with requiresOutputViews := _root_.Bool.true}
  let compiled ← match Types.compileType (← get).composites type with
    | .ok compiled => pure compiled
    | .error diagnostic => throwErrorAt site diagnostic.message
  let (before, reference) ← match value.term with
    | .ref _ => pure (value.before, value.term)
    | _ => do
      let binding ← freshIterationRef "hash-to-curve-payload"
      pure (value.before ++ [.bind binding value.type value.term], Helpers.Term.ref binding)
  let operands ← match Helpers.Wire.fabDigestOperands compiled reference with
    | .ok operands => pure operands
    | .error message => throwErrorAt site message
  let operation := Helpers.BytesOp.fabHashToCurve type (operands.map Prod.fst)
  let (_, result) ← match operation.signature operands.length with
    | .ok signature => pure signature
    | .error message => throwErrorAt site message
  pure {value with
    before
    type := .scalar result
    term := .bytes operation (operands.map Prod.snd)}

private partial def lowerExpr (programName callPrefix : String) (env : SurfaceEnv)
    (stx : TSyntax `nlexpr) (expected : Option ResultType := none)
    (allowShapeOnly : _root_.Bool := _root_.Bool.false) : ExprM Lowered := do
  if let some type := expected then
    if let some value ← lowerExpectedIterationRef env type stx then
      return value
  match stx with
  | `(nlexpr| $id:ident) =>
    match env.find? (fun value => value.1 == id.getId.toString) with
    | some (_, type, term, (nominalUInt, nominalField), nominalUIntFields) =>
      if let .ref refName := term then
        let state ← get
        if state.shapeOnlyRefs.contains refName then
          unless allowShapeOnly && expected.isNone do
            throwErrorAt id "empty map has no element type. Use a typed result context at its definition"
          return {type, term, shapeOnly := _root_.Bool.true}
        match state.iterationParameters.find? (·.reference == refName) with
        | some parameter =>
          match parameter.views with
          | [(viewName, viewType)] => pure {type := viewType, term := .ref viewName}
          | [] => throwErrorAt id (unresolvedIterationDiagnostic parameter.surfaceName)
          | _ => throwErrorAt id s!"empty tuple item '{parameter.surfaceName}' has multiple inferred types. Use a typed binding"
        | none => pure {type, term, nominalUInt, nominalField, nominalUIntFields}
      else pure {type, term, nominalUInt, nominalField, nominalUIntFields}
    | none => throwErrorAt id s!"unknown readable witness value '{id.getId}'"
  | `(nlexpr| $n:num) => match expected with
    | some (.scalar .native) => numeralValue n .native
    | some (.scalar (.uint maximum)) => numeralValue n (.uint maximum)
    | _ => numeralValue n (.uint n.getNat)
  | `(nlexpr| true) => pure {type := .scalar .bool, term := .bool _root_.Bool.true}
  | `(nlexpr| false) => pure {type := .scalar .bool, term := .bool _root_.Bool.false}
  | `(nlexpr| left(Payload $name:ident, $source))
  | `(nlexpr| right(Payload $name:ident, $source)) => do
    let isLeft := stx.raw.getKind == ``readableEitherLeft
    let (codec, _) ← selectedCodec name
    let .structure id := codec.payload | throwErrorAt name "expected a checked Either Payload"
    let compiled ← checkedPayloadLayout name codec.payload
    let some declaration := compiled.environment.structures.find? (·.id == id)
      | throwErrorAt name "expected a checked Either Payload"
    let [(tag, tagType), (leftName, leftType), (rightName, rightType)] :=
        declaration.fields.map fun field => (field.name, field.type)
      | throwErrorAt name "expected a checked Either Payload"
    unless tag == "is_left" && tagType == .scalar .bool &&
        leftName == "left" && rightName == "right" do
      throwErrorAt name "expected a checked Either Payload"
    let activeType := if isLeft then leftType else rightType
    let inactiveType := if isLeft then rightType else leftType
    let expected := Helpers.resultTypeOfComposite activeType
    let value ← lowerExpr programName callPrefix env source (some expected)
    let value ← match activeType with
      | .scalar target => coerce source value target
      | _ => do
        unless value.layoutType == activeType do
          throwErrorAt source "Either branch does not match the declared arm type"
        pure value
    let span ← liftM (spanValue stx)
    let (before, references, _) ← stageIterationValues callPrefix env span [value]
    let [reference] := references | throwErrorAt source "Either branch staging failed"
    let activeLayout ← checkedPayloadLayout source activeType
    let activeLeaves ← match Helpers.Iteration.flattenResult span value.type
        activeLayout.checked.value reference with
      | .ok leaves => pure leaves
      | .error diagnostic => throwErrorAt source diagnostic.message
    let inactiveLeaves ← zeroPayloadLeaves name (← checkedPayloadLayout name inactiveType)
    let leaves := if isLeft then activeLeaves ++ inactiveLeaves else inactiveLeaves ++ activeLeaves
    let result := mergeLowered (.composite codec.payload)
      (.composite codec.payload (.bool isLeft :: leaves)) [value]
    pure {result with before}
  | `(nlexpr| either($tagSource, $leftSource, $rightSource)) => do
    let tag ← lowerExpr programName callPrefix env tagSource
    unless tag.type == .scalar .bool do
      throwErrorAt tagSource "Either tag requires Bool"
    let left ← lowerExpr programName callPrefix env leftSource
    let right ← lowerExpr programName callPrefix env rightSource
    if left.nominalField.isSome || right.nominalField.isSome then
      throwErrorAt stx "Either payloads do not retain nominal Field identity"
    let leftLayout := left.layoutType
    let rightLayout := right.layoutType
    let leftCompiled ← checkedPayloadLayout stx leftLayout
    let rightCompiled ← checkedPayloadLayout stx rightLayout
    let zerosLeft ← zeroPayloadLeaves stx leftCompiled
    let zerosRight ← zeroPayloadLeaves stx rightCompiled
    let fingerprint :=
      s!"{leftCompiled.fingerprint.length}:{leftCompiled.fingerprint}{rightCompiled.fingerprint.length}:{rightCompiled.fingerprint}"
    let eitherType ← compositeEitherType programName stx leftLayout rightLayout fingerprint
    let span ← liftM (spanValue stx)
    let (before, terms, _) ← stageIterationValues callPrefix env span [tag, left, right]
    let [tagTerm, leftTerm, rightTerm] := terms
      | throwErrorAt stx "composite Either argument staging failed"
    let leftLeaves ← match Helpers.Iteration.flattenResult span left.type
        leftCompiled.checked.value leftTerm with
      | .ok leaves => pure leaves
      | .error diagnostic => throwErrorAt stx diagnostic.message
    let rightLeaves ← match Helpers.Iteration.flattenResult span right.type
        rightCompiled.checked.value rightTerm with
      | .ok leaves => pure leaves
      | .error diagnostic => throwErrorAt stx diagnostic.message
    unless leftLeaves.length == zerosLeft.length && rightLeaves.length == zerosRight.length do
      throwErrorAt stx "composite Either payload leaf count mismatch"
    let selectedLeft := (leftLeaves.zip zerosLeft).map fun (payload, zero) =>
      Helpers.Term.select tagTerm payload zero
    let selectedRight := (zerosRight.zip rightLeaves).map fun (zero, payload) =>
      Helpers.Term.select tagTerm zero payload
    let result := mergeLowered (.composite eitherType)
      (.composite eitherType (tagTerm :: selectedLeft ++ selectedRight))
      [tag, left, right]
    pure {result with before}
  | `(nlexpr| some($source)) => do
    let value ← lowerExpr programName callPrefix env source
    if value.nominalField.isSome then
      throwErrorAt stx "Maybe payloads do not retain nominal Field identity"
    let payload := value.layoutType
    let compiled ← checkedPayloadLayout stx payload
    let maybeType ← checkedMaybeType programName stx payload compiled value.nominalUInt
    let nominalUIntFields ← if let .scalar ty := value.type then
      match Types.Maybe.scalarNominalUIntFields ty value.nominalUInt with
      | .ok fields => pure fields
      | .error message => throwErrorAt stx message
    else pure (prefixNominalUIntFields "value" value.nominalUIntFields)
    if let .scalar ty := value.type then
      unless ty.isBytes do
        return {mergeLowered (.composite maybeType)
          (.composite maybeType [.bool _root_.Bool.true, value.term]) [value] with
          nominalUIntFields}
    let span ← liftM (spanValue stx)
    let (before, terms, _) ← stageIterationValues callPrefix env span [value]
    let some stagedPayload := terms.head?
      | throwErrorAt stx "some payload staging failed"
    let payloadLeaves ← match Helpers.Iteration.flattenResult span value.type
        compiled.checked.value stagedPayload with
      | .ok leaves => pure leaves
      | .error diagnostic => throwErrorAt stx diagnostic.message
    pure {mergeLowered (.composite maybeType)
      (.composite maybeType (.bool _root_.Bool.true :: payloadLeaves)) [{value with before}] with
      nominalUIntFields}
  | `(nlexpr| none($type:nltype)) =>
    lowerAbsentScalarMaybe programName type
  | `(nlexpr| none($type:ident)) => do
    if type.getId == `Unit then
      lowerAbsentMaybe programName stx .unit
    else
      let scalarType ← `(nltype| $type:ident)
      lowerAbsentScalarMaybe programName scalarType
  | `(nlexpr| none(Payload $name:ident)) => do
    let (codec, _) ← selectedCodec name
    lowerAbsentMaybe programName name codec.payload
  | `(nlexpr| default(Payload $name:ident)) => do
    let (codec, _) ← selectedCodec name
    let compiled ← checkedPayloadLayout name codec.payload
    let zeros ← zeroPayloadLeaves name compiled
    let resultType := Helpers.resultTypeOfComposite codec.payload
    let term := Helpers.Term.composite codec.payload zeros
    pure {type := resultType, term}
  | `(nlexpr| default($target:nltype)) => do
    if let some name := nominalUIntTypeIdentifier target then
      if name.getId == `Unit then
        return {type := .unit, term := .unit}
    let sourceType ← liftM (readSourceScalarType target)
    let term ← zeroScalarTerm target sourceType.type
    pure {
      type := .scalar sourceType.type
      term := term
      nominalUInt := sourceType.nominalUInt
      nominalField := sourceType.nominalField
    }
  | `(nlexpr| record(Payload $name:ident, { $fields,* })) => do
    let (codec, _) ← selectedCodec name
    let .structure id := codec.payload
      | throwErrorAt name "record requires a nominal structure Payload codec"
    let compiled ← checkedPayloadLayout name codec.payload
    let .structure _ layoutFields := compiled.checked.value
      | throwErrorAt name "checked record Payload has a non-structure layout"
    let some declaration := compiled.environment.structures.find? (·.id == id)
      | throwErrorAt name "checked record Payload has no structure declaration"
    let mut spread : Option (TSyntax `nlexpr) := none
    let mut initializers : List (String × TSyntax `nlexpr) := []
    for (field, index) in fields.getElems.toList.zipIdx do
      let some (fieldName, source) := recordField field
        | throwErrorAt field "invalid record field initializer"
      let some fieldName := fieldName
        | unless index == 0 do throwErrorAt field "record spread must appear once, before named fields"
          spread := some source
          continue
      let key := fieldName.getId.toString
      if initializers.any (·.1 == key) then
        throwErrorAt fieldName s!"duplicate record field '{key}'"
      unless declaration.fields.any (·.name == key) do
        throwErrorAt fieldName s!"unknown record field '{key}'"
      initializers := initializers ++ [(key, source)]
    let span ← liftM (spanValue stx)
    let (spreadBefore, base) ← match spread with
      | none => pure ([], none)
      | some source => do
        let expected := ResultType.composite codec.payload
        let value ← match ← lowerExpectedIterationRef env expected source with
          | some value => pure value
          | none => lowerExpr programName callPrefix env source
        unless value.type == expected do
          throwErrorAt source "record spread requires the same nominal Payload type"
        let (before, references, _) ← stageIterationValues callPrefix env span [value]
        let [reference] := references
          | throwErrorAt source "record spread value staging failed"
        pure (before, some (value, reference))
    let written ← initializers.mapM fun (key, source) => do
      let some declared := declaration.fields.find? (·.name == key)
        | throwErrorAt stx s!"checked record field '{key}' has no declaration"
      let expected := Helpers.resultTypeOfComposite declared.type
      let value ← match ← lowerExpectedIterationRef env expected source with
        | some value => pure value
        | none => lowerExpr programName callPrefix env source (some expected)
      match expected with
      | .scalar target => coerce source value target
      | _ => do
        let matchingBytes := match value.type, declared.type with
          | .scalar (.bytes actual), .bytes wanted => actual == wanted
          | _, _ => _root_.Bool.false
        unless value.type == expected || matchingBytes do
          throwErrorAt source s!"record field '{key}' has the wrong Payload type"
        pure value
    let (before, references, _) ← stageIterationValues callPrefix env span written
    let supplied := (initializers.map Prod.fst).zip (written.zip references)
    let fields ← layoutFields.mapM fun (key, _) => do
      if let some value := supplied.lookup key then return value
      let some (baseValue, reference) := base
        | throwErrorAt stx s!"missing record field '{key}'"
      pure (← lowerProjection stx baseValue (.field key), .project reference (.field key))
    let values := fields.map Prod.fst
    let leaves ← (layoutFields.zip fields).flatMapM fun ((_, layout), value, reference) => do
      match Helpers.Iteration.flattenResult span value.type layout reference with
      | .ok leaves => pure leaves
      | .error diagnostic => throwErrorAt stx diagnostic.message
    let result := mergeLowered (.composite codec.payload) (.composite codec.payload leaves)
      (base.toList.map Prod.fst ++ values)
    let nominalUIntFields := (layoutFields.zip values).flatMap fun ((name, _), value) =>
      prefixNominalUIntFields name (loweredNominalUIntFields value)
    pure {result with before := spreadBefore ++ before, nominalUIntFields}
  | `(nlexpr| tuple($items,*)) | `(nlexpr| packBytes($items,*))
  | `(nlexpr| vector($items,*)) | `(nlexpr| vector(Payload $_:ident, [$items,*])) => do
    let pack := stx.raw.getKind == ``readablePackBytes
    let arguments ← items.getElems.toList.mapM fun item => do
      let some (spread, source) := tupleItem item
        | throwErrorAt item "invalid sequence construction argument"
      pure (spread, source, ← lowerExpr programName callPrefix env source)
    let values := arguments.map fun (_, _, value) => value
    if values.any (·.nominalField.isSome) then
      throwErrorAt stx "aggregate values do not retain nominal Field identity"
    let span ← liftM (spanValue stx)
    let (before, references, _) ← stageIterationValues callPrefix env span values
    modify fun state => {state with requiresOutputViews := _root_.Bool.true}
    if pack then
      let mut parts := []
      let mut length := 0
      for ((spread, source, value), reference) in arguments.zip references do
        let segments ← byteSegments source spread {value with term := reference}
        length := length + (segments.map Prod.fst).sum
        if length > maxByteSequenceOperationLength then
          throwErrorAt source "packBytes exceeds the fixed byte-string length limit"
        parts := segments :: parts
      let (_, term) := joinByteSegments parts.reverse.flatten
      return {mergeLowered (.scalar (.bytes length)) term values with before}
    let mut parts : List (List (TSyntax `nlexpr × Lowered)) := []
    let mut size := 1
    for ((spread, source, value), reference) in arguments.zip references do
      let fields ← if spread then sequenceItems source value.type reference 0 none value.nominalUIntFields
        else pure [{value with term := reference}]
      size := size + fields.length
      if size > Types.defaultLimits.maxLayoutNodes then
        throwErrorAt source "tuple construction exceeds the layout node limit"
      parts := fields.map (source, ·) :: parts
    let items := parts.reverse.flatten.map fun (source, value) => (source, value.layoutType)
    let fields := parts.reverse.flatten.map (·.2)
    let payload ← match stx with
      | `(nlexpr| vector(Payload $codec:ident, [$_items,*])) =>
        vectorPayload stx (some codec) items
      | _ =>
        if stx.raw.getKind == ``readableVector then vectorPayload stx none items
        else pure (.tuple (items.map (·.2)))
    let term ← checkedSequenceTerm stx payload fields
    let nominalUIntFields := indexedNominalUIntFields fields
    pure {mergeLowered (.composite payload) term values with before, nominalUIntFields}
  | `(nlexpr| uint($n:num)) => do
    match ScalarPolicy.validate (.uint n.getNat) with
    | .error message => throwErrorAt stx message
    | .ok _ => pure {type := .scalar (.uint n.getNat), term := .uint n.getNat n.getNat}
  | `(nlexpr| map([$sequences,*], fun $parameters:ident* => $body)) => do
    let sequenceSources := sequences.getElems.toList
    if sequenceSources.isEmpty then throwErrorAt stx "map requires at least one sequence"
    let mut values := []
    for source in sequenceSources do
      values := values ++ [← lowerExpr programName callPrefix env source]
    let sourceSpan ← liftM (spanValue stx)
    let (before, terms, staged) ← stageIterationValues callPrefix env sourceSpan values
    let program ← iterationProgram stx programName (values.flatMap (·.signatures))
    let helperEnv := iterationEnvironment env staged (← get).iterationParameters
    let elementTypes ← match Iteration.sequenceElementTypesWithLimits {}
        program 0 helperEnv sourceSpan terms with
      | .ok elementTypes => pure elementTypes
      | .error diagnostic => throwErrorAt stx diagnostic.message
    let sourceLength := values.head?.bind fun value =>
      match value.type with
      | .composite (.vector length _) | .composite (.bytes length)
      | .scalar (.bytes length) => some length
      | .composite (.tuple elements) => some elements.length
      | _ => none
    let expectedElement := match expected, sourceLength with
      | some (.composite (.vector length element)), some sourceLength =>
        if length == sourceLength then some (Helpers.resultTypeOfComposite element) else none
      | _, _ => none
    let parameterNames := parameters.toList
    unless parameterNames.length == terms.length do
      throwErrorAt stx "map callback parameter count must match its sequence count"
    unless (parameterNames.map (·.getId.toString) |>.eraseDups).length == parameterNames.length do
      throwErrorAt stx "duplicate iteration callback parameter"
    modify fun state => {state with
      iterationProgram := some program
      requiresOutputViews := _root_.Bool.true}
    let bindings ← prepareCallbackParameters parameterNames elementTypes
    let callbackEnv := callbackSurfaceEnv bindings ++ env
    let lowerCallback := fun expectedType =>
      lowerExpr programName (callPrefix ++ ".map") callbackEnv body expectedType
    let (callback, shapeOnly) ←
      if allowShapeOnly && expected.isNone && sourceLength == some 0 &&
          elementTypes.any Option.isNone then do
        let beforeCallback ← get
        let commandState ← liftM (get : CommandElabM Command.State)
        try
          pure (← lowerCallback none, _root_.Bool.false)
        catch error =>
          unless ← liftM (isUnresolvedIterationDiagnostic beforeCallback error) do throw error
          modify fun _ => beforeCallback
          liftM (modifyThe Command.State (fun _ => commandState) : CommandElabM Unit)
          -- Unit is only a checkable result stand-in for code with zero calls.
          pure (← lowerCallback (some .unit), _root_.Bool.true)
      else pure (← lowerCallback expectedElement, _root_.Bool.false)
    let callbackState ← get
    let localRefs := bindings.filterMap fun binding =>
      if binding.type.isNone then some binding.reference else none
    let localViews := iterationViewBindings callbackState.iterationParameters localRefs
    let retainedParameters := retainIterationScope callbackState.iterationParameters localRefs
    modify fun state => {state with iterationParameters := retainedParameters}
    let helperEnv := iterationEnvironment env staged retainedParameters
    let operatorParameters := bindings.map fun binding =>
      {name := binding.reference, type := none}
    let operator := Iteration.Operator.anonymous
      operatorParameters none
      (localViews ++ callback.before ++ [.return (some callback.term)])
    let program ← iterationProgram stx programName
      (values.flatMap (·.signatures) ++ callback.signatures)
    let (compiledProgram, term) ←
      match Iteration.mapWithLimits {} program 0 helperEnv sourceSpan terms operator
          (if shapeOnly then some .unit else expectedElement) with
      | .ok result => pure result
      | .error diagnostic => throwErrorAt stx diagnostic.message
    let type ← match Helpers.inferWithLimits {} compiledProgram 0 helperEnv sourceSpan term with
      | .ok value => pure value.ty
      | .error diagnostic => throwErrorAt stx diagnostic.message
    modify fun state => {state with
      iterationProgram := some compiledProgram
      iterationWitnesses := compiledProgram.witnesses
      requiresOutputViews := _root_.Bool.true}
    pure {
      type, term, before, shapeOnly
      signatures := uniqueWitnesses (values.flatMap (·.signatures) ++ callback.signatures)
      witnessNames := (values.flatMap (·.witnessNames) ++ callback.witnessNames).eraseDups
      generatedValidity :=
        (values.flatMap (·.generatedValidity) ++ callback.generatedValidity).eraseDups
    }
  | `(nlexpr| fold($initial, [$sequences,*], fun $parameters:ident* => $body)) => do
    let sequenceSources := sequences.getElems.toList
    if sequenceSources.isEmpty then throwErrorAt stx "fold requires at least one sequence"
    let initial ← lowerExpr programName callPrefix env initial
    let mut values := [initial]
    for source in sequenceSources do
      values := values ++ [← lowerExpr programName callPrefix env source]
    let sourceSpan ← liftM (spanValue stx)
    let (before, terms, staged) ← stageIterationValues callPrefix env sourceSpan values
    let program ← iterationProgram stx programName (values.flatMap (·.signatures))
    let helperEnv := iterationEnvironment env staged (← get).iterationParameters
    let elementTypes ← match Iteration.sequenceElementTypesWithLimits {}
        program 0 helperEnv sourceSpan (terms.drop 1) with
      | .ok elementTypes => pure elementTypes
      | .error diagnostic => throwErrorAt stx diagnostic.message
    let parameterNames := parameters.toList
    unless parameterNames.length == elementTypes.length + 1 do
      throwErrorAt stx "fold callback needs an accumulator and one parameter per sequence"
    unless (parameterNames.map (·.getId.toString) |>.eraseDups).length == parameterNames.length do
      throwErrorAt stx "duplicate iteration callback parameter"
    modify fun state => {state with
      iterationProgram := some program
      requiresOutputViews := _root_.Bool.true}
    let bindings ← prepareCallbackParameters parameterNames
      (some initial.type :: elementTypes)
    let callback ← lowerExpr programName (callPrefix ++ ".fold")
      (callbackSurfaceEnv bindings ++ env) body
    let callbackState ← get
    let localRefs := bindings.filterMap fun binding =>
      if binding.type.isNone then some binding.reference else none
    let localViews := iterationViewBindings callbackState.iterationParameters localRefs
    let retainedParameters := retainIterationScope callbackState.iterationParameters localRefs
    modify fun state => {state with iterationParameters := retainedParameters}
    let helperEnv := iterationEnvironment env staged retainedParameters
    let operatorParameters := bindings.map fun binding =>
      {name := binding.reference, type := none}
    let operator := Iteration.Operator.anonymous
      operatorParameters none
      (localViews ++ callback.before ++ [.return (some callback.term)])
    let program ← iterationProgram stx programName
      (values.flatMap (·.signatures) ++ callback.signatures)
    let (compiledProgram, term) ←
      match Iteration.foldWithLimits {} program 0 helperEnv sourceSpan
        terms.head! (terms.drop 1) operator with
      | .ok result => pure result
      | .error diagnostic => throwErrorAt stx diagnostic.message
    let type ← match Helpers.inferWithLimits {} compiledProgram 0 helperEnv sourceSpan term with
      | .ok value => pure value.ty
      | .error diagnostic => throwErrorAt stx diagnostic.message
    modify fun state => {state with
      iterationProgram := some compiledProgram
      iterationWitnesses := compiledProgram.witnesses
      requiresOutputViews := _root_.Bool.true}
    pure {
      type, term, before
      signatures := uniqueWitnesses (values.flatMap (·.signatures) ++ callback.signatures)
      witnessNames := (values.flatMap (·.witnessNames) ++ callback.witnessNames).eraseDups
      generatedValidity :=
        (values.flatMap (·.generatedValidity) ++ callback.generatedValidity).eraseDups
    }
  | `(nlexpr| let $id:ident := $value:nlexpr in $body:nlexpr) => do
    let name := id.getId.toString
    let contextualUses ← if needsExpectedResult value then
      liftM <| expectedVectorWitnessArguments name body
      else pure []
    let valueExpected :=
      if expected.isSome && expressionReturnsAlias [name] body then expected
      else
        match contextualUses.eraseDups with
        | [type] => some type
        | _ => none
    let shapeUse := valueExpected.isNone &&
      (needsExpectedResult value || !(← get).shapeOnlyRefs.isEmpty) &&
      hasShapeEqualityUse [name] body
    let value ← lowerExpr programName callPrefix env value valueExpected
      (allowShapeOnly := shapeUse || (allowShapeOnly && expressionReturnsAlias [name] body))
    let internalName ← freshReadableLet id
    let ref := Noctium.Helpers.Term.ref internalName
    if value.shapeOnly then
      modify fun state => {state with shapeOnlyRefs := internalName :: state.shapeOnlyRefs}
    let body ← lowerExpr programName callPrefix
      ((id.getId.toString, value.type, ref,
        (value.nominalUInt, value.nominalField), value.nominalUIntFields) :: env)
      body expected allowShapeOnly
    if value.shapeOnly then
      modify fun state => {state with shapeOnlyRefs := state.shapeOnlyRefs.filter (· != internalName)}
    pure
      { body with
        before := value.before ++ [.bind internalName value.type value.term] ++ body.before,
        signatures := uniqueWitnesses (value.signatures ++ body.signatures),
        witnessNames := (value.witnessNames ++ body.witnessNames).eraseDups,
        generatedValidity := (value.generatedValidity ++ body.generatedValidity).eraseDups }
  | `(nlexpr| do $steps:noctium_callback_step* return $result:nlexpr end) => do
    let expectedBinderIndices := if expected.isSome then
      callbackExpectedSourceIndices steps result
      else []
    let stateBeforeSteps ← get
    let mut siblingSourceTypes : List (Nat × ResultType) := []
    if expected.isNone && !stateBeforeSteps.iterationParameters.isEmpty then
      let callbackLocalNames := steps.toList.filterMap fun step =>
        (callbackStep step).bind fun
          | (some binder, _) => some binder.getId.toString
          | _ => none
      let armPairs := match result with
        | `(nlexpr| ite($_condition, $yes, $no))
        | `(nlexpr| if $_condition then $yes else $no) => [(yes, no)]
        | _ => []
      for (yesArm, noArm) in armPairs do
        let unresolvedYes := hasUnresolvedIterationReferenceNames env stateBeforeSteps
          (callbackResultReferenceNames steps yesArm)
        let unresolvedNo := hasUnresolvedIterationReferenceNames env stateBeforeSteps
          (callbackResultReferenceNames steps noArm)
        let sibling? :=
          if unresolvedYes && !unresolvedNo then some (yesArm, noArm)
          else if unresolvedNo && !unresolvedYes then some (noArm, yesArm)
          else none
        if let some (unresolvedArm, sibling) := sibling? then
          let siblingNamesInScope :=
            !containsIdentifierName callbackLocalNames sibling.raw &&
              (resultReferenceNames sibling).all fun name => env.any (·.1 == name)
          if siblingNamesInScope then
            if let some type ← probeIterationResultType
                (lowerExpr programName callPrefix env sibling) stateBeforeSteps then
              for index in callbackExpectedSourceIndices steps unresolvedArm do
                siblingSourceTypes := siblingSourceTypes ++ [(index, type)]
    let mut localEnv := env
    let mut loweredSteps := []
    for (step, index) in steps.toList.zipIdx do
      let some (binder, source) := callbackStep step
        | throwErrorAt step "invalid readable callback statement"
      let span ← liftM (spanValue step)
      match binder with
      | some id =>
        let sourceExpected := if expectedBinderIndices.contains index then expected else
          (siblingSourceTypes.find? (·.1 == index)).map Prod.snd
        let value ← lowerExpr programName callPrefix localEnv source sourceExpected
        let name ← freshReadableLet id
        localEnv := (id.getId.toString, value.type, .ref name,
          (value.nominalUInt, value.nominalField), value.nominalUIntFields) :: localEnv
        loweredSteps := {value with before := value.before ++
          [.bind name value.type (.at span value.term)]} :: loweredSteps
      | none =>
        let allowAssertThen := (← get).allowAssertThen
        modify fun state => {state with allowAssertThen := _root_.Bool.true}
        let value ← lowerExpr programName callPrefix localEnv source
        modify fun state => {state with allowAssertThen}
        let value ← coerce source value .bool
        loweredSteps := {value with before := value.before ++
          [.assert (.at span value.term)]} :: loweredSteps
    let result ← lowerExpr programName callPrefix localEnv result expected
    pure (mergeLowered result.type result.term (loweredSteps.reverse ++ [result]))
  | `(nlexpr| assertThen($condition, $body)) => do
    unless (← get).allowAssertThen do
      throwErrorAt stx "assertThen is accepted only inside an explicit prove statement"
    let condition ← lowerExpr programName callPrefix env condition
    let condition ← coerce stx condition .bool
    let body ← lowerExpr programName callPrefix env body expected
    pure
      { body with
        before := condition.before ++ [.assert condition.term] ++ body.before,
        signatures := uniqueWitnesses (condition.signatures ++ body.signatures),
        witnessNames := (condition.witnessNames ++ body.witnessNames).eraseDups,
        generatedValidity := (condition.generatedValidity ++ body.generatedValidity).eraseDups }
  | `(nlexpr| assertUnit($condition))
  | `(nlexpr| assertUnit($condition, $_:str)) => do
    let condition ← lowerExpr programName callPrefix env condition
    let condition ← coerce stx condition .bool
    let span ← spanValue stx
    pure
      { type := .unit
        term := .unit
        before := condition.before ++ [.assert (.at span condition.term)]
        signatures := condition.signatures
        witnessNames := condition.witnessNames
        generatedValidity := condition.generatedValidity }
  | `(nlexpr| cast(Payload $target:ident, $source:nlexpr)) => do
    let (codec, _) ← selectedCodec target
    let _ ← checkedFieldlessEnumMembers target codec.payload
    let source ← lowerExpr programName callPrefix env source
    if source.type == .composite codec.payload then return source
    let tag ← match source.type with
      | .scalar .native => pure source.term
      | .scalar (.uint _) => pure (.cast .native source.term)
      | .composite sourceType@(.enumeration _) => do
        unless (← compactFieldlessEnumCompatible stx codec.payload sourceType) do
          throwErrorAt stx "enum casts require a Native or UInt value"
        pure (.project source.term .enumTag)
      | .scalar _ => throwErrorAt stx "enum casts require a Native or UInt value"
      | _ => throwErrorAt stx "enum casts require a Native or UInt value"
    let result := mergeLowered (.composite codec.payload)
      (.composite codec.payload [tag]) [source]
    pure {result with
      generatedValidity := (s!"checked enum cast {renderExpr stx}") :: result.generatedValidity}
  | `(nlexpr| cast($target:nltype, $value:nlexpr)) => do
    let targetSource ← readSourceScalarType target
    let target := targetSource.type
    let value ← lowerTyped programName callPrefix env value target
    match value.type with
    | .composite (.enumeration id) => do
      let _ ← checkedFieldlessEnumMembers stx (.enumeration id)
      let numericTarget := match target with
        | .native => _root_.Bool.true
        | .uint _ => _root_.Bool.true
        | _ => _root_.Bool.false
      unless numericTarget do
        throwErrorAt stx "enum casts require a Native or UInt target"
      let castTerm := match targetSource.nominalField with
        | some nominal => Noctium.Helpers.Term.castNominalField nominal
            (.project value.term .enumTag)
        | none => .cast target (.project value.term .enumTag)
      let result := mergeLowered (.scalar target) castTerm [value]
      pure {result with
        nominalUInt := targetSource.nominalUInt,
        nominalField := targetSource.nominalField,
        generatedValidity := (s!"checked cast {renderExpr stx}") :: result.generatedValidity}
    | .scalar source => do
      if source.isJubjub || target.isJubjub then
        throwErrorAt stx "Jubjub values require an explicitly supported curve route"
      if source.isBytes || target.isBytes then
        throwErrorAt stx "byte strings do not support scalar casts"
      if targetSource.nominalField.isSome && source != .native then
        throwErrorAt stx "nominal Field casts require a Native source"
      let castTerm := match targetSource.nominalField with
        | some nominal => Noctium.Helpers.Term.castNominalField nominal value.term
        | none => .cast target value.term
      pure {value with
        type := .scalar target,
        term := castTerm,
        nominalUInt := targetSource.nominalUInt,
        nominalField := targetSource.nominalField,
        generatedValidity := (s!"checked cast {renderExpr stx}") :: value.generatedValidity
      }
    | _ => throwErrorAt stx "cannot cast Unit"
  | `(nlexpr| disclose($value)) => do
    let value ← lowerExpr programName callPrefix env value
    pure {value with term := .disclose (← liftM (spanValue stx)) value.term}
  | `(nlexpr| add($left, $right)) => lowerArithmetic programName callPrefix env stx .add left right
  | `(nlexpr| sub($left, $right)) => lowerArithmetic programName callPrefix env stx .sub left right
  | `(nlexpr| mul($left, $right)) => lowerArithmetic programName callPrefix env stx .mul left right
  | `(nlexpr| eq($leftSource, $rightSource)) => do
    let left ← lowerExpr programName callPrefix env leftSource (allowShapeOnly := _root_.Bool.true)
    let right ← lowerExpr programName callPrefix env rightSource (allowShapeOnly := _root_.Bool.true)
    if left.shapeOnly || right.shapeOnly then
      let isEmptySequence : ResultType → _root_.Bool
        | .composite (.vector 0 _) | .composite (.tuple []) => _root_.Bool.true
        | _ => _root_.Bool.false
      unless isEmptySequence left.type && isEmptySequence right.type do
        throwErrorAt stx "shape-only empty map equality requires two zero-length sequences"
      let span ← liftM (spanValue stx)
      let before := [left, right].flatMap fun value =>
        value.before ++ [.evaluate (.at span value.term)]
      return {mergeLowered (.scalar .bool) (.bool _root_.Bool.true) [left, right] with before}
    match left.type, right.type with
    | .composite leftType, .composite rightType => do
      let compactEnumMatch ← compactFieldlessEnumCompatible stx leftType rightType
      let common := conditionalCommonType left.type right.type
      unless compactEnumMatch || common.isSome do
        let message := match leftType, rightType with
          | .enumeration _, .enumeration _ => "eq enum operands must have the same nominal type"
          | .structure _, .structure _ => "eq record operands must have the same nominal type"
          | _, _ => "eq aggregate operands must have compatible checked types"
        refuseTypes stx message (leftSource, leftType) (rightSource, rightType)
      unless left.nominalUIntFields == right.nominalUIntFields do
        throwErrorAt stx "eq aggregate operands must have compatible checked types"
      modify fun state => {state with requiresOutputViews := _root_.Bool.true}
      if compactEnumMatch then
        let leftTag : Helpers.Term := .project left.term .enumTag
        let rightTag : Helpers.Term := .project right.term .enumTag
        pure (mergeLowered (.scalar .bool) (.eq leftTag rightTag) [left, right])
      else match common with
        | some (.composite target, _root_.Bool.true) => do
          let span ← liftM (spanValue stx)
          -- Evaluate both operands in source order before projecting either one.
          let (before, references, _) ← stageIterationValues callPrefix env span [left, right]
          let [leftRef, rightRef] := references
            | throwErrorAt stx "eq aggregate staging failed"
          let leftTerm ← coerceAggregateReference stx leftRef leftType target
          let rightTerm ← coerceAggregateReference stx rightRef rightType target
          let result := mergeLowered (.scalar .bool) (.eq leftTerm rightTerm) [left, right]
          pure {result with before}
        | _ =>
          pure (mergeLowered (.scalar .bool) (.eq left.term right.term) [left, right])
    | .composite _, _ | _, .composite _ =>
      throwErrorAt stx "eq aggregate operands must have compatible checked types"
    | _, _ => do
      let .scalar leftTy := left.type | throwErrorAt stx "eq does not accept Unit"
      let .scalar rightTy := right.type | throwErrorAt stx "eq does not accept Unit"
      unless left.nominalField == right.nominalField do
        throwErrorAt stx "eq nominal Field operands must have the same nominal type"
      unless left.nominalUInt == right.nominalUInt do
        throwErrorAt stx "eq nominal UInt operands must have the same nominal type"
      if left.nominalUInt.isSome then
        unless leftTy == rightTy do
          throwErrorAt stx "eq nominal UInt operands do not match their declared bound"
        pure (mergeLowered (.scalar .bool) (.eq left.term right.term) [left, right])
      else do
        let (left, right) := (← besideType leftSource left right.type,
          ← besideType rightSource right left.type)
        let .scalar leftTy := left.type | throwErrorAt stx "eq does not accept Unit"
        let .scalar rightTy := right.type | throwErrorAt stx "eq does not accept Unit"
        let ty ← commonType stx leftTy rightTy
        let left ← coerce stx left ty
        let right ← coerce stx right ty
        pure (mergeLowered (.scalar .bool) (.eq left.term right.term) [left, right])
  | `(nlexpr| boolAnd($left, $right)) => do
    let left ← lowerExpr programName callPrefix env left
    let right ← lowerExpr programName callPrefix env right
    unless left.type == .scalar .bool && right.type == .scalar .bool do
      throwErrorAt stx "boolAnd operands require Bool"
    pure (mergeLowered (.scalar .bool) (.boolAnd left.term right.term) [left, right])
  | `(nlexpr| boolOr($left, $right)) => do
    let left ← lowerExpr programName callPrefix env left
    let right ← lowerExpr programName callPrefix env right
    unless left.type == .scalar .bool && right.type == .scalar .bool do
      throwErrorAt stx "boolOr operands require Bool"
    pure (mergeLowered (.scalar .bool) (.boolOr left.term right.term) [left, right])
  | `(nlexpr| andThen($left, $right)) | `(nlexpr| orElse($left, $right)) => do
    let leftValue ← lowerExpr programName callPrefix env left
    let rightValue ← lowerExpr programName callPrefix env right
    unless leftValue.type == .scalar .bool && rightValue.type == .scalar .bool do
      throwErrorAt stx "short-circuit operands require Bool"
    let rightTerm ← lowerConditionalArm right programName env rightValue
    let term := match stx with
      | `(nlexpr| andThen($_left, $_right)) => Helpers.Term.andThen leftValue.term rightTerm
      | _ => Helpers.Term.orElse leftValue.term rightTerm
    modify fun state => {state with requiresOutputViews := _root_.Bool.true}
    let result := mergeLowered (.scalar .bool) term [leftValue, rightValue]
    pure {result with before := leftValue.before}
  | `(nlexpr| boolXor($left, $right)) => do
    let left ← lowerExpr programName callPrefix env left
    let right ← lowerExpr programName callPrefix env right
    unless left.type == .scalar .bool && right.type == .scalar .bool do
      throwErrorAt stx "boolXor operands require Bool"
    pure (mergeLowered (.scalar .bool) (.boolXor left.term right.term) [left, right])
  | `(nlexpr| boolNot($value)) => do
    let value ← lowerExpr programName callPrefix env value
    unless value.type == .scalar .bool do
      throwErrorAt stx "boolNot operand requires Bool"
    pure (mergeLowered (.scalar .bool) (.boolXor value.term (.bool Bool.true)) [value])
  | `(nlexpr| ite($condition, $yes, $no))
  | `(nlexpr| if $condition then $yes else $no) => do
    let predicate ← lowerExpr programName callPrefix env condition
    let predicate ← coerce condition predicate .bool
    let stateBeforeArms ← get
    let (unresolvedYes, unresolvedNo) :=
      if expected.isNone && !stateBeforeArms.iterationParameters.isEmpty then
        (hasUnresolvedIterationResultReference env stateBeforeArms yes,
          hasUnresolvedIterationResultReference env stateBeforeArms no)
      else (_root_.Bool.false, _root_.Bool.false)
    let siblingHint ←
      if unresolvedYes && !unresolvedNo &&
          (resultReferenceNames no).all (fun name => env.any (·.1 == name)) then
        probeIterationResultType (lowerExpr programName callPrefix env no) stateBeforeArms
      else pure none
    let yesValue ← lowerExpr programName callPrefix env yes (expected.or siblingHint)
    let noExpected := expected.or (if unresolvedNo then some yesValue.type else none)
    let noValue ← lowerExpr programName callPrefix env no noExpected
    let (yesValue, noValue) := (← besideType yes yesValue noValue.type,
      ← besideType no noValue yesValue.type)
    unless yesValue.nominalField == noValue.nominalField do
      throwErrorAt stx "conditional branches require the same nominal Field type"
    unless yesValue.nominalUInt == noValue.nominalUInt do
      throwErrorAt stx "conditional branches require the same nominal UInt type"
    unless yesValue.nominalUIntFields == noValue.nominalUIntFields do
      throwErrorAt stx "conditional branches require the same nominal UInt fields"
    match yesValue.type, noValue.type with
    | .scalar .native, .scalar (.uint _)
    | .scalar (.uint _), .scalar .native =>
      throwErrorAt stx "mixed Field and UInt conditional arms require an explicit Field cast"
    | _, _ => pure ()
    let some (type, rebuildSequences) := conditionalCommonType yesValue.type noValue.type
      | refuseTypes stx "conditional branches require a common type"
          (yes, yesValue.layoutType) (no, noValue.layoutType)
    unless yesValue.nominalUIntFields == noValue.nominalUIntFields do
      throwErrorAt stx "conditional branches require the same nominal UInt fields"
    let (yesValue, noValue) ← if rebuildSequences then do
      let .composite target := type
        | throwErrorAt stx "conditional sequence join requires an aggregate result"
      let yesValue ← coerceAggregate callPrefix env stx yesValue target
      let noValue ← coerceAggregate callPrefix env stx noValue target
      pure (yesValue, noValue)
    else pure (yesValue, noValue)
    let yesTerm ← lowerConditionalArm yes programName env yesValue
    let noTerm ← lowerConditionalArm no programName env noValue
    modify fun state => {state with requiresOutputViews := _root_.Bool.true}
    let result := mergeLowered type (.ite predicate.term yesTerm noTerm) [predicate, yesValue, noValue]
    pure {result with
      before := predicate.before,
      nominalUInt := yesValue.nominalUInt,
      nominalField := yesValue.nominalField,
      nominalUIntFields := yesValue.nominalUIntFields}
  | `(nlexpr| select($condition, $yes, $no)) => do
    let condition ← lowerExpr programName callPrefix env condition
    let condition ← coerce stx condition .bool
    let yesValue ← lowerExpr programName callPrefix env yes
    let noValue ← lowerExpr programName callPrefix env no
    let (yes, no) := (← besideType yes yesValue noValue.type, ← besideType no noValue yesValue.type)
    let .scalar yesTy := yes.type | throwErrorAt stx "select does not accept Unit"
    let .scalar noTy := no.type | throwErrorAt stx "select does not accept Unit"
    unless yes.nominalField == no.nominalField do
      throwErrorAt stx "select branches require the same nominal Field type"
    unless yes.nominalUInt == no.nominalUInt do
      throwErrorAt stx "select branches require the same nominal UInt type"
    let nominalUInt := yes.nominalUInt
    let nominalField := yes.nominalField
    let ty ← commonType stx yesTy noTy
    let yes ← coerce stx {yes with nominalUInt := none, nominalField := none} ty
    let no ← coerce stx {no with nominalUInt := none, nominalField := none} ty
    pure {mergeLowered (.scalar ty) (.select condition.term yes.term no.term) [condition, yes, no] with
      nominalUInt, nominalField}
  | `(nlexpr| poseidon2($domain:num, $left, $right)) => do
    let left ← lowerTyped programName callPrefix env left .native >>= (coerce stx · .native)
    let right ← lowerTyped programName callPrefix env right .native >>= (coerce stx · .native)
    pure (mergeLowered (.scalar .native) (.poseidon2 domain.getNat left.term right.term) [left, right])
  | `(nlexpr| secp256k1Base($value:num)) =>
    lowerForeignFieldConstant stx (.base .secp256k1) value.getNat
  | `(nlexpr| secp256k1Scalar($value:num)) =>
    lowerForeignFieldConstant stx (.scalar .secp256k1) value.getNat
  | `(nlexpr| secp256k1Point($x:num, $y:num)) =>
    lowerForeignPointConstant stx .secp256k1 x.getNat y.getNat
  | `(nlexpr| secp256k1Identity()) =>
    pure {
      type := .scalar (.foreign (.point .secp256k1))
      term := .foreignConstant (.point .secp256k1) (Foreign.identityEncoding .secp256k1)
    }
  | `(nlexpr| secp256r1Base($value:num)) =>
    lowerForeignFieldConstant stx (.base .secp256r1) value.getNat
  | `(nlexpr| secp256r1Scalar($value:num)) =>
    lowerForeignFieldConstant stx (.scalar .secp256r1) value.getNat
  | `(nlexpr| secp256r1Point($x:num, $y:num)) =>
    lowerForeignPointConstant stx .secp256r1 x.getNat y.getNat
  | `(nlexpr| secp256r1Identity()) =>
    pure {
      type := .scalar (.foreign (.point .secp256r1))
      term := .foreignConstant (.point .secp256r1) (Foreign.identityEncoding .secp256r1)
    }
  | `(nlexpr| curve25519Base($value:num)) =>
    lowerForeignFieldConstant stx (.base .curve25519) value.getNat
  | `(nlexpr| curve25519Scalar($value:num)) =>
    lowerForeignFieldConstant stx (.scalar .curve25519) value.getNat
  | `(nlexpr| curve25519Point($x:num, $y:num)) =>
    lowerForeignPointConstant stx .curve25519 x.getNat y.getNat
  | `(nlexpr| curve25519Identity()) =>
    pure {
      type := .scalar (.foreign (.point .curve25519))
      term := .foreignConstant (.point .curve25519) (Foreign.identityEncoding .curve25519)
    }
  | `(nlexpr| nativeToken()) | `(nlexpr| tokenType($_:nlexpr, $_:nlexpr)) => do
    let some expanded ← Noctium.expandTokenHelperSyntax stx
      | throwErrorAt stx "token helper expansion failed"
    lowerExpr programName callPrefix env expanded
  | `(nlexpr| bytes32($literal:str)) => do
    let bytes := literal.getString.toUTF8.data.toList.map UInt8.toNat
    if bytes.length > 32 then throwErrorAt stx "Bytes32 string literal exceeds 32 UTF-8 bytes"
    pure {type := .scalar (.bytes 32), term := .bytes32Literal (bytes ++ List.replicate (32 - bytes.length) 0)}
  | `(nlexpr| bytes($length:num, $literal:str)) => do
    let length := length.getNat
    if length > Types.defaultLimits.maxBytesLength then
      throwErrorAt stx s!"byte string length exceeds the maximum of {Types.defaultLimits.maxBytesLength}"
    let bytes := literal.getString.toUTF8.data.toList.map UInt8.toNat
    if bytes.length > length then
      throwErrorAt stx s!"byte string literal exceeds its declared length {length}"
    if length > maxByteLiteralLength then
      throwErrorAt stx "byte literal exceeds the materialization budget"
    let values := bytes ++ List.replicate (length - bytes.length) 0
    let operation := Noctium.Helpers.BytesOp.bytesLiteral length values
    match operation.signature 0 with
    | .error message => throwErrorAt stx message
    | .ok _ => pure ()
    pure {type := .scalar (.bytes length), term := .bytes operation []}
  | `(nlexpr| byteAt($value, $index:num)) => do
    let value ← lowerExpr programName callPrefix env value
    let .scalar (.bytes length) := value.type
      | throwErrorAt stx "byteAt requires a fixed byte-string value"
    unless length ≤ Types.defaultLimits.maxBytesLength do
      throwErrorAt stx s!"byte string length exceeds the maximum of {Types.defaultLimits.maxBytesLength}"
    unless index.getNat < length do throwErrorAt stx "byteAt index is outside the byte string"
    pure (mergeLowered (.scalar (.uint 255)) (.bytesAt value.term index.getNat) [value])
  | `(nlexpr| persistentHash32($value)) =>
    lowerBytesOperation programName callPrefix env stx .persistentHash32 [value]
  | `(nlexpr| persistentHashVector32([$values,*])) =>
    lowerBytesOperation programName callPrefix env stx .persistentHashVector32 values.getElems.toList
  | `(nlexpr| persistentHashNative($value)) =>
    lowerBytesOperation programName callPrefix env stx .persistentHashNative [value]
  | `(nlexpr| persistentHashNativeVector([$values,*])) =>
    lowerBytesOperation programName callPrefix env stx .persistentHashNativeVector values.getElems.toList
  | `(nlexpr| transientHashNativeVector([$values,*])) =>
    lowerBytesOperation programName callPrefix env stx .transientHashNativeVector values.getElems.toList
  | `(nlexpr| transientHashValue($source)) => do
    let value ← lowerTyped programName callPrefix env source .native
    let (before, operands) ← match value.type with
      | .unit => do
        modify fun state => {state with requiresOutputViews := _root_.Bool.true}
        pure (value.before ++ [.evaluate value.term], [])
      | .scalar ty => do
        if ty == .native then
          liftM (rejectNominalFieldErasure source "transientHashValue" value)
        unless (ScalarPolicy.validate ty.scalarKind).isOk do
          throwErrorAt source "transientHashValue requires Native, Bool or UInt"
        let operand := if ty == .native then value.term else .cast .native value.term
        pure (value.before, [operand])
      | .composite type => do
        modify fun state => {state with requiresOutputViews := _root_.Bool.true}
        let compiled ← match Types.compileType (← get).composites type with
          | .ok result => pure result
          | .error diagnostic => throwErrorAt source diagnostic.message
        let (before, reference) ← match value.term with
          | .ref _ => pure (value.before, value.term)
          | _ => do
            let binding ← freshIterationRef "hash-payload"
            pure (value.before ++ [.bind binding value.type value.term],
              Noctium.Helpers.Term.ref binding)
        let operands ← match Helpers.Wire.transientHashOperands compiled reference with
          | .ok result => pure result
          | .error message => throwErrorAt source message
        pure (before, operands)
    pure {
      value with
      type := .scalar .native
      term := .bytes .transientHashNativeVector operands
      before
    }
  | `(nlexpr| hashToCurveValue($source)) => do
    let value ← lowerExpr programName callPrefix env source
    if let .unit := value.type then
      throwErrorAt source "hashToCurveValue requires a checked FAB value"
    return ← lowerFabHashToCurve source value.layoutType value
  | `(nlexpr| persistentHashPoint($point)) =>
    lowerBytesOperation programName callPrefix env stx .persistentHashPoint [point]
  | `(nlexpr| sha256($value)) => do
    let value ← lowerExpr programName callPrefix env value
    let .scalar (.bytes length) := value.type
      | throwErrorAt stx "sha256 requires a fixed byte-string value"
    let operation := Noctium.Helpers.BytesOp.sha256 length
    let (_, result) ← match operation.signature 1 with
      | .error message => throwErrorAt stx message
      | .ok signature => pure signature
    pure (mergeLowered (.scalar result) (.bytes operation [value.term]) [value])
  | `(nlexpr| sha512($value)) => do
    let value ← lowerExpr programName callPrefix env value
    if let .composite type := value.type then
      return ← lowerFabDigest stx .sha512 type value
    let .scalar (.bytes length) := value.type
      | throwErrorAt stx "sha512 requires fixed bytes or a checked FAB payload"
    let operation := Noctium.Helpers.BytesOp.sha512 length
    let (_, result) ← match operation.signature 1 with
      | .error message => throwErrorAt stx message
      | .ok signature => pure signature
    pure (mergeLowered (.scalar result) (.bytes operation [value.term]) [value])
  | `(nlexpr| keccak256($value)) => do
    let value ← lowerExpr programName callPrefix env value
    if let .composite type := value.type then
      return ← lowerFabDigest stx .keccak256 type value
    let operation ← match value.type with
      | .scalar (.bytes length) => pure (Noctium.Helpers.BytesOp.keccak256 length)
      | .scalar .native => pure (Noctium.Helpers.BytesOp.fabDigest .keccak256
          (.tuple [.scalar .native]) [.native])
      | .scalar (.foreign (.point .secp256k1)) => pure .keccak256Secp256k1Point
      | .scalar (.foreign (.point _)) =>
        throwErrorAt stx "keccak256 point overload supports Secp256k1Point"
      | _ => throwErrorAt stx "keccak256 requires fixed bytes, Native, a checked FAB payload, or Secp256k1Point"
    if value.type == .scalar .native then
      liftM (rejectNominalFieldErasure stx "keccak256" value)
    let (_, result) ← match operation.signature 1 with
      | .error message => throwErrorAt stx message
      | .ok signature => pure signature
    pure (mergeLowered (.scalar result) (.bytes operation [value.term]) [value])
  | `(nlexpr| reverseBytes32($value)) =>
    lowerBytesOperation programName callPrefix env stx .reverseBytes32 [value]
  | `(nlexpr| reverseBytes($value)) => do
    let value ← lowerExpr programName callPrefix env value
    let .scalar (.bytes length) := value.type
      | throwErrorAt stx "reverseBytes requires a fixed byte-string value"
    let operation := Noctium.Helpers.BytesOp.reverseBytes length
    match operation.signature 1 with
    | .error message => throwErrorAt stx message
    | .ok _ => pure ()
    pure (mergeLowered (.scalar (.bytes length)) (.bytes operation [value.term]) [value])
  | `(nlexpr| sliceBytes($source, $start:num, $stop:num))
  | `(nlexpr| slice($source, $start:num, $stop:num)) => do
    let value ← lowerExpr programName callPrefix env source
    let first := start.getNat
    let limit := stop.getNat
    let length := limit - first
    let sequence := stx.raw.getKind == ``readableSequenceSlice
    if sequence then
      modify fun state => {state with requiresOutputViews := _root_.Bool.true}
    if let .scalar (.bytes width) := value.type then
      let operation := Noctium.Helpers.BytesOp.sliceBytes width first limit
      match operation.signature 1 with
      | .error message => throwErrorAt stx message
      | .ok _ => pure ()
      return {value with type := .scalar (.bytes length), term := .bytes operation [value.term]}
    unless sequence do throwErrorAt stx "sliceBytes requires a fixed byte-string value"
    let span ← liftM (spanValue stx)
    let (before, references, _) ← stageIterationValues callPrefix env span [value]
    let [reference] := references | throwErrorAt stx "sequence slice staging failed"
    let fields ← sequenceItems stx value.type reference first (some limit) value.nominalUIntFields
    if let .composite (.bytes _) := value.type then
      let segments ← fields.flatMapM (byteSegments stx _root_.Bool.false)
      let (_, term) := joinByteSegments segments
      return {value with type := .scalar (.bytes length), term, before}
    let payload := match value.type with
      | .composite (.vector _ element) => Types.CompositeType.vector length element
      | _ => .tuple (fields.map Lowered.layoutType)
    let term ← checkedSequenceTerm stx payload fields
    pure {value with
      type := .composite payload, term, before, nominalUIntFields := indexedNominalUIntFields fields}
  | `(nlexpr| concatBytes($left, $right)) => do
    let left ← lowerExpr programName callPrefix env left
    let right ← lowerExpr programName callPrefix env right
    let .scalar (.bytes leftLength) := left.type
      | throwErrorAt stx "concatBytes requires fixed byte-string values"
    let .scalar (.bytes rightLength) := right.type
      | throwErrorAt stx "concatBytes requires fixed byte-string values"
    let operation := Noctium.Helpers.BytesOp.concatBytes leftLength rightLength
    let (_, resultType) ← match operation.signature 2 with
      | .error message => throwErrorAt stx message
      | .ok signature => pure signature
    pure (mergeLowered (.scalar resultType) (.bytes operation [left.term, right.term]) [left, right])
  | `(nlexpr| degradeToNative($value)) =>
    lowerBytesOperation programName callPrefix env stx .degradeToNative [value]
  | `(nlexpr| upgradeFromNative($value)) => do
    let value ← lowerExpr programName callPrefix env value
    liftM (rejectNominalFieldErasure stx "upgradeFromNative" value)
    unless value.type == .scalar .native do throwErrorAt stx "upgradeFromNative requires Native"
    let bytes := Noctium.Helpers.Term.bytes (.toBytes32 .native) [value.term]
    let low := Noctium.Helpers.Term.bytes (.sliceBytes 32 0 31) [bytes]
    let high := Noctium.Helpers.Term.bytes (.bytesLiteral 1 [0]) []
    pure (mergeLowered (.scalar (.bytes 32)) (.bytes (.concatBytes 31 1) [low, high]) [value])
  | `(nlexpr| toBytes32($value)) => do
    let value ← lowerExpr programName callPrefix env value
    if value.type == .scalar .native then
      liftM (rejectNominalFieldErasure stx "toBytes32" value)
    let .scalar source := value.type | throwErrorAt stx "toBytes32 does not accept Unit"
    let operation := Noctium.Helpers.BytesOp.toBytes32 source
    match operation.signature 1 with
    | .error message => throwErrorAt stx message
    | .ok _ => pure ()
    pure (mergeLowered (.scalar (.bytes 32)) (.bytes operation [value.term]) [value])
  | `(nlexpr| serialize($value, $length:num)) => do
    let value ← lowerExpr programName callPrefix env value
    let (source, representation) ← match value.type with
      | .scalar source => pure (source, if value.nominalField.isSome || value.nominalUInt.isSome
          then .cast source value.term else value.term)
      | .composite (payload@(.enumeration _)) => do
        let members ← checkedFieldlessEnumMembers stx payload
        let maximum := members.length - 1
        pure (.uint maximum, .cast (.uint maximum) (.project value.term .enumTag))
      | _ => throwErrorAt stx "serialize requires a scalar, fixed bytes, or fieldless enum"
    let operation := Noctium.Helpers.BytesOp.serialize source length.getNat
    let (_, result) ← match operation.signature 1 with
      | .ok signature => pure signature
      | .error message => throwErrorAt stx message
    pure (mergeLowered (.scalar result) (.bytes operation [representation]) [value])
  | `(nlexpr| toBytes($sourceValue, $length:num)) => do
    let value ← lowerExpr programName callPrefix env sourceValue
    if value.type == .scalar .native then
      liftM (rejectNominalFieldErasure sourceValue "toBytes" value)
    let .scalar source := value.type
      | throwErrorAt stx "toBytes requires Native or UInt"
    let target ← match Noctium.Wire.numericBytesTarget source length.getNat with
      | .ok target => pure target
      | .error message => throwErrorAt stx message
    let operation := Noctium.Helpers.BytesOp.encode target length.getNat
    let (_, resultType) ← match operation.signature 1 with
      | .ok signature => pure signature
      | .error message => throwErrorAt stx message
    let encoded := if target == source then value.term else .cast target value.term
    let result := mergeLowered (.scalar resultType) (.bytes operation [encoded]) [value]
    pure {result with generatedValidity :=
      (if target == source then [] else [s!"checked byte fit {renderExpr stx}"]) ++
        result.generatedValidity |>.eraseDups}
  | `(nlexpr| deserialize($target:nltype, $value)) => do
    let sourceType ← readSourceScalarType target
    let target := sourceType.type
    let value ← lowerExpr programName callPrefix env value
    let .scalar (.bytes length) := value.type | throwErrorAt stx "deserialize requires fixed bytes"
    let operation := Noctium.Helpers.BytesOp.deserialize target length
    match operation.signature 1 with
    | .error message => throwErrorAt stx message
    | .ok _ => pure ()
    let decoded := Noctium.Helpers.Term.bytes operation [value.term]
    if sourceType.nominalField.isSome || sourceType.nominalUInt.isSome then
      modify fun state => {state with requiresOutputViews := _root_.Bool.true}
    let typed := match sourceType.nominalField, sourceType.nominalUInt with
      | some nominal, _ => Noctium.Helpers.Term.castNominalField nominal decoded
      | none, some nominal => Noctium.Helpers.Term.castNominalUInt nominal decoded
      | none, none => decoded
    let result := mergeLowered (.scalar target) typed [value]
    pure {result with
      nominalField := sourceType.nominalField
      nominalUInt := sourceType.nominalUInt
      generatedValidity := s!"checked wire decode {renderExpr stx}" :: result.generatedValidity}
  | `(nlexpr| deserialize(Payload $target:ident, $value)) => do
    let (codec, helper) ← selectedCodec target
    let members ← checkedFieldlessEnumMembers target codec.payload
    let value ← lowerExpr programName callPrefix env value
    let length := Wire.versionWidth + codec.frameBytes
    unless value.type == .scalar (.bytes length) do
      throwErrorAt stx s!"deserialize(Payload {target.getId}, ...) requires Bytes {length}"
    let frame := Helpers.Term.bytes (.deserialize (.bytes codec.frameBytes) length) [value.term]
    let result := mergeLowered (.composite codec.payload)
      (.call (helper ++ "Decode") [frame]) [value]
    modify fun state => {state with requiresOutputViews := _root_.Bool.true}
    pure {result with generatedValidity :=
      (s!"checked fieldless enum decode ({members.length} variants): {renderExpr stx}") ::
        result.generatedValidity}
  | `(nlexpr| fromBytes($target:nltype, $value)) => do
    let lowered ← lowerByteDecoding programName callPrefix env stx .fromBytes target value
    pure {lowered with generatedValidity :=
      s!"checked byte decode {renderExpr stx}" :: lowered.generatedValidity |>.eraseDups}
  | `(nlexpr| reduceBytes($target:nltype, $value)) =>
    lowerByteDecoding programName callPrefix env stx .reduceBytes target value
  | `(nlexpr| encode($name:ident, $value)) => do
    let (codec, helper) ← selectedCodec name
    let value ← lowerExpr programName callPrefix env value
    unless value.type == .composite codec.payload do
      throwErrorAt stx s!"encode requires the payload type of codec '{name.getId}'"
    pure (mergeLowered (.scalar (.bytes codec.frameBytes)) (.call (helper ++ "Encode") [value.term]) [value])
  | `(nlexpr| decode($name:ident, $value)) => do
    let (codec, helper) ← selectedCodec name
    let value ← lowerExpr programName callPrefix env value
    unless value.type == .scalar (.bytes codec.frameBytes) do
      throwErrorAt stx s!"decode requires Bytes {codec.frameBytes} for codec '{name.getId}'"
    let result := mergeLowered (.composite codec.payload) (.call (helper ++ "Decode") [value.term]) [value]
    pure {result with generatedValidity := s!"checked wire decode {renderExpr stx}" :: result.generatedValidity}
  | `(nlexpr| field($value, $name:ident)) =>
    lowerProjection stx (← lowerExpr programName callPrefix env value) (.field name.getId.toString)
  | `(nlexpr| elementAt($value, $index)) => do
    let value ← lowerExpr programName callPrefix env value
    if let `(nlexpr| $literal:num) := index then
      let offset := literal.getNat
      let projection ← match value.type with
        | .composite (.tuple _) => pure (Types.Projection.tupleIndex offset)
        | .composite (.vector _ _) => pure (.vectorIndex offset)
        | .composite (.bytes _) => pure (.byteIndex offset)
        | _ => throwErrorAt stx "elementAt requires an aggregate tuple, vector or byte string"
      return ← lowerProjection stx value projection
    let offset ← lowerExpr programName callPrefix env index
    let type ← match Helpers.indexResultType (← spanValue stx) value.type offset.type with
      | .ok type => pure type
      | .error diagnostic => throwErrorAt stx diagnostic.message
    let result := mergeLowered type (.index value.term offset.term) [value, offset]
    let result := {result with generatedValidity := s!"checked vector index {renderExpr index}" :: result.generatedValidity}
    if offset.before.isEmpty then return result
    -- Evaluate the vector before bindings introduced by the index expression.
    let next := (← get).nextLet
    modify fun state => {state with nextLet := state.nextLet + 1}
    let vector := s!"__noctium_index_vector_{next}"
    return { result with
      term := .index (.ref vector) offset.term
      before := value.before ++ [.bind vector value.type value.term] ++ offset.before}
  | `(nlexpr| enumTag($value)) =>
    lowerProjection stx (← lowerExpr programName callPrefix env value) .enumTag
  | `(nlexpr| enumMember($codecName:ident, $variantName:ident)) => do
    let (codec, _) ← selectedCodec codecName
    let members ← checkedFieldlessEnumMembers codecName codec.payload
    let some ordinal := members.findIdx? (· == variantName.getId.toString)
      | throwErrorAt variantName s!"unknown enum member '{variantName.getId}'"
    modify fun state => {state with requiresOutputViews := _root_.Bool.true}
    pure {type := .composite codec.payload, term := .composite codec.payload [.native ordinal]}
  | `(nlexpr| reduceToJubjubScalar($value)) =>
    lowerCurve programName callPrefix env stx .scalarFromNative [value]
  | `(nlexpr| jubjubScalarToNative($value)) =>
    lowerCurve programName callPrefix env stx .scalarToNative [value]
  | `(nlexpr| jubjubMulGenerator($value)) =>
    lowerCurve programName callPrefix env stx .mulGenerator [value]
  | `(nlexpr| jubjubMul($point, $scalar)) =>
    lowerCurve programName callPrefix env stx .mul [point, scalar]
  | `(nlexpr| jubjubAdd($left, $right)) =>
    lowerCurve programName callPrefix env stx .add [left, right]
  | `(nlexpr| jubjubNeg($point)) => lowerCurve programName callPrefix env stx .neg [point]
  | `(nlexpr| jubjubX($point)) => lowerCurve programName callPrefix env stx .x [point]
  | `(nlexpr| jubjubY($point)) => lowerCurve programName callPrefix env stx .y [point]
  | `(nlexpr| jubjubFromCoordinates($x, $y)) =>
    lowerCurve programName callPrefix env stx .fromCoordinates [x, y]
  | `(nlexpr| hashToCurve([$values,*])) => do
    let arguments := values.getElems.toList
    if arguments.length > Types.maxCryptoOperands then
      throwErrorAt stx s!"hashToCurve input count exceeds the maximum of {Types.maxCryptoOperands}"
    lowerCurve programName callPrefix env stx (.hashToCurve arguments.length) arguments
  | `(nlexpr| foreignNeg($value)) => lowerForeignUnary programName callPrefix env stx "neg" value
  | `(nlexpr| foreignInv($value)) => lowerForeignUnary programName callPrefix env stx "inv" value
  | `(nlexpr| curveMulGenerator($value)) =>
    lowerForeignUnary programName callPrefix env stx "mulGenerator" value
  | `(nlexpr| curveX($value)) => lowerForeignUnary programName callPrefix env stx "x" value
  | `(nlexpr| curveY($value)) => lowerForeignUnary programName callPrefix env stx "y" value
  | `(nlexpr| secp256k1EthereumAddress($source)) => do
    let key ← lowerExpr programName callPrefix env source
    let kind := Foreign.Kind.point .secp256k1
    unless key.type == .scalar (.foreign kind) do
      throwErrorAt source "secp256k1EthereumAddress requires a Secp256k1Point"
    let name ← freshIterationRef "ethereum-address-key"
    let point := Helpers.Term.ref name
    let identity := Helpers.Term.foreignConstant kind (Foreign.identityEncoding .secp256k1)
    let nonIdentity := Helpers.Term.eq (.eq point identity) (.bool _root_.Bool.false)
    let encode (coordinate : Foreign.UnaryOp) : Helpers.Term :=
      .bytes (.reverseBytes 32) [.bytes (.foreignToBytes (.base .secp256k1))
        [.curve (.foreignUnary coordinate) [point]]]
    let coordinates := Helpers.Term.bytes (.concatBytes 32 32) [encode (.x .secp256k1),
      encode (.y .secp256k1)]
    let span ← liftM (spanValue stx)
    pure { key with
      type := .scalar (.bytes 20)
      term := .bytes (.sliceBytes 32 12 32) [.bytes (.keccak256 64) [coordinates]]
      before := key.before ++ [.bind name key.type key.term, .assert (.at span nonIdentity)]
      generatedValidity := s!"non-identity key for {renderExpr stx}" :: key.generatedValidity }
  | `(nlexpr| secp256k1EcdsaVerify($digest, $r, $s, $key)) =>
    lowerEcdsa programName callPrefix env stx .secp256k1 digest r s key
  | `(nlexpr| secp256r1EcdsaVerify($digest, $r, $s, $key)) =>
    lowerEcdsa programName callPrefix env stx .secp256r1 digest r s key
  | `(nlexpr| jubjubSchnorrVerify([$messages,*], $announcement, $response, $key)) =>
    lowerJubjubSchnorr programName callPrefix env stx messages.getElems.toList
      announcement response key
  | `(nlexpr| ed25519Verify($message, $r, $s, $key)) =>
    lowerEd25519 programName callPrefix env stx message r s key
  | `(nlexpr| foreignAdd($left, $right)) =>
    lowerForeignBinary programName callPrefix env stx "add" left right
  | `(nlexpr| foreignSub($left, $right)) =>
    lowerForeignBinary programName callPrefix env stx "sub" left right
  | `(nlexpr| foreignMul($left, $right)) =>
    lowerForeignBinary programName callPrefix env stx "mul" left right
  | `(nlexpr| curveMul($point, $scalar)) =>
    lowerForeignBinary programName callPrefix env stx "ecMul" point scalar
  | `(nlexpr| curveFromCoordinates($x, $y)) =>
    lowerForeignBinary programName callPrefix env stx "fromCoordinates" x y
  | `(nlexpr| foreignToBytes($value)) => do
    let value ← lowerExpr programName callPrefix env value
    let .scalar (.foreign kind) := value.type
      | throwErrorAt stx "foreignToBytes requires a foreign value"
    let operation := Noctium.Helpers.BytesOp.foreignToBytes kind
    let (expected, result) ← match operation.signature 1 with
      | .ok signature => pure signature
      | .error message => throwErrorAt stx message
    unless expected == [.foreign kind] do throwErrorAt stx "foreignToBytes argument type mismatch"
    pure (mergeLowered (.scalar result) (.bytes operation [value.term]) [value])
  | `(nlexpr| invoke($function:ident, [$args:nlexpr,*])) => do
    let values ← args.getElems.toList.mapM (lowerExpr programName callPrefix env)
    let span ← liftM (spanValue stx)
    let program ← iterationProgram stx programName (values.flatMap (·.signatures))
    let signature ← match Helpers.resolveWithPartialTypes {} program 0 function.getId.toString
        (values.map fun value => some value.type) span (convertSequences := _root_.Bool.true) with
      | .ok signature => pure signature
      | .error diagnostic => throwErrorAt function diagnostic.message
    let (before, arguments, staged) ← lowerCallArguments stx callPrefix env values
      (signature.parameters.map signature.parameterType)
    let helperEnv := iterationEnvironment env staged (← get).iterationParameters
    let term := Helpers.Term.call signature.name arguments
    let type ← match Helpers.inferWithLimits {} program 0 helperEnv span term with
      | .ok value => pure value.ty
      | .error diagnostic => throwErrorAt function diagnostic.message
    for (value, parameter) in values.zip signature.parameters do
      unless value.nominalField == signature.nominalFieldParameters.lookup parameter.name do
        throwErrorAt stx "nominal Field helper arguments require the declared alias or an explicit cast"
    modify fun state => {state with iterationProgram := some program, requiresOutputViews := _root_.Bool.true}
    pure {mergeLowered type term values with before, nominalField := signature.nominalFieldResult}
  | `(nlexpr| witness $function:ident($args:nlexpr,*)) => do
    let signature ← liftM (witnessSignature function)
    let signatureName := signature.name
    validIdentity function signatureName
    unless signature.parameters.all (fun p => match p.type with
      | .unit | .scalar _ | .composite _ => _root_.Bool.true) do
      throwErrorAt function "witness callback parameters must use supported scalar or Payload types"
    unless args.getElems.size == signature.parameters.length do
      throwErrorAt stx s!"witness '{function.getId}' argument count does not match its declaration"
    let mut loweredArgs := []
    for (argument, parameter) in (args.getElems.toList.zip signature.parameters) do
      let value ← match parameter.type with
        | .scalar parameterTy => do
          let nominalUInt ← match parameter.sourceNominal with
            | none => pure none
            | some name => some <$> nominalUIntByName name
          let target := {
            type := parameterTy,
            nominalUInt,
            nominalField := parameter.sourceNominalField}
          let value ← match ← lowerExpectedIterationRef env (.scalar parameterTy) argument with
            | some value =>
              if nominalUInt.isSome then
                throwErrorAt argument "nominal UInt helper arguments cannot infer callback element identity"
              else if parameter.sourceNominalField.isSome then
                throwErrorAt argument "nominal Field helper arguments cannot infer callback element identity"
              else pure value
            | none => lowerTyped programName callPrefix env argument parameterTy
          coerceSourceType argument value target
        | .composite parameterType => do
          let value ← lowerExpr programName callPrefix env argument
            (some (.composite parameterType))
          let .composite source := value.type
            | throwErrorAt argument "witness callback aggregate argument must use the declared Payload codec"
          unless Helpers.sequenceSubtype source parameterType do
            throwErrorAt argument "witness callback aggregate argument must use the declared Payload codec"
          pure value
        | .unit => do
          let value ← lowerExpr programName callPrefix env argument
          unless value.type == .unit do
            throwErrorAt argument "witness callback argument type mismatch"
          pure value
      loweredArgs := loweredArgs ++ [value]
    let (before, arguments, _) ← lowerCallArguments stx callPrefix env loweredArgs
      (signature.parameters.map (·.type)) (allowDirect := _root_.Bool.true)
    let callNo ← get
    modify fun state => {state with nextCall := state.nextCall + 1}
    let site := s!"{programName}.call.{callPrefix}.{callNo.nextCall}"
    validIdentity stx site
    let term := .witnessCall site signatureName arguments
    let result := signature.result
    let resultNominal ← match signature.resultNominal with
      | none => pure none
      | some name => some <$> nominalUIntByName name
    pure
      { mergeLowered result term loweredArgs with
        before,
        nominalUInt := resultNominal,
        nominalField := signature.resultNominalField,
        signatures := uniqueWitnesses (signature :: loweredArgs.flatMap (·.signatures)),
        witnessNames := (signatureName :: loweredArgs.flatMap (·.witnessNames)).eraseDups,
        generatedValidity := (loweredArgs.flatMap (·.generatedValidity) ++
          [s!"typed witness reply: {signatureName}"]).eraseDups }
  | _ => throwErrorAt stx "unsupported readable witness expression"
where
  /-- Lower an operand of a known scalar type, so that a literal takes this type. -/
  lowerTyped (programName callPrefix : String) (env : SurfaceEnv) (source : TSyntax `nlexpr)
      (type : Ty) : ExprM Lowered := do
    if let `(nlexpr| $number:num) := source then
      if takesNumeral type then return ← numeralValue number type
    lowerExpr programName callPrefix env source

  lowerByteDecoding (programName callPrefix : String) (env : SurfaceEnv) (stx : Syntax)
      (decode : Ty → Nat → Noctium.Helpers.BytesOp) (target : TSyntax `nltype)
      (value : TSyntax `nlexpr) : ExprM Lowered := do
    let target ← readScalarTy target
    let value ← lowerExpr programName callPrefix env value
    let .scalar (.bytes length) := value.type
      | throwErrorAt stx "byte decoding requires a Bytes expression"
    let operation := decode target length
    if let .error message := operation.signature 1 then throwErrorAt stx message
    pure (mergeLowered (.scalar target) (.bytes operation [value.term]) [value])
  lowerBytesOperation (programName callPrefix : String) (env : SurfaceEnv) (stx : Syntax)
      (operation : Noctium.Helpers.BytesOp) (arguments : List (TSyntax `nlexpr)) : ExprM Lowered := do
    let (expected, result) ← match operation.signature arguments.length with
      | .ok signature => pure signature
      | .error message => throwErrorAt stx message
    unless arguments.length == expected.length do
      throwErrorAt stx s!"{operation.operationName} argument count mismatch"
    let values ← (arguments.zip expected).mapM fun (argument, type) =>
      lowerTyped programName callPrefix env argument type
    for (value, expectedType) in values.zip expected do
      if expectedType == .native then
        liftM (rejectNominalFieldErasure stx operation.operationName value)
      let .scalar actualType := value.type | throwErrorAt stx "byte operation argument cannot be Unit"
      unless actualType == expectedType do
        throwErrorAt stx s!"{operation.operationName} argument type mismatch"
    let term := Noctium.Helpers.Term.bytes operation (values.map (·.term))
    pure (mergeLowered (.scalar result) term values)

  lowerCurve (programName callPrefix : String) (env : SurfaceEnv) (stx : Syntax)
      (operation : Noctium.Helpers.CurveOp) (arguments : List (TSyntax `nlexpr)) : ExprM Lowered := do
    if let .hashToCurve arity := operation then
      if arity > Types.maxCryptoOperands then
        throwErrorAt stx s!"hashToCurve input count exceeds the maximum of {Types.maxCryptoOperands}"
      unless arity == arguments.length do
        throwErrorAt stx "hashToCurve argument count mismatch"
    let (expected, result) := operation.signature
    unless arguments.length == expected.length do
      throwErrorAt stx s!"{operation.operationName} argument count mismatch"
    let values ← (arguments.zip expected).mapM fun (argument, type) =>
      lowerTyped programName callPrefix env argument type
    for (value, expectedType) in values.zip expected do
      if expectedType == .native then
        liftM (rejectNominalFieldErasure stx operation.operationName value)
      let .scalar actualType := value.type | throwErrorAt stx "curve operation argument cannot be Unit"
      unless actualType == expectedType do
        throwErrorAt stx s!"{operation.operationName} argument type mismatch"
    let term := Noctium.Helpers.Term.curve operation (values.map (·.term))
    pure { mergeLowered (.scalar result) term values with
      generatedValidity := (values.flatMap (·.generatedValidity) ++
        if operation == .fromCoordinates then ["Jubjub point coordinate validation"] else []).eraseDups }

  lowerEcdsa (programName callPrefix : String) (env : SurfaceEnv) (stx : TSyntax `nlexpr)
      (curve : Foreign.Curve) (digest r s key : TSyntax `nlexpr) : ExprM Lowered := do
    let operand (source : TSyntax `nlexpr) (expected : Ty) : ExprM (Lowered × String) := do
      let value ← lowerExpr programName callPrefix env source
      if expected == .native then
        liftM (rejectNominalFieldErasure source "Jubjub Schnorr verification" value)
      unless value.type == .scalar expected do
        throwErrorAt source "ECDSA requires a Bytes32 digest and matching curve scalars and key"
      let name ← freshIterationRef "ecdsa-argument"
      pure (value, name)
    let (digest, digestName) ← operand digest (.bytes 32)
    let (r, rName) ← operand r (.foreign (.scalar curve))
    let (s, sName) ← operand s (.foreign (.scalar curve))
    let (key, keyName) ← operand key (.foreign (.point curve))
    let (checks, equation) ← match Crypto.readableEcdsaChecks curve digestName rName sName keyName with
      | .ok formula => pure formula
      | .error message => throwErrorAt stx message
    let span ← liftM (spanValue stx)
    let bindings := [(digest, digestName), (r, rName), (s, sName), (key, keyName)]
    let result := mergeLowered (.scalar .bool) equation (bindings.map Prod.fst)
    pure {result with
      before := (bindings.flatMap fun (value, name) =>
        value.before ++ [.bind name value.type value.term]) ++
        (checks.map fun check => .assert (.at span check))
      generatedValidity := s!"non-identity key for {renderExpr stx}" ::
        result.generatedValidity }

  lowerJubjubSchnorr (programName callPrefix : String) (env : SurfaceEnv) (stx : TSyntax `nlexpr)
      (messages : List (TSyntax `nlexpr)) (announcement response key : TSyntax `nlexpr) : ExprM Lowered := do
    unless messages.length ≤ maxSchnorrMessageFields do
      throwErrorAt stx s!"jubjubSchnorrVerify message exceeds {maxSchnorrMessageFields} Native fields"
    let operand (source : TSyntax `nlexpr) (expected : Ty) : ExprM (Lowered × String) := do
      let value ← lowerTyped programName callPrefix env source expected
      unless value.type == .scalar expected do
        throwErrorAt source "Jubjub Schnorr signature argument type mismatch"
      let name ← freshIterationRef s!"schnorr-argument-{callPrefix}"
      pure (value, name)
    let messages ← messages.mapM fun source => operand source .native
    let (announcement, announcementName) ← operand announcement .jubjubPoint
    let (response, responseName) ← operand response .jubjubScalar
    let (key, keyName) ← operand key .jubjubPoint
    -- Literals and immutable references already represent single evaluations.
    -- Stage effectful operands in source order without adding one binding per field.
    let staged := messages.map fun (value, name) =>
      match value.term with
      | .native number => (Expr.native number, value.before)
      | .ref reference => (Expr.ref (ty := .native) reference, value.before)
      | _ => (Expr.ref (ty := .native) name, value.before ++ [.bind name value.type value.term])
    let (checks, equation) ← match Crypto.readableJubjubSchnorrChecks
        (staged.map Prod.fst) announcementName responseName keyName with
      | .ok formula => pure formula
      | .error message => throwErrorAt stx message
    let span ← liftM (spanValue stx)
    let bindings := [(announcement, announcementName), (response, responseName), (key, keyName)]
    let result := mergeLowered (.scalar .bool) equation ((messages ++ bindings).map Prod.fst)
    pure {result with
      before := (staged.flatMap Prod.snd) ++ (bindings.flatMap fun (value, name) =>
        value.before ++ [.bind name value.type value.term]) ++
        (checks.map fun check => .assert (.at span check))
      generatedValidity := s!"non-identity Jubjub key for {renderExpr stx}" ::
        result.generatedValidity }

  lowerEd25519 (programName callPrefix : String) (env : SurfaceEnv) (stx : TSyntax `nlexpr)
      (message r s key : TSyntax `nlexpr) : ExprM Lowered := do
    let operand (source : TSyntax `nlexpr) (expected : Ty) : ExprM (Lowered × String) := do
      let value ← lowerTyped programName callPrefix env source expected
      unless value.type == .scalar expected do
        throwErrorAt source "Ed25519 signature argument type mismatch"
      let name ← freshIterationRef s!"ed25519-argument-{callPrefix}"
      pure (value, name)
    let messageValue ← lowerExpr programName callPrefix env message
    let .scalar (.bytes length) := messageValue.type
      | throwErrorAt message "ed25519Verify requires a Bytes message"
    unless length ≤ Crypto.maxEd25519MessageBytes do
      throwErrorAt stx s!"ed25519Verify message exceeds {Crypto.maxEd25519MessageBytes} bytes"
    let messageName ← freshIterationRef s!"ed25519-argument-{callPrefix}"
    let (r, rName) ← operand r (.foreign (.point .curve25519))
    let (s, sName) ← operand s (.foreign (.scalar .curve25519))
    let (key, keyName) ← operand key (.foreign (.point .curve25519))
    let (checks, equation) ← match Crypto.readableEd25519Checks length
        messageName rName sName keyName with
      | .ok formula => pure formula
      | .error error => throwErrorAt stx error
    let span ← liftM (spanValue stx)
    let bindings := [(messageValue, messageName), (r, rName), (s, sName), (key, keyName)]
    let result := mergeLowered (.scalar .bool) equation (bindings.map Prod.fst)
    pure {result with
      before := (bindings.flatMap fun (value, name) =>
        value.before ++ [.bind name value.type value.term]) ++
        (checks.map fun check => .assert (.at span check))
      generatedValidity := s!"non-identity Ed25519 key for {renderExpr stx}" ::
        result.generatedValidity }

  lowerForeignUnary (programName callPrefix : String) (env : SurfaceEnv) (stx : Syntax)
      (operationName : String) (valueStx : TSyntax `nlexpr) : ExprM Lowered := do
    let value ← lowerExpr programName callPrefix env valueStx
    let .scalar (.foreign kind) := value.type
      | throwErrorAt stx s!"{operationName} requires a foreign value"
    let operation ← match operationName with
      | "neg" => pure (Foreign.UnaryOp.neg kind)
      | "inv" =>
        match kind.fieldKind? with
        | some field => pure (Foreign.UnaryOp.inv field)
        | none => throwErrorAt stx "foreignInv does not accept points"
      | "mulGenerator" =>
        if let .scalar curve := kind then pure (Foreign.UnaryOp.mulGenerator curve)
        else throwErrorAt stx "curveMulGenerator requires a foreign scalar"
      | "x" =>
        if let .point curve := kind then pure (Foreign.UnaryOp.x curve)
        else throwErrorAt stx "curveX requires a foreign point"
      | "y" =>
        if let .point curve := kind then pure (Foreign.UnaryOp.y curve)
        else throwErrorAt stx "curveY requires a foreign point"
      | _ => throwErrorAt stx "unsupported foreign unary operation"
    finishForeignCurve stx (.foreignUnary operation) [value]

  lowerForeignBinary (programName callPrefix : String) (env : SurfaceEnv) (stx : Syntax)
      (operationName : String) (leftStx rightStx : TSyntax `nlexpr) : ExprM Lowered := do
    let left ← lowerExpr programName callPrefix env leftStx
    let right ← lowerExpr programName callPrefix env rightStx
    let .scalar (.foreign leftKind) := left.type
      | throwErrorAt stx s!"{operationName} requires foreign values"
    let .scalar (.foreign rightKind) := right.type
      | throwErrorAt stx s!"{operationName} requires foreign values"
    let operation ← match operationName with
      | "add" =>
        unless leftKind == rightKind do throwErrorAt stx "foreignAdd requires matching foreign types"
        pure (Foreign.BinaryOp.add leftKind)
      | "sub" =>
        unless leftKind == rightKind do throwErrorAt stx "foreignSub requires matching foreign types"
        pure (Foreign.BinaryOp.sub leftKind)
      | "mul" =>
        unless leftKind == rightKind do throwErrorAt stx "foreignMul requires matching foreign types"
        match leftKind.fieldKind? with
        | some field => pure (Foreign.BinaryOp.mul field)
        | none => throwErrorAt stx "foreignMul does not multiply points"
      | "ecMul" =>
        match leftKind, rightKind with
        | .point curve, .scalar otherCurve =>
          unless curve == otherCurve do throwErrorAt stx "curveMul requires a matching curve scalar"
          pure (Foreign.BinaryOp.ecMul curve)
        | _, _ => throwErrorAt stx "curveMul requires a foreign point and matching scalar"
      | "fromCoordinates" =>
        match leftKind, rightKind with
        | .base curve, .base otherCurve =>
          unless curve == otherCurve do throwErrorAt stx "curveFromCoordinates requires a matching curve family"
          pure (Foreign.BinaryOp.fromCoordinates curve)
        | _, _ => throwErrorAt stx "curveFromCoordinates requires two matching foreign base values"
      | _ => throwErrorAt stx "unsupported foreign binary operation"
    finishForeignCurve stx (.foreignBinary operation) [left, right]

  finishForeignCurve (stx : Syntax) (operation : Noctium.Helpers.CurveOp)
      (values : List Lowered) : ExprM Lowered := do
    let (expected, result) := operation.signature
    unless values.length == expected.length do
      throwErrorAt stx s!"{operation.operationName} argument count mismatch"
    for (value, expectedType) in values.zip expected do
      unless value.type == .scalar expectedType do
        throwErrorAt stx s!"{operation.operationName} argument type mismatch"
    let validity := match operation with
      | .foreignUnary (.inv _) => ["foreign inverse nonzero check"]
      | .foreignUnary (.x _) | .foreignUnary (.y _) => ["foreign point coordinate validity"]
      | .foreignBinary (.fromCoordinates _) => ["foreign point membership validation"]
      | _ => []
    let term := Noctium.Helpers.Term.curve operation (values.map (·.term))
    pure {mergeLowered (.scalar result) term values with
      generatedValidity := (values.flatMap (·.generatedValidity) ++ validity).eraseDups}

  lowerArithmetic (programName callPrefix : String) (env : SurfaceEnv) (stx : Syntax)
      (op : ScalarPolicy.Binary) (leftStx rightStx : TSyntax `nlexpr) : ExprM Lowered := do
    let leftValue ← lowerExpr programName callPrefix env leftStx
    let rightValue ← lowerExpr programName callPrefix env rightStx
    let left ← if rightValue.type == .scalar .native then besideType leftStx leftValue rightValue.type
      else pure leftValue
    let right ← if leftValue.type == .scalar .native then besideType rightStx rightValue leftValue.type
      else pure rightValue
    let .scalar leftTy := left.type | throwErrorAt stx "arithmetic does not accept Unit"
    let .scalar rightTy := right.type | throwErrorAt stx "arithmetic does not accept Unit"
    let result ← match ScalarPolicy.infer op leftTy.scalarKind rightTy.scalarKind with
      | .ok (.native) => pure .native
      | .ok (.uint maximum) => pure (.uint maximum)
      | .ok _ => throwErrorAt stx "unsupported scalar arithmetic result"
      | .error message => throwErrorAt stx message
    if left.nominalField.isSome || right.nominalField.isSome then
      unless left.nominalField == right.nominalField do
        throwErrorAt stx "nominal Field arithmetic requires matching nominal operands"
      let some nominalField := left.nominalField
        | throwErrorAt stx "nominal Field arithmetic requires matching nominal operands"
      unless leftTy == .native && rightTy == .native do
        throwErrorAt stx "nominal Field arithmetic operands do not match their field representation"
      return {
        type := .scalar .native
        term := .binary op left.term right.term
        nominalField := some nominalField
        before := left.before ++ right.before
        signatures := uniqueWitnesses (left.signatures ++ right.signatures)
        witnessNames := (left.witnessNames ++ right.witnessNames).eraseDups
        generatedValidity := (left.generatedValidity ++ right.generatedValidity).eraseDups
      }
    if left.nominalUInt.isSome || right.nominalUInt.isSome then
      unless left.nominalUInt == right.nominalUInt do
        throwErrorAt stx "nominal UInt arithmetic requires matching nominal operands"
      let some nominalUInt := left.nominalUInt
        | throwErrorAt stx "nominal UInt arithmetic requires matching nominal operands"
      unless leftTy == .uint nominalUInt.maximum && rightTy == .uint nominalUInt.maximum do
        throwErrorAt stx "nominal UInt arithmetic operands do not match their declared bound"
      let term := Noctium.Helpers.Term.cast (.uint nominalUInt.maximum)
        (.binary op left.term right.term)
      return {
        type := .scalar (.uint nominalUInt.maximum)
        term
        nominalUInt := some nominalUInt
        before := left.before ++ right.before
        signatures := uniqueWitnesses (left.signatures ++ right.signatures)
        witnessNames := (left.witnessNames ++ right.witnessNames).eraseDups
        generatedValidity := (left.generatedValidity ++ right.generatedValidity ++
          [s!"checked nominal UInt bound {nominalUInt.name}"] ++
          if op == .sub then ["unsigned subtraction underflow"] else []).eraseDups
      }
    let left ← match result with
      | .native => coerce stx left .native
      | .uint _ => pure left
      | _ => throwErrorAt stx "unsupported arithmetic result type"
    let right ← match result with
      | .native => coerce stx right .native
      | .uint _ => pure right
      | _ => throwErrorAt stx "unsupported arithmetic result type"
    let term := Noctium.Helpers.Term.binary op left.term right.term
    let underflow := match op, leftTy, rightTy with
      | .sub, .uint _, .uint _ => ["unsigned subtraction underflow"]
      | _, _, _ => []
    pure {
      type := .scalar result, term,
      before := left.before ++ right.before,
      signatures := uniqueWitnesses (left.signatures ++ right.signatures),
      witnessNames := (left.witnessNames ++ right.witnessNames).eraseDups,
      generatedValidity := (left.generatedValidity ++ right.generatedValidity ++ underflow).eraseDups
    }

private def authoringForeignCurveTerm : Foreign.Curve → CommandElabM (TSyntax `term)
  | .secp256k1 => `(Noctium.Foreign.Curve.secp256k1)
  | .secp256r1 => `(Noctium.Foreign.Curve.secp256r1)
  | .curve25519 => `(Noctium.Foreign.Curve.curve25519)

private def authoringForeignKindTerm : Foreign.Kind → CommandElabM (TSyntax `term)
  | .base curve => do
    let curve ← authoringForeignCurveTerm curve
    `(Noctium.Foreign.Kind.base $curve)
  | .scalar curve => do
    let curve ← authoringForeignCurveTerm curve
    `(Noctium.Foreign.Kind.scalar $curve)
  | .point curve => do
    let curve ← authoringForeignCurveTerm curve
    `(Noctium.Foreign.Kind.point $curve)

private def authoringForeignFieldKindTerm : Foreign.FieldKind → CommandElabM (TSyntax `term)
  | .base curve => do
    let curve ← authoringForeignCurveTerm curve
    `(Noctium.Foreign.FieldKind.base $curve)
  | .scalar curve => do
    let curve ← authoringForeignCurveTerm curve
    `(Noctium.Foreign.FieldKind.scalar $curve)

private def authoringForeignUnaryTerm : Foreign.UnaryOp → CommandElabM (TSyntax `term)
  | .neg kind => do
    let kind ← authoringForeignKindTerm kind
    `(Noctium.Foreign.UnaryOp.neg $kind)
  | .inv kind => do
    let kind ← authoringForeignFieldKindTerm kind
    `(Noctium.Foreign.UnaryOp.inv $kind)
  | .mulGenerator curve => do
    let curve ← authoringForeignCurveTerm curve
    `(Noctium.Foreign.UnaryOp.mulGenerator $curve)
  | .x curve => do
    let curve ← authoringForeignCurveTerm curve
    `(Noctium.Foreign.UnaryOp.x $curve)
  | .y curve => do
    let curve ← authoringForeignCurveTerm curve
    `(Noctium.Foreign.UnaryOp.y $curve)

private def authoringForeignBinaryTerm : Foreign.BinaryOp → CommandElabM (TSyntax `term)
  | .add kind => do
    let kind ← authoringForeignKindTerm kind
    `(Noctium.Foreign.BinaryOp.add $kind)
  | .sub kind => do
    let kind ← authoringForeignKindTerm kind
    `(Noctium.Foreign.BinaryOp.sub $kind)
  | .mul kind => do
    let kind ← authoringForeignFieldKindTerm kind
    `(Noctium.Foreign.BinaryOp.mul $kind)
  | .ecMul curve => do
    let curve ← authoringForeignCurveTerm curve
    `(Noctium.Foreign.BinaryOp.ecMul $curve)
  | .fromCoordinates curve => do
    let curve ← authoringForeignCurveTerm curve
    `(Noctium.Foreign.BinaryOp.fromCoordinates $curve)

private def nominalUIntTypeTerm (target : NominalUIntType) : CommandElabM (TSyntax `term) := do
  `(Noctium.NominalUIntType.mk $(stringTerm target.name) $(natTerm target.maximum))

private partial def termTerm : Noctium.Helpers.Term → CommandElabM (TSyntax `term)
  | .unit => `(Noctium.Helpers.Term.unit)
  | .native value => `(Noctium.Helpers.Term.native $(natTerm value))
  | .bool value => do
    let value ← if value then `(Bool.true) else `(Bool.false)
    `(Noctium.Helpers.Term.bool $value)
  | .uint maximum value => `(Noctium.Helpers.Term.uint $(natTerm maximum) $(natTerm value))
  | .opaqueBytesEmpty => `(Noctium.Helpers.Term.opaqueBytesEmpty)
  | .opaqueStringEmpty => `(Noctium.Helpers.Term.opaqueStringEmpty)
  | .ref name => `(Noctium.Helpers.Term.ref $(stringTerm name))
  | .binary op left right => do
    let op ← match op with
      | .add => `(Noctium.ScalarPolicy.Binary.add)
      | .sub => `(Noctium.ScalarPolicy.Binary.sub)
      | .mul => `(Noctium.ScalarPolicy.Binary.mul)
    `(Noctium.Helpers.Term.binary $op $(← termTerm left) $(← termTerm right))
  | .boolAnd left right => do
    `(Noctium.Helpers.Term.boolAnd $(← termTerm left) $(← termTerm right))
  | .boolOr left right => do
    `(Noctium.Helpers.Term.boolOr $(← termTerm left) $(← termTerm right))
  | .boolXor left right => do
    `(Noctium.Helpers.Term.boolXor $(← termTerm left) $(← termTerm right))
  | .foreignConstant kind encoding => do
    let kind ← match kind with
      | .base .secp256k1 => `(Noctium.Foreign.Kind.base Noctium.Foreign.Curve.secp256k1)
      | .scalar .secp256k1 => `(Noctium.Foreign.Kind.scalar Noctium.Foreign.Curve.secp256k1)
      | .point .secp256k1 => `(Noctium.Foreign.Kind.point Noctium.Foreign.Curve.secp256k1)
      | .base .secp256r1 => `(Noctium.Foreign.Kind.base Noctium.Foreign.Curve.secp256r1)
      | .scalar .secp256r1 => `(Noctium.Foreign.Kind.scalar Noctium.Foreign.Curve.secp256r1)
      | .point .secp256r1 => `(Noctium.Foreign.Kind.point Noctium.Foreign.Curve.secp256r1)
      | .base .curve25519 => `(Noctium.Foreign.Kind.base Noctium.Foreign.Curve.curve25519)
      | .scalar .curve25519 => `(Noctium.Foreign.Kind.scalar Noctium.Foreign.Curve.curve25519)
      | .point .curve25519 => `(Noctium.Foreign.Kind.point Noctium.Foreign.Curve.curve25519)
    let encoding := encoding.map natTerm |>.toArray
    `(Noctium.Helpers.Term.foreignConstant $kind [$encoding,*])
  | .eq left right => do `(Noctium.Helpers.Term.eq $(← termTerm left) $(← termTerm right))
  | .cast ty value => do `(Noctium.Helpers.Term.cast $(← tyTerm ty) $(← termTerm value))
  | .castNominalUInt target value => do
    let target ← nominalUIntTypeTerm target
    `(Noctium.Helpers.Term.castNominalUInt $target $(← termTerm value))
  | .castNominalField target value => do
    `(Noctium.Helpers.Term.castNominalField $(stringTerm target) $(← termTerm value))
  | .disclose span value => do
    let span ← quoteSpan span
    `(Noctium.Helpers.Term.disclose $span $(← termTerm value))
  | .ite condition yes no => do
    `(Noctium.Helpers.Term.ite $(← termTerm condition) $(← termTerm yes) $(← termTerm no))
  | .andThen left right => do
    `(Noctium.Helpers.Term.andThen $(← termTerm left) $(← termTerm right))
  | .orElse left right => do
    `(Noctium.Helpers.Term.orElse $(← termTerm left) $(← termTerm right))
  | .select condition yes no => do
    `(Noctium.Helpers.Term.select $(← termTerm condition) $(← termTerm yes) $(← termTerm no))
  | .witnessCall site name args => do
    let args ← args.mapM termTerm
    let args := args.toArray
    `(Noctium.Helpers.Term.witnessCall $(stringTerm site) $(stringTerm name) [$args,*])
  | .call name args => do
    let args := (← args.mapM termTerm).toArray
    `(Noctium.Helpers.Term.call $(stringTerm name) [$args,*])
  | .poseidon2 domain left right => do
    `(Noctium.Helpers.Term.poseidon2 $(natTerm domain) $(← termTerm left) $(← termTerm right))
  | .curve operation arguments => do
    let operation ← match operation with
      | .scalarFromNative => `(Noctium.Helpers.CurveOp.scalarFromNative)
      | .scalarToNative => `(Noctium.Helpers.CurveOp.scalarToNative)
      | .mulGenerator => `(Noctium.Helpers.CurveOp.mulGenerator)
      | .mul => `(Noctium.Helpers.CurveOp.mul)
      | .add => `(Noctium.Helpers.CurveOp.add)
      | .neg => `(Noctium.Helpers.CurveOp.neg)
      | .x => `(Noctium.Helpers.CurveOp.x)
      | .y => `(Noctium.Helpers.CurveOp.y)
      | .fromCoordinates => `(Noctium.Helpers.CurveOp.fromCoordinates)
      | .hashToCurve arity => `(Noctium.Helpers.CurveOp.hashToCurve $(natTerm arity))
      | .foreignUnary foreignOperation => do
        let operation ← authoringForeignUnaryTerm foreignOperation
        `(Noctium.Helpers.CurveOp.foreignUnary $operation)
      | .foreignBinary foreignOperation => do
        let operation ← authoringForeignBinaryTerm foreignOperation
        `(Noctium.Helpers.CurveOp.foreignBinary $operation)
      | .foreignEncodedField kind index => do
        let kind ← authoringForeignKindTerm kind
        `(Noctium.Helpers.CurveOp.foreignEncodedField $kind $(natTerm index))
    let arguments ← arguments.mapM termTerm
    let arguments := arguments.toArray
    `(Noctium.Helpers.Term.curve $operation [$arguments,*])
  | .bytes operation arguments => do
    let operation ← match operation with
      | .persistentHash32 => `(Noctium.Helpers.BytesOp.persistentHash32)
      | .persistentHashVector32 => `(Noctium.Helpers.BytesOp.persistentHashVector32)
      | .persistentHashNative => `(Noctium.Helpers.BytesOp.persistentHashNative)
      | .persistentHashNativeVector => `(Noctium.Helpers.BytesOp.persistentHashNativeVector)
      | .transientHashNativeVector => `(Noctium.Helpers.BytesOp.transientHashNativeVector)
      | .jubjubSchnorrChallenge => `(Noctium.Helpers.BytesOp.jubjubSchnorrChallenge)
      | .persistentHashPoint => `(Noctium.Helpers.BytesOp.persistentHashPoint)
      | .sha256 length => `(Noctium.Helpers.BytesOp.sha256 $(natTerm length))
      | .sha512 length => `(Noctium.Helpers.BytesOp.sha512 $(natTerm length))
      | .keccak256 length => `(Noctium.Helpers.BytesOp.keccak256 $(natTerm length))
      | .keccak256Secp256k1Point => `(Noctium.Helpers.BytesOp.keccak256Secp256k1Point)
      | .fabDigest algorithm type parameters => do
        let algorithm ← match algorithm with
          | .persistentHash => `(Noctium.Helpers.FabDigest.persistentHash)
          | .sha512 => `(Noctium.Helpers.FabDigest.sha512)
          | .keccak256 => `(Noctium.Helpers.FabDigest.keccak256)
        let parameters ← parameters.toArray.mapM tyTerm
        `(Noctium.Helpers.BytesOp.fabDigest $algorithm $(← compositeTypeTerm type) [$parameters,*])
      | .fabHashToCurve type parameters => do
        let parameters ← parameters.toArray.mapM tyTerm
        `(Noctium.Helpers.BytesOp.fabHashToCurve $(← compositeTypeTerm type) [$parameters,*])
      | .reverseBytes32 => `(Noctium.Helpers.BytesOp.reverseBytes32)
      | .reverseBytes length => `(Noctium.Helpers.BytesOp.reverseBytes $(natTerm length))
      | .sliceBytes length start stop =>
        `(Noctium.Helpers.BytesOp.sliceBytes $(natTerm length) $(natTerm start) $(natTerm stop))
      | .concatBytes leftLength rightLength =>
        `(Noctium.Helpers.BytesOp.concatBytes $(natTerm leftLength) $(natTerm rightLength))
      | .foreignToBytes kind => do
        let kind ← authoringForeignKindTerm kind
        `(Noctium.Helpers.BytesOp.foreignToBytes $kind)
      | .degradeToNative => `(Noctium.Helpers.BytesOp.degradeToNative)
      | .toBytes32 source => `(Noctium.Helpers.BytesOp.toBytes32 $(← tyTerm source))
      | .encode source length =>
        `(Noctium.Helpers.BytesOp.encode $(← tyTerm source) $(natTerm length))
      | .decode target length =>
        `(Noctium.Helpers.BytesOp.decode $(← tyTerm target) $(natTerm length))
      | .serialize source length =>
        `(Noctium.Helpers.BytesOp.serialize $(← tyTerm source) $(natTerm length))
      | .deserialize target length =>
        `(Noctium.Helpers.BytesOp.deserialize $(← tyTerm target) $(natTerm length))
      | .fromBytes target length =>
        `(Noctium.Helpers.BytesOp.fromBytes $(← tyTerm target) $(natTerm length))
      | .reduceBytes target length =>
        `(Noctium.Helpers.BytesOp.reduceBytes $(← tyTerm target) $(natTerm length))
      | .bytesLiteral length values => do
        let values := values.map natTerm |>.toArray
        `(Noctium.Helpers.BytesOp.bytesLiteral $(natTerm length) [$values,*])
    let arguments ← arguments.mapM termTerm
    let arguments := arguments.toArray
    `(Noctium.Helpers.Term.bytes $operation [$arguments,*])
  | .bytes32Literal values => do
    let values := values.map natTerm |>.toArray
    `(Noctium.Helpers.Term.bytes32Literal [$values,*])
  | .bytesAt value index => do
    `(Noctium.Helpers.Term.bytesAt $(← termTerm value) $(natTerm index))
  | .composite type leaves => do
    let type ← compositeTypeTerm type
    let leaves ← leaves.mapM termTerm
    let leaves := leaves.toArray
    `(Noctium.Helpers.Term.composite $type [$leaves,*])
  | .project value projection => do
    let projection ← match projection with
      | .field name => `(Noctium.Types.Projection.field $(stringTerm name))
      | .tupleIndex index => `(Noctium.Types.Projection.tupleIndex $(natTerm index))
      | .vectorIndex index => `(Noctium.Types.Projection.vectorIndex $(natTerm index))
      | .byteIndex index => `(Noctium.Types.Projection.byteIndex $(natTerm index))
      | .enumTag => `(Noctium.Types.Projection.enumTag)
      | .enumField variant name =>
        `(Noctium.Types.Projection.enumField $(stringTerm variant) $(stringTerm name))
    `(Noctium.Helpers.Term.project $(← termTerm value) $projection)
  | .index value index => do
    `(Noctium.Helpers.Term.index $(← termTerm value) $(← termTerm index))
  | .at span value => do
    let span ← quoteSpan span
    `(Noctium.Helpers.Term.at $span $(← termTerm value))
  | _ => throwError "unsupported generated helper term"

private partial def statementTerm : Statement → CommandElabM (TSyntax `term)
  | .bind name type value => do
    `(Noctium.Helpers.Statement.bind $(stringTerm name) $(← resultTypeTerm type) $(← termTerm value))
  | .evaluate value => do `(Noctium.Helpers.Statement.evaluate $(← termTerm value))
  | .assert value => do `(Noctium.Helpers.Statement.assert $(← termTerm value))
  | .return value => do
    let value ← match value with
      | none => `(none)
      | some value => `(some $(← termTerm value))
    `(Noctium.Helpers.Statement.«return» $value)
  | .stage capability key type value => do
    `(Noctium.Helpers.Statement.stage $(stringTerm capability) $(stringTerm key)
      $(← resultTypeTerm type) $(← termTerm value))
  | .readCell .. => throwError "readable witness source does not support ledger cell reads"
  | .writeCell .. => throwError "readable witness source does not support ledger cell writes"
  | .readMap .. | .readMember .. =>
    throwError "readable witness source does not support ledger map reads"
  | .writeMap .. => throwError "readable witness source does not support ledger map writes"
  | .emitEvent .. => throwError "readable witness source does not support ledger events"
  | .claimShielded .. => throwError "readable witness source does not support shielded claims"
  | .claimContractCall address entryPointHash commitment => do
    `(Noctium.Helpers.Statement.claimContractCall $(← termTerm address)
      $(← termTerm entryPointHash) $(← termTerm commitment))
  | .branch condition yes no => do
    let yes ← yes.toArray.mapM statementTerm
    let no ← no.toArray.mapM statementTerm
    `(Noctium.Helpers.Statement.branch $(← termTerm condition) [$yes,*] [$no,*])
  | .forRange index start stop body => do
    let body ← body.toArray.mapM statementTerm
    `(Noctium.Helpers.Statement.forRange $(stringTerm index) $(natTerm start) $(natTerm stop)
      [$body,*])

private def inputTerm (name : String) (ty : Ty) (visibility : Noctium.Visibility)
    (span : SourceSpan) : CommandElabM (TSyntax `term) := do
  let visibility ← if visibility == .public then `(Noctium.Visibility.public)
    else `(Noctium.Visibility.private)
  let span ← quoteSpan span
  let ty ← tyTerm ty
  `(Noctium.Input.mk $(stringTerm name) $ty $visibility $span)

private def observationTerm (metadata : ObservationMetadata) : CommandElabM (TSyntax `term) := do
  let inputs ← metadata.inputs.mapM fun input => do
    let visibility ← if input.visibility == .public then `(Noctium.Visibility.public)
      else `(Noctium.Visibility.private)
    `(Noctium.Authoring.ObservationInput.mk $(stringTerm input.name) $(stringTerm input.type) $visibility)
  let inputs := inputs.toArray
  let list (values : List String) := (values.map stringTerm).toArray
  let entryText := stringTerm metadata.entryName
  let reads := list metadata.privateReads
  let stages := list metadata.privateStages
  let witnesses := list metadata.witnessNames
  let proves := list metadata.authoredProves
  let releases := list metadata.explicitReleases
  let validity := list metadata.generatedValidity
  let assertionDiagnostics ← metadata.assertionDiagnostics.mapM fun diagnostic => do
    let span ← quoteSpan diagnostic.span
    `(Noctium.Authoring.AuthoredAssertionDiagnostic.mk $span $(stringTerm diagnostic.message))
  let assertionDiagnostics := assertionDiagnostics.toArray
  `(Noctium.Authoring.ObservationMetadata.mk $entryText [$inputs,*] [$reads,*] [$stages,*]
    [$witnesses,*] [$proves,*] [$releases,*] [$validity,*] [$assertionDiagnostics,*])

@[command_elab noctiumPrivateStateCommand] unsafe def elabPrivateState : CommandElab := fun stx => do
  match stx with
  | `(noctium_private_state $name:ident where $fields:noctium_private_field* end) => do
    let schemaName ← lowerSchemaName name
    let mut fieldValues : List PrivateStateField := []
    for fieldStx in fields do
      match fieldStx with
      | `(noctium_private_field| cell $field:ident : $type:noctium_witness_input_type) => do
        let (result, codec, resultNominal, resultNominalField) ← match type with
          | `(noctium_witness_input_type| $scalar:nltype) => do
            let sourceType ← readSourceScalarType scalar
            pure (ResultType.scalar sourceType.type, none,
              sourceType.nominalUInt.map (·.name), sourceType.nominalField)
          | `(noctium_witness_input_type| Payload $name:ident) => do
            let constant ← liftCoreM <| resolveGlobalConstNoOverload name
            let codec ← Evaluation.evalComplete Helpers.Wire.Codec ``Helpers.Wire.Codec constant
            let result := if codec.payload == .unit then .unit else .composite codec.payload
            pure (result, some constant, none, none)
          | _ => throwErrorAt type "unsupported private-state cell type"
        let key := "noctium/" ++ schemaName ++ "/" ++ field.getId.toString
        let capability := "private_state:" ++ schemaName
        let signatureName := "private_state.read." ++ schemaName ++ "." ++ field.getId.toString ++ ".v1"
        let operation := "private_state.read.v1"
        validIdentity field signatureName
        validIdentity field capability
        let fieldSpan ← spanValue fieldStx
        let signature : WitnessSignature :=
          { name := signatureName,
            operation := operation,
            capability := capability,
            privateKey := some key,
            result,
            resultNominal,
            resultNominalField,
            span := fieldSpan }
        fieldValues := fieldValues ++ [PrivateStateField.mk
          field.getId.toString key capability signature codec]
      | _ => throwErrorAt fieldStx "unsupported private-state field"
    let fields := fieldValues
    if !uniqueStrings (fields.map (·.name)) then throwErrorAt name "duplicate private-state field"
    let fullName := (← getCurrNamespace) ++ name.getId
    let generated := generatedName fullName "__privateStateSchema"
    let generatedSyntaxName := generatedName name.getId "__privateStateSchema"
    if (← getEnv).contains generated then throwErrorAt name "private-state schema descriptor already exists"
    let schemaTerm ← do
      let fieldTerms ← fields.mapM quoteField
      let fieldTerms := fieldTerms.toArray
      `(Noctium.Authoring.PrivateStateSchema.mk $(stringTerm schemaName) [$fieldTerms,*])
    elabCommand (← `(def $(mkIdent generatedSyntaxName) : Noctium.Authoring.PrivateStateSchema := $schemaTerm))
    modifyEnv fun env => noctiumPrivateStateRegistry.addEntry env
      {name := schemaName, fields := fields}
  | _ => throwUnsupportedSyntax

@[command_elab noctiumWitnessDeclarationCommand] unsafe def elabWitnessDeclaration : CommandElab := fun stx => do
  match stx with
  | `(noctium_witness $name:ident ($params:noctium_witness_parameter,*) : $result:noctium_witness_result) => do
    let fullName := ((← getCurrNamespace) ++ name.getId).toString
    let signatureName := fullName
    let operation := "noctium.witness." ++ fullName ++ ".v1"
    let capability := fullName
    validIdentity name signatureName
    validIdentity name operation
    validIdentity name capability
    let mut parameters : List WitnessParameter := []
    let mut parameterCodecs : List WitnessParameterCodec := []
    for parameterStx in params.getElems do
      match parameterStx with
      | `(noctium_witness_parameter| $parameter:ident : $type:nltype) => do
        if let some unitName := nominalUIntTypeIdentifier type then
          if unitName.getId == `Unit then
            parameters := parameters ++ [{name := parameter.getId.toString, type := .unit}]
          else
            let sourceType ← readSourceScalarType type
            parameters := parameters ++ [{
              name := parameter.getId.toString,
              type := .scalar sourceType.type,
              sourceNominal := sourceType.nominalUInt.map (·.name),
              sourceNominalField := sourceType.nominalField
            }]
        else
          let sourceType ← readSourceScalarType type
          parameters := parameters ++ [{
            name := parameter.getId.toString,
            type := .scalar sourceType.type,
            sourceNominal := sourceType.nominalUInt.map (·.name),
            sourceNominalField := sourceType.nominalField
          }]
      | `(noctium_witness_parameter| $parameter:ident : Payload $codecName:ident) => do
        let source ← liftCoreM <| resolveGlobalConstNoOverload codecName
        let codec ← Evaluation.evalComplete Helpers.Wire.Codec ``Helpers.Wire.Codec source
        match codec.payload with
        | .unit | .scalar _ =>
          throwErrorAt codecName "witness callback Payload parameters must use an aggregate"
        | _ => pure ()
        let compiled ← match Types.compileType codec.composites codec.payload with
          | .ok value => pure value
          | .error diagnostic => throwErrorAt codecName diagnostic.message
        let _ ← match Helpers.Wire.declarations compiled
            (fullName ++ ".parameter." ++ parameter.getId.toString) codec.frameBytes ⟨0, 1⟩ ⟨0, 2⟩ with
          | .ok declarations => pure declarations
          | .error message => throwErrorAt codecName message
        let parameterName := parameter.getId.toString
        parameters := parameters ++ [{name := parameterName, type := .composite codec.payload}]
        parameterCodecs := parameterCodecs ++ [{signatureName := fullName, parameterName, codec := source}]
      | _ => throwErrorAt parameterStx "unsupported witness parameter"
    let parameterNames := parameters.map (·.name)
    unless uniqueStrings parameterNames do throwErrorAt name "duplicate witness parameter"
    let mut resultCodec : Option Name := none
    let mut resultNominal : Option String := none
    let mut resultNominalField : Option String := none
    let result ← match result with
      | `(noctium_witness_result| $type:nltype) => do
        if let some name := nominalUIntTypeIdentifier type then
          if name.getId == `Unit then pure .unit
          else do
            let sourceType ← readSourceScalarType type
            resultNominal := sourceType.nominalUInt.map (·.name)
            resultNominalField := sourceType.nominalField
            pure (.scalar sourceType.type)
        else do
          let sourceType ← readSourceScalarType type
          resultNominal := sourceType.nominalUInt.map (·.name)
          resultNominalField := sourceType.nominalField
          pure (.scalar sourceType.type)
      | `(noctium_witness_result| Payload $codecName:ident) => do
        let source ← liftCoreM <| resolveGlobalConstNoOverload codecName
        let codec ← Evaluation.evalComplete Helpers.Wire.Codec ``Helpers.Wire.Codec source
        let compiled ← match Types.compileType codec.composites codec.payload with
          | .ok value => pure value
          | .error diagnostic => throwErrorAt codecName diagnostic.message
        let _ ← match Helpers.Wire.declarations compiled
            (fullName ++ ".result") codec.frameBytes ⟨0, 1⟩ ⟨0, 2⟩ with
          | .ok declarations => pure declarations
          | .error message => throwErrorAt codecName message
        resultCodec := some source
        pure (.composite codec.payload)
      | _ => throwErrorAt result "unsupported witness result"
    let signatureSpan ← spanValue name
    let signature : WitnessSignature :=
      { name := signatureName,
        operation := operation,
        capability := capability,
        parameters := parameters,
        result := result,
        resultNominal := resultNominal,
        resultNominalField := resultNominalField,
        span := signatureSpan }
    let generated := generatedName ((← getCurrNamespace) ++ name.getId) "__witnessSignature"
    let generatedSyntaxName := generatedName name.getId "__witnessSignature"
    if (← getEnv).contains generated then throwErrorAt name "witness signature already exists"
    let signatureTerm ← quoteSignature signature
    elabCommand (← `(def $(mkIdent generatedSyntaxName) : Noctium.Helpers.WitnessSignature := $signatureTerm))
    modifyEnv fun env => noctiumWitnessSignatureRegistry.addEntry env signature
    for parameterCodec in parameterCodecs do
      modifyEnv fun env => noctiumWitnessParameterCodecRegistry.addEntry env parameterCodec
    if let some codec := resultCodec then
      modifyEnv fun env => noctiumWitnessResultCodecRegistry.addEntry env
        {signatureName, codec}
  | _ => throwUnsupportedSyntax

private def collectExpressionMetadata (metadata : ObservationMetadata) (stx : TSyntax `nlexpr) :
    ObservationMetadata :=
  { metadata with
    explicitReleases := (metadata.explicitReleases ++ disclosedValues stx).eraseDups,
    authoredProves := (metadata.authoredProves ++ inlineAssertions stx).eraseDups }

private structure ReadableBody where
  env : SurfaceEnv := []
  statements : List Statement := []
  witnesses : List WitnessSignature := []
  observation : ObservationMetadata
  composites : Types.CompositeEnv := {}
  logicalAliases : List LogicalAliasBinding := []
  scopeBindings : List String := []
  nextLet : Nat := 0
  helperProgram : Option Helpers.Program := none
  requiresOutputViews : _root_.Bool := _root_.Bool.false
  iterationParameters : List IterationParameter := []
  shapeOnlyRefs : List String := []
  deriving Inhabited

private def ReadableBody.lower (body : ReadableBody) (programName path : String)
    (exprState : AuthoringExprState) (source : TSyntax `nlexpr)
    (expected : Option ResultType := none) (allowShapeOnly : _root_.Bool := _root_.Bool.false) :
    CommandElabM (Lowered × ReadableBody) := do
  let action : ExprM Lowered := do
    match expected with
    | some type =>
      match ← lowerExpectedIterationRef body.env type source with
      | some value => pure value
      | none => do
        let lowered ← lowerExpr programName ("s" ++ path) body.env source (some type)
        if let (.composite actual, .composite target) := (lowered.type, type) then
          if Helpers.sequenceSubtype actual target then
            return ← coerceAggregate ("s" ++ path) body.env source lowered target
        pure lowered
    | none => lowerExpr programName ("s" ++ path) body.env source (allowShapeOnly := allowShapeOnly)
  let (value, state) ← action.run
    {exprState with
      composites := body.composites
      iterationProgram := body.helperProgram
      iterationWitnesses := body.witnesses
      requiresOutputViews := body.requiresOutputViews
      nextLet := body.nextLet
      iterationParameters := body.iterationParameters
      shapeOnlyRefs := body.shapeOnlyRefs}
  pure (value, {body with
    composites := state.composites
    nextLet := state.nextLet
    helperProgram := state.iterationProgram
    requiresOutputViews := state.requiresOutputViews
    iterationParameters := state.iterationParameters})

private def ReadableBody.observe (body : ReadableBody) (value : Lowered)
    (sources : List (TSyntax `nlexpr)) (extraValidity : List String := [])
    (typedReplies : _root_.Bool := _root_.Bool.true) : ReadableBody :=
  let observation := sources.foldl collectExpressionMetadata body.observation
  let replies := if typedReplies then
    value.witnessNames.map fun name => s!"typed witness reply: {name}"
    else []
  {body with
    witnesses := uniqueWitnesses (body.witnesses ++ value.signatures)
    observation := {observation with
      witnessNames := (observation.witnessNames ++ value.witnessNames).eraseDups
      generatedValidity :=
        (observation.generatedValidity ++ value.generatedValidity ++ extraValidity ++ replies).eraseDups}}

private def readableAliasSource (value : Lowered) (source : TSyntax `nlexpr) : LogicalAliasSource :=
  match value.term with
  | .witnessCall site .. | .at _ (.witnessCall site ..) => .call site
  | _ => .expression source

private def lookupPrivateField (fieldPath : TSyntax `ident) : CommandElabM PrivateStateField := do
  let (schemaName, fieldName) ← splitSchemaField fieldPath
  let schema ← privateStateSchema schemaName fieldPath
  let some field := schema.fields.find? (·.name == fieldName)
    | throwErrorAt fieldPath "schema '{schema.name}' has no field '{fieldName}'"
  pure field

private def checkPrivateFieldCodec (fieldPath : TSyntax `ident) (field : PrivateStateField)
    (codecTerms : Array (TSyntax `term)) : CommandElabM Unit := do
  if let some codec := field.codec then
    unless codecTerms.any (·.raw.getId == codec) do
      throwErrorAt fieldPath s!"add codec '{privateToUserName codec}' to the circuit's using clause"

private abbrev PatternNominals := Option NominalUIntType × List (List String × NominalUIntType)
private abbrev PatternBinding :=
  TSyntax `ident × ResultType × (Helpers.Term → Helpers.Term) × PatternNominals

private structure ScopedPatternBinding where
  id : TSyntax `ident
  internalName : String
  type : ResultType
  project : Helpers.Term → Helpers.Term

private def bindReadableName (body : ReadableBody) (id : TSyntax `ident) :
    CommandElabM (ReadableBody × String) := do
  let name := id.getId.toString
  if body.scopeBindings.contains name then
    throwErrorAt id s!"duplicate readable witness value '{name}'"
  let shadowed := body.env.any (·.1 == name)
  let internalName := if shadowed then s!"__noctium:branch-shadow:{body.nextLet}" else name
  pure ({body with
    scopeBindings := body.scopeBindings ++ [name]
    nextLet := if shadowed then body.nextLet + 1 else body.nextLet}, internalName)

private partial def patternBindings (composites : Types.CompositeEnv)
    (pattern : TSyntax `noctium_bind_pattern) (type : ResultType)
    (select : Helpers.Term → Helpers.Term) (nominals : PatternNominals := (none, [])) :
    CommandElabM (List PatternBinding) := do
  match pattern with
  | `(noctium_bind_pattern| $id:ident) => pure [(id, type, select, nominals)]
  | `(noctium_bind_pattern| _) => pure []
  | `(noctium_bind_pattern| [$items,*]) => do
    match type with
    | .composite (.vector length _) | .composite (.bytes length) | .scalar (.bytes length) =>
      unless length == items.getElems.size do
        throwErrorAt pattern s!"positional pattern requires {length} positions"
    | _ => pure ()
    let (types, project) : List Types.CompositeType × (Nat → Helpers.Term → Helpers.Term) ←
      match type with
      | .unit => pure ([], fun _ value => value)
      | .composite (.tuple types) => pure (types, fun index value => .project value (.tupleIndex index))
      | .composite (.vector length type) =>
        pure (List.replicate length type, fun index value => .project value (.vectorIndex index))
      | .composite (.bytes length) =>
        pure (List.replicate length (.scalar (.uint 255)), fun index value => .project value (.byteIndex index))
      | .scalar (.bytes length) =>
        pure (List.replicate length (.scalar (.uint 255)), fun index value => .bytesAt value index)
      | _ => throwErrorAt pattern "positional pattern requires a tuple, vector or fixed bytes"
    unless items.getElems.size == types.length do
      throwErrorAt pattern s!"positional pattern requires {types.length} positions"
    (items.getElems.toList.zip types).zipIdx.flatMapM fun ((item, child), index) =>
      let childType := Helpers.resultTypeOfComposite child
      patternBindings composites item childType (project index ∘ select)
        (selectNominalUIntFields nominals.2 (toString index) childType)
  | `(noctium_bind_pattern| {$fields,*}) => do
    let .composite (.structure id) := type | throwErrorAt pattern "record pattern requires a nominal record value"
    let mut seen : List String := []
    let mut bindings := []
    for field in fields.getElems do
      let `(noctium_bind_field| $name:ident $[:= $nested:noctium_bind_pattern]?) := field
        | throwErrorAt field "invalid record pattern field"
      let key := name.getId.toString
      if seen.contains key then throwErrorAt name s!"duplicate record pattern field '{key}'"
      let projection := Types.Projection.field key
      let span ← spanValue name
      let child ← match Helpers.projectedType composites span (.structure id) projection with
        | .ok child => pure (Helpers.resultTypeOfComposite child)
        | .error diagnostic => throwErrorAt name diagnostic.message
      let projectChild := fun value => Helpers.Term.project (select value) projection
      let childNominals := selectNominalUIntFields nominals.2 key child
      let selected ← match nested with
        | none => pure [(name, child, projectChild, childNominals)]
        | some binding => patternBindings composites binding child projectChild childNominals
      seen := seen ++ [key]
      bindings := bindings ++ selected
    pure bindings
  | _ => throwErrorAt pattern "unsupported readable binding pattern"

private def scopePatternBindings (initial : ReadableBody) (bindings : List PatternBinding) :
    CommandElabM (ReadableBody × List ScopedPatternBinding) := do
  let mut body := initial
  let mut scopedBindings := []
  for (id, type, project, nominalUInt, fields) in bindings do
    let (updated, internalName) ← bindReadableName body id
    body := {updated with env :=
      (id.getId.toString, type, .ref internalName, (nominalUInt, none), fields) :: updated.env}
    scopedBindings := scopedBindings ++ [{id, internalName, type, project}]
  pure (body, scopedBindings)

private def patternStatements (bindings : List ScopedPatternBinding) (source : Helpers.Term) :
    CommandElabM (List Statement) :=
  bindings.mapM fun binding => do
    pure (.bind binding.internalName binding.type
      (.at (← spanValue binding.id) (binding.project source)))

private def lowerReadablePattern (programName path : String) (exprState : AuthoringExprState)
    (body : ReadableBody) (statement : Syntax) (pattern : TSyntax `noctium_bind_pattern)
    (source : TSyntax `nlexpr) : CommandElabM ReadableBody := do
  let (value, body) ← body.lower programName path exprState source
  let bindings ← patternBindings body.composites pattern value.type id
    (value.nominalUInt, value.nominalUIntFields)
  let (body, bindings) ← scopePatternBindings body bindings
  let span ← spanValue statement
  let ((before, terms, _), state) ← (stageIterationValues ("s" ++ path) body.env span [value]).run
    {exprState with nextLet := body.nextLet, iterationProgram := body.helperProgram}
  let [staged] := terms | throwErrorAt statement "binding pattern must stage one source value"
  let projected ← patternStatements bindings staged
  let body := body.observe value [source]
  pure {body with
    statements := body.statements ++ before ++ projected
    nextLet := state.nextLet
    requiresOutputViews := _root_.Bool.true}

private def readRangeBound (source : TSyntax `noctium_range_bound) : CommandElabM Nat :=
  match source with
  | `(noctium_range_bound| $value:num) => pure value.getNat
  | `(noctium_range_bound| ($value:term)) => liftTermElabM do
    let bound ← Term.withoutErrToSorry do
      let bound ← Term.elabTermEnsuringType value (mkConst ``Nat)
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars bound
    unless !bound.hasFVar && !bound.hasMVar do
      throwErrorAt value "range endpoint must be a closed Lean Nat expression"
    let bound ← Meta.whnf bound
    let some result := bound.nat? <|> bound.rawNatLit?
      | throwErrorAt value "range endpoint must reduce to a Lean Nat numeral"
    pure result
  | _ => throwErrorAt source "expected a literal or parenthesized Lean Nat expression"

private partial def lowerReadableStatement (programName path : String)
    (exprState : AuthoringExprState) (codecTerms : Array (TSyntax `term))
    (body : ReadableBody) (statement : TSyntax `noctium_witness_statement)
    (following : Unit → List (TSyntax `noctium_witness_statement) := fun _ => []) :
    CommandElabM ReadableBody := do
  match statement with
  | `(noctium_witness_statement| let [$items,*] := $source:nlexpr) =>
    lowerReadablePattern programName path exprState body statement (← `(noctium_bind_pattern| [$items,*])) source
  | `(noctium_witness_statement| let {$fields,*} := $source:nlexpr) =>
    lowerReadablePattern programName path exprState body statement (← `(noctium_bind_pattern| {$fields,*})) source
  | `(noctium_witness_statement| read private $fieldPath:ident as $id:ident) => do
    let field ← lookupPrivateField fieldPath
    let valueName := id.getId.toString
    let (body, internalName) ← bindReadableName body id
    let site := s!"{programName}.read.{path}"
    validIdentity statement site
    checkPrivateFieldCodec fieldPath field codecTerms
    let signature := field.signature
    let readTerm := Noctium.Helpers.Term.witnessCall site signature.name []
    let resultNominal ← match signature.resultNominal with
      | none => pure none
      | some name => some <$> nominalUIntByName name
    let resultNominalField := signature.resultNominalField
    let logicalAliases := match signature.result with
      | .scalar ty => body.logicalAliases ++ [{name := valueName, ty, source := .call site}]
      | _ => body.logicalAliases
    pure {body with
      env := (valueName, signature.result, .ref internalName,
        (resultNominal, resultNominalField), []) :: body.env
      statements := body.statements ++ [.bind internalName signature.result (.at (← spanValue statement) readTerm)]
      witnesses := uniqueWitnesses (body.witnesses ++ [signature])
      logicalAliases
      observation := {body.observation with
        privateReads := (body.observation.privateReads ++ [field.key]).eraseDups
        generatedValidity :=
          (body.observation.generatedValidity ++ [s!"typed private-state read reply: {field.key}"]).eraseDups}}
  | `(noctium_witness_statement| witness $function:ident($args:nlexpr,*)) => do
    let source ← `(nlexpr| witness $function($args,*))
    let (value, body) ← body.lower programName path exprState source
    let .unit := value.type | throwErrorAt statement "standalone witness statements must call a Unit witness"
    let body := body.observe value args.getElems.toList (typedReplies := _root_.Bool.false)
    pure {body with statements := body.statements ++ value.before ++ [.evaluate value.term]}
  | `(noctium_witness_statement| let $id:ident : Payload $codecName:ident := $source:nlexpr) => do
    let (codec, _) ← (selectedCodec codecName).run' exprState
    let (body, internalName) ← bindReadableName body id
    let target := ResultType.composite codec.payload
    let (value, body) ← body.lower programName path exprState source (some target)
    unless value.type == target do
      throwErrorAt source "assignment requires a compatible Payload type"
    let body := body.observe value [source]
    pure {body with
      env := (id.getId.toString, target, .ref internalName, (none, none), value.nominalUIntFields) :: body.env
      statements := body.statements ++ value.before ++ [.bind internalName target (.at (← spanValue statement) value.term)]}
  | `(noctium_witness_statement| let $id:ident $[: $type:nltype]? := $source:nlexpr) => do
    let valueName := id.getId.toString
    let (body, internalName) ← bindReadableName body id
    let annotation ← match type with
      | some annotation => some <$> readSourceScalarType annotation
      | none => pure none
    let laterVectorContext ← if annotation.isNone && needsExpectedResult source then
      expectedVectorFromFollowingStatements valueName (following ())
      else pure none
    let expected := match annotation with
      | some annotation => some (ResultType.scalar annotation.type)
      | none => laterVectorContext
    let shapeUse := expected.isNone &&
      (needsExpectedResult source || !body.shapeOnlyRefs.isEmpty) &&
      hasFollowingShapeEqualityUse valueName (following ())
    let (lowered, body) ← body.lower programName path exprState source
      expected (allowShapeOnly := shapeUse)
    let value ← match annotation with
      | some annotation => coerceSourceType source lowered annotation
      | none => pure lowered
    let logicalAliases := match value.type with
      | .scalar ty => body.logicalAliases ++ [{name := valueName, ty, source := readableAliasSource value source}]
      | _ => body.logicalAliases
    let body := body.observe value [source]
    pure {body with
      env := (valueName, value.type, .ref internalName,
        (value.nominalUInt, value.nominalField), value.nominalUIntFields) :: body.env
      statements := body.statements ++ value.before ++ [.bind internalName value.type (.at (← spanValue statement) value.term)]
      shapeOnlyRefs := if value.shapeOnly then internalName :: body.shapeOnlyRefs else body.shapeOnlyRefs
      logicalAliases}
  | `(noctium_witness_statement| prove $source:nlexpr $[as $binder:ident]?) => do
    let (body, internalBinder) ← match binder with
      | none => pure (body, none)
      | some id => do
        let (body, internalName) ← bindReadableName body id
        pure (body, some internalName)
    let (lowered, body) ← body.lower programName path
      {exprState with allowAssertThen := _root_.Bool.true} source
    let value ← coerce source lowered .bool
    let observation := {body.observation with
      authoredProves := (body.observation.authoredProves ++ [renderExpr source]).eraseDups}
    let body := {body with observation}.observe value [source]
    let span ← spanValue statement
    let body := {body with statements := body.statements ++ value.before ++ [.assert (.at span value.term)]}
    match binder with
    | none => pure body
    | some id =>
      let name := id.getId.toString
      let internalName := internalBinder.getD name
      pure {body with
        env := (name, .unit, .ref internalName, (none, none), []) :: body.env
        statements := body.statements ++ [.bind internalName .unit (.at span .unit)]}
  | `(noctium_witness_statement| stage $fieldPath:ident := $source:nlexpr) => do
    let field ← lookupPrivateField fieldPath
    checkPrivateFieldCodec fieldPath field codecTerms
    let type := field.signature.result
    let (lowered, body) ← body.lower programName path exprState source (some type)
    let value ← match type with
      | .scalar ty => do
        let nominalUInt ← match field.signature.resultNominal with
          | none => pure none
          | some name => some <$> nominalUIntByName name
        coerceSourceType source lowered {
          type := ty,
          nominalUInt,
          nominalField := field.signature.resultNominalField}
      | .composite _ => do
        unless Helpers.subtype lowered.type type do
          throwErrorAt source "private stage value does not match its declared Payload type"
        pure lowered
      | .unit => throwErrorAt fieldPath "private stage requires a cell value"
    let body := body.observe value [source] [s!"typed staged private-state value: {field.key}"]
    let stagedTerm := if field.signature.resultNominalField.isSome then
      .cast .native value.term
    else
      value.term
    pure {body with
      statements := body.statements ++ value.before ++ [.stage field.capability field.key type (.at (← spanValue statement) stagedTerm)]
      observation := {body.observation with
        privateStages := (body.observation.privateStages ++ [field.key]).eraseDups}}
  | `(noctium_witness_statement| if $condition:nlexpr then $yes:noctium_witness_statement*
      $[else $no:noctium_witness_statement*]? end) => do
    let (conditionValue, body) ← body.lower programName path exprState condition
    let conditionValue ← coerce condition conditionValue .bool
    let body := body.observe conditionValue [condition]
    let mut yesBody := {body with
      statements := []
      logicalAliases := []
      scopeBindings := []}
    for (child, ordinal) in yes.toList.zipIdx do
      yesBody ← lowerReadableStatement programName s!"{path}.0.{ordinal}"
        exprState codecTerms yesBody child (fun _ => yes.toList.drop (ordinal + 1))
    let mut noBody := {yesBody with
      env := body.env
      statements := []
      logicalAliases := []
      scopeBindings := []
      shapeOnlyRefs := body.shapeOnlyRefs}
    for (child, ordinal) in (no.getD #[]).toList.zipIdx do
      noBody ← lowerReadableStatement programName s!"{path}.1.{ordinal}"
        exprState codecTerms noBody child (fun _ => (no.getD #[]).toList.drop (ordinal + 1))
    let span ← spanValue statement
    let arm : Lowered := {
      type := .unit
      term := .unit
      before := [.branch (.at span conditionValue.term) yesBody.statements noBody.statements]
      signatures := noBody.witnesses}
    -- Keep the continuation outside the branch so subsequent effects lower once.
    let (term, lowered) ← (lowerConditionalArm statement programName body.env arm).run {
      exprState with
      composites := noBody.composites
      iterationProgram := noBody.helperProgram
      iterationWitnesses := noBody.witnesses
      iterationParameters := noBody.iterationParameters}
    pure {noBody with
      env := body.env
      logicalAliases := body.logicalAliases
      scopeBindings := body.scopeBindings
      shapeOnlyRefs := body.shapeOnlyRefs
      statements := body.statements ++ conditionValue.before ++ [.evaluate term]
      helperProgram := lowered.iterationProgram}
  | `(noctium_witness_statement| for $index:ident in $start:noctium_range_bound ..<
      $stop:noctium_range_bound do $nested:noctium_witness_statement* end) => do
    let start ← readRangeBound start
    let stop ← readRangeBound stop
    let indexName := index.getId.toString
    let (loopScope, internalIndex) ← bindReadableName {body with scopeBindings := []} index
    let mut loop := {loopScope with
      env := (indexName, .scalar .native, .ref internalIndex, (none, none), []) :: body.env,
      statements := [],
      logicalAliases := []}
    for (child, ordinal) in nested.toList.zipIdx do
      loop ← lowerReadableStatement programName s!"{path}.{ordinal}"
        exprState codecTerms loop child (fun _ => nested.toList.drop (ordinal + 1))
    pure {body with
      statements := body.statements ++ [.forRange internalIndex start stop loop.statements]
      witnesses := loop.witnesses
      observation := loop.observation
      composites := loop.composites
      nextLet := loop.nextLet
      helperProgram := loop.helperProgram
      requiresOutputViews := loop.requiresOutputViews
      iterationParameters := loop.iterationParameters}
  | `(noctium_witness_statement| for $item:ident $[: $annotation:nltype]? in $sequence:nlexpr do
      $nested:noctium_witness_statement* end) => do
    let itemName := item.getId.toString
    let (sequenceValue, sourceBody) ← body.lower programName path exprState sequence
    let sourceBody := sourceBody.observe sequenceValue [sequence]
    let sequenceSpan ← spanValue statement
    let loopExprState : AuthoringExprState := {
      exprState with
      iterationProgram := sourceBody.helperProgram
      iterationWitnesses := sourceBody.witnesses
      requiresOutputViews := sourceBody.requiresOutputViews
      nextLet := sourceBody.nextLet
      iterationParameters := sourceBody.iterationParameters}
    let ((before, terms, staged), loopExprState) ←
      (stageIterationValues ("s" ++ path) sourceBody.env sequenceSpan [sequenceValue]).run loopExprState
    let [sequenceTerm] := terms
      | throwErrorAt statement "sequence loop must contain one sequence"
    let helperEnv := iterationEnvironment
      sourceBody.env staged sourceBody.iterationParameters
    let (program, _) ← (iterationProgram statement programName sequenceValue.signatures).run loopExprState
    let inferred ← match Iteration.sequenceElementTypesWithLimits {}
        program 0 helperEnv sequenceSpan [sequenceTerm] with
      | .ok [elementType] => pure elementType
      | .ok _ => throwErrorAt statement "sequence loop type inference failed"
      | .error diagnostic => throwErrorAt sequence diagnostic.message
    let knownElementType ← match annotation with
      | some type => some <$> (ResultType.scalar <$> readScalarTy type)
      | none => pure inferred
    let childScope := {sourceBody with
      scopeBindings := []
      nextLet := loopExprState.nextLet}
    let (childScope, internalItem) ← bindReadableName childScope item
    let initialLoopState : AuthoringExprState := {
      exprState with
      iterationProgram := some program
      iterationWitnesses := sourceBody.witnesses
      requiresOutputViews := sourceBody.requiresOutputViews
      nextLet := childScope.nextLet
      iterationParameters := loopExprState.iterationParameters}
    let (elementRef, loopExprState) ← match knownElementType with
      | some _ => pure (internalItem, initialLoopState)
      | none =>
        (unresolvedIterationParameter itemName).run initialLoopState
    let placeholderType := knownElementType.getD .unit
    let mut loop := {childScope with
      env := (itemName, placeholderType, .ref elementRef, (none, none), []) :: sourceBody.env
      statements := []
      logicalAliases := []
      helperProgram := some program
      nextLet := loopExprState.nextLet
      iterationParameters := loopExprState.iterationParameters}
    for (child, ordinal) in nested.toList.zipIdx do
      loop ← lowerReadableStatement programName s!"{path}.{ordinal}"
        exprState codecTerms loop child (fun _ => nested.toList.drop (ordinal + 1))
    let localViews := iterationViewBindings loop.iterationParameters [elementRef]
    let retainedParameters := retainIterationScope loop.iterationParameters [elementRef]
    let resolvedHelperEnv := iterationEnvironment
      sourceBody.env staged retainedParameters
    let operator := Iteration.Operator.anonymous
      [{name := elementRef, type := knownElementType}] (some .unit)
      (localViews ++ loop.statements ++ [.return none])
    let callbackState : AuthoringExprState := {
      exprState with
      iterationProgram := loop.helperProgram
      iterationWitnesses := loop.witnesses
      requiresOutputViews := loop.requiresOutputViews
      nextLet := loop.nextLet
      iterationParameters := retainedParameters}
    let (callbackProgram, _) ←
      (iterationProgram statement programName loop.witnesses).run callbackState
    let (compiledProgram, term) ← match Iteration.mapWithLimits {}
        callbackProgram 0 resolvedHelperEnv sequenceSpan [sequenceTerm] operator with
      | .ok result => pure result
      | .error diagnostic => throwErrorAt statement diagnostic.message
    pure {body with
      statements := body.statements ++ before ++ [.evaluate term]
      witnesses := loop.witnesses
      observation := loop.observation
      composites := loop.composites
      nextLet := loop.nextLet
      helperProgram := some compiledProgram
      requiresOutputViews := loop.requiresOutputViews
      iterationParameters := retainedParameters}
  | _ => throwErrorAt statement "nested bodies accept let, prove, witness, private read and stage, if, and for statements"

@[command_elab noctiumAuthoredWitnessCircuitCommand] unsafe def elabAuthoredWitnessCircuit : CommandElab := fun stx => do
  match stx with
  | `(noctium_witness_circuit $name:ident $[using $usingCodecs:ident,*]?
      $[with $librarySources:ident,*]? $[expose $exposure:ident]?
      where $statements:noctium_witness_statement* end) => do
    let quoteCheckedCircuit ← match exposure with
      | none => pure Bool.false
      | some option => do
        unless option.getId == `checkedCircuit do
          throwErrorAt option "expected 'checkedCircuit' after 'expose'"
        pure Bool.true
    let fullName := (← getCurrNamespace) ++ name.getId
    let programName := generatedName fullName "__program"
    let observationName := generatedName fullName "__observation"
    let programSyntaxName := generatedName name.getId "__program"
    let observationSyntaxName := generatedName name.getId "__observation"
    if (← getEnv).contains programName || (← getEnv).contains observationName then
      throwErrorAt name "generated readable witness program name already exists"
    let programNameText := fullName.toString
    validIdentity name programNameText
    let exportName := "noctium.witness-circuit." ++ programNameText ++ ".v1"
    validIdentity name exportName
    let codecNames := (usingCodecs.map (·.getElems)).getD #[]
    let mut codecs : List (Name × Helpers.Wire.Codec) := []
    let mut resolvedCodecs : List (Name × Helpers.Wire.Codec) := []
    let mut codecTerms : Array (TSyntax `term) := #[]
    for codecName in codecNames do
      if codecs.any (·.1 == codecName.getId) then
        throwErrorAt codecName "duplicate readable wire codec"
      let source ← liftCoreM <| resolveGlobalConstNoOverload codecName
      let codec ← Evaluation.evalComplete Helpers.Wire.Codec ``Helpers.Wire.Codec source
      codecs := codecs ++ [(codecName.getId, codec)]
      resolvedCodecs := resolvedCodecs ++ [(source, codec)]
      codecTerms := codecTerms.push ⟨mkIdent source⟩
    let librarySourceSyntaxes := (librarySources.map (·.getElems)).getD #[]
    let mut libraryNames : List Name := []
    let mut libraries : List Helpers.Program := []
    for librarySource in librarySourceSyntaxes do
      let source ← liftCoreM <| resolveGlobalConstNoOverload librarySource
      if libraryNames.contains source then
        throwErrorAt librarySource "duplicate readable helper program"
      let library ← Evaluation.evalComplete Helpers.Program ``Helpers.Program source
      libraryNames := libraryNames ++ [source]
      libraries := libraries ++ [library]
    let linkedLibrary ← if libraries.isEmpty then pure none else
      match Helpers.linkPrograms libraries with
      | .ok value => pure (some value)
      | .error message => throwErrorAt stx message
    let attached ← match linkedLibrary with
      | none => pure none
      | some library =>
        match Helpers.Wire.attach library (codecs.map (·.2)) with
        | .ok program => pure (some program)
        | .error message => throwErrorAt stx message
    let initialComposites := (attached.map (·.composites)).getD
      (Helpers.Wire.compositeEnv {} (codecs.map (·.2)))
    let exprState : AuthoringExprState := {codecs, composites := initialComposites}
    let mut sourceBody : ReadableBody := {
      observation := {entryName := exportName}
      composites := initialComposites
      helperProgram := attached
      witnesses := (attached.map (·.witnesses)).getD []}
    let mut parameters : List Parameter := []
    let mut inputs : List Input := []
    let mut nominalUIntInputs : List (String × NominalUIntType) := []
    let mut nominalFieldInputs : List (String × String) := []
    let mut aggregateInputs : List AggregateInput := []
    let mut outputName := ""
    let mut outputType : ResultType := .unit
    let mut outputNominalField : Option String := none
    let mut authoredOutputs : List AuthoredOutput := []
    let sourceStatements := statements.toList
    for (statement, ordinal) in sourceStatements.zipIdx do
      let isOutput := statement.raw[0].getAtomVal == "output"
      if !authoredOutputs.isEmpty && !isOutput then
        throwErrorAt statement "no statements may follow the circuit outputs"
      match statement with
      | `(noctium_witness_statement| public $id:ident : $type:noctium_witness_input_type $[as $pattern:noctium_bind_pattern]?)
      | `(noctium_witness_statement| private $id:ident : $type:noctium_witness_input_type $[as $pattern:noctium_bind_pattern]?) => do
        let valueName := id.getId.toString
        if sourceBody.scopeBindings.contains valueName then
          throwErrorAt id s!"duplicate readable witness value '{valueName}'"
        let visibility := if statement.raw[0].getAtomVal == "public" then Noctium.Visibility.public else Noctium.Visibility.private
        let span ← spanValue statement
        let (inputType, inputLabel, inputNominal, inputField) :
            ResultType × String × Option NominalUIntType × Option String ← match type with
          | `(noctium_witness_input_type| $scalar:nltype) => do
            let sourceType ← readSourceScalarType scalar
            parameters := parameters ++ [{name := valueName, ty := sourceType.type}]
            inputs := inputs ++ [{name := valueName, ty := sourceType.type, visibility, span}]
            if let some nominalUInt := sourceType.nominalUInt then
              nominalUIntInputs := nominalUIntInputs ++ [(valueName, nominalUInt)]
            if let some nominalField := sourceType.nominalField then
              nominalFieldInputs := nominalFieldInputs ++ [(valueName, nominalField)]
            pure (.scalar sourceType.type, sourceScalarTypeName sourceType,
              sourceType.nominalUInt, sourceType.nominalField)
          | `(noctium_witness_input_type| Payload $codecName:ident) => do
            let (codec, _) ← (selectedCodec codecName).run' exprState
            let result := if codec.payload == .unit then .unit else .composite codec.payload
            parameters := parameters ++ [{name := valueName, ty := .native}]
            aggregateInputs := aggregateInputs ++ [{name := valueName, type := codec.payload, visibility, span}]
            pure (result, s!"Payload {codecName.getId}", none, none)
          | _ => throwErrorAt type "unsupported readable witness input type"
        let input : ObservationInput := {name := valueName, type := inputLabel, visibility}
        let source := Helpers.Term.ref valueName
        sourceBody := {sourceBody with
          env := (valueName, inputType, source, (inputNominal, inputField), []) :: sourceBody.env
          scopeBindings := sourceBody.scopeBindings ++ [valueName]
          observation := {sourceBody.observation with inputs := sourceBody.observation.inputs ++ [input]}}
        if let some pattern := pattern then
          let bindings ← patternBindings sourceBody.composites pattern inputType _root_.id
          let (sourceBodyWithPattern, bindings) ← scopePatternBindings sourceBody bindings
          let projected ← patternStatements bindings source
          sourceBody := {sourceBodyWithPattern with
            statements := sourceBody.statements ++ projected
            requiresOutputViews := _root_.Bool.true}
      | `(noctium_witness_statement| output $id:ident $[: $type:nltype]? := $value:nlexpr) => do
        let valueName := id.getId.toString
        if sourceBody.env.any (·.1 == valueName) || authoredOutputs.any (·.name == valueName) then
          throwErrorAt id s!"duplicate readable witness output '{valueName}'"
        let sourceExpr := value
        let annotation ← type.mapM (readSourceScalarType ·)
        let expected := match sourceExpr with
          | `(nlexpr| $_:num) => annotation.map (ResultType.scalar ·.type)
          | _ => none
        let (lowered, updatedBody) ← sourceBody.lower programNameText (toString ordinal) exprState
          sourceExpr expected
        let outputSpan ← spanValue statement
        let value ← match annotation with
          | some annotation => coerceSourceType sourceExpr lowered annotation
          | none => do
            let .composite _ := lowered.type
              | throwErrorAt id "scalar outputs require a type annotation"
            pure lowered
        let source := readableAliasSource value sourceExpr
        authoredOutputs := authoredOutputs ++ [{
          name := valueName
          value := value
          span := outputSpan
          ordinal := ordinal
          source := source
        }]
        sourceBody := updatedBody.observe value [sourceExpr]
      | _ =>
        sourceBody ← lowerReadableStatement programNameText (toString ordinal) exprState codecTerms
          sourceBody statement (fun _ => sourceStatements.drop (ordinal + 1))
    let witnesses := sourceBody.witnesses
    let resultCodecs := (noctiumWitnessResultCodecRegistry.getState (← getEnv)).toList
    let parameterCodecs := (noctiumWitnessParameterCodecRegistry.getState (← getEnv)).toList
    for signature in witnesses do
      if let some required := resultCodecs.find? (·.signatureName == signature.name) then
        let some (_, requiredCodec) := resolvedCodecs.find? (·.1 == required.codec)
          | throwErrorAt name
              s!"witness result '{signature.name}' requires codec '{required.codec}' in this circuit's using clause"
        if let .composite payload := signature.result then
          for (candidateName, candidate) in resolvedCodecs do
            let conflicts := candidate.payload == payload &&
              (candidate.frameBytes != requiredCodec.frameBytes ||
                candidate.composites != requiredCodec.composites)
            if conflicts then
              throwErrorAt name
                s!"witness result '{signature.name}' has conflicting codecs '{required.codec}' and '{candidateName}' in this circuit's using clause"
      for parameter in signature.parameters do
        if let some required := parameterCodecs.find? (fun item =>
            item.signatureName == signature.name && item.parameterName == parameter.name) then
          let some (_, requiredCodec) := resolvedCodecs.find? (·.1 == required.codec)
            | throwErrorAt name
                s!"witness parameter '{signature.name}.{parameter.name}' requires codec '{required.codec}' in this circuit's using clause"
          if let .composite payload := parameter.type then
            unless requiredCodec.payload == payload do
              throwErrorAt name s!"witness parameter '{signature.name}.{parameter.name}' codec payload identity mismatch"
            for (candidateName, candidate) in resolvedCodecs do
              let conflicts := candidate.payload == payload &&
                (candidate.frameBytes != requiredCodec.frameBytes ||
                  candidate.composites != requiredCodec.composites)
              if conflicts then
                throwErrorAt name
                  s!"witness parameter '{signature.name}.{parameter.name}' has conflicting codecs '{required.codec}' and '{candidateName}' in this circuit's using clause"
    let mut body := sourceBody.statements
    let compositeId := programNameText ++ ".Output"
    let compositeType := Types.CompositeType.structure compositeId
    let grouped := authoredOutputs.length > 1
    let hasAggregate := authoredOutputs.any fun item =>
      match item.value.type with
      | .composite _ => _root_.Bool.true
      | _ => _root_.Bool.false
    let hasAggregateRead := witnesses.any fun signature =>
      signature.privateKey.isSome && match signature.result with
      | .composite _ => _root_.Bool.true
      | _ => _root_.Bool.false
    let useOutputViews := hasAggregate ||
      (grouped && (sourceBody.requiresOutputViews || !aggregateInputs.isEmpty || hasAggregateRead))
    let compositeFields : List Types.Field := authoredOutputs.map fun item =>
      {name := item.name, type := item.layoutType, span := item.span}
    let declarationSpan ← spanValue stx
    let compositeEnv : Types.CompositeEnv := if grouped then
      {structures := [{id := compositeId, fields := compositeFields, span := declarationSpan}]}
      else {}
    match authoredOutputs with
    | [] => body := body ++ [.return none]
    | [item] =>
      if let .scalar _ := item.value.type then outputName := item.name
      outputType := item.value.type
      outputNominalField := item.value.nominalField
      body := body ++ item.value.before ++ [.return (some (.at item.span item.value.term))]
    | _ =>
      outputType := .composite compositeType
      let outputEnv := {sourceBody.composites with
        structures := compositeEnv.structures ++ sourceBody.composites.structures}
      match Types.checkedExpansion Types.defaultLimits outputEnv compositeType declarationSpan with
      | .error diagnostic => throwErrorAt stx diagnostic.message
      | .ok _ => pure ()
      let mut outputReferences := []
      for item in authoredOutputs do
        let bindingName := item.bindingName
        if sourceBody.env.any (·.1 == bindingName) || authoredOutputs.any (·.name == bindingName) then
          throwErrorAt stx "generated composite output binding collides with a source name"
        body := body ++ item.value.before ++ [
          .bind bindingName item.value.type (.at item.span item.value.term)]
        let leaves : List Noctium.Helpers.Term ← match item.value.type with
          | .scalar (.bytes length) =>
            pure ((List.range length).map fun index => .cast .native (.bytesAt (.ref bindingName) index))
          | .composite payload => do
            let .ok layout := Types.compileType sourceBody.composites payload
              | throwErrorAt stx s!"invalid aggregate output layout for '{item.name}'"
            match Helpers.Iteration.flattenResult item.span item.value.type
                layout.checked.value (.ref bindingName) with
            | .ok leaves => pure leaves
            | .error diagnostic => throwErrorAt stx diagnostic.message
          | _ => pure [.ref bindingName]
        outputReferences := outputReferences ++ leaves
      body := body ++ [.return (some (.composite compositeType outputReferences))]
    let observation := sourceBody.observation
    let helperProgram := sourceBody.helperProgram
    let mut ordinal := 0
    if linkedLibrary.isSome then
      let declarations := (helperProgram.map (·.declarations)).getD []
      while declarations.any (fun declaration => declaration.id == ⟨0, ordinal⟩) do
        ordinal := ordinal + 1
    let declId : DeclarationId := ⟨0, ordinal⟩
    let declaration : Noctium.Helpers.Declaration :=
      { id := declId,
        name := programNameText,
        parameters := parameters,
        compositeParameters := aggregateInputs.map fun input => (input.name, input.type),
        nominalFieldParameters := nominalFieldInputs,
        result := outputType,
        nominalFieldResult := outputNominalField,
        body := body,
        span := declarationSpan }
    let exportSpan ← spanValue stx
    let entryExport : Export :=
      { name := exportName,
        target := declId,
        inputs := inputs,
        compositeInputs := aggregateInputs,
        span := exportSpan }
    let program : Program := match helperProgram with
      | none =>
        {declarations := [declaration], exports := [entryExport],
          composites := {
            sourceBody.composites with
            structures := (sourceBody.composites.structures ++ compositeEnv.structures).eraseDups
            enumerations := (sourceBody.composites.enumerations ++ compositeEnv.enumerations).eraseDups},
          witnesses := witnesses}
      | some program =>
        {program with
          declarations := (program.declarations.filter fun item =>
            linkedLibrary.isSome || item.id != ⟨0, 0⟩) ++ [declaration]
          exports := [entryExport]
          composites := {
            sourceBody.composites with
            structures := (sourceBody.composites.structures ++ compositeEnv.structures ++
              program.composites.structures).eraseDups
            enumerations := (sourceBody.composites.enumerations ++ compositeEnv.enumerations ++
              program.composites.enumerations).eraseDups},
          witnesses := witnesses}
    if helperProgram.isNone then
      match Helpers.Wire.attach program (codecs.map (·.2)) with
      | .ok _ => pure ()
      | .error message => throwErrorAt stx message
    let describeOutputs (program : Program) (compiled : Witness.Compiled) : CommandElabM _ := do
      let mut logicalEnv : List (String × Ty × TSyntax `term) := []
      for input in inputs do
        let value ← `(@Noctium.Expr.ref $(← tyTerm input.ty) $(stringTerm input.name))
        logicalEnv := logicalEnv ++ [(input.name, input.ty, value)]
      let mut logicalOutputAliases : List (String × Ty × Name) := []
      let mut nominalUIntOutputs : List (String × NominalUIntType) := []
      let bytes32Bindings := if grouped then
          (authoredOutputs.filter (·.value.type == .scalar (.bytes 32))).map fun item =>
            (item.name, item.bindingName)
        else []
      let defineAlias (item : AuthoredOutput) (ty : Ty) (value : TSyntax `term) : CommandElabM Name := do
        let suffix := s!"__logicalOutput_{item.ordinal}_{item.name}"
        let aliasName := generatedName fullName suffix
        if (← getEnv).contains aliasName then
          throwErrorAt stx "generated logical output alias name already exists"
        let localName := generatedName name.getId suffix
        elabCommand (← `(def $(mkIdent localName) : Noctium.Expr $(← tyTerm ty) := $value))
        pure aliasName
      for binding in (if grouped && !useOutputViews then sourceBody.logicalAliases else []) do
        if logicalEnv.any (fun alias => alias.1 == binding.name) then
          throwErrorAt stx s!"duplicate logical output alias source '{binding.name}'"
        let value ← match binding.source with
          | .expression source =>
            Noctium.quoteSourceExpression logicalEnv source binding.ty
          | .call site => do
            let some call := compiled.calls.find? (·.site == site)
              | throwErrorAt stx s!"compiled witness call '{site}' is missing its result binding"
            unless call.result == .scalar binding.ty do
              throwErrorAt stx s!"witness call '{site}' does not produce a scalar logical alias"
            let some inputName := call.inputs.head?
              | throwErrorAt stx s!"witness call '{site}' has no scalar result binding"
            `(@Noctium.Expr.ref $(← tyTerm binding.ty) $(stringTerm inputName))
        logicalEnv := logicalEnv ++ [(binding.name, binding.ty, value)]
      if grouped && !useOutputViews then
        for item in authoredOutputs do
          let .scalar fieldType := item.value.type
            | throwErrorAt stx "expected a grouped scalar circuit output"
          let value ← match item.source with
            | .expression expression =>
              Noctium.quoteSourceExpression logicalEnv expression fieldType
            | .call site => do
              let some call := compiled.calls.find? (·.site == site)
                | throwErrorAt stx s!"compiled witness call '{site}' is missing its result binding"
              unless call.result == .scalar fieldType do
                throwErrorAt stx s!"witness call '{site}' does not produce a scalar logical output"
              let some inputName := call.inputs.head?
                | throwErrorAt stx s!"witness call '{site}' has no scalar result binding"
              `(@Noctium.Expr.ref $(← tyTerm fieldType) $(stringTerm inputName))
          let aliasName ← defineAlias item fieldType value
          logicalOutputAliases := logicalOutputAliases ++ [(item.name, fieldType, aliasName)]
      let mut registeredAggregates := []
      if useOutputViews then
        let mut remaining := compiled.circuit.outputs.map (·.name)
        for item in authoredOutputs do
          let .ok layout := Types.compileType program.composites item.layoutType
            | throwErrorAt stx s!"invalid circuit output layout for '{item.name}'"
          let (fields, rest) := remaining.splitAt layout.checked.value.leafCount
          unless fields.length == layout.checked.value.leafCount do
            throwErrorAt stx "circuit output layout exceeds the compiled Native fields"
          remaining := rest
          if let some nominalUInt := item.value.nominalUInt then
            let [physicalName] := fields
              | throwErrorAt stx "nominal UInt scalar output must have one Native field"
            nominalUIntOutputs := nominalUIntOutputs ++ [
              (item.name, nominalUInt), (physicalName, nominalUInt)]
          match item.value.type with
          | .composite payload =>
            let suffix := if grouped then s!"__returnView_{item.ordinal}" else "__returnView"
            let localName := generatedName name.getId suffix
            let fullViewName := generatedName fullName suffix
            if (← getEnv).contains fullViewName then throwErrorAt name "aggregate return view already exists"
            let fieldTerms := (fields.map stringTerm).toArray
            let payload ← compositeTypeTerm payload
            let nominalUIntFieldTerms ← item.value.nominalUIntFields.toArray.mapM fun (path, nominalUInt) => do
              let pathTerms := path.toArray.map stringTerm
              let nominalUIntTerm ← nominalUIntTypeTerm nominalUInt
              `(Noctium.NominalUIntReturnField.mk [$pathTerms,*] $nominalUIntTerm)
            elabCommand (← `(def $(mkIdent localName) : Noctium.ReturnView := {
              name := $(stringTerm item.name)
              environment := $(mkIdent programName).composites
              type := $payload
              fields := [$fieldTerms,*]
              nominalUIntFields := [$nominalUIntFieldTerms,*]
            }))
            registeredAggregates := registeredAggregates ++ [(item.name, fullViewName, fields)]
          | .scalar ty =>
            let value ← match ty with
              | .bytes _ => quoteByteLeaves fields
              | .jubjubScalar | .jubjubPoint | .foreign _ => do
                let inputs ← fields.toArray.mapM fun field =>
                  `(@Noctium.Expr.ref Noctium.Ty.native $(stringTerm field))
                let type ← tyTerm ty
                `((Noctium.Wire.decodeCurveFields $type [$inputs,*]).toOption.get (by decide))
              | _ => do
                let [field] := fields | throwErrorAt stx "expected one Native field for a scalar output"
                let ref ← `(@Noctium.Expr.ref Noctium.Ty.native $(stringTerm field))
                if ty == .native then pure ref else `(Noctium.Expr.cast $(← tyTerm ty) $ref)
            let aliasName ← defineAlias item ty value
            logicalOutputAliases := logicalOutputAliases ++ [(item.name, ty, aliasName)]
          | .unit => throwErrorAt stx "unexpected Unit circuit output"
        unless remaining.isEmpty do
          throwErrorAt stx "circuit output layout did not consume the compiled Native fields"
      else if authoredOutputs.any (·.value.nominalUInt.isSome) then
        let mut remaining := compiled.circuit.outputs.map (·.name)
        for item in authoredOutputs do
          let .ok layout := Types.compileType program.composites item.layoutType
            | throwErrorAt stx s!"invalid circuit output layout for '{item.name}'"
          let (fields, rest) := remaining.splitAt layout.checked.value.leafCount
          unless fields.length == layout.checked.value.leafCount do
            throwErrorAt stx "circuit output layout exceeds the compiled Native fields"
          remaining := rest
          if let some nominalUInt := item.value.nominalUInt then
            let [physicalName] := fields
              | throwErrorAt stx "nominal UInt scalar output must have one Native field"
            nominalUIntOutputs := nominalUIntOutputs ++ [
              (item.name, nominalUInt), (physicalName, nominalUInt)]
        unless remaining.isEmpty do
          throwErrorAt stx "circuit output layout did not consume the compiled Native fields"
      pure (logicalOutputAliases, registeredAggregates, bytes32Bindings,
        nominalUIntOutputs.eraseDups)
    let signatureTerms ← witnesses.mapM quoteSignature
    let signatureTerms := signatureTerms.toArray
    let inputTerms ← inputs.mapM fun input => inputTerm input.name input.ty input.visibility input.span
    let inputTerms := inputTerms.toArray
    let aggregateInputTerms ← aggregateInputs.mapM fun input => do
      let visibility ← if input.visibility == .public then `(Noctium.Visibility.public)
        else `(Noctium.Visibility.private)
      `(Noctium.Helpers.AggregateInput.mk $(stringTerm input.name) $(← compositeTypeTerm input.type)
        $visibility $(← quoteSpan input.span))
    let aggregateInputTerms := aggregateInputTerms.toArray
    let libraryDeclarations := (attached.map (·.declarations)).getD []
    let newDeclarations := program.declarations.filter fun declaration =>
      !libraryDeclarations.any (fun inherited => inherited.id == declaration.id)
    let declarationTerms ← newDeclarations.mapM fun declaration => do
      let parameterTerms ← declaration.parameters.mapM fun parameter => do
        `( ({ name := $(stringTerm parameter.name), ty := $(← tyTerm parameter.ty) } : Noctium.Helpers.Parameter))
      let parameterTerms := parameterTerms.toArray
      let compositeParameterTerms ← declaration.compositeParameters.mapM fun (name, type) => do
        `(($(stringTerm name), $(← compositeTypeTerm type)))
      let compositeParameterTerms := compositeParameterTerms.toArray
      let nominalUIntParameterTerms ← declaration.nominalUIntParameters.mapM fun (name, target) => do
        `(($(stringTerm name), $(← nominalUIntTypeTerm target)))
      let nominalUIntParameterTerms := nominalUIntParameterTerms.toArray
      let nominalFieldParameterTerms ← declaration.nominalFieldParameters.mapM fun (name, target) =>
        `(($(stringTerm name), $(stringTerm target)))
      let nominalFieldParameterTerms := nominalFieldParameterTerms.toArray
      let statementTerms ← declaration.body.mapM statementTerm
      let statementTerms := statementTerms.toArray
      let id ← `(Noctium.Helpers.DeclarationId.mk $(natTerm declaration.id.scope)
        $(natTerm declaration.id.ordinal))
      let result ← resultTypeTerm declaration.result
      let nominalUIntResult ← match declaration.nominalUIntResult with
        | none => `(none)
        | some target => `(some $(← nominalUIntTypeTerm target))
      let nominalFieldResult ← match declaration.nominalFieldResult with
        | none => `(none)
        | some target => `(some $(stringTerm target))
      let declaredPure ← if declaration.declaredPure then `(Bool.true) else `(Bool.false)
      `(Noctium.Helpers.Declaration.mk $id $(stringTerm declaration.name)
        [$parameterTerms,*] [$compositeParameterTerms,*] [$nominalUIntParameterTerms,*]
        [$nominalFieldParameterTerms,*] $result $nominalUIntResult $nominalFieldResult
        [$statementTerms,*] $declaredPure $(← quoteSpan declaration.span))
    let declarationTerms := declarationTerms.toArray
    let structureTerms ← program.composites.structures.mapM fun structDecl => do
      let fieldTerms ← structDecl.fields.mapM fun field => do
        let fieldType ← compositeTypeTerm field.type
        let fieldSpan ← quoteSpan field.span
        `(Noctium.Types.Field.mk $(stringTerm field.name) $fieldType $fieldSpan)
      let fieldTerms := fieldTerms.toArray
      `(Noctium.Types.StructDecl.mk $(stringTerm structDecl.id) [$fieldTerms,*]
        $(← quoteSpan structDecl.span))
    let structureTerms := structureTerms.toArray
    let enumerationTerms ← program.composites.enumerations.mapM fun enumeration => do
      let variantTerms ← enumeration.variants.mapM fun variant => do
        let fieldTerms ← variant.fields.mapM fun field => do
          `(Noctium.Types.Field.mk $(stringTerm field.name)
            $(← compositeTypeTerm field.type) $(← quoteSpan field.span))
        let fieldTerms := fieldTerms.toArray
        `(Noctium.Types.VariantDecl.mk $(stringTerm variant.name) [$fieldTerms,*]
          $(← quoteSpan variant.span))
      let variantTerms := variantTerms.toArray
      `(Noctium.Types.EnumDecl.mk $(stringTerm enumeration.id) [$variantTerms,*]
        $(← quoteSpan enumeration.span))
    let enumerationTerms := enumerationTerms.toArray
    let compositeEnvTerm ← `({
      structures := [$structureTerms,*]
      enumerations := [$enumerationTerms,*]
      : Noctium.Types.CompositeEnv })
    let exportSpanTerm ← quoteSpan entryExport.span
    let exportId ← `(Noctium.Helpers.DeclarationId.mk 0 $(natTerm ordinal))
    let exportTerm ← `(Noctium.Helpers.Export.mk $(stringTerm entryExport.name) $exportId
      [$inputTerms,*] [$aggregateInputTerms,*] [] $exportSpanTerm)
    let localDeclarations ← `([$declarationTerms,*])
    let nominalUIntCellTerms ← program.nominalUIntCells.mapM fun (name, target) => do
      `(($(stringTerm name), $(← nominalUIntTypeTerm target)))
    let nominalUIntCellTerms := nominalUIntCellTerms.toArray
    let nominalUIntMapTerms ← program.nominalUIntMaps.mapM fun (name, nominalMap) => do
      let key ← match nominalMap.key with
        | none => `(none)
        | some target => `(some $(← nominalUIntTypeTerm target))
      let value ← match nominalMap.value with
        | none => `(none)
        | some target => `(some $(← nominalUIntTypeTerm target))
      `(($(stringTerm name), ({key := $key, value := $value} : Noctium.NominalUIntMap)))
    let nominalUIntMapTerms := nominalUIntMapTerms.toArray
    let programTerm ← if libraryNames.isEmpty then `({
          scopes := [{id := 0}]
          declarations := $localDeclarations
          exports := [$exportTerm]
          composites := $compositeEnvTerm
          witnesses := [$signatureTerms,*]
          nominalUIntCells := [$nominalUIntCellTerms,*]
          nominalUIntMaps := [$nominalUIntMapTerms,*]
          : Noctium.Helpers.Program }) else do
      let libraryTerms := (libraryNames.map fun source => (⟨mkIdent source⟩ : TSyntax `term)).toArray
      let linkedStructures ← `([$structureTerms,*])
      let linkedEnumerations ← `([$enumerationTerms,*])
      `(let linked := match Noctium.Helpers.linkPrograms [$libraryTerms,*] with
        | .ok library => library
        | .error _ => {}
        let attached := match Noctium.Helpers.Wire.attach linked [$codecTerms,*] with
          | .ok program => program
          | .error _ => {}
        {attached with
          declarations := attached.declarations ++ $localDeclarations
          exports := [$exportTerm]
          composites := {
            structures := (attached.composites.structures ++ $linkedStructures).eraseDups
            enumerations := (attached.composites.enumerations ++ $linkedEnumerations).eraseDups}
          witnesses := [$signatureTerms,*]
          nominalUIntCells := [$nominalUIntCellTerms,*]
          nominalUIntMaps := [$nominalUIntMapTerms,*]
        : Noctium.Helpers.Program })
    let programTerm ← if libraryNames.isEmpty && !codecTerms.isEmpty && helperProgram.isNone then
      `(match Noctium.Helpers.Wire.attach $programTerm [$codecTerms,*] with
        | .ok program => program
        | .error _ => {}) else pure programTerm
    let assertionDiagnostics ← sourceStatements.flatMapM (authoredAssertionDiagnostics ∘ (·.raw))
    let observation := {observation with assertionDiagnostics}
    for text in observation.explicitReleases ++ observation.authoredProves ++
        observation.generatedValidity do
      if text.contains unnamedForm then
        throwErrorAt name "the disclosure report has no name for a form in '{text}'"
    let metadataTerm ← observationTerm observation
    let envBefore ← getEnv
    try
      elabCommand (← `(def $(mkIdent programSyntaxName) : Noctium.Helpers.Program := $programTerm))
      elabCommand (← `(def $(mkIdent observationSyntaxName) : Noctium.Authoring.ObservationMetadata := $metadataTerm))
      Noctium.registerWitnessCircuit name.raw programName exportName outputName
        (some observation.toJson.compress) describeOutputs
        (useCheckedCircuitValue := quoteCheckedCircuit)
        (nominalUIntInputs := nominalUIntInputs)
    catch error =>
      modifyEnv fun _ => envBefore
      throw error
  | _ => throwUnsupportedSyntax

end Noctium
