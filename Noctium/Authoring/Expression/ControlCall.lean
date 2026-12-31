import Noctium.Authoring.Expression.Shared
import Noctium.Frontend.Surface.Control

open Lean

namespace Noctium

initialize noctiumWitnessSignatureRegistry : SimplePersistentEnvExtension
    Noctium.Helpers.WitnessSignature (Array Noctium.Helpers.WitnessSignature) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

end Noctium

namespace Noctium.Authoring.Internal
open Lean Elab Command Surface
open Noctium.Helpers

private abbrev Source := Surface.Tree

def nominalUIntByName (name : String) : CommandElabM NominalUIntType := do
  let registry := noctiumNominalUIntTypeRegistry.getState (← getEnv)
  match registry.find? (·.2.name == name) with
  | some (_, declaration) => pure declaration
  | none => throwError m!"unknown nominal UInt identity '{name}'"

def validIdentity (stx : Syntax) (value : String) : CommandElabM _root_.Unit :=
  unless Helpers.validWitnessIdentifier value do
    throwErrorAt stx s!"generated witness identity is invalid or too long: {value}"

private def resolvedSurfaceName (id : TSyntax `ident) : CommandElabM String := do
  let current := ((← getCurrNamespace) ++ id.getId).toString
  let registry := noctiumWitnessSignatureRegistry.getState (← getEnv)
  if registry.any (·.name == current) then return current
  let direct := id.getId.toString
  if registry.any (·.name == direct) then return direct
  throwErrorAt id s!"unknown Noctium witness '{id.getId}'"

def witnessSignature (function : TSyntax `ident) : CommandElabM WitnessSignature := do
  let registry := noctiumWitnessSignatureRegistry.getState (← getEnv)
  let name ← resolvedSurfaceName function
  match registry.find? (·.name == name) with
  | some signature => pure signature
  | none => throwErrorAt function s!"unknown Noctium witness '{function.getId}'"

def coerceSourceType (stx : Syntax) (value : Lowered)
    (target : CircuitSourceType) : CommandElabM Lowered := do
  unless value.nominalField == target.nominalFieldName do
    throwErrorAt stx "nominal Field values require an explicit cast and must match the target type"
  requireMatchingUInt stx value.nominalUInt target.nominalUInt
    "nominal UInt values require an explicit cast and must match the target type"
  let coerced ← coerce stx {value with nominalUInt := none, nominalField := none} target.type
  pure {coerced with nominalUInt := target.nominalUInt, nominalField := target.nominalFieldName}

private def refuseLostNominals (site : Syntax) (values : List Lowered) : ExprM Unit := do
  for value in values do
    if let .composite _ := value.type then
      unless value.nominalUIntFields.isEmpty do
        throwErrorAt site "Payload arguments cannot erase nominal UInt fields"

private def stageArguments (context : LowerContext) (site : Syntax) (values : List Lowered)
    (targets : List ResultType) :
    ExprM (List Statement × List Helpers.Term × List (String × ResultType)) := do
  let span ← liftM (spanValue site)
  let (before, references, staged) ←
    stageIterationValues context.callPrefix context.env span values
  let arguments ← ((values.zip references).zip targets).mapM
      fun ((value, reference), target) => do
    match value.type, target with
    | .composite source, .composite target => coerceAggregateReference site reference source target
    | _, _ => pure reference
  pure (before, arguments, staged)

def lowerCall (context : LowerContext) (site : Source) (function : Ident)
    (arguments : List Source) : ExprM Lowered := do
  let values ← arguments.mapM fun source => context.lower source none Bool.false
  let span ← liftM (spanValue site)
  let program ← iterationProgram site context.programName (values.flatMap (·.signatures))
  let name := function.getId.toString
  let hint := if program.declarations.any (·.name == name) then "" else operatorHint name
  let signature ← match Helpers.resolveWithPartialTypes {} program 0 name
      (values.map fun value => some value.type) span (convertSequences := Bool.true) with
    | .ok signature => pure signature
    | .error diagnostic => throwErrorAt function (diagnostic.message ++ hint)
  refuseLostNominals site values
  let (before, references, staged) ← stageArguments context site values
    (signature.parameters.map signature.parameterType)
  let environment := iterationEnvironment context.env staged (← get).iterationParameters
  let term := Helpers.Term.call signature.name references
  let type ← match Helpers.inferWithLimits {} program 0 environment span term with
    | .ok value => pure value.ty
    | .error diagnostic => throwErrorAt function diagnostic.message
  for (value, parameter) in values.zip signature.parameters do
    requireMatchingUInt site value.nominalUInt (signature.nominalUIntParameters.lookup parameter.name)
      "nominal UInt helper arguments require the declared alias or an explicit cast"
    unless value.nominalField == signature.nominalFieldParameters.lookup parameter.name do
      throwErrorAt site "nominal Field helper arguments require the declared alias or an explicit cast"
  modify fun state => {state with iterationProgram := some program, requiresOutputViews := Bool.true}
  pure {mergeLowered type term values with
    before, nominalField := signature.nominalFieldResult
    nominalUInt := signature.nominalUIntResult}

private def lowerScalarArgument (context : LowerContext) (parameter : Helpers.WitnessParameter)
    (type : Ty) (source : Source) : ExprM Lowered := do
  let nominalUInt ← parameter.sourceNominal.mapM fun name => liftM (nominalUIntByName name)
  let nominalField := parameter.sourceNominalField.map NominalFieldType.mk
  let value ← match ← lowerExpectedIterationRef context.env (.scalar type) source with
    | none => lowerAs context source type
    | some value => do
      if nominalUInt.isSome then
        throwErrorAt source "nominal UInt helper arguments cannot infer callback element identity"
      if nominalField.isSome then
        throwErrorAt source "nominal Field helper arguments cannot infer callback element identity"
      pure value
  coerceSourceType source value {type, nominalUInt, nominalField}

private def lowerWitnessArgument (context : LowerContext) (source : Source)
    (parameter : Helpers.WitnessParameter) : ExprM Lowered := do
  match parameter.type with
  | .scalar type => lowerScalarArgument context parameter type source
  | .composite type => do
    let value ← context.lower source (some (.composite type)) Bool.false
    let accepted := match value.type with
      | .composite found => Helpers.sequenceSubtype found type
      | _ => Bool.false
    unless accepted do
      throwErrorAt source "witness callback aggregate argument must use the declared Payload codec"
    pure value
  | .unit => do
    let value ← context.lower source none Bool.false
    unless value.type == .unit do throwErrorAt source "witness callback argument type mismatch"
    pure value

def lowerWitness (context : LowerContext) (site : Source) (function : Ident)
    (arguments : List Source) : ExprM Lowered := do
  let signature ← liftM (witnessSignature function)
  validIdentity function signature.name
  unless arguments.length == signature.parameters.length do
    throwErrorAt site s!"witness '{function.getId}' argument count does not match its declaration"
  let values ← (arguments.zip signature.parameters).mapM fun (source, parameter) =>
    lowerWitnessArgument context source parameter
  refuseLostNominals site values
  let targets := signature.parameters.map (·.type)
  let direct := (values.zip targets).all fun (value, target) =>
    value.before.isEmpty && value.type == target
  let (before, references) ← if direct then
      pure ([], values.map (·.term))
    else do
      let (before, references, _) ← stageArguments context site values targets
      pure (before, references)
  let ordinal := (← get).nextCall
  modify fun state => {state with nextCall := ordinal + 1}
  let call := s!"{context.programName}.call.{context.callPrefix}.{ordinal}"
  validIdentity site call
  let nominalUInt ← signature.resultNominal.mapM fun name => liftM (nominalUIntByName name)
  let result := mergeLowered signature.result
    (.witnessCall call signature.name references) values
  pure {result with
    before, nominalUInt
    nominalField := signature.resultNominalField
    signatures := uniqueWitnesses (signature :: values.flatMap (·.signatures))
    witnessNames := (signature.name :: result.witnessNames).eraseDups
    generatedValidity :=
      (result.generatedValidity ++ [s!"typed witness reply: {signature.name}"]).eraseDups}

end Noctium.Authoring.Internal
