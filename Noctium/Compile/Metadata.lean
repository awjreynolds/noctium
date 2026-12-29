import Noctium.Compile.Entry
import Noctium.Compile.Standalone
import Noctium.EntryPointHash
import Noctium.StateLayout

namespace Noctium.Compile
open Lean (Json Name toJson)
open Compiler (circuitSchemaJson constructorJsonChecked guardedEffectJson inputViewsJson
  nativeCircuitFile nativePlanFile returnViewsJsonChecked stateJsonChecked)

def File.text (file : File) : String := file.content ++ "\n"

private def File.digest (file : File) : String := EntryPointHash.sha256Hex file.text.toUTF8

private def before (left right : File) : Bool :=
  if left.path == right.path then decide (left.role.label < right.role.label)
  else if left.path.toLower == right.path.toLower then decide (left.path < right.path)
  else decide (left.path.toLower < right.path.toLower)

def checkPaths (files : Array File) : Except Refusal Unit := do
  let ordered := files.toList.mergeSort before
  for (previous, file) in ordered.zip (ordered.drop 1) do
    if previous.path == file.path then
      throw <| .plain s!"generated artifact filenames collide: '{file.path}' \
        ({previous.role.label} and {file.role.label}); rename the circuit or contract entrypoint"
    if previous.path.toLower == file.path.toLower then
      throw <| .plain s!"generated artifact filenames differ only in letter case: \
        '{previous.path}' and '{file.path}'; rename the circuit or contract entrypoint"

private def assertionFields (source : Source) (sites : List (Name × Option String)) :
    List (String × Json) :=
  let rows := sites.flatMap fun (name, operation) =>
    match source.assertions.find? fun row => row.name == name && row.operation == operation with
    | some row => row.diagnostics
    | none => []
  if rows.isEmpty then [] else [("assertionDiagnostics", toJson rows)]

private def digestOf (files : Array File) (path what : String) : Except Refusal String := do
  let some file := files.find? (·.path == path) | throw <| .plain s!"no digest for {what}"
  return file.digest

private def returnRow (returned : Output) : Json := Json.mkObj [
  ("name", toJson returned.name), ("type", toJson (NativeExpression.typeName returned.ty)),
  ("visibility", toJson ("public" : String)),
  ("expression", NativeExpression.toJson returned.value)]

private def entryRow (source : Source) (files : Array File) (owner : Name) (entry : Entrypoint) :
    Except Refusal Json := do
  let circuitFile := nativeCircuitFile owner entry
  let planFile := nativePlanFile owner entry
  let returnViews ← orRefuse "" (returnViewsJsonChecked entry.returnViews)
  let plan ← digestOf files planFile s!"the plan of entrypoint '{entry.name}'"
  let circuit ← digestOf files circuitFile s!"the circuit of entrypoint '{entry.name}'"
  let effects := entry.effects.zipIdx.map fun (effect, index) =>
    guardedEffectJson (entry.effectGuards[index]?.getD none) effect
  let optional := fun (name : String) (absent : Bool) (value : Json) =>
    if absent then [] else [(name, value)]
  return Json.mkObj ([("name", toJson entry.name), ("circuit", toJson entry.circuit.name),
    ("nativeCircuitFile", toJson circuitFile), ("nativePlanFile", toJson planFile),
    ("nativeCircuitQualified", toJson false), ("effects", toJson effects),
    ("nativePlanSha256", toJson plan), ("nativeCircuitSha256", toJson circuit)] ++
    assertionFields source [((source.declarationOf owner entry.circuit.name).toName, none), (owner, some entry.name)] ++
    optional "callInputs" entry.callInputs.isEmpty (toJson entry.callInputs) ++
    optional "callInputViews" entry.callInputViews.isEmpty (inputViewsJson entry.callInputViews) ++
    optional "returns" entry.returns.isEmpty (toJson (entry.returns.map returnRow)) ++
    optional "returnViews" entry.returnViews.isEmpty returnViews)

private def ownerRow (source : Source) (files : Array File) (owner : Owner) :
    Except Refusal Json := do
  let entrypoints ← owner.contract.entrypoints.mapM (entryRow source files owner.name)
  let constructor? ← owner.contract.constructor.mapM fun constructor =>
    orRefuse "invalid constructor metadata: " (constructorJsonChecked constructor)
  let state ← orRefuse "" (owner.contract.state.mapM stateJsonChecked)
  let prior? ← owner.migration?.mapM fun migration =>
    orRefuse "" (migration.priorState.mapM stateJsonChecked)
  return Json.mkObj ([("name", toJson owner.name.toString), ("state", toJson state),
    ("entrypoints", toJson entrypoints)] ++
    constructor?.toList.map (("constructor", ·)) ++
    prior?.toList.map fun prior => ("priorState", toJson prior))

private def controlRow (name : Name) : Json := Json.mkObj [("name", toJson name.toString),
  ("file", toJson (controlFile name)), ("nativeGuardQualified", toJson false)]

private def circuitRow (source : Source) (item : ResolvedCircuit) : Json :=
  let schema := circuitSchemaJson item.name item.circuit (inputViews := item.inputViews)
  (assertionFields source [(item.name, none)]).foldl
    (fun (json : Json) (key, value) => json.setObjVal! key value) schema

private def inventoryRow (file : File) : Json :=
  let digest := ("sha256", toJson file.digest)
  let binding := match file.role with
    | .typescriptBinding => [("abiVersion", toJson (1 : Nat)), digest]
    | .rustBinding => [digest]
    | .ledger | .standalone | .witness | .control | .specialization | .observations => []
  Json.mkObj ([("role", toJson file.role.label), ("file", toJson file.path)] ++ binding)

def metadataFile (request : Request) (source : Source) (resolved : Resolved)
    (files : Array File) (witnessRows : Array Json) : Except Refusal String := do
  let circuits := if request.emits .standalone then resolved.circuits else #[]
  let controls := if request.emits .control then resolved.controls.map (·.1) else #[]
  let contracts ← (resolved.selectedOwners request).mapM (ownerRow source files)
  let roles := ArtifactRole.selectable.filter request.emits ++
    (if request.rust then [.rustBinding] else []) ++
    (if request.typescript then [.typescriptBinding] else [])
  let document := Json.mkObj ([("schemaVersion", toJson (4 : Nat)),
    ("stateLayout", StateLayout.json), ("roles", toJson (roles.map ArtifactRole.label)),
    ("target", toJson request.profile.name), ("targetProfile", toJson request.profile),
    ("qualification", toJson ("unqualified-relation-and-state-description" : String)),
    ("deployable", toJson false), ("contracts", Json.arr contracts),
    ("circuits", Json.arr (circuits.map (circuitRow source))),
    ("artifacts", Json.arr (files.map inventoryRow))] ++
    (if controls.isEmpty then [] else [("hostControlPlans", Json.arr (controls.map controlRow))]) ++
    (if witnessRows.isEmpty then [] else [("hostWitnessPlans", Json.arr witnessRows)]))
  return document.pretty ++ "\n"

end Noctium.Compile
