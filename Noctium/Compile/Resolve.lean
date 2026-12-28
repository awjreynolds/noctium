import Noctium.AsciiNames
import Noctium.Backend.PlanJson
import Noctium.Compile.Refusal
import Noctium.Compile.Source
import Noctium.Compile.Witness
import Noctium.ComponentDisclosure
import Noctium.Disclosure
import Noctium.Helpers.Specialization

namespace Noctium.Compile
open Lean (Name)

def shippedRewrites : Backend.Zkir.Rewrites := .rangeAndAssertions

structure HostedEntry where
  contract : Name
  entrypoint : String
  witness : Witness.Compiled

structure Resolved where
  circuits : Array (Name × Circuit)
  contracts : Array (Name × Contract)
  migrations : Array (Name × Migration)
  controls : Array Name
  hosted : Array HostedEntry
  witnesses : Array (SourceWitness × Witness.Compiled)

private def resolveEntry (source : SourceContract) (stored : Entrypoint) :
    Except Refusal (Entrypoint × Option Witness.Compiled) := do
  let some entry := source.entries.find? (·.circuit == stored.circuit.name)
    | return (stored, none)
  let (fresh, witness?) ← located <| Witness.compileStateEntrypointWithWitness entry.program
    entry.exportName source.contract.state stored.circuit.name shippedRewrites
  let circuit := {fresh.circuit with name := stored.circuit.name}
  return ({fresh with name := stored.name, circuit}, witness?)

private def resolveConstructorWitness (source : SourceContract) (stored : ConstructorWitness) :
    Except Refusal ConstructorWitness := do
  let some witness := source.constructorWitness?
    | throw <| .plain s!"constructor witness of '{source.name}' has no registered circuit"
  let prepared ← located <|
    Witness.prepare witness.program witness.exportName stored.circuit witness.outputName
  unless prepared.plan.compress == stored.control do
    throw <| .plain s!"constructor witness of '{source.name}' does not match its circuit"
  let relation ← located <| Backend.Zkir.lowerCircuit prepared.circuit .disabled
  let compiled ← located <| Witness.bind prepared relation
  return {stored with control := compiled.plan.compress}

private def resolveContract (source : SourceContract) :
    Except Refusal (Contract × Array HostedEntry) := do
  let mut entrypoints := []
  let mut hosted := #[]
  for stored in source.contract.entrypoints do
    let (entrypoint, witness?) ← resolveEntry source stored
    if let some witness := witness? then
      hosted := hosted.push {contract := source.name, entrypoint := entrypoint.name, witness}
    entrypoints := entrypoints ++ [entrypoint]
  let mut contract := {source.contract with entrypoints}
  if let some constructor := contract.constructor then
    if let some stored := constructor.witness then
      let witness ← resolveConstructorWitness source stored
      contract := {contract with constructor := some {constructor with witness := some witness}}
  located <| contract.validate Capabilities.source
  located <| Disclosure.contract contract
  return (contract, hosted)

private def resolveCircuit (contracts : Array (Name × Contract)) (source : SourceCircuit) :
    Except Refusal Circuit := do
  if let some (program, exportName) := source.program? then
    discard <| located <| ComponentDisclosure.checkProgram program exportName
  if let some text := source.specialization? then
    if let .error message := Helpers.Specialization.parseSignatureArtifactText text then
      throw <| .plain s!"invalid generic specialization signature artifact: {message}"
  let circuit ← match source.value with
    | .evaluated circuit => pure circuit
    | .contractEntry =>
      let entries := contracts.toList.flatMap (·.2.entrypoints)
      let some entry := entries.find? (·.circuit.name == source.name.toString)
        | throw <| .plain s!"structured ledger circuit has no owning contract: {source.name}"
      pure entry.circuit
  located <| circuit.validate Capabilities.source
  if source.imported && circuit.name != source.name.toString then
    throw <| .plain s!"registered circuit identity does not match declaration '{source.name}'"
  located <| Disclosure.circuit circuit
  return circuit

private def checkStem (text : String) : Except Refusal Unit := do
  if text.contains '/' || text.contains '\\' || (text.splitOn "..").length > 1 then
    throw <| .plain s!"declaration name is not a safe artifact filename: {text}"

private def circuitNames (circuit : Circuit) : List String :=
  circuit.name :: circuit.inputs.map (·.name) ++ circuit.outputs.map (·.name)

private def entryNames (entry : Entrypoint) : List String :=
  entry.name :: Backend.Impact.sourceNames entry ++ entry.returns.map (·.name) ++
    entry.returnViews.map (·.name) ++ entry.callInputViews.map (·.name)

private def contractNames (contract : Contract) : List String :=
  contract.name :: contract.state.map (·.name) ++ contract.entrypoints.flatMap entryNames

private def writtenNames (source : Source) (circuits : Array (Name × Circuit))
    (contracts : Array (Name × Contract)) : List String :=
  source.controls.toList.map (·.toString) ++
    source.witnesses.toList.flatMap (fun item => [item.circuit.toString, item.exportName]) ++
    source.contracts.toList.flatMap (·.entries.map (·.exportName)) ++
    circuits.toList.flatMap (fun (name, circuit) => name.toString :: circuitNames circuit) ++
    contracts.toList.flatMap (fun (name, contract) => name.toString :: contractNames contract) ++
    source.migrations.toList.flatMap fun (name, migration) =>
      name.toString :: migration.name :: migration.priorState.map (·.name) ++
        migration.nextState.map (·.name)

private def checkNames (source : Source) (circuits : Array (Name × Circuit))
    (contracts : Array (Name × Contract)) : Except Refusal Unit := do
  for (name, _) in source.migrations do checkStem (Compiler.artifactName name)
  for name in source.controls do checkStem (Compiler.artifactName name)
  for (name, _) in circuits do checkStem (Compiler.artifactName name)
  for (name, contract) in contracts do
    checkStem (Compiler.artifactName name)
    for entrypoint in contract.entrypoints do
      checkStem entrypoint.name
      unless circuits.any (·.2.name == entrypoint.circuit.name) do
        throw <| .plain s!"contract entrypoint references imported circuit \
          '{entrypoint.circuit.name}'; include its source declaration in this compilation unit"

def resolve (source : Source) : Except Refusal Resolved := do
  let mut contracts := #[]
  let mut hosted := #[]
  for item in source.contracts do
    let (contract, entries) ← resolveContract item
    contracts := contracts.push (item.name, contract)
    hosted := hosted ++ entries
  let circuits ← source.circuits.mapM fun item => do
    return (item.name, ← resolveCircuit contracts item)
  for (_, migration) in source.migrations do
    located <| migration.validate Capabilities.source
  if circuits.isEmpty && source.controls.isEmpty && source.migrations.isEmpty then
    throw <| .plain "source contains no Noctium circuit declarations"
  checkNames source circuits contracts
  if let some name := nonAsciiName? (writtenNames source circuits contracts) then
    throw <| .plain (nonAsciiMessage name)
  let witnesses ← source.witnesses.mapM fun item => do
    return (item, ← located <| Witness.compile item.program item.exportName
      item.circuit.toString item.outputName shippedRewrites)
  let {migrations, controls, ..} := source
  return {circuits, contracts, migrations, controls, hosted, witnesses}

end Noctium.Compile
