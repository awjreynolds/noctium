import Noctium.Compile.Refusal
import Noctium.Compile.Source
import Noctium.Compile.Witness
import Noctium.Compile.WrittenNames
import Noctium.ComponentDisclosure
import Noctium.Disclosure
import Noctium.Helpers.Specialization

namespace Noctium.Compile
open Lean (Name)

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
  unless witness.circuit.toString == stored.circuit do
    throw <| .plain s!"constructor witness of '{source.name}' does not match its circuit"
  let prepared ← located <|
    Witness.prepare witness.program witness.exportName stored.circuit witness.outputName
  unless prepared.plan.compress == stored.control do
    throw <| .plain s!"constructor witness of '{source.name}' does not match its circuit"
  let relation ← located <| lowerAtSource prepared.circuit .disabled
    (outputSites witness.program witness.exportName)
  let compiled ← located <| Witness.bind prepared relation
  return {stored with control := compiled.plan.compress}

def resolveContract (source : SourceContract) :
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
    Except Refusal ResolvedCircuit := do
  if let some (program, exportName) := source.program? then
    discard <| located <| ComponentDisclosure.checkProgram program exportName
  let specialization? ← source.specialization?.mapM fun text =>
    orRefuse "invalid generic specialization signature artifact: " <|
      Helpers.Specialization.parseSignatureArtifactText text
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
  let {name, inputViews, ..} := source
  return {name, circuit, inputViews, specialization?}

private def withRelation (witnesses : Array (SourceWitness × Witness.Compiled))
    (item : ResolvedCircuit) : Except Refusal ResolvedCircuit := do
  let some (_, compiled) := witnesses.find? (·.1.declaration == item.name) | return item
  let schema := fun circuit => Compiler.circuitSchemaJson item.name circuit
  unless compiled.circuit.name == item.circuit.name &&
      schema compiled.circuit == schema item.circuit do
    throw <| .plain s!"witness circuit '{item.name}' does not match its declaration"
  return {item with relation? := (compiled.binding.getObjVal? "nativeRelation").toOption}

private def checkStem (text : String) : Except Refusal Unit := do
  if text.contains '/' || text.contains '\\' || (text.splitOn "..").length > 1 then
    throw <| .plain s!"declaration name is not a safe artifact filename: {text}"

private def checkNames (source : Source) (circuits : Array ResolvedCircuit)
    (contracts : Array (Name × Contract)) : Except Refusal Unit := do
  for (name, _) in source.migrations do checkStem (Compiler.artifactName name)
  for (name, _) in source.controls do checkStem (Compiler.artifactName name)
  for {name, ..} in circuits do checkStem (Compiler.artifactName name)
  for (name, contract) in contracts do
    checkStem (Compiler.artifactName name)
    for entrypoint in contract.entrypoints do
      checkStem entrypoint.name
      unless circuits.any (·.circuit.name == entrypoint.circuit.name) do
        throw <| .plain s!"contract entrypoint references imported circuit \
          '{entrypoint.circuit.name}'; include its source declaration in this compilation unit"

def resolveWitness (item : SourceWitness) : Except Refusal Witness.Compiled :=
  located <| Witness.compile item.program item.exportName item.circuit.toString item.outputName
    shippedRewrites

def resolve (source : Source) : Except Refusal Resolved := do
  let mut contracts := #[]
  let mut hosted := #[]
  for item in source.contracts do
    let (contract, entries) ← resolveContract item
    contracts := contracts.push (item.name, contract)
    hosted := hosted ++ entries
  let circuits ← source.circuits.mapM (resolveCircuit contracts)
  for (_, migration) in source.migrations do
    located <| migration.validate Capabilities.source
  if circuits.isEmpty && source.controls.isEmpty && source.migrations.isEmpty && source.functions.isEmpty then
    throw <| .plain "source contains no Noctium circuit declarations"
  checkNames source circuits contracts
  let witnesses ← source.witnesses.mapM fun item => return (item, ← resolveWitness item)
  let circuits ← circuits.mapM (withRelation witnesses)
  let {migrations, controls, ..} := source
  let resolved := {circuits, contracts, migrations, controls, hosted, witnesses}
  if let some name := nonAsciiOutput? source resolved then
    throw <| .plain (nonAsciiMessage name)
  return resolved

end Noctium.Compile
