import Noctium.Backend.PlanJson
import Noctium.Compile.Refusal
import Noctium.Compile.Request
import Noctium.Compile.Witness
import Noctium.Compile.WrittenNames

namespace Noctium.Compile
open Lean (Json Name toJson)
open Compiler (artifactName)

structure StandaloneOutput where
  files : Array File := #[]
  witnessRows : Array Json := #[]

def controlFile (name : Name) : String := artifactName name ++ ".control.json"

private def relationFile (item : ResolvedCircuit) : Except Refusal File := do
  let relation ← match item.relation? with
    | some relation => pure relation
    | none => located <| Backend.Zkir.lowerCircuit item.circuit shippedRewrites
  checkKeyGeneration item.circuit.span relation
  return ⟨.standalone, artifactName item.name ++ ".zkir", relation.pretty⟩

private def specializationFile? (item : ResolvedCircuit) : Option File :=
  item.specialization?.map fun artifact =>
    ⟨.specialization, artifactName item.name ++ ".specialization.json", (toJson artifact).pretty⟩

private def witnessOutput (name : Name) (compiled : Witness.Compiled) :
    Except Refusal StandaloneOutput := do
  let compiled ← located <| Witness.nameCircuit compiled name.toString
  let binding := artifactName name ++ ".witness.json"
  let control := artifactName name ++ ".witness.control.json"
  let row := Json.mkObj [("circuit", toJson name.toString), ("bindingFile", toJson binding),
    ("controlFile", toJson control), ("target", toJson ("standalone" : String)),
    ("nativeWitnessQualified", toJson false)]
  let files := #[⟨.witness, binding, compiled.binding.compress⟩,
    ⟨.witness, control, ← located <| HostLimits.planText compiled.plan⟩]
  return {files, witnessRows := #[row]}

private def observationFile? (item : SourceWitness) : Except Refusal (Option File) :=
  item.observation?.mapM fun text => do
    let observation ← orRefuse "invalid source observation artifact: " (Json.parse text)
    return ⟨.observations, artifactName item.declaration ++ ".observations.json", observation.pretty⟩

def compileStandalone (request : Request) (resolved : Resolved) :
    Except Refusal StandaloneOutput := do
  let mut files := #[]
  let mut witnessRows := #[]
  if request.emits .control then
    files := files ++ (← resolved.controls.mapM fun (name, plan) => do
      return ⟨.control, controlFile name, ← located <| HostLimits.planText plan⟩)
  if request.emits .standalone then
    files := files ++ (← resolved.circuits.mapM relationFile)
  if request.emits .specialization then
    files := files ++ resolved.circuits.filterMap specializationFile?
  for (item, compiled) in resolved.witnesses do
    if request.emits .witness && request.emits .standalone then
      let output ← witnessOutput item.declaration compiled
      files := files ++ output.files
      witnessRows := witnessRows ++ output.witnessRows
    if request.emits .observations then
      files := files ++ (← observationFile? item).toArray
  return {files, witnessRows}

end Noctium.Compile
