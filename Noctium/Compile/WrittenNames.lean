import Noctium.AsciiNames
import Noctium.Backend.PlanJson
import Noctium.Compile.Source
import Noctium.Helpers.Specialization
import Noctium.Witness

namespace Noctium.Compile
open Lean (Json Name toJson)
open Compiler (circuitSchemaJson constructorJson guardedEffectJson inputViewsJson nativePlanJson
  stateJson)

structure HostedEntry where
  contract : Name
  entrypoint : String
  witness : Witness.Compiled

structure ResolvedCircuit where
  name : Name
  circuit : Circuit
  inputViews : List CallInputView
  specialization? : Option Helpers.Specialization.SignatureArtifact := none
  relation? : Option Json := none

structure Resolved where
  circuits : Array ResolvedCircuit
  contracts : Array (Name × Contract)
  migrations : Array (Name × Migration)
  controls : Array (Name × Lean.Json)
  hosted : Array HostedEntry
  witnesses : Array (SourceWitness × Witness.Compiled)

private def entryDocuments (name : Name) (contract : Contract) (entry : Entrypoint) : List Json :=
  nativePlanJson TargetProfile.current name contract.state contract.constructor entry {} ::
    inputViewsJson entry.callInputViews ::
    entry.effects.zipIdx.map fun (effect, index) =>
      guardedEffectJson (entry.effectGuardAt index) effect

private def contractDocuments (name : Name) (contract : Contract) : List Json :=
  contract.state.map stateJson ++ contract.constructor.toList.map constructorJson ++
    contract.entrypoints.flatMap (entryDocuments name contract)

private def textDocument (text : String) : Json := (Json.parse text).toOption.getD (.str text)

def nonAsciiOutput? (source : Source) (resolved : Resolved) : Option String :=
  let hosted := resolved.hosted.toList.map (·.witness)
  let witnesses := resolved.witnesses.toList.map (·.2) ++ hosted
  let contracts := resolved.contracts.toList
  let names :=
    resolved.controls.toList.map (·.1.toString) ++
    resolved.circuits.toList.flatMap (fun item => [item.name.toString, item.circuit.name]) ++
    source.circuits.toList.filterMap (·.program?.map Prod.snd) ++
    source.contracts.toList.flatMap (·.entries.map (·.exportName)) ++
    contracts.flatMap (fun (name, contract) => name.toString :: contract.name ::
      contract.entrypoints.flatMap (Backend.Impact.sourceNames ·)) ++
    resolved.migrations.toList.flatMap fun (name, migration) => [name.toString, migration.name]
  let documents :=
    resolved.controls.toList.map (·.2) ++ witnesses.map (·.plan) ++
    source.witnesses.toList.filterMap (·.observation?.map textDocument) ++
    resolved.circuits.toList.filterMap (·.specialization?.map toJson) ++
    resolved.circuits.toList.map (fun {name, circuit, inputViews, ..} =>
      circuitSchemaJson name circuit (inputViews := inputViews)) ++
    contracts.flatMap (fun (name, contract) => contractDocuments name contract) ++
    resolved.migrations.toList.flatMap fun (_, migration) =>
      (migration.priorState ++ migration.nextState).map stateJson
  nonAsciiWritten? names documents

end Noctium.Compile
