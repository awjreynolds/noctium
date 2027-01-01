import Noctium.Backend.Migration
import Noctium.Backend.PlanJson
import Noctium.Compile.Refusal
import Noctium.Compile.Request
import Noctium.Compile.Witness
import Noctium.Compile.WrittenNames
import Noctium.PlanFields
import Noctium.RustBinding
import Noctium.TypeScriptBinding

namespace Noctium.Compile
open Lean (Json Name toJson)
open Compiler (artifactName nativeCircuitFile nativePlanFile nativePlanJsonChecked withPriorState)

structure EntrySource where
  owner : Name
  declaration : Name
  state : List StateDecl
  constructor : Option Constructor
  entrypoint : Entrypoint
  migration? : Option Migration := none
  witness? : Option Witness.Compiled := none
  standaloneFile : Bool
  inputViews : List CallInputView := []

structure Owner where
  name : Name
  contract : Contract
  migration? : Option Migration := none

def Resolved.owners (resolved : Resolved) : Array Owner :=
  resolved.contracts.map (fun (name, contract) => {name := name, contract := contract}) ++
    resolved.migrations.map fun (name, migration) => {
      name := name, migration? := some migration, contract := {
      name := migration.name
      state := migration.nextState
      entrypoints := [migration.entrypoint]
      span := migration.span}}

def Resolved.selectedOwners (resolved : Resolved) (request : Request) : Array Owner :=
  if request.emits .ledger then resolved.owners else #[]

private def hostedWitness? (resolved : Resolved) (owner : Name) (entry : Entrypoint) :
    Option Witness.Compiled :=
  (resolved.hosted.find? fun item => item.contract == owner && item.entrypoint == entry.name).map
    (·.witness)

private def needsHost (item : SourceWitness) : Bool :=
  (Witness.exportNeedsHost item.program item.exportName).toOption != some false

def entrySource (request : Request) (source : Source) (resolved : Resolved) (owner : Owner)
    (stored : Entrypoint) : Except Refusal EntrySource := do
  let entrypoint := Passes.pruneEntrypoint stored
  let declaration := (source.declarationOf owner.name entrypoint.circuit.name).toName
  let standalone? := resolved.witnesses.find? (·.1.declaration == declaration)
  let hosted? := hostedWitness? resolved owner.name entrypoint
  if !request.emits .witness && (standalone?.any (needsHost ·.1) || hosted?.isSome) then
    throw <| .plain s!"ledger entrypoint '{owner.name}.{entrypoint.name}' requires --emit witness"
  let witness? := if request.emits .witness then (standalone?.map (·.2)).orElse fun _ => hosted?
    else none
  let circuit? := resolved.circuits.find? (·.name == declaration)
  let inputViews := if standalone?.isSome then [] else (circuit?.map (·.inputViews)).getD []
  let {state, constructor, ..} := owner.contract
  let standaloneFile := request.emits .standalone && circuit?.isSome
  return {owner := owner.name, declaration, state, constructor, entrypoint
          migration? := owner.migration?, witness?, standaloneFile, inputViews}

structure EntryOutput where
  files : Array File
  witnessRow? : Option Json := none

private def lowerEntry (source : EntrySource) :
    Except Refusal (Backend.Impact.Plan × Json) := do
  let lowered ← located <| match source.migration? with
    | some migration => migration.lower shippedRewrites
    | none => Backend.Zkir.lowerPrunedEntrypoint source.state source.entrypoint shippedRewrites
  checkKeyGeneration source.entrypoint.circuit.span lowered.2
  return lowered

private def bindEntry (request : Request) (source : EntrySource) (plan : Backend.Impact.Plan)
    (relation : Json) (witness : Witness.Compiled) : Except Refusal Witness.Compiled :=
  let entry := source.entrypoint
  let publicReads := Backend.Impact.publicInputReadCount entry.circuit.inputs
  located <| Witness.bindEntrypoint witness relation source.owner.toString entry.name
    (nativeCircuitFile source.owner entry) request.profile.name
    ((plan.reads.drop publicReads).flatMap (·.bindings)) entry.callInputs

private def witnessOutput (request : Request) (source : EntrySource) (bound : Witness.Compiled) :
    Except Refusal EntryOutput := do
  let stem := artifactName source.owner ++ "." ++ source.entrypoint.name
  let binding := stem ++ ".witness.json"
  let control := stem ++ ".witness.control.json"
  let mut files := #[File.mk .witness binding bound.binding.compress,
    .mk .witness control (← located <| HostLimits.planText bound.plan)]
  if request.rust then
    let code ← orRefuse "invalid Rust witness interface: " <|
      RustBinding.generate control bound.binding
    files := files.push ⟨.rustBinding, "bindings/rust/" ++ stem ++ ".rs", code⟩
  let row := Json.mkObj [("circuit", toJson source.entrypoint.circuit.name),
    ("bindingFile", toJson binding), ("controlFile", toJson control),
    ("target", toJson ("entrypoint" : String)), ("contract", toJson source.owner.toString),
    ("entrypoint", toJson source.entrypoint.name), ("nativeWitnessQualified", toJson false)]
  return {files, witnessRow? := some row}

private def planDocument (request : Request) (source : EntrySource)
    (plan : Backend.Impact.Plan) : Except Refusal Json := do
  let entry := source.entrypoint
  let document ← orRefuse "invalid native plan metadata: " <|
    nativePlanJsonChecked request.profile source.owner source.state source.constructor entry plan
      source.standaloneFile source.inputViews source.declaration
  let document := match source.migration? with
    | some migration => withPriorState migration document
    | none => document
  unless PlanFields.listed document do
    throw <| .plain s!"the plan of {source.owner}.{entry.name} has other fields than \
      Noctium.PlanFields lists. Proof readers that call currentPlan accept a new field of \
      PlanFields.always unseen, so decide in each of them what the field means"
  return document

def compileEntry (request : Request) (source : EntrySource) : Except Refusal EntryOutput := do
  let entry := source.entrypoint
  let (plan, relation) ← lowerEntry source
  let mut files := #[File.mk .ledger (nativeCircuitFile source.owner entry) relation.pretty]
  let mut witnessRow? := none
  if let some witness := source.witness? then
    let output ← witnessOutput request source (← bindEntry request source plan relation witness)
    files := files ++ output.files
    witnessRow? := output.witnessRow?
  let document ← planDocument request source plan
  if request.typescript then
    let code ← orRefuse s!"invalid TypeScript interface for {source.owner}.{entry.name}: " <|
      TypeScriptBinding.generate request.profile.name document (source.witness?.map (·.plan))
    let path := "bindings/typescript/" ++ artifactName source.owner ++ "." ++ entry.name ++ ".ts"
    files := files.push ⟨.typescriptBinding, path, code⟩
  let content := if request.emits .standalone then document.pretty else document.compress
  return {files := files.push ⟨.ledger, nativePlanFile source.owner entry, content⟩, witnessRow?}

end Noctium.Compile
