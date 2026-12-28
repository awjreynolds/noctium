import Noctium.Compile.Accepted
import Noctium.Compile.Metadata
import Noctium.Compile.Resolve

namespace Noctium.Compile

structure Output where
  files : Array File
  metadata : String
  controls : Nat
  circuits : Nat
  entrypoints : Nat

private def checkSelection (request : Request) (files : Array File) : Except Refusal Unit := do
  if files.isEmpty then throw <| .plain "source has no artifacts for the selected roles"
  if request.typescript && !files.any (·.role == .typescriptBinding) then
    throw <| .plain "--bindings typescript requires a ledger entrypoint"
  if request.rust && !files.any (·.role == .rustBinding) then
    throw <| .plain "--bindings rust requires a ledger entrypoint with a host witness"

private def checkCircuits (targets : List Target) (files : Array File) : Except Refusal Unit := do
  for target in targets do
    let some file := files.find? (·.path == target.path)
      | throw <| .plain s!"circuit file '{target.path}' is missing"
    checkCircuit target file.text.toUTF8.toList

private def compileOwners (request : Request) (resolved : Resolved) :
    Except Refusal (Array EntryOutput) := do
  let mut outputs := #[]
  for owner in resolved.selectedOwners request do
    for stored in owner.contract.entrypoints do
      outputs := outputs.push (← compileEntry request (← entrySource request resolved owner stored))
  return outputs

def compile (request : Request) (source : Source) : Except Refusal Output := do
  let resolved ← resolve source
  if request.typescript && !resolved.migrations.isEmpty then
    throw <| .plain "a migration has no TypeScript binding; the layout migration host runs it"
  let standalone ← compileStandalone request resolved
  let entries ← compileOwners request resolved
  let files := standalone.files ++ entries.flatMap (·.files)
  checkSelection request files
  checkPaths files
  checkCircuits (resolved.targets request) files
  let witnessRows := standalone.witnessRows ++ entries.filterMap (·.witnessRow?)
  let metadata ← metadataFile request source resolved files witnessRows
  return {files, metadata, entrypoints := entries.size
          controls := if request.emits .control then resolved.controls.size else 0
          circuits := if request.emits .standalone then resolved.circuits.size else 0}

end Noctium.Compile
