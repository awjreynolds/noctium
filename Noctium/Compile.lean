import Noctium.Compile.Accepted
import Noctium.Compile.Metadata
import Noctium.Compile.Resolve
import Noctium.Compile.TypeScriptPure

namespace Noctium.Compile

structure Checked (request : Request) (source : Source) where
  private mk ::
  files : List WrittenFile
  controls : Nat
  circuits : Nat
  entrypoints : Nat
  resolved : Resolved
  isResolved : resolve source = .ok resolved
  accepted : Accepted (resolved.targets request) files

private def checkSelection (request : Request) (files : Array File) : Except Refusal Unit := do
  if files.isEmpty then throw <| .plain "source has no artifacts for the selected roles"
  if request.typescript && !files.any (·.role == .typescriptBinding) then
    throw <| .plain "--bindings typescript requires a ledger entrypoint"
  if request.rust && !files.any (·.role == .rustBinding) then
    throw <| .plain "--bindings rust requires a ledger entrypoint with a host witness"

private def compileOwners (request : Request) (source : Source) (resolved : Resolved) :
    Except Refusal (Array EntryOutput) := do
  let mut outputs := #[]
  for owner in resolved.selectedOwners request do
    for stored in owner.contract.entrypoints do
      outputs := outputs.push (← compileEntry request (← entrySource request source resolved owner stored))
  return outputs

private structure Draft where
  files : List WrittenFile
  entrypoints : Nat

private def draft (request : Request) (source : Source) (resolved : Resolved) :
    Except Refusal Draft := do
  if request.typescript && !resolved.migrations.isEmpty then
    throw <| .plain "a migration has no TypeScript binding; the layout migration host runs it"
  let standalone ← compileStandalone request resolved
  let entries ← compileOwners request source resolved
  let mut files := standalone.files ++ entries.flatMap (·.files)
  if request.typescript && !source.functions.isEmpty then
    let code ← orRefuse "invalid TypeScript pure function: " <|
      TypeScriptBinding.generatePure source.functions
    files := files.push ⟨.typescriptBinding, "bindings/typescript/pureCircuits.ts", code⟩
  checkSelection request files
  checkPaths files
  let witnessRows := standalone.witnessRows ++ entries.filterMap (·.witnessRow?)
  let metadata ← metadataFile request source resolved files witnessRows
  let written := files.toList.map fun file => {path := file.path, text := file.text}
  return {files := written ++ [{path := "noctium.json", text := metadata}], entrypoints := entries.size}

def compile (request : Request) (source : Source) : Except Refusal (Checked request source) :=
  match isResolved : resolve source with
  | .error refusal => .error refusal
  | .ok resolved => do
    let {files, entrypoints} ← draft request source resolved
    let ⟨files, accepted⟩ ← complete (resolved.targets request) files
    return {
      files, entrypoints, resolved, isResolved, accepted
      controls := if request.emits .control then resolved.controls.size else 0
      circuits := if request.emits .standalone then resolved.circuits.size else 0}

theorem written_circuits {request : Request} {source : Source} {out : Checked request source}
    (_ran : compile request source = .ok out) :
    ∃ resolved, resolve source = .ok resolved ∧
      (∀ target ∈ resolved.targets request, ∃ file ∈ out.files, target.Owns file) ∧
      (∀ file ∈ out.files, file.path.endsWith ".zkir" →
        ∃ target ∈ resolved.targets request, target.Owns file) ∧
      (out.files.map (·.path.toLower)).Nodup :=
  ⟨out.resolved, out.isResolved, out.accepted⟩

end Noctium.Compile
