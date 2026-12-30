import Noctium.Frontend.Core.Grammar

namespace Noctium
open Lean Elab Command
open scoped Noctium

scoped syntax (name := orphanDocumentation) docComment+ : command
scoped syntax (name := documentedCircuit) docComment "noctium_circuit" nlDeclName "where" nlcstmt* "end" : command
scoped syntax (name := documentedContract) docComment "noctium_contract" nlDeclName "where" nlstate* nlentry* "end" : command
scoped syntax (name := documentedInput) docComment (nlcstmt)? : nlcstmt
scoped syntax (name := documentedState) atomic(docComment nlstate) : nlstate
scoped syntax (name := documentedParameter) docComment (nlconstructorparam)? : nlconstructorparam
scoped syntax (name := documentedInit) docComment (nlconstructorinit)? : nlconstructorinit
scoped syntax (name := documentedEntry) docComment (nlentry)? : nlentry
scoped syntax (name := documentedStatement) docComment (nlstatement)? : nlstatement

initialize entryDocumentation : SimplePersistentEnvExtension
    (Name × String × String) (Array (Name × String × String)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

private def documentedItem (stx : Syntax) : Option Syntax := do
  guard ([``documentedInput, ``documentedState, ``documentedParameter, ``documentedInit,
    ``documentedEntry, ``documentedStatement].contains stx.getKind)
  return if stx.isOfKind ``documentedState then stx[1] else stx[1][0]

private def withoutTopDocumentation (source : Syntax) : Syntax :=
  if source.isOfKind ``documentedCircuit then .node .none ``circuitCommand (source.getArgs.extract 1 source.getNumArgs)
  else if source.isOfKind ``documentedContract then .node .none ``contractCommand (source.getArgs.extract 1 source.getNumArgs)
  else source

/-- Returns the declaration as if its source had no doc comments, with the place of each other part. -/
def withoutDocumentation (source : Syntax) : Syntax :=
  (withoutTopDocumentation source).rewriteBottomUp fun stx => (documentedItem stx).getD stx

namespace Frontend.Core.Internal

private def misplacedDocumentation {α : Type} (comment : Syntax) : CommandElabM α :=
  throwErrorAt comment "Put one /-- ... -/ directly before a contract, circuit, cell, map, tree, constructor, constructor parameter, entry, input, output or assert. Move or remove this comment."

@[command_elab orphanDocumentation] def elabOrphanDocumentation : CommandElab := fun stx =>
  misplacedDocumentation (stx[0].getArgs[1]?.getD stx[0][0])

private def memberSite (kind : Name) (item : Syntax) : Option Syntax := do
  if kind == ``documentedParameter then
    guard item[0].isIdent
    return item[0]
  if kind == ``documentedStatement then
    let effect := item[0]
    if effect[0].isToken "when" && effect[2].isToken "assert" then return effect[2]
    guard (effect[0].isToken "assert")
    return effect[0]
  let first := item[0].getAtomVal
  if first == "assert" || first == "constructor" then return item[0]
  if first == "sealed" && ["cell", "map", "tree"].contains item[1].getAtomVal then return item[2]
  guard (["cell", "map", "tree", "merkleTree", "historicMerkleTree", "entry",
    "private", "public", "output"].contains first)
  return item[1]

private def documentMembers (owner : Name) (source : Syntax) : CommandElabM Unit := do
  for stx in source.topDown do
    let some item := documentedItem stx | continue
    if (documentedItem item).isSome then misplacedDocumentation item[0]
    let some site := memberSite stx.getKind item
      | misplacedDocumentation stx[0]
    let text := (← getDocStringText ⟨stx[0]⟩).trimAscii.toString
    pushInfoLeaf <| .ofDelabTermInfo {
      elaborator := decl_name%, stx := site, lctx := {}, expectedType? := none,
      expr := mkSort .zero, mkDocString? := some fun _ => pure text }
    if stx.isOfKind ``documentedEntry then
      modifyEnv fun env => entryDocumentation.addEntry env (owner, site.getId.toString, text)

def readDocumentation (source : Syntax) : CommandElabM (Syntax × Option (TSyntax `Lean.Parser.Command.docComment)) := do
  if (source.find? (·.isOfKind ``Lean.Parser.Command.docComment)).isNone then return (source, none)
  if let some bad := source.find? (·.isOfKind ``commentBeforeName) then
    return ← misplacedDocumentation bad[0][0]
  let top := source.isOfKind ``documentedCircuit || source.isOfKind ``documentedContract
  let bare := withoutTopDocumentation source
  documentMembers ((← getCurrNamespace) ++ bare[1].getId) bare
  return (withoutDocumentation source, if top then some ⟨source[0]⟩ else none)

end Frontend.Core.Internal
end Noctium
