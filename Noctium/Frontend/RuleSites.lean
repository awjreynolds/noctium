import Lean.Elab.Command

namespace Noctium
open Lean Elab Command

abbrev RuleLocation := Nat × String × String × Nat × Nat

def ruleSite (index : Nat) (stx : Syntax) (message : TSyntax `str) : CommandElabM RuleLocation := do
  let pos := (← getFileMap).toPosition (stx.getPos?.getD 0)
  return (index, message.getString, ← getFileName, pos.line, pos.column + 1)

initialize ruleSites : SimplePersistentEnvExtension
    (Name × List RuleLocation) (Array (Name × List RuleLocation)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

def registerRuleSites (name : Name) (sites : Array RuleLocation) : CommandElabM Unit := do
  unless sites.isEmpty do
    modifyEnv fun env => ruleSites.addEntry env (name, sites.toList)

end Noctium
