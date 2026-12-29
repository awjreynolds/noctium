import Lean

namespace Noctium
open Lean Elab Command

initialize ruleSites : SimplePersistentEnvExtension
    (Name × List (Nat × String)) (Array (Name × List (Nat × String))) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

def registerRuleSites (name : Name) (sites : Array (Nat × String)) : CommandElabM Unit := do
  unless sites.isEmpty do
    modifyEnv fun env => ruleSites.addEntry env (name, sites.toList)

initialize assertionRegistry : SimplePersistentEnvExtension
    (Name × Option String × List Json) (Array (Name × Option String × List Json)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

def registerAssertions (name : Name) (operation : Option String)
    (diagnostics : List Json) : CommandElabM Unit := do
  unless diagnostics.isEmpty do
    modifyEnv fun env => assertionRegistry.addEntry env (name, operation, diagnostics)

def validateAssertionMessage (message : TSyntax `str) : CommandElabM Unit := do
  if ["missingKey", "emptyList", "counterUnderflow"].contains message.getString then
    throwErrorAt message "reserved refusal name '{message.getString}', choose another assertion message"

def assertionDiagnostic (stx : Syntax) (message : TSyntax `str) : CommandElabM (Option Json) := do
  validateAssertionMessage message
  let pos := (← getFileMap).toPosition (stx.getPos?.getD 0)
  let span := Json.mkObj [("file", toJson (← getFileName)), ("line", toJson pos.line),
    ("column", toJson (pos.column + 1))]
  pure (some (Json.mkObj [("span", span), ("message", toJson message.getString)]))

end Noctium
