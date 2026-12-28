import Noctium.Modules.Expansion
import Noctium.Modules.Specialization

namespace Noctium.Modules

open Lean Noctium.Modules.Internal

/-- Expand a root, collect its visible circuits, and specialize each exact
source program in one issue46 batch session. The caller supplies source values
looked up from registered Lean constants, not cached generated programs. -/
def specializeRequestWithSources (moduleLimits : Limits)
    (specializationLimits : Noctium.Helpers.Specialization.Limits)
    (registry : Registry) (request : Request)
    (sources : List (Name × Noctium.Helpers.Specialization.Program)) :
    Except Diagnostic SpecializedModule := do
  if sources.length > moduleLimits.maxModules then resource {} "source program count"
  unless (sources.map (·.1)).eraseDups.length == sources.length do
    fail {} "duplicate source program identity in module request"
  let expansion ← expandWithLimits moduleLimits registry request.sourceName request.arguments
  let plan ← expansion.contractPlan expansion.root request.constructorInputs request.constructorHelper?
  plan.specializeWithSources specializationLimits sources

/-- Resolve one selected public type import to its checked specialization data.
The returned type keeps the original member identity through any import alias
or re-export spelling. -/
def importedType (registry : Registry) (request : Request)
    (viewName localName : String) : Except Diagnostic TypeInfo := do
  let expansion ← expandWithLimits {} registry request.sourceName request.arguments
  let some root := expansion.findInstance expansion.root
    | fail {} "Noctium imported type root instance is unavailable"
  let some view := root.imports.find? (·.name == viewName)
    | fail root.span s!"unknown module import view '{viewName}'"
  let binding ← match view.members.filter (fun member =>
      member.name == localName && member.kind == .type) with
    | [binding] => pure binding
    | [] => fail view.span s!"module view '{viewName}' does not expose '{localName}' as a type"
    | _ => fail view.span s!"module view '{viewName}' exposes ambiguous type '{localName}'"
  let some info := expansion.typeInfo binding.identity
    | fail binding.span s!"module type member '{localName}' has no checked type data"
  pure info

end Noctium.Modules
