import Noctium.Frontend.Core.Grammar
import Noctium.Frontend.Core.Expression.Shared

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

namespace Frontend.Core.Internal

def checkEntryName (names : List Name) (id : Ident) : CommandElabM Unit := do
  if names.contains id.getId then
    throwErrorAt id s!"Entry '{id.getId}' is already declared.\nhelp: Give each entry a unique name and update its callers."

private def unknownCircuit (circuit : Ident) : CommandElabM CircuitInfo := do
  let name := circuit.getId.toString
  let choices ← (circuitRegistry.getState (← getEnv)).toList.mapM fun info => do
    return (← unresolveNameGlobal info.declName).toString
  let hint := spellingHint name choices
  if hint.isEmpty then throwErrorAt circuit "entrypoint requires a registered Noctium circuit"
  throwErrorAt circuit s!"Unknown circuit '{name}'.{hint}"

/-- Source checks and the emitted entry use the same resolved circuit. -/
def entryCircuit (circuit : Ident) : CommandElabM CircuitInfo := do
  let some name ← try pure (some (← liftCoreM <| resolveGlobalConstNoOverload circuit)) catch _ => pure none
    | return ← unknownCircuit circuit
  let some info := (circuitRegistry.getState (← getEnv)).find? (·.declName == name)
    | return ← unknownCircuit circuit
  unless info.stateNominalFieldCells.isEmpty do
    throwErrorAt circuit "use 'entry from' to bind a structured nominal Field Cell circuit to its contract"
  unless info.stateNominalFieldMapKeys.isEmpty && info.stateNominalFieldMapValues.isEmpty do
    throwErrorAt circuit "use 'entry from' to bind a structured nominal Field Map circuit to its contract"
  unless info.stateNominalUIntCells.isEmpty && info.stateNominalUIntMaps.isEmpty do
    throwErrorAt circuit "use 'entry from' to bind a structured nominal UInt circuit to its contract"
  return info

def checkLedgerFunctionBody (body : Array (TSyntax `nlstatement)) : CommandElabM Unit := do
  for statement in body do
    for step in statement.raw.topDown do
      match step with
      | `(nlstatement| $_:ident($_:ident,*)) =>
        throwErrorAt step "nested ledger function calls are unsupported"
      | `(nlstatement| $effect:nleffect) =>
        match effect with
        | `(nleffect| read $_:nlpath as $_:ident)
        | `(nleffect| write $_:ident := $_:nlexpr)
        | `(nleffect| increment $_:nlpath by $_:nlexpr)
        | `(nleffect| $_:ident $_:nlpath to $_:nlexpr)
        | `(nleffect| decrement $_:nlpath by $_:nlexpr)
        | `(nleffect| assert $_:nlexpr, $_:str) => pure ()
        | _ => throwErrorAt step "unsupported ledger function operation"
      | _ => pure ()

end Frontend.Core.Internal

end Noctium
