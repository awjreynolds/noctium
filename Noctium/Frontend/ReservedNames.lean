import Lean.Elab.Command

namespace Noctium.Frontend
open Lean

def refuseReservedName (message : TSyntax `str) : Elab.Command.CommandElabM Unit := do
  if ["missingKey", "emptyList", "counterUnderflow"].contains message.getString then
    throwErrorAt message
      "reserved refusal name '{message.getString}', choose another assertion message"

end Noctium.Frontend
