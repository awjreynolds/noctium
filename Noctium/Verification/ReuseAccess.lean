import Lean
import Noctium.Backend.Zkir

namespace Noctium.Verification.ReuseAccess

open Lean Elab Command

def openPrivate (module space : Name) (names : Array Ident) : CommandElabM Unit := do
  for name in names do
    let declaration := mkPrivateNameCore module (space ++ name.getId)
    unless (← getEnv).contains declaration do
      throwErrorAt name "no private helper {declaration}"
    modifyScope fun scope =>
      {scope with openDecls := .explicit name.getId declaration :: scope.openDecls}

elab "open_native_meaning " names:ident+ : command => do
  openPrivate `Noctium.Backend.NativeMeaning `Noctium.Backend.Native names

elab "open_source " names:ident+ : command => do
  openPrivate `Noctium.IR.HashLayout `Noctium names

elab "open_composite " names:ident+ : command => do
  openPrivate `Noctium.Types.Composite `Noctium.Types names

end Noctium.Verification.ReuseAccess
