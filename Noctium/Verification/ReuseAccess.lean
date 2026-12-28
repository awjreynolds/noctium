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

/-- Resolve private lowering helpers by their real names. A theorem stated with
such a name is about the compiler's own constant, so no copy can drift from it.
This adds names to the current scope only. It exports nothing and changes no
definition. -/
elab "open_lowering " names:ident+ : command => do
  openPrivate `Noctium.Backend.Zkir `Noctium.Backend.Zkir names

/-- The same for the input declarations the native validator expects. -/
elab "open_native_meaning " names:ident+ : command => do
  openPrivate `Noctium.Backend.NativeMeaning `Noctium.Backend.Native names

/-- The same for source layout validation. -/
elab "open_source " names:ident+ : command => do
  openPrivate `Noctium.IR.HashLayout `Noctium names

/-- The same for the composite type encoding and its layout. -/
elab "open_composite " names:ident+ : command => do
  openPrivate `Noctium.Types.Composite `Noctium.Types names

end Noctium.Verification.ReuseAccess
