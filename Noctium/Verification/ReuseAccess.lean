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

/-- Resolve private helpers for the input declarations that the native validator expects by their real
names. This adds names to the current scope only. It exports nothing and changes no definition. -/
elab "open_native_meaning " names:ident+ : command => do
  openPrivate `Noctium.Backend.NativeMeaning `Noctium.Backend.Native names

/-- The same for source layout validation. -/
elab "open_source " names:ident+ : command => do
  openPrivate `Noctium.IR `Noctium names

/-- The same for the composite type encoding and its layout. -/
elab "open_composite " names:ident+ : command => do
  openPrivate `Noctium.Types.Composite `Noctium.Types names

end Noctium.Verification.ReuseAccess
