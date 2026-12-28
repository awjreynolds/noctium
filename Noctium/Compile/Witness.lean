import Noctium.Backend.Zkir
import Noctium.Witness

namespace Noctium.Witness
open Lean Helpers

def compileWithLimits (limits : Helpers.Limits) (program : Program) (entryName : String)
    (circuitName : String := "") (outputName : String := "")
    (rewrites : Backend.Zkir.Rewrites := .disabled) : Except Diagnostic Compiled := do
  let prepared ← prepareWithLimits limits program entryName circuitName outputName
  Witness.bind prepared (← Backend.Zkir.lowerCircuit prepared.circuit rewrites)

def compile (program : Program) (entryName : String) (circuitName : String := "")
    (outputName : String := "") (rewrites : Backend.Zkir.Rewrites := .disabled) :
    Except Diagnostic Compiled :=
  compileWithLimits {} program entryName circuitName outputName rewrites

def compileEntrypoint (prepared : PreparedEntrypoint) (ledger : List StateDecl)
    (rewrites : Backend.Zkir.Rewrites := .disabled) : Except Diagnostic Compiled := do
  let relation ← Backend.Zkir.lowerEntrypoint ledger prepared.entrypoint rewrites
  let (impact, boundaries) ← Backend.Impact.lowerWithEffectBoundaries ledger prepared.entrypoint
  bindLedger prepared relation impact.operations.length boundaries

def compileLedger (program : Program) (entryName : String) (ledger : List StateDecl)
    (circuitName : String := "") (rewrites : Backend.Zkir.Rewrites := .disabled) :
    Except Diagnostic (Entrypoint × Compiled) := do
  let prepared ← prepareLedger program entryName ledger circuitName
  return (prepared.entrypoint, ← compileEntrypoint prepared ledger rewrites)

def compileStateEntrypointWithWitness (program : Program) (entryName : String)
    (ledger : List StateDecl) (circuitName : String := "")
    (rewrites : Backend.Zkir.Rewrites := .disabled) :
    Except Diagnostic (Entrypoint × Option Compiled) := do
  let (entrypoint, prepared?) ← prepareStateEntrypoint program entryName ledger circuitName
  pure (entrypoint, ← prepared?.mapM (compileEntrypoint · ledger rewrites))

end Noctium.Witness

namespace Noctium.Compile

def shippedRewrites : Backend.Zkir.Rewrites := .rangeAndAssertions

end Noctium.Compile
