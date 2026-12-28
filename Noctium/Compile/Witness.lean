import Noctium.Backend.Zkir
import Noctium.Witness

namespace Noctium.Compile

def shippedRewrites : Backend.Zkir.Rewrites := .rangeAndAssertions

structure OutputSite where
  span : SourceSpan
  holds : Output → Bool

private def refusesWith (circuit : Circuit) (rewrites : Backend.Zkir.Rewrites) (message : String)
    (outputs : List Output) : Bool :=
  match Backend.Zkir.lowerCircuit {circuit with outputs, constraints := []} rewrites with
  | .ok _ => false
  | .error diagnostic => diagnostic.message == message

private def refusedSite? (circuit : Circuit) (rewrites : Backend.Zkir.Rewrites)
    (message : String) (sites : List OutputSite) : Option OutputSite :=
  if refusesWith circuit rewrites message [] then none else
    let refused := sites.filter fun site =>
      let outputs := circuit.outputs.filter site.holds
      !outputs.isEmpty && refusesWith circuit rewrites message outputs
    match refused with
    | [site] => some site
    | _ => none

def lowerAtSource (circuit : Circuit) (rewrites : Backend.Zkir.Rewrites)
    (sites : List OutputSite := []) : Except Diagnostic Lean.Json :=
  (Backend.Zkir.lowerCircuit circuit rewrites).mapError fun diagnostic =>
    if diagnostic.span != circuit.span then diagnostic else
      match refusedSite? circuit rewrites diagnostic.message sites with
      | some {span, ..} => {diagnostic with span}
      | none => diagnostic

def outputSites (program : Helpers.Program) (exportName : String) : List OutputSite :=
  let declaration? : Option Helpers.Declaration := do
    let selected ← program.exports.find? (·.name == exportName)
    program.declarations.find? (·.id == selected.target)
  match declaration? with
  | none => []
  | some declaration => match declaration.result, declaration.body.getLast? with
    | .composite (.structure id), _ =>
      let fields := (program.composites.structures.find? (·.id == id)).elim [] (·.fields)
      fields.map fun field =>
        let path := "result." ++ field.name
        {span := field.span
         holds := fun output => output.name == path || output.name.startsWith (path ++ ".")}
    | _, some (.return (some (.at span _))) => [{span, holds := fun _ => true}]
    | _, _ => []

end Noctium.Compile

namespace Noctium.Witness
open Lean Helpers

def compileWithLimits (limits : Helpers.Limits) (program : Program) (entryName : String)
    (circuitName : String := "") (outputName : String := "")
    (rewrites : Backend.Zkir.Rewrites := .disabled) : Except Diagnostic Compiled := do
  let prepared ← prepareWithLimits limits program entryName circuitName outputName
  Witness.bind prepared (← Compile.lowerAtSource prepared.circuit rewrites
    (Compile.outputSites program entryName))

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
