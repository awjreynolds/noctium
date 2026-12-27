import SelectedRecordAssertion

/-! Write the host plan that the Swift package test reads. The compiler emits a plan bound to its
circuit, but the package test runs the witness calls alone, so it needs this plan without a binding. -/

open Noctium

private def hostPlan : Except Diagnostic Lean.Json :=
  Control.compileTypedWithLimits {} SelectedRecordAssertion.compare.__program
    "noctium.witness-circuit.SelectedRecordAssertion.compare.v1"
    (assertionDiagnostics := SelectedRecordAssertion.compare.__observation.assertionDiagnostics.map
      fun diagnostic => (diagnostic.span, diagnostic.message))

def main (args : List String) : IO Unit := do
  let [directory] := args
    | throw (IO.userError "usage: lean --run tests/SelectedRecordAssertionHostPlan.lean DIRECTORY")
  let plan ← IO.ofExcept (hostPlan.mapError (·.message))
  IO.FS.createDirAll directory
  IO.FS.writeFile (System.FilePath.mk directory / "compareHost.control.json") (plan.pretty ++ "\n")
