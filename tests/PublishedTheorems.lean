import Lean
import Noctium.Compile
import Noctium.Passes
import Noctium.Verification.ShippedCertificate

open Lean

run_cmd do
  for theoremName in [
      ``Noctium.Compile.written_circuits,
      ``Noctium.Passes.pruneEntrypoint_run,
      ``Noctium.Verification.ShippedCertificate.checked_bytes_accepted_iff] do
    let some (.thmInfo _) := (← getEnv).find? theoremName
      | throwError "{theoremName} is not a theorem"
    let used ← collectAxioms theoremName
    for axiomName in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unapproved axiom {axiomName} in {theoremName}"
    logInfo m!"{theoremName}: {used}"
