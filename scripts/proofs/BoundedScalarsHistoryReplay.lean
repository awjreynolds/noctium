import proofs.BoundedScalarsObservedHistory

open Lean Noctium Noctium.Verification Noctium.BoundedScalarsVerification
open BoundedScalarsObservedHistory (cellTotal)

/-- The Lean model chooses each decision from the canonical frame and actual
prior. Only an accepted step supplies a decoded successor to the next step. -/
private def observe (plan : ArtifactBytes.Bytes) (prior : Nat) (input : Inputs) :
    IO (Nat × Json) := do
  let frame := BoundedScalarsABI.encode input
  let accepted := BoundedScalarsABI.checkFrame frame prior
  let next ← if accepted then do
      let some observed := BoundedScalarsObservedSoundness.applyPlan plan frame prior prior |
        throw (IO.userError "modeled BoundedScalars history lost an accepted step")
      let some total := cellTotal observed |
        throw (IO.userError "modeled BoundedScalars history has an invalid successor cell")
      pure total
    else pure prior
  return (next, Json.mkObj [
    ("expected", toJson input.expected), ("left", toJson input.left), ("right", toJson input.right),
    ("prior", toJson prior), ("accepted", toJson accepted), ("next", toJson next)])

def main (args : List String) : IO Unit := do
  let [directory, destination] := args |
    throw (IO.userError "expected a BoundedScalars artifact directory and history output path")
  let dir := System.FilePath.mk directory
  let plan := (← IO.FS.readBinFile (dir / "BoundedScalars.apply.impact.json")).data.toList
  let call := (← IO.FS.readBinFile (dir / "BoundedScalars.apply.zkir")).data.toList
  unless BoundedScalarsIdentity.check BoundedScalarsRelation.program BoundedScalarsImpact.referencePlan plan call do
    throw (IO.userError "BoundedScalars.apply artifact certificate failed")
  -- Refuse a wrong sum between two zero writes. A positive write then
  -- prevents both a zero retry and another otherwise valid positive call.
  let requests : List Inputs := [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨0, 0, 0⟩, ⟨3, 1, 2⟩, ⟨0, 0, 0⟩, ⟨4, 2, 2⟩]
  let (_, rows) ← requests.foldlM (init := (0, #[])) fun (prior, rows) input => do
    let (next, row) ← observe plan prior input
    pure (next, rows.push row)
  IO.FS.writeFile destination ((Json.arr rows).compress ++ "\n")
