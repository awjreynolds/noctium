import proofs.GuardedArtifactReaders
import Noctium.Verification.GuardedCallArtifacts
import Noctium.Verification.ShippedGuardedCertificate

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected guarded cell directory")
  let read := fun (suffix : String) => do
    let path := System.FilePath.mk dir / s!"GuardedScalarCellAdmission.update.{suffix}"
    return (← IO.FS.readBinFile path).data.toList
  IO.ofExcept (Noctium.GuardedArtifactReaders.check (← read "impact.json") (← read "zkir"))
  IO.println "Guarded update matched the baseline rows, plan, shipped certificate and both activity states."
