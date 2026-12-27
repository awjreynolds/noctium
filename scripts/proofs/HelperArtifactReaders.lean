import proofs.HelperArtifactReaders
import Noctium.Verification.HelperCertificate

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected helper directory")
  IO.ofExcept Noctium.HelperArtifactReaders.pureCircuit
  for name in ["transfer", "batch", "settle"] do
    let read := fun (suffix : String) => do
      let path := System.FilePath.mk dir / s!"HelperLowering.Vault.{name}.{suffix}"
      return (← IO.FS.readBinFile path).data.toList
    IO.ofExcept (Noctium.HelperArtifactReaders.check name (← read "impact.json") (← read "zkir"))
    IO.println s!"{name}: helper lowering and effect certificate matched"
