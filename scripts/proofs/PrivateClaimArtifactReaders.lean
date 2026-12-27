import Noctium.Verification.ArtifactBytes
import proofs.PrivateClaimArtifactReaders

def main (args : List String) : IO Unit := do
  let [standalone, ledger, profile] := args | throw (IO.userError "expected claim directories and profile")
  let read := fun (path : System.FilePath) => do
    return (← IO.FS.readBinFile path).data.toList
  let dir := System.FilePath.mk ledger
  IO.ofExcept (Noctium.PrivateClaimArtifactReaders.check
    (← read (System.FilePath.mk standalone / "claimRelation.zkir"))
    (← read (dir / "PrivateClaim.claim.impact.json"))
    (← read (dir / "PrivateClaim.claim.zkir")) (← read profile))
  IO.println "PrivateClaim matched standalone program, symbolic plan, call program and profile."
