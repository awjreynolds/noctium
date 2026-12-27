import proofs.ScalarArtifactReaders
import Noctium.Verification.GenericStateAcceptedSoundness
import Noctium.Verification.GenericStateConverseCompleteness
import Noctium.Verification.RangeDedup
import Noctium.Verification.RangeDedupKernel
import Noctium.Verification.RangeDedupAcceptedEntrypoint
import Noctium.Verification.ScalarTranslationSoundness
import Noctium.Verification.ScalarCircuitWitness
import Noctium.Verification.ShippedCertificate

def main (args : List String) : IO Unit := do
  let [bounded, optimized, standalone] := args | throw (IO.userError "expected three bounded builds")
  let read := fun (dir file : String) => do
    return (← IO.FS.readBinFile (System.FilePath.mk dir / file)).data.toList
  let plan ← read bounded "BoundedScalars.apply.impact.json"
  unless plan == (← read optimized "BoundedScalars.apply.impact.json") do
    throw (IO.userError "comparison reuse changed the bounded plan")
  IO.ofExcept (Noctium.ScalarArtifactReaders.check plan (← read bounded "BoundedScalars.apply.zkir")
    (← read optimized "BoundedScalars.apply.zkir") (← read standalone "boundedRelation.zkir"))
  IO.println "BoundedScalars matched the raw ABI, shipped call, both rewrite modes and standalone circuit."
