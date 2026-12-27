import proofs.CacheArtifactReaders
import Noctium.Verification.ScalarCache
import Noctium.Verification.ScalarLowering

def main : IO Unit := do
  IO.ofExcept Noctium.CacheArtifactReaders.check
  IO.println "Seven cache hits matched their keys, operands, decoded rows and reused destinations."
