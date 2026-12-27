import proofs.ConfidentialTokenMintProcessorCases
import proofs.ConfidentialTokenMintComparison

open OpenZeppelinPort

def main (args : List String) : IO Unit := do
  let [original, optimized] := args | throw (IO.userError "expected both mint prefixes")
  let before ← ConfidentialTokenMintComparison.readFiles original
  let after ← ConfidentialTokenMintComparison.readFiles optimized
  unless ConfidentialTokenMintComparison.check before after do throw (IO.userError "wrong mint files")
  IO.ofExcept (ConfidentialTokenMintProcessorAgreement.checkInitialMemory after.relation.toList)
  IO.println "Mint processor matched three stored arguments and empty initial auxiliary lanes."
