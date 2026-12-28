import proofs.ConfidentialTokenMintProcessorCases
import proofs.ConfidentialTokenMintComparison

open OpenZeppelinPort

def main (args : List String) : IO Unit := do
  let [original] := args | throw (IO.userError "expected default mint prefix")
  let before ← ConfidentialTokenMintComparison.readFiles original
  unless ConfidentialTokenMintComparison.check before do throw (IO.userError "wrong mint files")
  IO.ofExcept (ConfidentialTokenMintProcessorAgreement.checkInitialMemory before.relation.toList)
  IO.println "Mint processor matched three stored arguments and empty initial auxiliary lanes."
