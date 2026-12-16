import proofs.ConfidentialTokenMintProcessorCases

def main (args : List String) : IO Unit := do
  let sidecar :: artifact :: cases := args
    | throw (IO.userError "expected sidecar, ZKIR artifact and four case paths")
  OpenZeppelinPort.ConfidentialTokenMintProcessorAgreement.run sidecar artifact
    (cases.map System.FilePath.mk)
