import proofs.ConfidentialTokenMintFreshSupply

open Noctium.Verification OpenZeppelinPort
open ConfidentialTokenMintFreshSupply (planReplay supplyProjection)
open ConfidentialTokenMintImpactMachine (capReads uint128Cell)

/-- Verify the emitted mint Impact plan on the supply-only conflict fixture. -/
private def replay (path : System.FilePath) : IO Unit := do
  let bytes := (← IO.FS.readBinFile path).data.toList
  unless ConfidentialTokenMintImpactPlan.check bytes do
    throw (IO.userError "mint Impact plan failed the typed layout check")
  let plan ← IO.ofExcept (ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree bytes))
  unless supplyProjection plan 16 16 ==
      some (55, capReads.set 14 (uint128Cell 16), some (.cell (uint128Cell 17))) do
    throw (IO.userError "supply 16 replay failed")
  if (planReplay plan 17 16).isSome then
    throw (IO.userError "stale supply replay succeeded")
  unless supplyProjection plan 17 17 ==
      some (55, capReads.set 14 (uint128Cell 17), some (.cell (uint128Cell 18))) do
    throw (IO.userError "replay with refreshed supply failed")
  IO.println "55 operations, 15 reads. Supply 16 advances to 17. A stale supply read refuses. A refreshed read advances to 18."

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the mint Impact plan path")
  replay path
