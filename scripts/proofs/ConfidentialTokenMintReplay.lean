import proofs.ConfidentialTokenMintExamples
import proofs.ConfidentialTokenMintHistory
import proofs.ConfidentialTokenMintObserver
import proofs.ConfidentialTokenMintWitness
import proofs.ConfidentialTokenMintAgreement
import proofs.ConfidentialTokenMintHistoryExamples
import proofs.ConfidentialTokenMintImpactPlan

open Lean
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for modName in env.header.moduleNames, mod in env.header.moduleData do
    if modName.toString.startsWith "proofs.ConfidentialTokenMint" then
      for info in mod.constants do
        if info.isTheorem || info.isAxiom then
          for ax in ← Lean.collectAxioms info.name do
            unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
              throwError "unapproved axiom {ax} in {info.name}"
          count := count + 1
  logInfo m!"checked {count} theorems"

open OpenZeppelinPort

def main (args : List String) : IO Unit := do
  let [base] := args | throw (IO.userError "expected one mint artifact prefix")
  let zkir := System.FilePath.mk (base ++ ".zkir")
  let impact := System.FilePath.mk (base ++ ".impact.json")
  ConfidentialTokenMintNativeSupply.run zkir
  ConfidentialTokenMintNativeImpact.run impact
  ConfidentialTokenMintRelation.run zkir
  ConfidentialTokenMintNativeMeaning.run zkir
  ConfidentialTokenMintImpactPlan.run impact
  IO.println "Mint artifact checks and rejection controls passed"
