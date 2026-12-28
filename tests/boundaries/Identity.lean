import Noctium.Target
import Noctium.Backend.Zkir

open Lean Noctium

def main : IO Unit := do
  let fixture ← IO.ofExcept (Json.parse (← IO.FS.readFile "tests/boundaries/identity.json"))
  let profile ← IO.ofExcept (fixture.getObjVal? "profile")
  let version ← IO.ofExcept (fixture.getObjVal? "zkirVersion")
  let manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile TargetProfile.currentManifest))
  unless profile == toJson TargetProfile.current && profile == manifest do
    throw (IO.userError "target profile mismatch")
  let circuit : Circuit := {name := "identity"}
  let ledger := Backend.Zkir.ledgerCallProgram {name := "identity", circuit} #[]
  let .ok standalone := Backend.Zkir.lowerCircuit circuit
    | throw (IO.userError "identity circuit refused")
  for program in [ledger, standalone] do
    unless (← IO.ofExcept (program.getObjVal? "version")) == version do
      throw (IO.userError "ZKIR version mismatch")
  IO.println "passed compiler target, manifest and both ZKIR versions"
