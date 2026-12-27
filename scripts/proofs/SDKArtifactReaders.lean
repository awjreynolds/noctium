import proofs.SDKArtifactReaders

open Lean Noctium.SDKArtifactReaders

def main (args : List String) : IO Unit := do
  let [constructor, witness] := args | throw (IO.userError "expected constructor and witness directories")
  let read := fun (dir stem suffix : String) => do
    let path := System.FilePath.mk dir / (stem ++ "." ++ suffix)
    IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let check := read constructor "ConstructorPreflight.inspect"
  IO.ofExcept (inspect (← check "impact.json") (← check "zkir"))
  let claim := read witness "TypedWitness.ScalarWitness.claim"
  IO.ofExcept (scalarClaim (← claim "impact.json") (← claim "zkir"))
  let arguments := read witness "TypedWitness.PairCallArguments.claim"
  let callee := read witness "TypedWitness.PairWitness.claim"
  let caller := read witness "TypedWitness.PairCaller.forward"
  IO.ofExcept (pair (← arguments "impact.json") (← arguments "zkir")
    (← callee "impact.json") (← callee "zkir") (← caller "impact.json") (← caller "zkir"))
  IO.println "SDK artifact readers matched five plans and relations, evaluated schedules and ABI frames."
