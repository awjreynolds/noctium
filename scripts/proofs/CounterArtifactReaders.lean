import proofs.CounterArtifactReaders

def checkCounterArtifacts (dir : System.FilePath) : IO Unit := do
  let read := fun (suffix : String) => do
    return (← IO.FS.readBinFile (dir / s!"NoctiumExamples.PrivateStateCounter.advance.{suffix}")).data.toList
  IO.ofExcept (Noctium.CounterArtifactReaders.check (← read "impact.json") (← read "zkir"))
  IO.println "PrivateStateCounter.advance certificate matched"

#eval show IO Unit from do
  if let some dir ← IO.getEnv "NOCTIUM_COUNTER_ARTIFACTS" then checkCounterArtifacts dir
