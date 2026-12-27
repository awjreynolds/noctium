import proofs.TokenArtifactReaders

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected token directory")
  let checks := OpenZeppelinPort.TokenArtifactReaders.checks
  unless (checks.map Prod.fst).eraseDups.length == 9 do throw (IO.userError "missing token call")
  for (name, check) in checks do
    let read := fun (suffix : String) => do
      let file := System.FilePath.mk dir / s!"OpenZeppelinPort.ConfidentialToken.{name}.{suffix}"
      return (← IO.FS.readBinFile file).data.toList
    unless check (← read "zkir") (← read "impact.json") do
      throw (IO.userError s!"{name}: native token certificate refused emitted artifacts")
    IO.println s!"{name}: checked circuit and plan"
