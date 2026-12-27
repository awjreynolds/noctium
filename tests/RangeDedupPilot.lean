import Noctium.Compiler

open Noctium
open scoped Noctium

noctium_circuit rangeDedupArtifactPilot where
  public value : UInt 8
  public marker : Native
  output first : UInt 8 := disclose(cast(UInt 8, value))
  output middle : Native := disclose(marker)
  output last : UInt 8 := disclose(cast(UInt 8, value))
end

noctium_contract RangeDedupArtifactPilot where
  entry echo uses rangeDedupArtifactPilot where
    return firstResult : UInt 8 := first
    return middleResult : Native := middle
    return lastResult : UInt 8 := last
  end
end

def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "expected an output directory")
  let [ep] := RangeDedupArtifactPilot.entrypoints | throw (IO.userError "expected echo")
  let (_, relation) ← IO.ofExcept ((Backend.Zkir.lowerPrunedEntrypoint
    RangeDedupArtifactPilot.state (Passes.pruneEntrypoint ep) .disabled).mapError (·.message))
  IO.FS.createDirAll directory
  IO.FS.writeFile (System.FilePath.mk directory / "default.zkir") (relation.pretty ++ "\n")
