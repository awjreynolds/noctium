import contracts.GuardedWitness

open Noctium Noctium.Helpers

#guard (Witness.compile guardedWitnessProgram "claim").isOk
#guard !(Helpers.compile (Witness.eraseProgram guardedWitnessProgram) "claim").isOk

private def noReleaseProgram : Program := {
  guardedWitnessProgram with declarations := guardedWitnessProgram.declarations.map fun declaration =>
    {declaration with body := [
      .bind "choice" (.scalar .bool) (.witnessCall "choice" "flag" []),
      .branch (.ref "choice") [.return (some (.native 1))] [.return (some (.native 2))]]}
}

#guard !(Witness.compile noReleaseProgram "claim").isOk
