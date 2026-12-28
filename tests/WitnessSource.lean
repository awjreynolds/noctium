import contracts.WitnessSource

open Noctium Noctium.Helpers
open scoped Noctium

namespace TypedWitness

#guard (Witness.compile scalarProgram "scalar").isOk
#guard (Witness.compile pairProgram "pair").isOk
#guard (Witness.compile emptyProgram "empty").isOk
#guard (Witness.compile unitProgram "unit").isOk

def leakingPair : Program := {pairProgram with declarations := pairProgram.declarations.map fun declaration =>
  if declaration.id == ⟨0, 1⟩ then {declaration with body := [
    .return (some (.call "fetchPair" [.ref "request"]))]} else declaration}

#guard !(Witness.compile leakingPair "pair").isOk
#guard !(Witness.compile {scalarProgram with witnesses := []} "scalar").isOk
#guard !(Witness.compile {scalarProgram with witnesses := scalarProgram.witnesses ++ scalarProgram.witnesses} "scalar").isOk

def duplicateSites : Program := {scalarProgram with declarations := scalarProgram.declarations.map fun declaration =>
  if declaration.id == ⟨0, 0⟩ then {declaration with body := [
    .evaluate (.witnessCall "same" "lookup" [.ref "seed"]),
    .return (some (.witnessCall "same" "lookup" [.ref "seed"]))]} else declaration}

#guard !(Witness.compile duplicateSites "scalar").isOk

def reservedCommitProvider : Program := {unitProgram with witnesses := [
  {name := "unit", operation := "private_state.compare_exchange.v1", capability := "unit", result := .unit}]}

#guard !(Witness.compile reservedCommitProvider "unit").isOk

def privateControlLeak : Program := {
  witnesses := [{name := "flag", operation := "noctium.flag.v1", capability := "flag", result := .scalar .bool}]
  declarations := [{id := ⟨0, 0⟩, name := "leak", result := .scalar .native, body := [
    .branch (.witnessCall "flag-call" "flag" []) [.return (some (.native 1))] [.return (some (.native 0))]]}]
  exports := [{name := "leak", target := ⟨0, 0⟩}]
}

#guard !(Control.compileTypedWithLimits {} privateControlLeak "leak").isOk

end TypedWitness
