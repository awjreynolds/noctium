import Noctium.Frontend
import Noctium.Compiler

open scoped Noctium
open Noctium.Helpers.Specialization

private def reversedRangeSource : Program := {
  declarations := [{
    id := ⟨0, 0⟩
    name := "range"
    parameters := [⟨"N", .natural⟩]
    result := .unit
    body := [
      .forRange "index" (.literal 3) (.parameter "N") [.evaluate (.ref "index")],
      .return none]
  }]
  exports := [{
    name := "reverse"
    target := ⟨0, 0⟩
    arguments := [.natural (.literal 2)]
  }]
}

noctium_generic_circuit reverse from reversedRangeSource entry "reverse"
