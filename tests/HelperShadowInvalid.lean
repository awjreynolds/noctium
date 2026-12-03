import Noctium.Frontend

open scoped Noctium
open Noctium Noctium.Helpers

private def helperShadowInvalidSource : Helpers.Program := {
  declarations := [
    {id := ⟨0, 0⟩, name := "measure", parameters := [⟨"value", .native⟩],
      result := .scalar .native, declaredPure := Bool.true,
      body := [.return (some (.ref "value"))]},
    {id := ⟨0, 1⟩, name := "shadowed", result := .scalar .native,
      declaredPure := Bool.true,
      body := [.bind "measure" (.scalar .native) (.native 0),
        .return (some (.call "measure" [.native 7]))]}]
  exports := [{name := "shadowed", target := ⟨0, 1⟩}]
}

noctium_helper_circuit helperShadowInvalid from helperShadowInvalidSource entry "shadowed"
