import Noctium.Frontend
import Noctium.Compiler

open scoped Noctium
open Noctium Noctium.Helpers

private def helperShadowSource : Helpers.Program := {
  declarations := [
    {id := ⟨0, 0⟩, name := "measure", parameters := [⟨"value", .native⟩],
      result := .scalar .native, declaredPure := Bool.true,
      body := [.return (some (.ref "value"))]},
    {id := ⟨0, 1⟩, name := "outer", result := .scalar .native, declaredPure := Bool.true,
      body := [.return (some (.call "measure" [.native 7]))]},
    {id := ⟨0, 2⟩, name := "distinct", result := .scalar .native,
      declaredPure := Bool.true,
      body := [.bind "measured" (.scalar .native) (.native 0),
        .return (some (.call "measure" [.native 7]))]}]
  exports := [
    {name := "outer", target := ⟨0, 1⟩},
    {name := "distinct", target := ⟨0, 2⟩}]
}

noctium_helper_circuit helperShadowOuter from helperShadowSource entry "outer"
noctium_helper_circuit helperShadowDistinct from helperShadowSource entry "distinct"

noctium_contract HelperShadow where
  entry outer uses helperShadowOuter where
    return answer : Native := result
  end
  entry distinct uses helperShadowDistinct where
    return answer : Native := result
  end
end
