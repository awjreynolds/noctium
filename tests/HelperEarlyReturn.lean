import Noctium.Frontend

open scoped Noctium
open Noctium Noctium.Helpers

private def earlyReturnProgram : Program := {
  declarations := [{
    id := ⟨0, 0⟩, name := "choose"
    parameters := [⟨"early", .bool⟩, ⟨"amount", .native⟩]
    result := .scalar .native
    body := [
      .branch (.ref "early") [.return (some (.native 17))] [],
      .assert (.eq (.ref "amount") (.native 7)),
      .return (some (.ref "amount"))]},
    {id := ⟨0, 1⟩, name := "evaluate",
      parameters := [⟨"early", .bool⟩, ⟨"amount", .native⟩],
      result := .scalar .native,
      body := [.return (some (.call "choose" [.ref "early", .ref "amount"]))]}]
  exports := [{name := "evaluate", target := ⟨0, 1⟩, inputs := [
    {name := "early", ty := .bool, visibility := .public},
    {name := "amount", ty := .native, visibility := .public}]}]
}

noctium_helper_circuit earlyReturnHelper from earlyReturnProgram entry "evaluate"

noctium_contract HelperEarlyReturn where
  entry evaluate uses earlyReturnHelper where
    return observed : Native := result
  end
end
