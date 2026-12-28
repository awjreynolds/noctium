import Noctium.Frontend

open scoped Noctium
open Noctium
open Noctium.Helpers

def nativeBranchProgram : Program := {
  declarations := [{
    id := ⟨0, 0⟩, name := "main"
    parameters := [⟨"enabled", .bool⟩, ⟨"value", .native⟩]
    result := .scalar .native
    body := [
      .bind "outer" (.scalar .native) (.ref "value"),
      .branch (.disclose {} (.ref "enabled")) [
        .bind "outer" (.scalar .native) (.native 99),
        .assert (.eq (.ref "value") (.native 7)),
        .evaluate (.cast (.uint 7) (.ref "value"))] [],
      .return (some (.ref "outer"))]}]
  exports := [{name := "update", target := ⟨0, 0⟩, inputs := [
    {name := "enabled", ty := .bool, visibility := .private},
    {name := "value", ty := .native, visibility := .public}]}]
}

noctium_helper_circuit nativeBranchValues from nativeBranchProgram entry "update"

noctium_contract NativeHelperBranches where
  cell balance : Native
  entry update uses nativeBranchValues where
    if disclose(enabled) then {
      write balance := result
    } else {
    }
    return observed : Native := result
  end
end
