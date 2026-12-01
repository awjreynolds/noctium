import Noctium.Frontend

open scoped Noctium
open Noctium Noctium.Helpers

private def ambiguousHelpers : Helpers.Program := {
  declarations := [
    {id := ⟨0, 0⟩, name := "selected", parameters := [⟨"value", .uint 255⟩],
      result := .scalar .native, body := [.return (some (.cast .native (.ref "value")))]},
    {id := ⟨0, 1⟩, name := "selected", parameters := [⟨"value", .uint 65535⟩],
      result := .scalar .native, body := [.return (some (.cast .native (.ref "value")))]}]
}

noctium_witness_circuit ambiguousHelperCall with ambiguousHelpers where
  public value : UInt 3
  output result : Native := disclose(invoke(selected, [value]))
end
