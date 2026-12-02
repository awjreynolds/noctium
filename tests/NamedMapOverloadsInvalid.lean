import Noctium.Frontend

open scoped Noctium
open Noctium Noctium.Helpers

private def selectedMapHelpers : Helpers.Program := {
  declarations := [
    {id := ⟨0, 0⟩, name := "selected", parameters := [⟨"value", .bool⟩],
      result := .scalar .native,
      body := [.return (some (.select (.ref "value") (.native 41) (.native 42)))]},
    {id := ⟨0, 1⟩, name := "selected", parameters := [⟨"value", .uint 255⟩],
      result := .scalar .native,
      body := [.return (some (.binary .add (.cast .native (.ref "value")) (.native 80)))]}]
}

noctium_witness_circuit invalidMapOverloads with selectedMapHelpers where
  public firstCount : Native
  public secondCount : Native
  let counts := map([vector(firstCount, secondCount)], fun value => invoke(selected, [value]))
  output first : Native := disclose(elementAt(counts, 0))
end
