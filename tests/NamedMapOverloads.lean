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

noctium_witness_circuit namedMapOverloads with selectedMapHelpers where
  public firstFlag : Bool
  public secondFlag : Bool
  public firstCount : UInt 8
  public secondCount : UInt 8
  let flags := map([vector(firstFlag, secondFlag)], fun value => invoke(selected, [value]))
  let counts := map([vector(firstCount, secondCount)], fun value => invoke(selected, [value]))
  output firstFlagResult : Native := disclose(elementAt(flags, 0))
  output secondFlagResult : Native := disclose(elementAt(flags, 1))
  output firstCountResult : Native := disclose(elementAt(counts, 0))
  output secondCountResult : Native := disclose(elementAt(counts, 1))
end

noctium_contract NamedMapOverloads where
  entry compare uses namedMapOverloads where
    return first : Native := firstFlagResult
    return second : Native := secondFlagResult
    return third : Native := firstCountResult
    return fourth : Native := secondCountResult
  end
end
