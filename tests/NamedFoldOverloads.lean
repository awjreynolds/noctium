import Noctium.Frontend

open scoped Noctium
open Noctium Noctium.Helpers

private def foldHelpers : Helpers.Program := {
  declarations := [
    {id := ⟨0, 0⟩, name := "step",
      parameters := [⟨"acc", .bool⟩, ⟨"flag", .bool⟩],
      result := .scalar .bool,
      body := [.return (some (.boolXor (.ref "acc") (.ref "flag")))]},
    {id := ⟨0, 1⟩, name := "step",
      parameters := [⟨"acc", .native⟩, ⟨"flag", .bool⟩],
      result := .scalar .native,
      body := [.return (some (.binary .add
        (.binary .mul (.ref "acc") (.native 10))
        (.select (.ref "flag") (.native 1) (.native 2))))]}]
}

noctium_witness_circuit namedFoldOverloads with foldHelpers where
  public firstFlag : Bool
  public secondFlag : Bool
  let flags := vector(firstFlag, secondFlag)
  let boolResult : Bool := fold(true, [flags],
    fun acc flag => invoke(step, [acc, flag]))
  let fieldResult : Native := fold(cast(Native, 3), [flags],
    fun acc flag => invoke(step, [acc, flag]))
  output foldedBool : Bool := disclose(boolResult)
  output foldedField : Native := disclose(fieldResult)
end

noctium_contract NamedFoldOverloads where
  entry compare uses namedFoldOverloads where
    return boolResult : Bool := foldedBool
    return fieldResult : Native := foldedField
  end
end
