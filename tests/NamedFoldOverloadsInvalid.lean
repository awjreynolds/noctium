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

noctium_witness_circuit invalidNamedFoldOverloads with foldHelpers where
  public seed : Bytes 1
  public flag : Bool
  output folded : Bytes 1 := fold(seed, [vector(flag)],
    fun acc item => invoke(step, [acc, item]))
end
