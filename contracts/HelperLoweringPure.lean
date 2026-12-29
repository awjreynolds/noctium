import Noctium.Frontend

open scoped Noctium
open Noctium Noctium.Helpers

namespace HelperLoweringPure

abbrev small : Ty := .uint 255

private def steps : Helpers.Program := {
  declarations := [{
    id := ⟨0, 0⟩, name := "step", parameters := [⟨"acc", small⟩, ⟨"part", small⟩],
    result := .scalar small,
    body := [.return (some (.cast small (.binary .add (.ref "acc") (.ref "part"))))]}]}

noctium_witness_circuit total with steps where
  public a : UInt 8
  public b : UInt 8
  public c : UInt 8
  let first : UInt 8 := uint(0)
  let parts := vector(a, b, c)
  let sum : UInt 8 := fold(first, [parts], fun acc part => step(acc, part))
  output total : UInt 8 := disclose(sum)
end

end HelperLoweringPure
