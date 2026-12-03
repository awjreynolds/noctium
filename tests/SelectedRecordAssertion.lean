import Noctium.Frontend

open scoped Noctium
open Noctium
open Noctium.Helpers
open Noctium.Types

namespace SelectedRecordAssertion

private def innerWire : Helpers.Wire.Codec := {
  payload := .structure "SelectedRecordAssertion.Inner"
  frameBytes := 33
  composites := {structures := [{
    id := "SelectedRecordAssertion.Inner"
    fields := [
      {name := "amount", type := .scalar .native},
      {name := "fromLeft", type := .scalar .bool}
    ]
  }]}
}

private def outerWire : Helpers.Wire.Codec := {
  payload := .structure "SelectedRecordAssertion.Outer"
  frameBytes := 34
  composites := {structures := innerWire.composites.structures ++ [{
    id := "SelectedRecordAssertion.Outer"
    fields := [
      {name := "nested", type := innerWire.payload},
      {name := "marker", type := .scalar (.uint 255)}
    ]
  }]}
}

noctium_witness markLeft() : Native
noctium_witness markRight() : Native

noctium_witness_circuit compare using innerWire, outerWire where
  public choice : Bool
  public firstAllowed : Bool
  public secondAllowed : Bool
  let selected := if choice then
    let checked := assertUnit(firstAllowed, "left record denied") in
    let amount := witness markLeft() in
    record(Payload outerWire, {
      nested := record(Payload innerWire, {amount := amount, fromLeft := true}),
      marker := uint(1)
    })
  else
    let checked := assertUnit(secondAllowed, "right record denied") in
    let amount := witness markRight() in
    record(Payload outerWire, {
      nested := record(Payload innerWire, {amount := amount, fromLeft := false}),
      marker := uint(2)
    })
  output value : Native := disclose(field(field(selected, nested), amount))
end

#guard (Noctium.Witness.compile compare.__program
  "noctium.witness-circuit.SelectedRecordAssertion.compare.v1").isOk
#guard (compare.inputs.take 3).map (·.name) == ["choice", "firstAllowed", "secondAllowed"]
#guard compare.inputs.length == 5
#guard compare.outputs.map (·.name) == ["value"]

noctium_control compareHost from compare.__program
  entry "noctium.witness-circuit.SelectedRecordAssertion.compare.v1"

end SelectedRecordAssertion

noctium_contract SelectedRecordAssertion where
  entry compare uses SelectedRecordAssertion.compare where
    return result : Native := value
  end
end
