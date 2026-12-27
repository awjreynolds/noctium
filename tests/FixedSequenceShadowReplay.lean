import Noctium.Frontend

open scoped Noctium
open Noctium

namespace FixedSequenceShadowReplayFixture

private def shadowItemsWire : Helpers.Wire.Codec := {
  payload := .vector 2 (.scalar .native)
  frameBytes := 64
}

noctium_witness shadowItems(seed : Native) : Payload shadowItemsWire
noctium_witness shadowVisit(item : Native, outer : Native) : Native

noctium_witness_circuit shadowSequence using shadowItemsWire where
  let item : Native := 7
  let outer : Native := item
  for item in witness shadowItems(item) do
    let observed : Native := witness shadowVisit(item, outer)
    assert eq(observed, add(item, outer)), "check failed: eq(observed, add(item, outer))"
  end
  assert eq(item, outer), "item does not match outer"
  output result : Native := item
end

noctium_contract FixedSequenceShadowReplay where
  entry run uses shadowSequence where
    return restoredOuter : Native := result
  end
end

end FixedSequenceShadowReplayFixture
