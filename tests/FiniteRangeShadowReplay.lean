import Noctium.Frontend

open scoped Noctium
open Noctium

namespace FiniteRangeShadowReplayFixture

noctium_witness visit(index : Native, offset : Native) : Native

noctium_witness_circuit shadowRange where
  let index : Native := 7
  let offset : Native := 11
  for index in 1 ..< 3 do
    let observed : Native := witness visit(index, offset)
    assert eq(observed, add(index, offset)), "check failed: eq(observed, add(index, offset))"
  end
  let restored : Native := witness visit(index, offset)
  assert eq(restored, add(index, offset)), "check failed: eq(restored, add(index, offset))"
  output result : Native := index
end

noctium_contract FiniteRangeShadowReplay where
  entry run uses shadowRange where
    return restoredOuter : Native := result
  end
end

end FiniteRangeShadowReplayFixture
