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
    assert observed == add(index, offset), "check failed: observed == add(index, offset)"
  end
  let restored : Native := witness visit(index, offset)
  assert restored == add(index, offset), "check failed: restored == add(index, offset)"
  output result : Native := index
end

noctium_contract FiniteRangeShadowReplay where
  entry run uses shadowRange where
    return restoredOuter : Native := result
  end
end

end FiniteRangeShadowReplayFixture
