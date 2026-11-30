import Noctium.Frontend

open scoped Noctium
open Noctium

namespace NestedMaybeBytes4

private def maybeBytes4Wire : Helpers.Wire.Codec :=
  let payload : Types.CompositeType := .bytes 4
  -- Use the nominal type that some and none generate for this payload.
  let id := s!"NestedMaybeBytes4.inspect.MaybeComposite{hash (payload.fingerprint {})}"
  Helpers.Wire.maybe id {payload, frameBytes := 4}

noctium_witness_circuit inspect using maybeBytes4Wire where
  public outer : Bool
  public inner : Bool
  public value : Bytes 4
  output result := if outer then
    some(if inner then some(value) else none(Bytes 4))
  else none(Payload maybeBytes4Wire)
end

end NestedMaybeBytes4

noctium_contract NestedMaybeBytes4 where
  entry inspect uses NestedMaybeBytes4.inspect where
    return result
  end
end
