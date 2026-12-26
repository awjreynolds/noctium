import Noctium.Authoring

open scoped Noctium

namespace ReadableNominalScalarSerialization

noctium_field_type Commitment := Field
noctium_field_type OtherField := Field
noctium_uint_type Quantity := UInt 7
noctium_uint_type OtherQuantity := UInt 7

noctium_witness_circuit transcode where
  private commitmentWire : Bytes 34
  private quantityWire : Bytes 3
  let commitment : Commitment := deserialize(Commitment, commitmentWire)
  let quantity : Quantity := deserialize(Quantity, quantityWire)
  output commitmentEncoding : Bytes 34 := disclose(serialize(commitment, 34))
  output quantityEncoding : Bytes 3 := disclose(serialize(quantity, 3))
end

noctium_contract Codec where
  entry transcode uses transcode where
    return commitment : Bytes 34 := commitmentEncoding
    return quantity : Bytes 3 := quantityEncoding
  end
end

/-- error: nominal Field values require an explicit cast and must match the target type -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsRawField where
  public wire : Bytes 34
  output value : Native := deserialize(Commitment, wire)
end

/-- error: nominal Field values require an explicit cast and must match the target type -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsOtherField where
  public wire : Bytes 34
  output value : OtherField := deserialize(Commitment, wire)
end

/-- error: nominal UInt values require an explicit cast and must match the target type -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsOtherUInt where
  public wire : Bytes 3
  output value : OtherQuantity := deserialize(Quantity, wire)
end

end ReadableNominalScalarSerialization
