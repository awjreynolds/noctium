import Noctium.Authoring
import Noctium.Backend.NativeProducer
import Noctium.Backend.Zkir

open scoped Noctium
open Noctium
open Noctium.Helpers

namespace SerializationConformance

noctium_witness_circuit boolean where
  private frame : Bytes 3
  let decoded := deserialize(Bool, frame)
  output value : Bool := disclose(decoded)
  output encoded : Bytes 3 := disclose(serialize(decoded, 3))
end

private def structEmptyWire : Wire.Codec := {
  payload := .structure "SerializationConformance.Empty"
  frameBytes := 0
  composites := {
    structures := [
      {id := "SerializationConformance.Empty", fields := []}
    ]
  }
}

noctium_witness_circuit structEmpty using structEmptyWire where
  private frame : Bytes 2
  let decoded := decode(structEmptyWire, deserialize(Bytes 0, frame))
  output value := disclose(decoded)
  output encoded : Bytes 2 := disclose(serialize(encode(structEmptyWire, decoded), 2))
end

noctium_witness_circuit uint8 where
  private frame : Bytes 3
  let decoded := deserialize(UInt 8, frame)
  output value : UInt 8 := disclose(decoded)
  output encoded : Bytes 3 := disclose(serialize(decoded, 3))
end

noctium_witness_circuit uint16 where
  private frame : Bytes 4
  let decoded := deserialize(UInt 16, frame)
  output value : UInt 16 := disclose(decoded)
  output encoded : Bytes 4 := disclose(serialize(decoded, 4))
end

noctium_witness_circuit uint64 where
  private frame : Bytes 10
  let decoded := deserialize(UInt 64, frame)
  output value : UInt 64 := disclose(decoded)
  output encoded : Bytes 10 := disclose(serialize(decoded, 10))
end

noctium_witness_circuit uint128 where
  private frame : Bytes 18
  let decoded := deserialize(UInt 128, frame)
  output value : UInt 128 := disclose(decoded)
  output encoded : Bytes 18 := disclose(serialize(decoded, 18))
end

noctium_witness_circuit uint248 where
  private frame : Bytes 33
  let decoded := deserialize(UInt 248, frame)
  output value : UInt 248 := disclose(decoded)
  output encoded : Bytes 33 := disclose(serialize(decoded, 33))
end

noctium_witness_circuit uintMax999 where
  private frame : Bytes 4
  let decoded := deserialize(UIntRange 1000, frame)
  output value : UIntRange 1000 := disclose(decoded)
  output encoded : Bytes 4 := disclose(serialize(decoded, 4))
end

noctium_witness_circuit uintMax256 where
  private frame : Bytes 4
  let decoded := deserialize(UIntRange 257, frame)
  output value : UIntRange 257 := disclose(decoded)
  output encoded : Bytes 4 := disclose(serialize(decoded, 4))
end

noctium_witness_circuit uintMax0 where
  private frame : Bytes 2
  let decoded := deserialize(UIntRange 1, frame)
  output value : UIntRange 1 := disclose(decoded)
  output encoded : Bytes 2 := disclose(serialize(decoded, 2))
end

noctium_witness_circuit field where
  private frame : Bytes 34
  let decoded := deserialize(Native, frame)
  output value : Native := disclose(decoded)
  output encoded : Bytes 34 := disclose(serialize(decoded, 34))
end

noctium_witness_circuit jubjubScalar where
  private frame : Bytes 34
  let decoded := deserialize(JubjubScalar, frame)
  output value : JubjubScalar := disclose(decoded)
  output encoded : Bytes 34 := disclose(serialize(decoded, 34))
end

noctium_witness_circuit secp256k1Base where
  private frame : Bytes 34
  let decoded := deserialize(Secp256k1Base, frame)
  output value : Secp256k1Base := disclose(decoded)
  output encoded : Bytes 34 := disclose(serialize(decoded, 34))
end

noctium_witness_circuit secp256k1Scalar where
  private frame : Bytes 34
  let decoded := deserialize(Secp256k1Scalar, frame)
  output value : Secp256k1Scalar := disclose(decoded)
  output encoded : Bytes 34 := disclose(serialize(decoded, 34))
end

noctium_witness_circuit secp256r1Base where
  private frame : Bytes 34
  let decoded := deserialize(Secp256r1Base, frame)
  output value : Secp256r1Base := disclose(decoded)
  output encoded : Bytes 34 := disclose(serialize(decoded, 34))
end

noctium_witness_circuit secp256r1Scalar where
  private frame : Bytes 34
  let decoded := deserialize(Secp256r1Scalar, frame)
  output value : Secp256r1Scalar := disclose(decoded)
  output encoded : Bytes 34 := disclose(serialize(decoded, 34))
end

noctium_witness_circuit curve25519Base where
  private frame : Bytes 34
  let decoded := deserialize(Curve25519Base, frame)
  output value : Curve25519Base := disclose(decoded)
  output encoded : Bytes 34 := disclose(serialize(decoded, 34))
end

noctium_witness_circuit curve25519Scalar where
  private frame : Bytes 34
  let decoded := deserialize(Curve25519Scalar, frame)
  output value : Curve25519Scalar := disclose(decoded)
  output encoded : Bytes 34 := disclose(serialize(decoded, 34))
end

noctium_witness_circuit bytes0 where
  private frame : Bytes 2
  let decoded := deserialize(Bytes 0, frame)
  output value : Bytes 0 := disclose(decoded)
  output encoded : Bytes 2 := disclose(serialize(decoded, 2))
end

noctium_witness_circuit bytes4 where
  private frame : Bytes 6
  let decoded := deserialize(Bytes 4, frame)
  output value : Bytes 4 := disclose(decoded)
  output encoded : Bytes 6 := disclose(serialize(decoded, 6))
end

noctium_witness_circuit bytes32 where
  private frame : Bytes 34
  let decoded := deserialize(Bytes 32, frame)
  output value : Bytes 32 := disclose(decoded)
  output encoded : Bytes 34 := disclose(serialize(decoded, 34))
end

private def enumColorWire : Wire.Codec := {
  payload := .enumeration "SerializationConformance.Color"
  frameBytes := 1
  composites := {
    enumerations := [
      {id := "SerializationConformance.Color", variants :=
        [{name := "red"}, {name := "green"}, {name := "blue"}]}
    ]
  }
}

noctium_witness_circuit enumColor using enumColorWire where
  private frame : Bytes 3
  let decoded := decode(enumColorWire, deserialize(Bytes 1, frame))
  output value := disclose(decoded)
  output encoded : Bytes 3 := disclose(serialize(encode(enumColorWire, decoded), 3))
end

private def enumOnlyWire : Wire.Codec := {
  payload := .enumeration "SerializationConformance.Only"
  frameBytes := 0
  composites := {
    enumerations := [
      {id := "SerializationConformance.Only", variants :=
        [{name := "only"}]}
    ]
  }
}

noctium_witness_circuit enumOnly using enumOnlyWire where
  private frame : Bytes 2
  let decoded := decode(enumOnlyWire, deserialize(Bytes 0, frame))
  output value := disclose(decoded)
  output encoded : Bytes 2 := disclose(serialize(encode(enumOnlyWire, decoded), 2))
end

private def vector3Wire : Wire.Codec := {
  payload := .vector 3 (.scalar (.uint 65535))
  frameBytes := 6
}

noctium_witness_circuit vector3 using vector3Wire where
  private frame : Bytes 8
  let decoded := decode(vector3Wire, deserialize(Bytes 6, frame))
  output value := disclose(decoded)
  output encoded : Bytes 8 := disclose(serialize(encode(vector3Wire, decoded), 8))
end

private def vector0Wire : Wire.Codec := {
  payload := .vector 0 (.scalar .native)
  frameBytes := 0
}

noctium_witness_circuit vector0 using vector0Wire where
  private frame : Bytes 2
  let decoded := decode(vector0Wire, deserialize(Bytes 0, frame))
  output value := disclose(decoded)
  output encoded : Bytes 2 := disclose(serialize(encode(vector0Wire, decoded), 2))
end

private def vector2Wire : Wire.Codec := {
  payload := .vector 2 (.scalar .bool)
  frameBytes := 2
}

noctium_witness_circuit vector2 using vector2Wire where
  private frame : Bytes 4
  let decoded := decode(vector2Wire, deserialize(Bytes 2, frame))
  output value := disclose(decoded)
  output encoded : Bytes 4 := disclose(serialize(encode(vector2Wire, decoded), 4))
end

private def tuple3Wire : Wire.Codec := {
  payload := .tuple [.scalar .bool, .scalar (.uint 65535), .scalar .native]
  frameBytes := 35
}

noctium_witness_circuit tuple3 using tuple3Wire where
  private frame : Bytes 37
  let decoded := decode(tuple3Wire, deserialize(Bytes 35, frame))
  output value := disclose(decoded)
  output encoded : Bytes 37 := disclose(serialize(encode(tuple3Wire, decoded), 37))
end

private def tuple0Wire : Wire.Codec := {
  payload := .tuple []
  frameBytes := 0
}

noctium_witness_circuit tuple0 using tuple0Wire where
  private frame : Bytes 2
  let decoded := decode(tuple0Wire, deserialize(Bytes 0, frame))
  output value := disclose(decoded)
  output encoded : Bytes 2 := disclose(serialize(encode(tuple0Wire, decoded), 2))
end

private def tuple2Wire : Wire.Codec := {
  payload := .tuple [.scalar .bool, .scalar .native]
  frameBytes := 33
}

noctium_witness_circuit tuple2 using tuple2Wire where
  private frame : Bytes 35
  let decoded := decode(tuple2Wire, deserialize(Bytes 33, frame))
  output value := disclose(decoded)
  output encoded : Bytes 35 := disclose(serialize(encode(tuple2Wire, decoded), 35))
end

private def structTransferWire : Wire.Codec := {
  payload := .structure "SerializationConformance.Transfer"
  frameBytes := 13
  composites := {
    structures := [
      {id := "SerializationConformance.Transfer", fields := [
        {name := "ok", type := .scalar .bool},
        {name := "amount", type := .scalar (.uint 18446744073709551615)},
        {name := "to", type := .bytes 4}
      ]}
    ]
  }
}

noctium_witness_circuit structTransfer using structTransferWire where
  private frame : Bytes 15
  let decoded := decode(structTransferWire, deserialize(Bytes 13, frame))
  output value := disclose(decoded)
  output encoded : Bytes 15 := disclose(serialize(encode(structTransferWire, decoded), 15))
end

private def structZeroSizedWire : Wire.Codec := {
  payload := .structure "SerializationConformance.ZeroSized"
  frameBytes := 1
  composites := {
    structures := [
      {id := "SerializationConformance.ZeroSized", fields := [
        {name := "a", type := .scalar (.uint 0)},
        {name := "b", type := .scalar .bool},
        {name := "c", type := .enumeration "SerializationConformance.One"}
      ]}
    ]
    enumerations := [
      {id := "SerializationConformance.One", variants :=
        [{name := "one"}]}
    ]
  }
}

noctium_witness_circuit structZeroSized using structZeroSizedWire where
  private frame : Bytes 3
  let decoded := decode(structZeroSizedWire, deserialize(Bytes 1, frame))
  output value := disclose(decoded)
  output encoded : Bytes 3 := disclose(serialize(encode(structZeroSizedWire, decoded), 3))
end

private def structOuterWire : Wire.Codec := {
  payload := .structure "SerializationConformance.Outer"
  frameBytes := 69
  composites := {
    structures := [
      {id := "SerializationConformance.Entry", fields := [
        {name := "id", type := .scalar (.uint 65535)},
        {name := "scalar", type := .scalar .jubjubScalar}
      ]},
      {id := "SerializationConformance.Outer", fields := [
        {name := "entries", type := .vector 2 (.structure "SerializationConformance.Entry")},
        {name := "flag", type := .scalar .bool}
      ]}
    ]
  }
}

noctium_witness_circuit structOuter using structOuterWire where
  private frame : Bytes 71
  let decoded := decode(structOuterWire, deserialize(Bytes 69, frame))
  output value := disclose(decoded)
  output encoded : Bytes 71 := disclose(serialize(encode(structOuterWire, decoded), 71))
end

private def structMaybeWire : Wire.Codec := {
  payload := .structure "SerializationConformance.Maybe"
  frameBytes := 3
  composites := {
    structures := [
      {id := "SerializationConformance.Maybe", fields := [
        {name := "is_some", type := .scalar .bool},
        {name := "value", type := .scalar (.uint 65535)}
      ]}
    ]
  }
}

noctium_witness_circuit structMaybe using structMaybeWire where
  private frame : Bytes 5
  let decoded := decode(structMaybeWire, deserialize(Bytes 3, frame))
  output value := disclose(decoded)
  output encoded : Bytes 5 := disclose(serialize(encode(structMaybeWire, decoded), 5))
end

private def structMaybeBooleanWire : Wire.Codec := {
  payload := .structure "SerializationConformance.MaybeBoolean"
  frameBytes := 2
  composites := {
    structures := [
      {id := "SerializationConformance.MaybeBoolean", fields := [
        {name := "is_some", type := .scalar .bool},
        {name := "value", type := .scalar .bool}
      ]}
    ]
  }
}

noctium_witness_circuit structMaybeBoolean using structMaybeBooleanWire where
  private frame : Bytes 4
  let decoded := decode(structMaybeBooleanWire, deserialize(Bytes 2, frame))
  output value := disclose(decoded)
  output encoded : Bytes 4 := disclose(serialize(encode(structMaybeBooleanWire, decoded), 4))
end

noctium_witness_circuit booleanPadded where
  private frame : Bytes 4
  output value : Bool := disclose(deserialize(Bool, frame))
end

private def paddedWire : Wire.Codec := {
  payload := .tuple [.scalar .bool]
  frameBytes := 2
}

noctium_witness_circuit structPadded using paddedWire where
  private frame : Bytes 4
  output value := disclose(decode(paddedWire, deserialize(Bytes 2, frame)))
end

private def nestedWire : Wire.Codec :=
  Wire.either "SerializationConformance.Choice"
    (Wire.maybe "SerializationConformance.OptionalScalar"
      {payload := .tuple [.vector 1 (.scalar (.foreign (.scalar .secp256r1)))], frameBytes := 32})
    {payload := .scalar .bool, frameBytes := 1}

noctium_witness_circuit structChoice using nestedWire where
  private frame : Bytes 37
  output value := disclose(decode(nestedWire, deserialize(Bytes 35, frame)))
end

private def emptyPaddedWire : Wire.Codec := {tuple0Wire with frameBytes := 2}

noctium_witness_circuit structEmptyPadded using emptyPaddedWire where
  private frame : Bytes 4
  let decoded := decode(emptyPaddedWire, deserialize(Bytes 2, frame))
  output encoded : Bytes 4 := disclose(serialize(encode(emptyPaddedWire, decoded), 4))
end

noctium_contract Codec where
  entry structEmptyPadded uses structEmptyPadded where
    return encoding : Bytes 4 := encoded
  end
  entry structChoice uses structChoice where
    return value
  end
  entry booleanPadded uses booleanPadded where
    return result : Bool := value
  end
  entry structPadded uses structPadded where
    return value
  end
  entry boolean uses boolean where
    return result : Bool := value
    return encoding : Bytes 3 := encoded
  end
  entry structEmpty uses structEmpty where
    return value
    return encoding : Bytes 2 := encoded
  end
  entry uint8 uses uint8 where
    return result : UInt 8 := value
    return encoding : Bytes 3 := encoded
  end
  entry uint16 uses uint16 where
    return result : UInt 16 := value
    return encoding : Bytes 4 := encoded
  end
  entry uint64 uses uint64 where
    return result : UInt 64 := value
    return encoding : Bytes 10 := encoded
  end
  entry uint128 uses uint128 where
    return result : UInt 128 := value
    return encoding : Bytes 18 := encoded
  end
  entry uint248 uses uint248 where
    return result : UInt 248 := value
    return encoding : Bytes 33 := encoded
  end
  entry uintMax999 uses uintMax999 where
    return result : UIntRange 1000 := value
    return encoding : Bytes 4 := encoded
  end
  entry uintMax256 uses uintMax256 where
    return result : UIntRange 257 := value
    return encoding : Bytes 4 := encoded
  end
  entry uintMax0 uses uintMax0 where
    return result : UIntRange 1 := value
    return encoding : Bytes 2 := encoded
  end
  entry field uses field where
    return result : Native := value
    return encoding : Bytes 34 := encoded
  end
  entry jubjubScalar uses jubjubScalar where
    return result : JubjubScalar := value
    return encoding : Bytes 34 := encoded
  end
  entry secp256k1Base uses secp256k1Base where
    return result : Secp256k1Base := value
    return encoding : Bytes 34 := encoded
  end
  entry secp256k1Scalar uses secp256k1Scalar where
    return result : Secp256k1Scalar := value
    return encoding : Bytes 34 := encoded
  end
  entry secp256r1Base uses secp256r1Base where
    return result : Secp256r1Base := value
    return encoding : Bytes 34 := encoded
  end
  entry secp256r1Scalar uses secp256r1Scalar where
    return result : Secp256r1Scalar := value
    return encoding : Bytes 34 := encoded
  end
  entry curve25519Base uses curve25519Base where
    return result : Curve25519Base := value
    return encoding : Bytes 34 := encoded
  end
  entry curve25519Scalar uses curve25519Scalar where
    return result : Curve25519Scalar := value
    return encoding : Bytes 34 := encoded
  end
  entry bytes0 uses bytes0 where
    return result : Bytes 0 := value
    return encoding : Bytes 2 := encoded
  end
  entry bytes4 uses bytes4 where
    return result : Bytes 4 := value
    return encoding : Bytes 6 := encoded
  end
  entry bytes32 uses bytes32 where
    return result : Bytes 32 := value
    return encoding : Bytes 34 := encoded
  end
  entry enumColor uses enumColor where
    return value
    return encoding : Bytes 3 := encoded
  end
  entry enumOnly uses enumOnly where
    return value
    return encoding : Bytes 2 := encoded
  end
  entry vector3 uses vector3 where
    return value
    return encoding : Bytes 8 := encoded
  end
  entry vector0 uses vector0 where
    return value
    return encoding : Bytes 2 := encoded
  end
  entry vector2 uses vector2 where
    return value
    return encoding : Bytes 4 := encoded
  end
  entry tuple3 uses tuple3 where
    return value
    return encoding : Bytes 37 := encoded
  end
  entry tuple0 uses tuple0 where
    return value
    return encoding : Bytes 2 := encoded
  end
  entry tuple2 uses tuple2 where
    return value
    return encoding : Bytes 35 := encoded
  end
  entry structTransfer uses structTransfer where
    return value
    return encoding : Bytes 15 := encoded
  end
  entry structZeroSized uses structZeroSized where
    return value
    return encoding : Bytes 3 := encoded
  end
  entry structOuter uses structOuter where
    return value
    return encoding : Bytes 71 := encoded
  end
  entry structMaybe uses structMaybe where
    return value
    return encoding : Bytes 5 := encoded
  end
  entry structMaybeBoolean uses structMaybeBoolean where
    return value
    return encoding : Bytes 4 := encoded
  end
end

#guard Codec.entrypoints.all fun entrypoint =>
  match Backend.Zkir.lowerEntrypoint Codec.state entrypoint with
  | .ok _ => Bool.true
  | .error _ => Bool.false

private def strictCases : Except String (List String) := do
  let published ← (← Lean.Json.parse (include_str "compact/serialization-v0.json")).getObjVal? "cases" >>= Lean.Json.getArr?
  let cases ← (← Lean.Json.parse (include_str "strict-deserialize.json")).getArr?
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  let mut accepted := []
  for row in cases do
    let id ← row.getObjValAs? String "id"
    let name ← row.getObjValAs? String "entry"
    let some form := Codec.entrypoints.find? (·.name == name) | throw name
    let source := (published.find? fun c => (c.getObjValAs? String "id").toOption == some id).getD row
    let some bytes := Backend.Native.hexBytes (← source.getObjValAs? String "bytes").toList | throw id
    let run := fun frame => form.circuit.run ctx [("frame", .bytes bytes.length frame)]
    unless (run (List.replicate bytes.length 0)).isOk do throw s!"{id}: valid control refused"
    if (run bytes).isOk then accepted := id :: accepted
  unless cases.size == 21 do throw "wrong refusal count"
  return accepted

#eval show IO Unit from do
  match strictCases with
  | .ok [] => IO.println "17 published refusals, 3 padding refusals and 1 nested foreign refusal"
  | .ok names => throw (IO.userError s!"accepted {names}")
  | .error message => throw (IO.userError message)

end SerializationConformance
