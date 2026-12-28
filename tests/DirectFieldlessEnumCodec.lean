import Noctium.Compile.Witness
import Noctium.Authoring
import Noctium.Backend.Zkir

open scoped Noctium
open Noctium
open Noctium.Helpers

namespace DirectFieldlessEnumCodec

private def statusWire : Wire.Codec := {
  payload := .enumeration "DirectFieldlessEnumCodec.Status"
  frameBytes := 2
  composites := {enumerations := [{
    id := "DirectFieldlessEnumCodec.Status"
    variants := [{name := "Pending"}, {name := "Done"}]
  }]}
}

noctium_witness_circuit transcode using statusWire where
  public wire : Bytes 4
  let decoded := deserialize(Payload statusWire, wire)
  output encoded : Bytes 4 := disclose(serialize(enumMember(statusWire, Done), 4))
  output isDone : Bool := disclose(eq(decoded, enumMember(statusWire, Done)))
end

#guard (Noctium.Witness.compile transcode.__program
  "noctium.witness-circuit.DirectFieldlessEnumCodec.transcode.v1").isOk

private def enumCodecContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by direct enum codec"
}

#guard match transcode.run enumCodecContext [("wire", .bytes 4 [0, 0, 1, 0])] with
  | .ok outputs =>
    (List.range 4).map (outputs.lookup s!"result.encoded.{·}") ==
      [some (.native 0), some (.native 0), some (.native 1), some (.native 0)] &&
    outputs.lookup "result.isDone" == some (.native 1)
  | .error _ => Bool.false

#guard match transcode.run enumCodecContext [("wire", .bytes 4 [0, 0, 2, 0])] with
  | .error message => message == "scalar conversion exceeds unsigned bound"
  | .ok _ => Bool.false

#guard match transcode.run enumCodecContext [("wire", .bytes 4 [0, 1, 1, 0])] with
  | .error message => message == "helper assertion failed"
  | .ok _ => Bool.false

#guard match transcode.run enumCodecContext [("wire", .bytes 4 [0, 0, 1, 9])] with
  | .error message => message == "helper assertion failed"
  | .ok _ => Bool.false

private def onlyWire : Wire.Codec := {
  payload := .enumeration "DirectFieldlessEnumCodec.Only"
  frameBytes := 1
  composites := {enumerations := [{
    id := "DirectFieldlessEnumCodec.Only"
    variants := [{name := "Only"}]
  }]}
}

noctium_witness_circuit singleVariant using onlyWire where
  output encoded : Bytes 3 := disclose(serialize(enumMember(onlyWire, Only), 3))
end

#guard match singleVariant.run enumCodecContext [] with
  | .ok [("encoded", .bytes 3 [0, 0, 0])] => Bool.true
  | _ => Bool.false

private def otherStatusWire : Wire.Codec := {
  payload := .enumeration "OtherModule.Status"
  frameBytes := 2
  composites := {enumerations := [{
    id := "OtherModule.Status"
    variants := [{name := "Pending"}, {name := "Done"}]
  }]}
}

-- As in Compact, two modules may declare the same enum, with one name and the same members.
noctium_witness_circuit comparesTheSameEnumOfTwoModules using statusWire, otherStatusWire where
  public wire : Bytes 4
  let decoded := deserialize(Payload statusWire, wire)
  output isDone : Bool := eq(decoded, enumMember(otherStatusWire, Done))
end

#guard ([(0, 0), (1, 1)] : List (Nat × Nat)).all fun (index, isDone) =>
  match comparesTheSameEnumOfTwoModules.run enumCodecContext
    [("wire", .bytes 4 [0, 0, index, 0])] with
  | .ok outputs => outputs.lookup "isDone" == some (.bool (isDone == 1))
  | .error _ => Bool.false

private def renamedStatusWire : Wire.Codec := {
  payload := .enumeration "OtherModule.Phase"
  frameBytes := 2
  composites := {enumerations := [{
    id := "OtherModule.Phase"
    variants := [{name := "Pending"}, {name := "Done"}]
  }]}
}

private def longerStatusWire : Wire.Codec := {
  payload := .enumeration "OtherModule.Status"
  frameBytes := 2
  composites := {enumerations := [{
    id := "OtherModule.Status"
    variants := [{name := "Pending"}, {name := "Done"}, {name := "Failed"}]
  }]}
}

/-- error: eq enum operands must have the same nominal type -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsAnotherName using statusWire, renamedStatusWire where
  public wire : Bytes 4
  let decoded := deserialize(Payload statusWire, wire)
  output mismatch : Bool := eq(decoded, enumMember(renamedStatusWire, Done))
end

/-- error: eq enum operands must have the same nominal type -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsAnotherMember using statusWire, longerStatusWire where
  public wire : Bytes 4
  let decoded := deserialize(Payload statusWire, wire)
  output mismatch : Bool := eq(decoded, enumMember(longerStatusWire, Done))
end

/-- undisclosed private parameter 'wire' -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsPrivateDecodeOutput using statusWire where
  private wire : Bytes 4
  output decoded := deserialize(Payload statusWire, wire)
end

noctium_contract Codec where
  entry transcode uses transcode where
    return serialized : Bytes 4 := encoded
    return matchesDone : Bool := isDone
  end
end

#guard Codec.entrypoints.all fun entrypoint =>
  match Backend.Zkir.lowerEntrypoint Codec.state entrypoint with
  | .ok _ => Bool.true
  | .error _ => Bool.false

end DirectFieldlessEnumCodec
