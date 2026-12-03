import Noctium.Authoring

open scoped Noctium
open Noctium
open Noctium.Helpers

namespace EnumOrdinalBoundary

private def ordinalVariants (count : Nat) : List Types.VariantDecl :=
  (List.range count).map fun index => {name := s!"V{index}"}

private def kind256 : Wire.Codec := {
  payload := .enumeration "EnumOrdinalBoundary.Kind256"
  frameBytes := 1
  composites := {enumerations := [{
    id := "EnumOrdinalBoundary.Kind256"
    variants := ordinalVariants 256
  }]}
}

private def kind257 : Wire.Codec := {
  payload := .enumeration "EnumOrdinalBoundary.Kind257"
  frameBytes := 2
  composites := {enumerations := [{
    id := "EnumOrdinalBoundary.Kind257"
    variants := ordinalVariants 257
  }]}
}

noctium_witness_circuit transcode using kind256, kind257 where
  public wire : Bytes 2
  let decoded := deserialize(Payload kind257, wire)
  output encoded255 : Bytes 1 := disclose(serialize(enumMember(kind256, V255), 1))
  output encoded256 : Bytes 2 := disclose(serialize(enumMember(kind257, V256), 2))
  output decodedOrdinal : Native := disclose(enumTag(decoded))
end

private def enumCodecContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by enum ordinal codec"
}

#guard match transcode.run enumCodecContext [("wire", .bytes 2 [255, 0])] with
  | .ok outputs =>
    outputs.lookup "result.encoded255.0" == some (.native 255) &&
    outputs.lookup "result.encoded256.0" == some (.native 0) &&
    outputs.lookup "result.encoded256.1" == some (.native 1) &&
    outputs.lookup "result.decodedOrdinal" == some (.native 255)
  | .error _ => Bool.false

#guard match transcode.run enumCodecContext [("wire", .bytes 2 [0, 1])] with
  | .ok outputs => outputs.lookup "result.decodedOrdinal" == some (.native 256)
  | .error _ => Bool.false

#guard match transcode.run enumCodecContext [("wire", .bytes 2 [255, 255])] with
  | .error _ => Bool.true
  | .ok _ => Bool.false
#guard match transcode.run enumCodecContext [("wire", .bytes 2 [1, 1])] with
  | .error _ => Bool.true
  | .ok _ => Bool.false

noctium_contract EnumOrdinalBoundary where
  entry transcode uses transcode where
    return first : Bytes 1 := encoded255
    return second : Bytes 2 := encoded256
    return ordinal : Native := decodedOrdinal
  end
end

end EnumOrdinalBoundary
