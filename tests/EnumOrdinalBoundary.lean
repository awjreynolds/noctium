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
  public wire : Bytes 4
  let decoded := deserialize(Payload kind257, wire)
  output encoded255 : Bytes 3 := disclose(serialize(enumMember(kind256, V255), 3))
  output encoded256 : Bytes 4 := disclose(serialize(enumMember(kind257, V256), 4))
  output decodedOrdinal : Native := disclose(enumTag(decoded))
end

private def enumCodecContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by enum ordinal codec"
}

#guard match transcode.run enumCodecContext [("wire", .bytes 4 [0, 0, 255, 0])] with
  | .ok outputs =>
    (List.range 3).map (outputs.lookup s!"result.encoded255.{·}") ==
      [some (.native 0), some (.native 0), some (.native 255)] &&
    (List.range 4).map (outputs.lookup s!"result.encoded256.{·}") ==
      [some (.native 0), some (.native 0), some (.native 0), some (.native 1)] &&
    outputs.lookup "result.decodedOrdinal" == some (.native 255)
  | .error _ => Bool.false

#guard match transcode.run enumCodecContext [("wire", .bytes 4 [0, 0, 0, 1])] with
  | .ok outputs => outputs.lookup "result.decodedOrdinal" == some (.native 256)
  | .error _ => Bool.false

#guard match transcode.run enumCodecContext [("wire", .bytes 4 [0, 0, 255, 255])] with
  | .error message => message == "scalar conversion exceeds unsigned bound"
  | .ok _ => Bool.false
#guard match transcode.run enumCodecContext [("wire", .bytes 4 [0, 0, 1, 1])] with
  | .error message => message == "scalar conversion exceeds unsigned bound"
  | .ok _ => Bool.false

#guard [[1, 0], [0, 1]].all fun version =>
  match transcode.run enumCodecContext [("wire", .bytes 4 (version ++ [255, 0]))] with
  | .error message => message == "helper assertion failed"
  | .ok _ => Bool.false

noctium_contract EnumOrdinalBoundary where
  entry transcode uses transcode where
    return first : Bytes 3 := encoded255
    return second : Bytes 4 := encoded256
    return ordinal : Native := decodedOrdinal
  end
end

end EnumOrdinalBoundary
