import Noctium.Authoring

open scoped Noctium
open Noctium
open Noctium.Helpers

namespace EnumOrdinalBoundaryInvalid

private def kind257 : Wire.Codec := {
  payload := .enumeration "EnumOrdinalBoundaryInvalid.Kind257"
  frameBytes := 2
  composites := {enumerations := [{
    id := "EnumOrdinalBoundaryInvalid.Kind257"
    variants := (List.range 257).map fun index => {name := s!"V{index}"}
  }]}
}

noctium_witness_circuit invalid using kind257 where
  output encoded : Bytes 1 := disclose(serialize(enumMember(kind257, V256), 1))
end

end EnumOrdinalBoundaryInvalid
