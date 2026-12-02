import Noctium.Frontend
import Noctium.Backend.Impact
import Noctium.Backend.Zkir

open scoped Noctium
open Noctium

noctium_circuit jubjubScalarSerializeInputs where
  public scalar : JubjubScalar
  let encoded : Bytes 32 := serialize(scalar, 32)
  output wire : Bytes 32 := disclose(encoded)
  output decoded : JubjubScalar := disclose(deserialize(JubjubScalar, encoded))
end

noctium_contract JubjubScalarSerializeProbe where
  entry roundTrip uses jubjubScalarSerializeInputs where
    return encoded : Bytes 32 := wire
    return restored : JubjubScalar := decoded
  end
end

private def jubjubScalarSerializeEntry : Entrypoint :=
  (JubjubScalarSerializeProbe.entrypoints.find? (·.name == "roundTrip")).getD
    {name := "missing", circuit := {name := "missing"}}

#guard (JubjubScalarSerializeProbe.validate Capabilities.source).isOk
#guard (jubjubScalarSerializeEntry.validate Capabilities.source JubjubScalarSerializeProbe.state).isOk
#guard (Backend.Impact.lower JubjubScalarSerializeProbe.state jubjubScalarSerializeEntry).isOk
#guard (Backend.Zkir.lowerEntrypoint JubjubScalarSerializeProbe.state jubjubScalarSerializeEntry).isOk
