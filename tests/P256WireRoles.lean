import Noctium.Frontend
import Noctium.Backend.Impact
import Noctium.Backend.Zkir

open scoped Noctium
open Noctium

noctium_circuit p256WireRolesInputs where
  private frame : Bytes 32
  let base : Secp256r1Base := deserialize(Secp256r1Base, frame)
  let scalar : Secp256r1Scalar := deserialize(Secp256r1Scalar, frame)
  output baseWire : Bytes 32 := disclose(serialize(base, 32))
  output scalarWire : Bytes 33 := disclose(serialize(scalar, 33))
end

noctium_contract P256WireRoles where
  entry roundTrip uses p256WireRolesInputs where
    return baseBytes : Bytes 32 := baseWire
    return scalarBytes : Bytes 33 := scalarWire
  end
end

private def p256WireRolesEntry : Entrypoint :=
  (P256WireRoles.entrypoints.find? (·.name == "roundTrip")).getD
    {name := "missing", circuit := {name := "missing"}}

#guard (P256WireRoles.validate Capabilities.source).isOk
#guard (p256WireRolesEntry.validate Capabilities.source P256WireRoles.state).isOk
#guard (Backend.Impact.lower P256WireRoles.state p256WireRolesEntry).isOk
#guard (Backend.Zkir.lowerEntrypoint P256WireRoles.state p256WireRolesEntry).isOk
