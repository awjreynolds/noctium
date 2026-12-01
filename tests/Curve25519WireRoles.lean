import Noctium.Frontend
import Noctium.Backend.Impact
import Noctium.Backend.Zkir

open scoped Noctium
open Noctium

noctium_circuit curve25519WireRolesInputs where
  private frame : Bytes 32
  let base : Curve25519Base := deserialize(Curve25519Base, frame)
  let scalar : Curve25519Scalar := deserialize(Curve25519Scalar, frame)
  output baseWire : Bytes 32 := disclose(serialize(base, 32))
  output scalarWire : Bytes 32 := disclose(serialize(scalar, 32))
end

noctium_contract Curve25519WireRoles where
  entry roundTrip uses curve25519WireRolesInputs where
    return baseBytes : Bytes 32 := baseWire
    return scalarBytes : Bytes 32 := scalarWire
  end
end

private def curve25519WireRolesEntry : Entrypoint :=
  (Curve25519WireRoles.entrypoints.find? (·.name == "roundTrip")).getD
    {name := "missing", circuit := {name := "missing"}}

#guard (Curve25519WireRoles.validate Capabilities.source).isOk
#guard (curve25519WireRolesEntry.validate Capabilities.source Curve25519WireRoles.state).isOk
#guard (Backend.Impact.lower Curve25519WireRoles.state curve25519WireRolesEntry).isOk
#guard (Backend.Zkir.lowerEntrypoint Curve25519WireRoles.state curve25519WireRolesEntry).isOk
