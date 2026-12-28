import Noctium.Compile.Witness
import Noctium.Frontend

open scoped Noctium
open Noctium
open Noctium.Helpers
open Noctium.Types

namespace CrossedTupleUIntEquality

private def narrowWire : Helpers.Wire.Codec := {
  payload := .tuple [.scalar (.uint 255), .scalar (.uint 255)]
  frameBytes := 2
}

private def wideWire : Helpers.Wire.Codec := {
  payload := .tuple [.scalar (.uint 255), .scalar (.uint 65535)]
  frameBytes := 3
}

private def crossedWire : Helpers.Wire.Codec := {
  payload := .tuple [.scalar (.uint 65535), .scalar (.uint 255)]
  frameBytes := 3
}

noctium_witness_circuit narrowFirst using narrowWire, wideWire where
  public left : Payload narrowWire
  private right : Payload wideWire
  output same : Bool := disclose(eq(left, right))
end

noctium_witness_circuit wideFirst using wideWire, narrowWire where
  public left : Payload wideWire
  private right : Payload narrowWire
  output same : Bool := disclose(eq(left, right))
end

#guard (Noctium.Witness.compile narrowFirst.__program
  "noctium.witness-circuit.CrossedTupleUIntEquality.narrowFirst.v1").isOk
#guard (Noctium.Witness.compile wideFirst.__program
  "noctium.witness-circuit.CrossedTupleUIntEquality.wideFirst.v1").isOk

/-- error: eq aggregate operands must have compatible checked types -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsCrossedFirst using wideWire, crossedWire where
  public left : Payload wideWire
  public right : Payload crossedWire
  output same : Bool := disclose(eq(left, right))
end

/-- error: eq aggregate operands must have compatible checked types -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsCrossedReverse using crossedWire, wideWire where
  public left : Payload crossedWire
  public right : Payload wideWire
  output same : Bool := disclose(eq(left, right))
end

end CrossedTupleUIntEquality

noctium_contract CrossedTupleUIntEquality where
  entry narrowFirst uses CrossedTupleUIntEquality.narrowFirst where
    return result : Bool := same
  end
  entry wideFirst uses CrossedTupleUIntEquality.wideFirst where
    return result : Bool := same
  end
end
