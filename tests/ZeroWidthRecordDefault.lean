import Noctium.Compile.Witness
import Noctium.Frontend

open scoped Noctium
open Noctium
open Noctium.Helpers

namespace ZeroWidthRecordDefault

private def packetWire : Wire.Codec := {
  payload := .structure "ZeroWidthRecordDefault.Packet"
  frameBytes := 2
  composites := {structures := [
    {id := "ZeroWidthRecordDefault.Inner", fields := [
      {name := "emptyBytes", type := .bytes 0},
      {name := "emptyVector", type := .vector 0 (.scalar (.uint 255))},
      {name := "count", type := .scalar (.uint 255)}]},
    {id := "ZeroWidthRecordDefault.Packet", fields := [
      {name := "inner", type := .structure "ZeroWidthRecordDefault.Inner"},
      {name := "enabled", type := .scalar .bool}]}]}
}

noctium_witness_circuit compare using packetWire where
  private packet : Payload packetWire
  let defaultPacket := default(Payload packetWire)
  output baseline := defaultPacket
  output equalValue : Bool := disclose(eq(defaultPacket, packet))
end

#guard match Witness.compile compare.__program
    "noctium.witness-circuit.ZeroWidthRecordDefault.compare.v1" with
  | .ok compiled =>
    compiled.circuit.inputs.map (fun (input : Input) => input.name) ==
      ["packet.inner.count", "packet.enabled"] &&
    compiled.circuit.outputs.map (fun (result : Output) => result.name) ==
      ["result.baseline.inner.count", "result.baseline.enabled", "result.equalValue"]
  | .error _ => Bool.false

private def context : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by the nested record comparison"
}

private def compares (count enabled : Nat) (equal : _root_.Bool) : _root_.Bool :=
  match compare.run context [("packet.inner.count", .native count),
      ("packet.enabled", .native enabled)] with
  | .ok values => values == [("result.baseline.inner.count", .native 0),
      ("result.baseline.enabled", .native 0), ("result.equalValue", .native (if equal then 1 else 0))]
  | .error _ => Bool.false

#guard compares 0 0 Bool.true
#guard compares 1 0 Bool.false
#guard compares 0 1 Bool.false

end ZeroWidthRecordDefault

noctium_contract ZeroWidthRecordDefault where
  entry compare uses ZeroWidthRecordDefault.compare arguments [packet] where
    return baseline
    return same : Bool := equalValue
  end
end
