import Noctium.Compile.Witness
import Noctium.Frontend

open scoped Noctium
open Noctium
open Noctium.Helpers
open Noctium.Types

namespace EndVectorSlice

private def payloadWire : Helpers.Wire.Codec := {
  payload := .vector 2 (.scalar (.uint 255))
  frameBytes := 2
}

noctium_witness_circuit terminal using payloadWire where
  public payload : Payload payloadWire
  output result := disclose(slice(payload, 2, 2))
end

#guard (terminal.__program.declarations.find? (·.name == "EndVectorSlice.terminal")).map
  (·.result) == some (.composite (.vector 0 (.scalar (.uint 255))))

#guard (Noctium.Witness.compile terminal.__program
  "noctium.witness-circuit.EndVectorSlice.terminal.v1").isOk

end EndVectorSlice

noctium_contract EndVectorSlice where
  entry terminal uses EndVectorSlice.terminal where
    return result
  end
end
