import Noctium.Frontend

open scoped Noctium
open Noctium

namespace WitnessGateShortCircuit

noctium_witness chooseGate(seed : UInt 8) : Bool
noctium_witness readGate(seed : UInt 8) : Bool

noctium_witness_circuit evaluate where
  public seed : UInt 8
  let gate : Bool := disclose(witness chooseGate(seed))
  output accepted : Bool := andThen(gate, disclose(witness readGate(seed)))
end

end WitnessGateShortCircuit

noctium_contract WitnessGateShortCircuit where
  entry evaluate uses WitnessGateShortCircuit.evaluate where
    return acceptedResult : Bool := accepted
  end
end
