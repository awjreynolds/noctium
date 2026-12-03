import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit terminalEmptyOutOfBounds where
  public payload : Bytes 33
  output invalid : Bytes 0 := disclose(sliceBytes(payload, 34, 34))
end
