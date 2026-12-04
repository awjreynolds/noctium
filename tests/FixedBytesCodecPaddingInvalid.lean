import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit reverseNarrowFrame where
  public frame : Bytes 32
  output decoded : Bytes 33 := disclose(deserialize(Bytes 33, frame))
end
