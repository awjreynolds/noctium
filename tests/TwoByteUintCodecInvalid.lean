import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit tooShort where
  public value : UIntRange 257
  output wire : Bytes 1 := disclose(serialize(value, 1))
end
