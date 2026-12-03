import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit invalidTupleProjection where
  public pair : [UInt 8, Bool]
  output first : UInt 8 := tupleAt(pair, 0)
  output flag : Bool := tupleAt(pair, 2)
end
