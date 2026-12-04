import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_uint_type Amount := UInt 8
noctium_uint_type Count := UInt 8

noctium_witness_circuit crossedNominalEquality where
  public amount : Amount
  public count : Count
  output equal : Bool := disclose(eq(amount, count))
end
