import Noctium.Frontend

open scoped Noctium
open Noctium

namespace BalancedUintProductControl

noctium_witness_circuit multiply where
  public left : UInt 124
  public right : UInt 124
  output product : UInt 248 := mul(left, right)
end

end BalancedUintProductControl

def main : IO Unit := do
  match Control.compileTypedWithLimits {}
      BalancedUintProductControl.multiply.__program
      "noctium.witness-circuit.BalancedUintProductControl.multiply.v1" with
  | .ok plan => IO.println plan.pretty
  | .error diagnostic => throw (IO.userError diagnostic.message)
