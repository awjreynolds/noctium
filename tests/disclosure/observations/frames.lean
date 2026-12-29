import Noctium.Compiler

open scoped Noctium
open Noctium

private def receiptWire : Helpers.Wire.Codec := {
  payload := .structure "Payment.Receipt"
  frameBytes := 2
  composites := {structures := [{id := "Payment.Receipt", fields := [
    {name := "amount", type := .scalar (.uint 255)},
    {name := "approved", type := .scalar .bool}
  ]}]}
}

noctium_witness_circuit decodeFrame using receiptWire where
  private frame : Bytes 2
  let decoded := decode(receiptWire, frame)
  output qty : UInt 8 := disclose(field(decoded, amount))
  output ok : Bool := disclose(field(decoded, approved))
end

noctium_contract Frames where
  cell total : UInt 8
  cell copy : UInt 8
  cell approved : Bool
  entry store uses decodeFrame where
    write total := qty
    write approved := ok
    read total as stored
    write copy := stored
  end
end
