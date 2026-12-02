import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit fixedByteIndexDiagnostic where
  public source : Bytes 3
  output selected : UInt 8 := byteAt(source, 2)
end

noctium_contract FixedByteIndexDiagnostic where
  entry selected uses fixedByteIndexDiagnostic where
    return result : UInt 8 := selected
  end
end

private def fixedByteIndexContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by fixed byte indexing"
}

#guard match fixedByteIndexDiagnostic.run fixedByteIndexContext
    [("source", .bytes 3 [0x11, 0x2a, 0x63])] with
  | .ok [("selected", .uint 255 99)] => _root_.Bool.true
  | _ => _root_.Bool.false
