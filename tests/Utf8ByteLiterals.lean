import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit utf8Bytes where
  output exact : Bytes 2 := disclose(bytes(2, "é"))
  output padded : Bytes 4 := disclose(bytes(4, "é"))
end

noctium_contract Utf8ByteLiterals where
  entry inspect uses utf8Bytes where
    return exactResult : Bytes 2 := exact
    return paddedResult : Bytes 4 := padded
  end
end

private def utf8LiteralContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by UTF-8 byte literals"
}

#guard match utf8Bytes.run utf8LiteralContext [] with
  | .ok [("exact", .bytes 2 [0xc3, 0xa9]),
         ("padded", .bytes 4 [0xc3, 0xa9, 0, 0])] => _root_.Bool.true
  | _ => _root_.Bool.false
