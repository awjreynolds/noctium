import Noctium.Frontend
open scoped Noctium

noctium_circuit Inputs0 where
  public a0 : UInt 8
  assert eq(copyValue(bytes(33, "")), bytes(33, "")), "copy"
end

noctium_contract Subject where
  cell f0 : Bytes 4
  counter f1
  entry e0 uses Inputs0 where
    write f0 := copyValue(bytes(4, "a"))
    if eq(copyValue(bytes(4, "a")), reverseBytes(bytes(4, "zz"))) then {
    } else {
      increment f1 by a0
    }
    return out0 : Bytes32 := copyValue(bytes32("Noctium"))
  end
end
