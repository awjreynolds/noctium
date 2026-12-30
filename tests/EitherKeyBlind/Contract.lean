import Noctium.Frontend
open scoped Noctium

noctium_circuit recovery where
  private code : Bytes32
end

noctium_contract EmergencyStop where
  sealed cell A : Bytes32
  sealed cell B : Bytes32
  cell stopped : Bool
  constructor(hashA : Bytes32, hashB : Bytes32) where
    initialize A := hashA
    initialize B := hashB
    initialize stopped := false
  end
  entry stop uses recovery where
    read stopped as halted
    assert boolNot(halted), "already stopped"
    read A as first
    read B as second
    let fingerprint := persistentHash32(code)
    assert boolOr(eq(fingerprint, first), eq(fingerprint, second)), "unknown code"
    write stopped := true
    return success : Bool := true
  end
end
