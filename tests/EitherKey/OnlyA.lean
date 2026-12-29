import Noctium.Frontend
open scoped Noctium

noctium_circuit onlyAInputs where
  private code : Bytes32
end

noctium_contract EitherKeyOnlyA where
  sealed cell A : Bytes32
  sealed cell B : Bytes32
  cell stopped : Bool
  constructor(hashA : Bytes32, hashB : Bytes32) where
    initialize A := hashA
    initialize B := hashB
    initialize stopped := false
  end
  entry stop uses onlyAInputs where
    read A as a
    read B as b
    read stopped as already
    assert boolNot(already), "already stopped"
    assert eq(persistentHash32(code), a), "wrong code"
    write stopped := true
    return done : Bool := true
  end
end
