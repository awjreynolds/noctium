import Noctium.Frontend
open scoped Noctium

noctium_circuit repeatInputs where
  private code : Bytes32
end

noctium_contract EitherKeyRepeat where
  sealed cell A : Bytes32
  sealed cell B : Bytes32
  cell stopped : Bool
  constructor(hashA : Bytes32, hashB : Bytes32) where
    initialize A := hashA
    initialize B := hashB
    initialize stopped := false
  end
  entry stop uses repeatInputs where
    read A as a
    read B as b
    read stopped as already
    assert boolOr(boolNot(already), true), "already stopped"
    assert boolOr(eq(persistentHash32(code), a), eq(persistentHash32(code), b)), "wrong code"
    write stopped := true
    return done : Bool := true
  end
end
