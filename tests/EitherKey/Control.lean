import Noctium.Frontend
open scoped Noctium

noctium_circuit controlInputs where
  private code : Bytes32
end

noctium_contract EitherKeyControl where
  sealed cell A : Bytes32
  sealed cell B : Bytes32
  cell stopped : Bool
  constructor(hashA : Bytes32, hashB : Bytes32) where
    initialize A := hashA
    initialize B := hashB
    initialize stopped := false
  end
  entry stop uses controlInputs where
    read A as a
    read B as b
    read stopped as already
    assert boolNot(already), "already stopped"
    assert boolOr(eq(persistentHash32(code), a), eq(persistentHash32(code), b)), "wrong code"
    when eq(a, persistentHash32(bytes32("a published recovery code"))) read stopped as again
    write stopped := true
    return done : Bool := true
  end
end
