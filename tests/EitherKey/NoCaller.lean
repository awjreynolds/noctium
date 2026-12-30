import Noctium.Frontend
open scoped Noctium

noctium_circuit noCallerInputs where
  private code : Bytes32
end

noctium_contract EitherKeyNoCaller where
  sealed cell A : Bytes32
  sealed cell B : Bytes32
  cell stopped : Bool
  constructor(hashA : Bytes32, hashB : Bytes32) where
    initialize A := hashA
    initialize B := hashB
    initialize stopped := false
  end
  entry stop uses noCallerInputs where
    read A as a
    read B as b
    read stopped as already
    assert boolNot(already), "already stopped"
    assert boolOr(eq(persistentHash32(code), a), eq(persistentHash32(code), b)), "wrong code"
    readCaller as (present, isContract, contractId, userId)
    assert boolNot(present), "a named sender is refused"
    write stopped := true
    return done : Bool := true
  end
end
