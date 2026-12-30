import Noctium.Frontend
open scoped Noctium

noctium_circuit noSenderInputs where
  private code : Bytes32
end

noctium_contract TwoCodeNoSender where
  sealed cell fingerprintA : Bytes32
  sealed cell fingerprintB : Bytes32
  cell approvedA : Bool
  cell approvedB : Bool
  constructor(codeHashA : Bytes32, codeHashB : Bytes32) where
    assert boolNot(eq(codeHashA, codeHashB)), "fingerprints are equal"
    initialize fingerprintA := codeHashA
    initialize fingerprintB := codeHashB
    initialize approvedA := false
    initialize approvedB := false
  end
  entry approve uses noSenderInputs where
    read fingerprintA as expectedA
    read fingerprintB as expectedB
    read approvedA as earlierA
    read approvedB as earlierB
    let digest := persistentHash32(code)
    let isA := eq(digest, expectedA)
    let isB := eq(digest, expectedB)
    assert boolOr(isA, isB), "unknown code"
    let approvesA := boolAnd(isA, boolNot(earlierA))
    let approvesB := boolAnd(isB, boolNot(earlierB))
    assert boolOr(approvesA, approvesB), "already approved"
    readCaller as (present, isContract, contractId, userId)
    assert boolNot(present), "a named sender is refused"
    let nowA := boolOr(earlierA, disclose(approvesA))
    let nowB := boolOr(earlierB, disclose(approvesB))
    write approvedA := nowA
    write approvedB := nowB
    return released : Bool := boolAnd(nowA, nowB)
  end
end
