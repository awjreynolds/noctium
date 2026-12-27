import Noctium.Frontend

open scoped Noctium

noctium_circuit userClaimInputs where
end

noctium_contract UserClaim where
  cell claimed : Bool
  cell owner : Bytes32

  entry claim uses userClaimInputs where
    readCaller as (present, isContract, contractId, userId)
    assert eq(present, true), "present must be true"
    assert eq(isContract, false), "isContract must be false"
    read claimed as taken
    assert eq(taken, false), "taken must be false"
    write claimed := true
    write owner := userId
  end
end
