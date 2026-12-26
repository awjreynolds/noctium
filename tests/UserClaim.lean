import Noctium.Frontend

open scoped Noctium

noctium_circuit userClaimInputs where
end

noctium_contract UserClaim where
  cell claimed : Bool
  cell owner : Bytes32

  entry claim uses userClaimInputs where
    readCaller as (present, isContract, contractId, userId)
    require eq(present, true)
    require eq(isContract, false)
    read claimed as taken
    require eq(taken, false)
    write claimed := true
    write owner := userId
  end
end
