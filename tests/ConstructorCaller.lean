import Noctium.Frontend

open scoped Noctium

noctium_circuit inspectConstructorCaller where
end

noctium_contract ConstructorCaller where
  sealed cell hadCaller : Bool
  sealed cell hadContract : Bool
  sealed cell contractAtCreation : Bytes32
  sealed cell userAtCreation : Bytes32
  sealed cell suppliedAddress : Bytes32

  constructor(address : Bytes32) where
    initialize suppliedAddress := address
    readCaller as (present, isContract, contractId, userId)
    initialize hadCaller := present
    initialize hadContract := isContract
    initialize contractAtCreation := contractId
    initialize userAtCreation := userId
  end

  entry inspect uses inspectConstructorCaller where
    read hadCaller as present
    read hadContract as isContract
    read contractAtCreation as contractId
    read userAtCreation as userId
    read suppliedAddress as supplied
    readCaller as (nowPresent, nowContract, nowContractId, nowUserId)
    return atCreation : Bool := present
    return contractTag : Bool := isContract
    return contractAddress : Bytes32 := contractId
    return userAddress : Bytes32 := userId
    return suppliedAddressValue : Bytes32 := supplied
    return currentCaller : Bool := nowPresent
    return currentContract : Bool := nowContract
    return currentContractAddress : Bytes32 := nowContractId
    return currentUserAddress : Bytes32 := nowUserId
  end
end

/-- error: duplicate constructor binding 'present' -/
#guard_msgs (substring := true) in
noctium_contract CallerShadowsArgument where
  cell seen : Bool
  constructor(present : Bool) where
    readCaller as (present, isContract, contractId, userId)
    initialize seen := present
  end
end

/-- error: duplicate constructor binding 'present' -/
#guard_msgs (substring := true) in
noctium_contract CallerShadowsProjectedByte where
  cell seen : Bool
  constructor(source : Bytes 1 as [present]) where
    readCaller as (present, isContract, contractId, userId)
    initialize seen := present
  end
end

/-- error: duplicate constructor binding 'contractId' -/
#guard_msgs (substring := true) in
noctium_contract DuplicateCallerComponents where
  cell seen : Bool
  constructor() where
    readCaller as (present, isContract, contractId, contractId)
    initialize seen := present
  end
end

/-- error: duplicate constructor binding 'userId' -/
#guard_msgs (substring := true) in
noctium_contract ReusedConstructorCaller where
  cell seen : Bool
  constructor() where
    readCaller as (present, isContract, contractId, userId)
    readCaller as (again, tag, otherContract, userId)
    initialize seen := present
  end
end

/-- error: unknown Noctium value 'present' -/
#guard_msgs (substring := true) in
noctium_contract CallerBeforeBinding where
  cell seen : Bool
  constructor() where
    initialize seen := present
    readCaller as (present, isContract, contractId, userId)
  end
end

/-- error: Noctium expression type mismatch -/
#guard_msgs (substring := true) in
noctium_contract CallerWrongType where
  cell seen : Bool
  constructor() where
    readCaller as (present, isContract, contractId, userId)
    initialize seen := contractId
  end
end
