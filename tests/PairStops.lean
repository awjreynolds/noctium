import Noctium.Frontend

section
open scoped Noctium

noctium_circuit lotInputs where
  private lot : UInt 8
end

noctium_contract Lots where
  map names : UInt 8 => UInt 8
  map taken : UInt 8 => UInt 8
  constructor() where
    insert names[0] := 1
    insert names[6] := 1
    insert names[7] := 1
    insert names[8] := 1
    insert names[70] := 1
    insert names[255] := 1
    insert taken[254] := 1
  end
  entry sell uses lotInputs arguments [lot] where
    assert boolNot(lot == 254), "closed"
    read names[disclose(lot)] as name
    assert missing(taken[disclose(lot)]), "sold"
    insert taken[disclose(lot)] := name
  end
  entry rent uses lotInputs arguments [lot] where
    assert boolNot(lot == 254), "closed"
    read names[disclose(lot)] as name
    insert names[disclose(lot)] := name
  end
end

noctium_circuit officeInputs where
  public lot : UInt 8
  public rented : Bool
  private opening : Native
end

noctium_contract Office where
  sealed cell lots : Bytes32
  constructor(address : Bytes32) where
    initialize lots := address
  end
  entry send uses officeInputs where
    read lots as target
    claimContractCall(target, disclose(callCommitment(Lots, "sell", opening, [lot], [])))
  end
  entry choose uses officeInputs where
    read lots as target
    when boolNot(rented) claimContractCall(target, disclose(callCommitment(Lots, "rent", opening, [lot], [])))
    when rented claimContractCall(target, disclose(callCommitment(Lots, "sell", opening, [lot], [])))
  end
end

end
