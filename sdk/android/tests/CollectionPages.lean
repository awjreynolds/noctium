import Noctium.Frontend

open scoped Noctium

noctium_circuit androidCollectionPages where
  public enabled : Bool
end

noctium_contract AndroidCollectionPages where
  map flags : Native => Bool
  set members : Bytes32
  list values : Native

  entry inspect uses androidCollectionPages where
    return result : Bool := enabled
  end
end
