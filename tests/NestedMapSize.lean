import Noctium.Frontend

open scoped Noctium

noctium_circuit nestedMapSizeOwner where
  public owner : Bytes32
end

noctium_circuit nestedMapSizeKey where
  public owner : Bytes32
  public key : Native
end

noctium_circuit nestedMapSizeWrite where
  public owner : Bytes32
  public key : Native
  public value : Bool
end

noctium_circuit nestedMapSizeQuery where
  public owner : Bytes32
  public active : Bool
end

noctium_contract NestedMapSize where
  tree flags : Bytes32 => Native => Bool

  entry initializeOwner uses nestedMapSizeOwner where
    insert flags[owner] := emptyMap
  end

  entry put uses nestedMapSizeWrite where
    insert flags[owner][key] := value
  end

  entry dropKey uses nestedMapSizeKey where
    remove flags[owner][key]
  end

  entry count uses nestedMapSizeQuery where
    when active size flags[owner] as sizeResult
    return innerSize : UInt 64 := sizeResult
  end
end
