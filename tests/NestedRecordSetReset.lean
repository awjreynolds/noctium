import Noctium.Frontend

open scoped Noctium

noctium_circuit nestedRecordSetOwnerInputs where
  public owner : Bytes 32
end

noctium_circuit nestedRecordSetMemberInputs where
  public owner : Bytes 32
  public active : Bool
  public amount : UInt 16
end

noctium_circuit nestedRecordSetResetInputs where
  public owner : Bytes 32
  public enabled : Bool
  public active : Bool
  public amount : UInt 16
end

noctium_contract NestedRecordSetReset where
  tree buckets : Bytes32 => Set struct Memo {
    active : Bool
    amount : UInt 16
  }

  entry initOwner uses nestedRecordSetOwnerInputs where
    insert buckets[owner] := emptyMap
  end

  entry seed uses nestedRecordSetMemberInputs where
    insert buckets[owner][fields(active, amount)]
  end

  entry resetSelected uses nestedRecordSetResetInputs where
    when enabled reset buckets[owner]
    member buckets[owner][fields(active, amount)] as present
    size buckets[owner] as selectedSize
    return contains : Bool := present
    return selectedCount : UInt 64 := selectedSize
  end
end
