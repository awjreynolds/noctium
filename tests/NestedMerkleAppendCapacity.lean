import Noctium.Frontend

open scoped Noctium

noctium_circuit nestedMerkleCapacityPath where
  private owner : Bytes32
  private bucket : Native
end

noctium_circuit nestedMerkleCapacityField where
  private owner : Bytes32
  private bucket : Native
  private leaf : Native
end

noctium_circuit nestedMerkleCapacityHash where
  private owner : Bytes32
  private bucket : Native
  private leafHash : Bytes32
end

noctium_contract NestedMerkleAppendCapacity where
  tree trees : Bytes32 => Native => MerkleTree 2 of Native

  entry setup uses nestedMerkleCapacityPath where
    member trees[disclose(owner)] as ownerExists
    if eq(ownerExists, false) then {
      insert trees[disclose(owner)] := emptyMap
    } else {
    }
    reset trees[disclose(owner)][disclose(bucket)]
  end

  entry appendField uses nestedMerkleCapacityField where
    insertField trees[disclose(owner)][disclose(bucket)] := disclose(leaf)
  end

  entry appendHash uses nestedMerkleCapacityHash where
    insertHash trees[disclose(owner)][disclose(bucket)] := disclose(leafHash)
  end

  entry fullStatus uses nestedMerkleCapacityPath where
    isFull trees[disclose(owner)][disclose(bucket)] as full
    return atCapacity : Bool := full
  end
end

/-- undisclosed private parameter 'leaf' -/
#guard_msgs (substring := true) in
noctium_contract UndisclosedNestedMerkleAppend where
  tree trees : Bytes32 => Native => MerkleTree 2 of Native

  entry appendField uses nestedMerkleCapacityField where
    insertField trees[disclose(owner)][disclose(bucket)] := leaf
  end
end
