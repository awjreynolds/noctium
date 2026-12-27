import Noctium.Compiler

open scoped Noctium
open Noctium

noctium_circuit treeInputs where
end

noctium_contract ConstructorMerkle where
  merkleTree ordinary : 3
  historicMerkleTree history : 3 of UInt 8
  constructor(position : UInt 64) where
    insertField ordinary := 7
    insertFieldIndex ordinary at position := 19
    insertHash ordinary := bytes(32, "")
    insertLeaf history := 7
    insertLeafIndex history at position := 19
    insertLeafDefault history at 1
    insertHashIndex history at 3 := bytes(32, "")
    insertLeaf history := 11
  end
  entry inspect uses treeInputs where
    isFull ordinary as first
    isFull history as second
    return ordinaryFull : Bool := first
    return historyFull : Bool := second
  end
end

#guard (ConstructorMerkle.validate Capabilities.source).isOk
#guard (ConstructorMerkle.constructor.map (·.actions.length)) == some 8

/-- insertField requires a Native MerkleTree leaf -/
#guard_msgs (substring := true) in
noctium_contract WrongTreeLeaf where
  merkleTree ordinary : 3 of UInt 8
  constructor() where
    insertField ordinary := 7
  end
  entry inspect uses treeInputs where isFull ordinary as full end
end
