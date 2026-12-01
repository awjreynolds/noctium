import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit capacityWriteInputs where
  private position : UInt 64
  private leafHash : Bytes32
end

noctium_circuit capacityRootInputs where
  private expectedRoot : Native
end

noctium_circuit capacityEmptyInputs where
end

noctium_contract NativeMerkleCapacity32 where
  merkleTree claims : 32
  entry writeHashIndex uses capacityWriteInputs where
    insertHashIndex claims at disclose(position) := disclose(leafHash)
    isFull claims as full
    return fullStatus : Bool := full
  end
  entry fullStatus uses capacityEmptyInputs where
    isFull claims as full
    return fullStatus : Bool := full
  end
  entry checkCurrent uses capacityRootInputs where
    checkRoot claims against disclose(expectedRoot) as rootMatches
    return isValid : Bool := rootMatches
  end
end
