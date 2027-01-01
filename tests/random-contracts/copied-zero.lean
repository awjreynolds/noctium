import Noctium.Frontend
open scoped Noctium

noctium_circuit Inputs where
  public key : UInt 8
end

noctium_contract Subject where
  cell wide : Bytes32
  cell narrow : Bytes 6
  entry store uses Inputs where
    write wide := serialize(copyValue(cast(UInt 8, 0)), 32)
    write narrow := concatBytes(serialize(copyValue(cast(UIntRange 3, 0)), 3), serialize(key, 3))
  end
end
