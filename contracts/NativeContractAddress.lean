import Noctium.Frontend

open scoped Noctium

noctium_circuit addressInputs where
  public enabled : Bool
end

noctium_contract NativeContractAddress where
  cell lastAddress : Bytes32
  entry identify uses addressInputs where
    when enabled readSelf as own
    when enabled write lastAddress := own
    return address : Bytes32 := own
  end
end
