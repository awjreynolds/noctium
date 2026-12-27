import Noctium.Frontend

open scoped Noctium

noctium_circuit writeInputs where
  public value : UInt 8
end

noctium_circuit readInputs where
end

noctium_contract VerifierMaintenance where
  cell saved : UInt 8

  entry updateValue uses writeInputs where
    assert eq(value, uint(14)), "check failed: eq(value, uint(14))"
    write saved := value
  end

  entry readValue uses readInputs where
    read saved as current
    return value : UInt 8 := current
  end
end
