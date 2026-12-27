import Noctium.Frontend

open scoped Noctium

noctium_circuit totalInputs where
end

noctium_contract ByteTotal where
  cell sum : UInt 16
  sealed cell layout : UInt 16

  constructor() where
    initialize layout := uint(513)
  end

  entry total uses totalInputs where
    read layout as version
    assert eq(version, uint(513)), "check failed: eq(version, uint(513))"
    read sum as current
    return value : UInt 16 := current
  end
end
