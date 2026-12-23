import Noctium.Frontend

open scoped Noctium

noctium_circuit increaseInputs where
  public amount : UInt 8
end

noctium_circuit totalInputs where
end

/- Version 2 keeps the total in one cell. The sealed layout number is outside the version 1
range of the same slot, so no state fits both versions. -/
noctium_contract ByteTotal where
  cell sum : UInt 16
  sealed cell layout : UInt 16

  constructor() where
    initialize layout := uint(512)
  end

  entry increase uses increaseInputs where
    read layout as version
    require eq(version, uint(512))
    read sum as before
    write sum := cast(UInt 16, add(before, amount))
  end

  entry total uses totalInputs where
    read layout as version
    require eq(version, uint(512))
    read sum as current
    return value : UInt 16 := current
  end
end
