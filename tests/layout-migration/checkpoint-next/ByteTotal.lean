import Noctium.Frontend

open scoped Noctium

noctium_circuit increaseInputs where
  public amount : UInt 8
end

/- Version 2 with a checkpoint. A layout migration refuses it, even though everything else about
it is valid. -/
noctium_contract ByteTotal where
  cell sum : UInt 16
  sealed cell layout : UInt 16

  constructor() where
    initialize layout := uint(512)
  end

  entry increase uses increaseInputs where
    read layout as version
    require eq(version, uint(512))
    checkpoint
    read sum as before
    write sum := cast(UInt 16, add(before, amount))
  end
end
