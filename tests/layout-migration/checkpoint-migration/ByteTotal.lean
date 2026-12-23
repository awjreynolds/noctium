import Noctium.Frontend

open scoped Noctium

noctium_circuit migrateInputs where
end

/- The migration with a checkpoint between its two writes. A layout migration refuses it, even
though everything else about it is valid. -/
noctium_contract ByteTotal where
  cell sum : UInt 16
  cell layout : UInt 16

  entry migrate uses migrateInputs where
    read sum as oldLow
    read layout as oldHigh
    write sum := cast(UInt 16,
      add(cast(UInt 8, oldLow), mul(cast(UInt 8, oldHigh), uint(256))))
    checkpoint
    write layout := uint(512)
  end
end
