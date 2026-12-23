import Noctium.Frontend

open scoped Noctium

noctium_circuit migrateInputs where
end

/- The one-time step. Slot 0 holds the old low byte and slot 1 the old high byte. The checked
casts accept only a version 1 state, so the layout number written to slot 1 stops a second run. -/
noctium_contract ByteTotal where
  cell sum : UInt 16
  cell layout : UInt 16

  entry migrate uses migrateInputs where
    read sum as oldLow
    read layout as oldHigh
    write sum := cast(UInt 16,
      add(cast(UInt 8, oldLow), mul(cast(UInt 8, oldHigh), uint(256))))
    write layout := uint(512)
  end
end
